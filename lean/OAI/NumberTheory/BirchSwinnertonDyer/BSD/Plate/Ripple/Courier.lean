module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ripple.Read
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ripple.Profile.Blend

/-! # Compose the interpolants from larger configurations -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ripple

open Function Common TruncPath Cord
open scoped TensorProduct


open Profile Wake
variable {G : Mesh} {h : ℕ} {H : Cord G} {B : Board G}
variable {I J K : Type} {P : Profile h H I} {Q : Profile h H J} {R : Profile h H K}

/-- A filtered linear operation, varying polynomially. -/
structure Parcel (B : Board G) (P : Profile h H I) (Q : Profile h H J) where
  step : ∀ v, B.Tape v → P.steps Q v
  read : B.Reads P.L Q.L (fun v p => (step v p).val)

namespace Parcel

def Signed (f : Parcel B P Q) (c : ℚ) (p : I → Option J) : Prop := ∀ v t, P.Sign Q c p (f.step v t)

def stay (B : Board G) (P : Profile h H I) : Parcel B P P where
  step v _ := P.stay v
  read := B.hom (hom_id _)

def next (f : Parcel B P Q) (g : Parcel B Q R) : Parcel B P R where
  step v t := nextMove (f.step v t) (g.step v t)
  read := g.read.comp f.read


lemma read_part (f : Parcel B P Q) (i) :
    B.Reads (P.F i) (Q.F i) (fun v t => part i (f.step v t)) :=
  Board.mono (Q.stable i).subtype (fun _ => Subtype.val_injective)
    (f.read.pre (P.stable i).subtype)

variable [Fintype I] [Fintype J]

open Classical in
def mix (s : Seed I J) (f : Deck I J h → Parcel B P Q) : Parcel B P Q where
  step v t := blend s (fun d => (f d).step v t)
  read := by
    simp only [blend,Submodule.coe_sum,Submodule.coe_smul_of_tower]
    exact Board.Reads.sum _ (fun d => (f d).read.smul (Deck.stamp s d))

end Parcel

structure Courier (B : Board G) (h : ℕ) (H : Cord G) where
  family : ∀ {J : Type} [Fintype J], Profile h H J → Prop
  low : 0 < h
  upstream : ∀ {J : Type} [Fintype J] {Q}, @family J _ Q →
    ∃ (I : Type) (_ : Fintype I) (P : Profile h H I),
      family P ∧ Deck.Room I J h ∧ Nonempty I ∧
      ∀ d : Deck I J h, ∃ f : Parcel B P Q, f.Signed d.scale d.pin

inductive Letter (Q : Profile h H J) :
    ∀ (X : Cord G) (n : ℕ), (∀ v, X v →ₗ[ℚ] Q.Gr n v) → Prop where
  | handle : Letter Q H 1 Q.handle
  | hook (t) : Letter Q (H.tensor H) 2 (Q.hook t)

variable {X : Cord G} {n : ℕ}

lemma Letter.hom {a} (ha : Letter Q X n a) : X.Hom (Q.Gr n) a := by
  cases ha with
  | handle => exact Q.hom_handle
  | hook t => exact Q.hom_hook t

/-- A map on the graded has a lift into the filtered object. -/
def Lift (B : Board G) (Q : Profile h H J) (X : Cord G) (n)
    (a : ∀ v, X v →ₗ[ℚ] Q.Gr n v) : Prop :=
  ∃ s, B.Reads X (Q.F n) s ∧ ∀ v t x, Q.gr n v (s v t x) = a v x

namespace Courier

lemma seed [Fintype I] [Fintype J] [Nonempty I] (room : Deck.Room I J h) (low : 0 < h)
    {f : Deck I J h → Parcel B P Q} (hf : ∀ d, (f d).Signed d.scale d.pin)
    {a} (ha : Letter Q X n a) :
    ∃ (s : Seed I J), ∃ b, s.target = n ∧ Letter P X n b ∧
      ∀ v p x, grade n ((Parcel.mix s f).step v p) (b v x) = a v x := by
  cases ha with
  | handle =>
    exact ⟨none, _, rfl, .handle, fun v p => keep_handle room (fun d => hf d v p) low⟩
  | hook t =>
    obtain ⟨i⟩ := ‹Nonempty I›
    exact ⟨some (i,t), _, rfl, .hook i, fun v p => keep_hook room (fun d => hf d v p) i t⟩


variable (C : Courier B h H) [Fintype J]

lemma chain (ok : C.family Q) {a} (ha : Letter Q X n a) (k : ℕ) :
    ∃ (I : Type) (P : Profile h H I) (f : Parcel B P Q), ∃ b, Letter P X n b ∧
      (∀ v p x, grade n (f.step v p) (b v x) = a v x) ∧
      (∀ v p, ∀ x ∈ P.W (n+1) v, (f.step v p).val x ∈ Q.W (n+1+k) v) := by
  induction k generalizing J with
  | zero => exact ⟨J, Q, .stay _ _,a,ha, fun _ _ _ => grade_stay _, fun _ _ _ => id⟩
  | succ k ih =>
    obtain ⟨I,_,P,hP,room,_,e⟩ := C.upstream ok
    choose f hf using e
    obtain ⟨s,b,target,hb,m⟩ := seed room C.low hf ha
    obtain ⟨K,R,g,c,hc,l,r⟩ := ih hP hb
    let F := Parcel.mix s f
    refine ⟨K,R,g.next F,c,hc, fun v p x => ?_, fun v p x hx => ?_⟩
    · change grade n (nextMove (g.step v p) (F.step v p)) (c v x) = _
      rw [grade_next,l]
      exact m v p x
    · let y : P.W (n+1+k) v := ⟨_,r v p x hx⟩
      apply (Q.gr_zero (part (n+1+k) (F.step v p) y)).mp
      rw [← grade_gr]
      exact killed room (fun d => hf d v p) s (by omega) _

/-- Interpolate h times, restrict, factor through graded, precompose
the upstream letter. In the hook case the precomposition thus uses
the image of the upstream hook (the peripheral line). -/
lemma letter (ok : C.family Q) {a} (ha : Letter Q X n a) : Lift B Q X n a := by
  obtain ⟨I,P,f,b,hb,g,r⟩ := C.chain ok ha h
  have z v p y (e : P.gr n v y = 0) : part n (f.step v p) y = 0 := by
    have k := Q.anti (show h+1 ≤ n+1+h by omega) v (r v p _ ((P.gr_zero y).mp e))
    rw [Q.high,Submodule.mem_bot] at k
    exact Subtype.ext k
  obtain ⟨s,t,u⟩ := Board.descend (P.hom_gr n) (P.onto n) (f.read_part n) z
  refine ⟨_, t.pre hb.hom, fun v p x => ?_⟩
  obtain ⟨y,e⟩ := P.onto n v (b v x)
  rw [LinearMap.comp_apply, ← e]
  exact (congrArg (Q.gr n v) (u v p y)).trans
    ((grade_gr n (f.step v p) y).symm.trans
      ((congrArg (grade n (f.step v p)) e).trans (g v p x)))

end Courier

def Clear (D : Clarity H) (B : Board G) (Q : Profile h H J) (n : ℕ) : Prop :=
  D.select (Q.Gr n) ∧ Lift B Q (Q.Gr n) n (fun _ => LinearMap.id)

namespace Clear
variable (D : Clarity H)

lemma quot {a} (s : D.select X) (ha : X.Hom (Q.Gr n) a) (g : Lift B Q X n a)
    (onto : ∀ v, Surjective (a v)) :
    Clear D B Q n := by
  obtain ⟨t,r,k,e⟩ := D.quotient s ha onto
  obtain ⟨f,l,p⟩ := g
  exact ⟨t,_,l.pre k, fun v u x => (p v u (r v x)).trans (e v x)⟩

lemma presentation {ι : Type} [Finite ι] (Y : ι → Cord G)
    (a : ∀ i v, Y i v →ₗ[ℚ] Q.Gr n v)
    (s : ∀ i, D.select (Y i)) (ha : ∀ i, (Y i).Hom (Q.Gr n) (a i))
    (g : ∀ i, Lift B Q (Y i) n (a i))
    (span : ∀ v, ⊤ ≤ ⨆ i, LinearMap.range (a i v)) :
    Clear D B Q n := by
  classical
  let := Fintype.ofFinite ι
  refine quot D (D.pi s) (hom_sum_apply (s := Finset.univ)
    (fun i _ => (ha i).comp (hom_proj Y i))) ?_ ?_
  · choose f h e using g
    refine ⟨_, Board.Reads.sum Finset.univ (fun i => (h i).pre (hom_proj Y i)), fun v p x => ?_⟩
    simp [LinearMap.sum_apply,e]
  · intro v
    refine LinearMap.range_eq_top.mp (top_unique ((span v).trans (iSup_le fun i => ?_)))
    rintro _ ⟨x,rfl⟩
    let w : ∀ j, Y j v := Pi.single i x
    refine ⟨w, ?_⟩
    rw [LinearMap.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · exact congrArg (a i v) (show w i = x by simp [w])
    intro j _ k
    exact (congrArg (a j v) (show w j = 0 by simp [w, k])).trans (map_zero _)

variable {D}
lemma join {i j} (e : i+j=n) (hi : Clear D B Q i) (hj : Clear D B Q j) :
    Lift B Q ((Q.Gr i).tensor (Q.Gr j)) n (fun v => TensorProduct.lift (Q.join e v)) := by
  obtain ⟨f,h,k⟩ := hi.2
  obtain ⟨g,r,s⟩ := hj.2
  refine ⟨_, (h.tensor r).post (Q.pair_cup e).lift, fun v u z => ?_⟩
  change Q.Gr i v ⊗[ℚ] Q.Gr j v at z
  induction z with
  | add _ _ a b => rw [map_add,map_add,map_add,a,b]
  | tmul x y =>
    exact (Q.join_gr e (f v u x) (g v u y)).symm.trans
      (congrArg₂ (fun a b => Q.join e v a b) (k v u x) (s v u y))

end Clear

lemma Courier.clear (C : Courier B h H) (D : Clarity H) [Fintype J] (ok : C.family Q)
    (n) (pos : 0 < n) : Clear D B Q n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases show n=1 ∨ n=2 ∨ 3 ≤ n by omega with rfl|rfl|high
    · exact Clear.quot D D.base Q.hom_handle (C.letter ok .handle) Q.onto_handle
    · exact Clear.presentation D _ Q.hook (fun _ => D.tensor D.base D.base) Q.hom_hook
        (fun i => C.letter ok (.hook i)) Q.span
    · have a (t : Adams.Fork n) := ih t.i t.lt.1 t.pos
      have b (t : Adams.Fork n) := ih t.j t.lt.2 t.pos'
      refine Clear.presentation D _ _ (fun t => D.tensor (a t).1 (b t).1)
        (fun t => (Q.pair_join t.total).lift) (fun t => Clear.join _ (a t) (b t)) ?_
      intro v z _
      refine Q.full high _ (fun t x y => ?_) z
      apply Submodule.mem_iSup_of_mem t
      exact ⟨x ⊗ₜ[ℚ] y, TensorProduct.lift.tmul _ _⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ripple
