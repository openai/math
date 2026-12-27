module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Press.Arena
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Press.Sector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Press.Expand

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum

namespace Press

open Gauss
open scoped Classical

universe u v
variable {Op : Type v} [Ring Op] [Algebra ℚ Op]
variable {M : Arena Op} {d Tag : Type} [Fintype d]

/-!
# Pressure game for a finite polynomial system

A setup prices tags, assigning a leg and bonus to each. A finite
system is a finite collection of taps (signal with tag). The games
come from
* one tap leg per available site; choices are words in taps
  at that site;
* row leg: choice of a row monomial;
* entry: coefficient of that monomial in the product across legs;
* score: total bonuses minus a common row penalty per degree, then
  divided by the scale.
-/

abbrev System (M : Arena Op) (Tag : Type) := Finset (M.A × Tag)

def Fresh (x : M.Row) (S : System M Tag) : Prop :=
  ∀ tap ∈ S, M.Fresh x tap.1

structure Setup (Op : Type v) [Ring Op] [Algebra ℚ Op] (d Tag : Type) [Fintype d] where
  K : Type
  [fin : Fintype K]
  leg : Tag → K
  bonus : Tag → ℝ
  T : ℝ
  T_pos : 0 < T
  a : ℝ
  a_pos : 0 < a
  pos : Option K → Point d
  origin : pos none = 0
  E : Engine Op pos

attribute [instance] Setup.fin

namespace Setup

variable (C : Setup Op d Tag)

inductive Can (S : System M Tag) (k : C.K) : M.A → ℝ → Prop
  | one : Can S k 1 0
  | atom {f t} : (f,t) ∈ S → C.leg t = k → Can S k f (C.bonus t)
  | mul {f g b c} : Can S k f b → Can S k g c → Can S k (f*g) (b+c)

structure Word (S : System M Tag) (k : C.K) where
  val : M.A
  bonus : ℝ
  can : C.Can S k val bonus

abbrev Words (S : System M Tag) := ∀ k, C.Word S k

namespace Words
variable {C} {S : System M Tag}

def val (w : C.Words S) : M.A := ∏ k, (w k).val

def bonus (w : C.Words S) : ℝ := ∑ k, (w k).bonus

end Words

abbrev Menu (S : System M Tag) : Option C.K → Type v
  | none => M.Exp
  | some k => C.Word S k

abbrev wordsOf {C : Setup Op d Tag} {S : System M Tag} (x : ∀ l, C.Menu S l) : C.Words S :=
  fun k => x (some k)

abbrev row {C : Setup Op d Tag} {S : System M Tag} (x : ∀ l, C.Menu S l) : M.Exp := x none

def score (i : M.Exp) (b : ℝ) : ℝ := (b - C.a * i.degree) / C.T

def game (S : System M Tag) : Game (Option C.K) Op where
  D := C.Menu S
  entry x := M.coeff (row x) (wordsOf x).val
  score x := C.score (row x) (wordsOf x).bonus

abbrev Cap (S : System M Tag) (p : ℝ) := (C.game S).Cap C.E p

theorem seed (S : System M Tag) : (C.game S).Seed := by
  let x : ∀ l, C.Menu S l
    | none => (0 : M.Exp)
    | some _ => ⟨1,0,.one⟩
  refine ⟨x, ?_⟩
  change M.coeff 0 (∏ _ : C.K, 1) = 1 ∧ C.score (0:M.Exp) (∑ _ : C.K, 0) = 0
  simp [Arena.coeff_one, score]

variable {C} {S S' : System M Tag} {k : C.K} {f : M.A} {b : ℝ}

theorem Can.pow (h : C.Can S k f b) (n : ℕ) : C.Can S k (f^n) (b*n) := by
  induction n with
  | zero => simp; exact .one
  | succ n ih => rw [pow_succ, Nat.cast_succ, mul_add, mul_one]; exact ih.mul h

theorem Can.mono (h : C.Can S k f b)
    (hsub : ∀ ⦃f t⦄, (f,t) ∈ S → C.leg t = k → (f,t) ∈ S') :
    C.Can S' k f b := by
  induction h with
  | one => exact .one
  | atom hf he => exact .atom (hsub hf he) he
  | mul _ _ ih jh => exact ih.mul jh

theorem Can.fresh (h : C.Can S k f b) {x : M.Row} (hx : Fresh x S) : M.Fresh x f := by
  induction h with
  | one => exact M.fresh_one _
  | atom hf => exact hx _ hf
  | mul _ _ ih jh => exact ih.mul jh

theorem Words.fresh {x : M.Row} (w : C.Words S) (hx : Fresh x S) : M.Fresh x w.val :=
  Arena.fresh_prod fun k _ => (w k).can.fresh hx

theorem cap_sub {p : ℝ} (h : S ⊆ S') (hh : C.Cap S' p) : C.Cap S p := by
  let f : ∀ l, C.Menu S l → C.Menu S' l
    | none => id
    | some k => fun (w : C.Word S k) => ⟨w.val, w.bonus, w.can.mono (fun _ _ hw _ => h hw)⟩
  exact Game.cap_map (g := C.game S) hh f (fun _ => ⟨rfl, le_rfl⟩)

theorem Can.empty (h : C.Can ∅ k f b) : f = 1 ∧ b = 0 := by
  induction h with
  | one => exact ⟨rfl,rfl⟩
  | atom hf => simp at hf
  | mul _ _ ih jh => simp [ih,jh]

theorem Words.empty (w : C.Words (∅:System M Tag)) : w.val = 1 ∧ w.bonus = 0 := by
  simp [val, bonus, fun k => (w k).can.empty]

theorem cap_empty (C : Setup Op d Tag) : C.Cap (∅:System M Tag) 0 := by
  apply Game.cap_pos
  intro I _ _ w hw A t b he hx
  obtain ⟨x,_⟩ := Game.exists_ne_zero hx
  have hb : b ≤ 0 := (he x).trans (Finset.sum_nonpos fun i _ => by
    change C.score _ (Words.bonus _) ≤ 0
    rw [(Words.empty _).2, score]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
      (mul_nonneg C.a_pos.le (Nat.cast_nonneg _))) C.T_pos.le)
  apply le_trans _ (Real.one_le_exp (by simpa using hb : (0 : ℝ) ≤ _))
  let f := fun r => w.π (fun i => M.coeff (t none r i) 1)
  have e : (C.game (∅:System M Tag)).table w t = fun y => f (y none) * ((1 : ℚ) • (1 : w.G)) := by
    funext y
    rw [one_smul, mul_one]
    apply congrArg w.π
    funext i
    change M.coeff (t none (y none) i) (Words.val _) = M.coeff _ 1
    rw [(Words.empty _).1]
  have : Nonempty A.ix := ⟨x⟩
  rw [Game.val, e]
  exact (w.left A _ C.origin f _).trans_eq
    ((w.scalar A (fun _ => 1)).trans (C.E.geom.toScalar.one _))

end Setup

variable {S S' : System M Tag}

def Face (axis : M.Axis) (S S' : System M Tag) : Prop :=
  ∀ ⦃f t⦄, (f,t) ∈ S → ∃ g a, (g,t) ∈ S' ∧ M.Face axis f g a

variable {axis : M.Axis}

theorem Face.union {V V'} (h : Face axis S S') (k : Face axis V V') :
    Face axis (S ∪ V) (S' ∪ V') := by
  intro f t hf
  rcases Finset.mem_union.mp hf with hf|hf
  · obtain ⟨g,a,e,d⟩ := h hf; exact ⟨g,a,Finset.mem_union_left _ e,d⟩
  · obtain ⟨g,a,e,d⟩ := k hf; exact ⟨g,a,Finset.mem_union_right _ e,d⟩

theorem face_fixed {J : Type} [Fintype J] {y : J → M.Row}
    (hy : ∀ j, Fresh (y j) S) (u : ℝ) :
    Face (M.axis y u) S S :=
  fun _ _ hf => ⟨_,_,hf,M.face_fixed y u (fun j => hy j _ hf)⟩

namespace Setup

variable {C : Setup Op d Tag} {k : C.K}

theorem Can.face (h : Face axis S S') {f b} (hf : C.Can S k f b) :
    ∃ g a, C.Can S' k g b ∧ M.Face axis f g a := by
  induction hf with
  | one => exact ⟨_,_,.one,.one⟩
  | atom m e =>
    obtain ⟨_,_,g,r⟩ := h m; exact ⟨_,_,.atom g e,r⟩
  | mul _ _ ih jh =>
    obtain ⟨_,_,g,r⟩ := ih
    obtain ⟨_,_,k,s⟩ := jh
    exact ⟨_,_,g.mul k,r.mul s⟩

theorem cap_face (h : Face axis S S') {p} (hp : C.Cap S' p) : C.Cap S p := by
  choose g a hag hface using fun k (w : C.Word S k) => w.can.face h
  let stat : ∀ l, C.Menu S l → ℝ
  | none => fun i => axis i
  | some k => fun w => -a k w
  let f : ∀ l, C.Menu S l → C.Menu S' l
  | none => id
  | some k => fun (w : C.Word S k) => ⟨g k w,w.bonus,hag k w⟩
  apply Game.cap_face hp stat f
  intro x _ _
  have hf := Arena.face_prod (t:=Finset.univ) (fun k _ => hface k (x (some k)))
  have eq : ∑ l, stat l (x l) = axis (row x) - ∑ k, a k (x (some k)) := by
    simp [Fintype.sum_option,stat,row,sub_eq_add_neg]
  exact ⟨le_rfl,
    fun e => hf.fixed (row x) (sub_ne_zero.mp (eq ▸ e)),
    fun e => hf.above (row x) (sub_nonneg.mp (eq ▸ e))⟩

end Setup

/-! ## Embedding one arena into another -/

structure Lift (M N : Arena Op) where
  push : M.A →ₐ[ℚ] N.A
  y : M.Row → N.Row
  aug (f) : N.aug (push f) = M.aug f
  push_X (x) : push (M.X x) = N.X (y x)
  coeff (f i) : N.coeff (i.mapDomain y) (push f) = M.coeff i f
  support (f i) : N.coeff i (push f) ≠ 0 → i ∈ Set.range (Finsupp.mapDomain y)

variable {N : Arena Op} (L : Lift M N)

attribute [simp] Lift.aug Lift.push_X

def Lift.taps (t : M.A × Tag) : N.A × Tag := (L.push t.1, t.2)

theorem Lift.fresh {x : N.Row} (hx : x ∉ Set.range L.y) (f : M.A) : N.Fresh x (L.push f) := by
  intro i hi
  obtain ⟨j,rfl⟩ := L.support _ _ hi
  exact _root_.Finsupp.mapDomain_of_notMem_range j _ hx

namespace Setup

variable {C : Setup Op d Tag} {k : C.K}

theorem Can.push {f b} (h : C.Can S k f b) :
    C.Can (S.image L.taps) k (L.push f) b := by
  induction h with
  | one => rw [map_one]; exact .one
  | atom m e => exact .atom (Finset.mem_image.mpr ⟨_,m,rfl⟩) e
  | mul _ _ ih jh => rw [map_mul]; exact ih.mul jh

theorem Can.preimage {f b} (h : C.Can (S.image L.taps) k f b) :
    ∃ g, C.Can S k g b ∧ L.push g = f := by
  induction h with
  | one => exact ⟨_,.one,map_one _⟩
  | atom m e =>
    obtain ⟨⟨g,t⟩,u,h⟩ := Finset.mem_image.mp m
    obtain ⟨hh,rfl⟩ := Prod.mk.inj h
    exact ⟨g,.atom u e,hh⟩
  | mul _ _ ih jh =>
    obtain ⟨_,h,rfl⟩ := ih
    obtain ⟨_,k,rfl⟩ := jh
    exact ⟨_,h.mul k,map_mul ..⟩

theorem play_entry (i : M.Exp) (w : C.Words S) :
    (C.game S).entry ((C.game S).plug i w) = M.coeff i w.val := rfl

theorem play_score (i : M.Exp) (w : C.Words S) :
    (C.game S).score ((C.game S).plug i w) = C.score i w.bonus := rfl

theorem cap_image {p} :
    C.Cap (S.image L.taps) p ↔ C.Cap S p := by
  let V := S.image L.taps
  constructor
  · intro h
    let f k (w : C.Word S k) : C.Word V k := ⟨_,_,w.can.push L⟩
    refine Game.cap_row h C.origin f fun i => .inr ⟨i.mapDomain L.y,?_⟩
    intro w
    simp only [play_entry,play_score,Words.val,f, ←map_prod,L.coeff,
      score,Finsupp.degree_mapDomain]
    exact ⟨trivial,le_rfl⟩
  · intro h
    choose g hg e using fun k (w : C.Word V k) => w.can.preimage L
    let f k w : C.Word S k := ⟨_,_,hg k w⟩
    have val (w : C.Words V) :
        L.push (Words.val (fun k => f k (w k))) = w.val := by simp [Words.val,f,e]
    refine Game.cap_row h C.origin f fun i => ?_
    by_cases hi : i ∈ Set.range (Finsupp.mapDomain L.y)
    · obtain ⟨j,rfl⟩ := hi
      right; use j; intro w
      simp only [play_entry,play_score]
      rw [←val w,L.coeff,score,Finsupp.degree_mapDomain]
      exact ⟨rfl,le_rfl⟩
    · left
      intro w
      rw [play_entry, ←val w]
      exact not_ne_iff.mp (mt (L.support _ _) hi)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Press.Setup
