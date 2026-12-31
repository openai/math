module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Morphisms
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.AW
public import Mathlib.Algebra.Group.ULift

/-!
## Nonaugmented semicosimplicial groups

Type 0, backed by `CoAb`.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf

structure Ladder where
  X : ℕ → Type
  [add (n : ℕ) : AddCommGroup (X n)]
  map {m n} : Δ (m+1) (n+1) → (X m →+ X n)
  map_id (n : ℕ) (x : X n) : map (.id _) x = x
  map_comp {l m n} (g : Δ (m+1) (n+1)) (f : Δ (l+1) (m+1)) (x : X l) :
    map (g.comp f) x = map g (map f x)

attribute [instance] Ladder.add

namespace Ladder

open Finset

def lift {M N : Type} [AddCommGroup M] [AddCommGroup N] (f : M →+ N) :
    ULift.{1} M →+ ULift.{1} N :=
  AddMonoidHom.mk' (fun x ↦ ⟨f x.down⟩) fun x y ↦ congrArg ULift.up (map_add f x.down y.down)

variable (A B C : Ladder)

@[instance_reducible]
def term : ℕ → Ab
  | 0 => .of PUnit
  | n+1 => .of (ULift (A.X n))

@[instance_reducible]
def face : {m n : ℕ} → Δ m n → (A.term m →+ A.term n)
  | _+1, _+1, g => lift (A.map g)
  | 0, _, _ => 0
  | _+1, 0, _ => 0

@[instance_reducible]
def coAb : CoAb where
  X := A.term
  map := @face A
  map_id n x := by
    cases n
    · rfl
    · cases x; exact congrArg ULift.up (A.map_id ..)
  map_comp {l m n} g f x := by
    cases n
    · rfl
    cases m
    · cases l
      · rfl
      · exact (f 0).elim0
    cases l
    · rw [show x = 0 from rfl,map_zero,map_zero,map_zero]
    · cases x; exact congrArg ULift.up (A.map_comp ..)

abbrev cx : Cx := A.coAb.cx

def down (n) : A.cx.X n ≃+ A.X n where
  toFun := ULift.down
  invFun := ULift.up
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

lemma d (n) (x) :
    A.down (n+1) (A.cx.d n x) =
    ∑ i ∈ range (n+2), sgn i • A.map (.δ _ i) (A.down n x) := by
  change A.down (n+1) (A.coAb.alt (n+1) x) = _
  rw [CoAb.alt_apply,map_sum]
  exact sum_congr rfl (fun _ _ ↦ by rw [map_zsmul]; rfl)

def arrow (f : ∀ n, A.X n →+ B.X n)
    (h : ∀ {m n} (g : Δ (m+1) (n+1)) x, B.map g (f m x) = f n (A.map g x)) :
    A.cx.Hom B.cx where
  f n := lift (f n)
  comm n x := by
    apply (B.down _).injective
    rw [d]
    change (∑ i ∈ range _, _ • B.map _ (f n (A.down n x))) = f _ (A.down _ (A.cx.d n x))
    simp only [d,h,map_sum,map_zsmul]

lemma arrow_f (f h) (n) (x) :
    B.down n ((A.arrow B f h).f n x) = f n (A.down n x) := rfl

def augment {M : Type} [AddCommGroup M] (f : M →+ A.X 0)
    (h : ∀ x, A.map (.δ 1 0) (f x) = A.map (.δ 1 1) (f x)) :
    (Cx.one (.of (ULift M))).Hom A.cx :=
  Cx.augment (lift f) (fun x ↦ (A.down _).injective (by
    rw [d,map_zero,show A.down 0 (lift f x) = f x.down from rfl]
    simp [sum_range_succ,h,sgn]))

section pair

variable (m : ∀ n, A.X n →+ B.X n →+ C.X n)

def op : ∀ n, A.term n →+ B.term n →+ C.term n
  | 0 => 0
  | n+1 =>
    bi (fun x y ↦ ULift.up (m n x.down y.down))
      (fun x x' y ↦ congrArg ULift.up (DFunLike.congr_fun (map_add (m n) x.down x'.down) y.down))
      (fun x y y' ↦ congrArg ULift.up (map_add (m n x.down) y.down y'.down))

variable (h : ∀ {i j} (g : Δ (i+1) (j+1)) x y,
    C.map g (m i x y) = m j (A.map g x) (B.map g y))

def cup : A.cx.Pair B.cx C.cx :=
  (show A.coAb.Pair B.coAb C.coAb from {
    mul := op A B C m
    natural {i j} g x y := by
      cases j
      · rfl
      cases i
      · rw [show x = 0 from rfl]; simp
      · exact congrArg ULift.up (h g x.down y.down)
  }).cx

lemma down_cup {i j k} (e : i+j=k) (x y) :
    C.down k ((A.cup B C m h).cup e x y) =
    m k (A.map (.front (by omega)) (A.down i x)) (B.map (.back (by omega)) (B.down j y)) := rfl

end pair

end Ladder
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf

end
end

/-!
## Associated graded terms

A module attached to each nilpotent thickening; the kernel when decreasing the
envelope order by one.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf

structure Tube (d : ℕ) (A : Type) [CommRing A] where
  T : Type
  [ring : CommRing T]
  p : T →+* A
  surj : Function.Surjective p
  nil : RingHom.ker p ^ (d+1) = ⊥

attribute [instance] Tube.ring

variable {d : ℕ} {A B : Type} [CommRing A] [CommRing B]

namespace Tube

variable (X : Tube d A) (Y : Tube d B)

/-- Top layer of infinitesimals. -/
def Layer : Type := ↥(RingHom.ker X.p ^ d)

instance : AddCommGroup X.Layer := inferInstanceAs (AddCommGroup ↥(_ : Ideal X.T))

def inc : X.Layer →+ X.T where
  toFun := Subtype.val
  map_zero' := rfl
  map_add' _ _ := rfl

lemma inj : Function.Injective X.inc := Subtype.val_injective

lemma mem (z : X.Layer) : X.inc z ∈ RingHom.ker X.p ^ d := z.2

lemma annul (t : X.T) (ht : X.p t = 0) (z : X.Layer) : t * X.inc z = 0 := by
  have := Ideal.mul_mem_mul (show t ∈ RingHom.ker X.p from ht) (X.mem z)
  rw [← pow_succ',X.nil] at this
  exact this

instance : SMul A X.Layer where
  smul a z := ⟨(X.surj a).choose * X.inc z, Ideal.mul_mem_left _ _ (X.mem z)⟩

lemma inc_smul (t : X.T) (z : X.Layer) : X.inc (X.p t • z) = t * X.inc z := by
  change (X.surj (X.p t)).choose * _ = _
  rw [← sub_eq_zero, ← sub_mul]
  exact X.annul _ (by rw [map_sub,(X.surj _).choose_spec,sub_self]) z

instance : Module A X.Layer where
  one_smul z := X.inj (by rw [← map_one X.p, X.inc_smul, one_mul])
  zero_smul z := X.inj (by rw [← map_zero X.p, X.inc_smul, zero_mul, map_zero])
  mul_smul a b z := X.inj (by
    obtain ⟨a,rfl⟩ := X.surj a
    obtain ⟨b,rfl⟩ := X.surj b
    rw [← map_mul,X.inc_smul,X.inc_smul,X.inc_smul,mul_assoc])
  add_smul a b z := X.inj (by
    obtain ⟨a,rfl⟩ := X.surj a
    obtain ⟨b,rfl⟩ := X.surj b
    rw [← map_add,map_add X.inc,X.inc_smul,X.inc_smul,X.inc_smul,add_mul])
  smul_add a z z' := X.inj (by
    obtain ⟨a,rfl⟩ := X.surj a
    rw [X.inc_smul,map_add,map_add,X.inc_smul,X.inc_smul,mul_add])
  smul_zero a := X.inj (by
    obtain ⟨a,rfl⟩ := X.surj a
    rw [X.inc_smul,map_zero,mul_zero])

section map

variable (f : A →+* B) (g : X.T →+* Y.T) (h : Y.p.comp g = f.comp X.p)

include h

lemma map_mem : RingHom.ker X.p ^ d ≤ Ideal.comap g (RingHom.ker Y.p ^ d) := by
  rw [← Ideal.map_le_iff_le_comap,Ideal.map_pow]
  refine Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr ?_) d
  intro t ht
  change X.p t = 0 at ht
  change Y.p.comp g t = 0
  rw [h,RingHom.comp_apply,ht,map_zero]

def map : X.Layer →+ Y.Layer where
  toFun z := ⟨g (X.inc z), X.map_mem Y f g h (X.mem z)⟩
  map_zero' := Subtype.ext (show g (X.inc 0) = 0 by rw [map_zero,map_zero])
  map_add' _ _ := Subtype.ext (show g (X.inc (_+_)) = g _ + g _ by rw [map_add,map_add])

lemma inc_map (z : X.Layer) : Y.inc (X.map Y f g h z) = g (X.inc z) := rfl

lemma map_smul (a : A) (z : X.Layer) :
    X.map Y f g h (a • z) = f a • X.map Y f g h z := by
  obtain ⟨t,rfl⟩ := X.surj a
  have e : Y.p (g t) = f (X.p t) := DFunLike.congr_fun h t
  exact Y.inj (by rw [← e,Y.inc_smul,inc_map,inc_map,X.inc_smul,map_mul])

end map

end Tube

namespace Env

variable {R : Type} [CommRing R] (s : R) (d : ℕ) (x : R →+* A) (I : Type) [Nonempty I]

@[instance_reducible]
def tube : Tube d (Red s x) where
  T := Env s (d+1) x I
  p := red s d x I
  surj := red_surj s d x I
  nil := nil s d x I

omit [Nonempty I] in
lemma ker_cut : RingHom.ker (cut s d x I) = RingHom.ker (red s d x I) ^ d := by
  apply le_antisymm (ker_cut_le ..)
  rw [ker_red, ← Ideal.map_pow, Ideal.map_le_iff_le_comap]
  intro p hp
  change cut _ _ _ _ _ = 0
  rw [cut_mk,mk_eq_zero]
  exact (show _ ≤ rel s d x I from le_sup_right) hp

lemma exact_cut (z : Env s (d+1) x I) :
    (∃ w, (tube s d x I).inc w = z) ↔ cut s d x I z = 0 := by
  rw [← RingHom.mem_ker, ker_cut]
  exact ⟨by rintro ⟨w,rfl⟩; exact w.2, fun hz ↦ ⟨⟨z,hz⟩,rfl⟩⟩

end Env

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf

end
end

/-!
## Semicosimplicial thickenings

Associated graded layers as a ladder; scalar action on its cohomology.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf

structure Diagram (d : ℕ) (A : Type) [CommRing A] where
  X (n : ℕ) : Tube d A
  face {m n} : Δ (m+1) (n+1) → ((X m).T →+* (X n).T)
  over {m n} (α : Δ (m+1) (n+1)) : (X n).p.comp (face α) = (X m).p
  identity (n : ℕ) : face (.id (n+1)) = RingHom.id _
  comp {l m n} (α : Δ (m+1) (n+1)) (β : Δ (l+1) (m+1)) :
    face (α.comp β) = (face α).comp (face β)

namespace Diagram

variable {d : ℕ} {A B : Type} [CommRing A] [CommRing B]
  (D : Diagram d A) (E : Diagram d B)

abbrev ladder : Ladder where
  X n := (D.X n).Layer
  map α := (D.X _).map _ (RingHom.id _) (D.face α) (D.over α)
  map_id n x := (D.X n).inj (by rw [Tube.inc_map,D.identity]; rfl)
  map_comp α β x := (D.X _).inj (by rw [Tube.inc_map,Tube.inc_map,Tube.inc_map,D.comp]; rfl)

abbrev cx := D.ladder.cx

def down (n : ℕ) : D.cx.X n ≃+ (D.X n).Layer := D.ladder.down _

lemma inc_map {m n} (α : Δ (m+1) (n+1)) (z) :
    (D.X n).inc (D.ladder.map α z) = D.face α ((D.X m).inc z) := rfl

lemma map_smul {m n} (α : Δ (m+1) (n+1)) (a : A) (z) :
    D.ladder.map α (a • z) = a • D.ladder.map α z :=
  (D.X m).map_smul _ (RingHom.id _) (D.face α) (D.over α) a z

def scale (a : A) : D.cx.Hom D.cx :=
  D.ladder.arrow _ (fun _ ↦ AddMonoidHom.mk' (fun z ↦ a • z) (smul_add a))
    (fun α ↦ D.map_smul α a)

lemma down_scale (a : A) (n) (z) :
    D.down n ((D.scale a).f n z) = a • D.down n z := rfl

def rho (q : ℕ) : A →+* AddMonoid.End (D.cx.H q) where
  toFun a := (D.scale a).H q
  map_zero' := by
    have : D.scale 0 = 0 := by
      ext n z; apply (D.down _).injective; rw [down_scale,zero_smul]; simp
    rw [this]; simp; rfl
  map_add' a b := by
    have : D.scale (a+b) = D.scale a + D.scale b := by
      ext n z; apply (D.down _).injective; simp [down_scale,add_smul]
    rw [this]; simp; rfl
  map_one' := by
    have : D.scale 1 = D.cx.id := by
      ext n z; apply (D.down _).injective; simp [down_scale]
    rw [this,Cx.Hom.id_H]; rfl
  map_mul' a b := by
    have : D.scale (a*b) = (D.scale a).comp (D.scale b) := by
      ext n z; apply (D.down _).injective; simp [down_scale,mul_smul]
    rw [this]; simp; rfl

@[instance_reducible]
def moduleH (q : ℕ) : Module A (D.cx.H q) :=
  Module.compHom _ (D.rho q)

structure Hom (f : A →+* B) where
  g (n : ℕ) : (D.X n).T →+* (E.X n).T
  over (n : ℕ) : (E.X n).p.comp (g n) = f.comp (D.X n).p
  natural {m n} (α : Δ (m+1) (n+1)) : (E.face α).comp (g m) = (g n).comp (D.face α)

namespace Hom

variable {D E} {f : A →+* B} (h : D.Hom E f)

def map (n) : (D.X n).Layer →+ (E.X n).Layer :=
  (D.X n).map _ f (h.g n) (h.over n)

lemma inc (n) (z) : (E.X n).inc (h.map n z) = h.g n ((D.X n).inc z) := rfl

lemma smul (n) (a : A) (z) : h.map n (a • z) = f a • h.map n z :=
  (D.X n).map_smul _ f (h.g n) (h.over n) a z

def chain : D.cx.Hom E.cx :=
  D.ladder.arrow _ h.map (fun {_ n} α z ↦ (E.X n).inj (by
    rw [E.inc_map,inc,inc,D.inc_map]
    exact DFunLike.congr_fun (h.natural α) _))

lemma down (n) (z) : E.down n (h.chain.f n z) = h.map n (D.down n z) := rfl

lemma scale (a : A) : h.chain.comp (D.scale a) = (E.scale (f a)).comp h.chain := by
  ext n z
  apply (E.down _).injective
  simp only [Cx.Hom.comp_f, AddMonoidHom.coe_comp, Function.comp_apply,
    down_scale,down,smul]

lemma rho (q) (a : A) (z) :
    h.chain.H q (D.rho q a z) = E.rho q (f a) (h.chain.H q z) := by
  have := congrArg (fun m => Cx.Hom.H m q z) (h.scale a)
  simp at this; exact this

end Hom
end Diagram

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf

end
end

/-!
## The infinitesimal complex
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf

abbrev V (n : ℕ) := Fin (n+1)

variable {R A B C : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  (s : R) (d : ℕ) (x : R →+* A) (y : R →+* B) (z : R →+* C)
  (f : A →+* B) (hf : ∀ r, f (x r) = y r)
  (g : B →+* C) (hg : ∀ r, g (y r) = z r)

namespace Env

variable {I J K : Type}

def face (α : I → J) : Env s d x I →+* Env s d x J :=
  push x x (RingHom.id _) (fun _ ↦ rfl) α dvd_rfl le_rfl

lemma face_c (α : I → J) (r) : face s d x α (c s d x I r) = c s d x J r :=
  push_c ..

lemma face_v (α : I → J) (i a) : face s d x α (v s d x I i a) = v s d x J (α i) a :=
  push_v ..

lemma face_id : face s d x (id : I → I) = RingHom.id _ := push_id _

lemma face_comp (α : J → K) (β : I → J) :
    (face s d x α).comp (face s d x β) = face s d x (α ∘ β) :=
  push_comp ..

lemma red_face (α : I → J) :
    (red s d x J).comp (face s (d+1) x α) = red s d x I := by
  rw [face,red_push,Red.push_id]; rfl

lemma face_push {s t d e} (α : I → J) (hs : t ∣ s) (hd : e ≤ d) :
    (face t e y α).comp (push x y f hf id hs hd) =
    (push x y f hf id hs hd).comp (face s d x α) := by
  apply ext
  · intro; simp only [RingHom.comp_apply,push_c,face_c]
  · intro i a; simp only [RingHom.comp_apply,push_v,face_v,id_eq]

end Env

abbrev envL : Ladder where
  X n := Env s d x (V n)
  map α := (Env.face s d x α).toAddMonoidHom
  map_id _ _ := DFunLike.congr_fun (Env.face_id s d x) _
  map_comp α β _ := DFunLike.congr_fun (Env.face_comp s d x α β).symm _

/-- Infinitesimal complex, precision `d`, mod `s`. -/
@[instance_reducible]
def box : Cx := (envL s d x).cx

abbrev dg : Diagram d (Red s x) where
  X n := Env.tube s d x (V n)
  face α := Env.face s _ x α
  over α := Env.red_face s d x α
  identity _ := Env.face_id ..
  comp α β := (Env.face_comp s _ x α β).symm

/-- Associated graded, index `d`. -/
@[instance_reducible]
def grade : Cx := (dg s d x).cx

def entry (n : ℕ) : (box s d x).X n ≃+ Env s d x (V n) := (envL s d x).down n

lemma entry_d (n) (a) :
    entry s d x (n+1) ((box s d x).d n a) =
    ∑ i ∈ Finset.range (n+2), sgn i • Env.face s d x (Δ.δ _ i) (entry s d x n a) :=
  (envL s d x).d n a

def mulbox : (box s d x).Pair (box s d x) (box s d x) :=
  (envL s d x).cup _ _
    (fun _ ↦ bi (· * ·) add_mul mul_add)
    (fun α ↦ map_mul (Env.face s d x α))

lemma entry_cup {i j k : ℕ} (e : i+j=k) (a b) :
    entry s d x k ((mulbox s d x).cup e a b) =
    Env.face s d x (Δ.front (by omega)) (entry s d x i a) *
    Env.face s d x (Δ.back (by omega)) (entry s d x j b) := rfl

def inc : (grade s d x).Hom (box s (d+1) x) :=
  (dg s d x).ladder.arrow _ (fun _ ↦ Tube.inc _) (fun _ _ ↦ rfl)

section

variable {s d} {t u : R} {e k : ℕ} (hs : t ∣ s) (ht : u ∣ t) (hd : e ≤ d) (he : k ≤ e)

def step : (box s d x).Hom (box t e y) :=
  (envL s d x).arrow _ (fun _ ↦ (Env.push x y f hf id hs hd).toAddMonoidHom)
    (fun α ↦ DFunLike.congr_fun (Env.face_push x y f hf α hs hd))

lemma entry_step (n a) :
    entry t e y n ((step x y f hf hs hd).f n a) =
    Env.push x y f hf id hs hd (entry s d x n a) := rfl

lemma step_id :
    step x x (RingHom.id _) (fun _ ↦ rfl) (dvd_refl s) (le_refl d) = Cx.id _ := by
  ext n a
  apply (entry _ _ _ _).injective
  rw [entry_step,Env.push_id]
  rfl

lemma step_comp (h : ∀ r, g.comp f (x r) = z r) :
    (step y z g hg ht he).comp (step x y f hf hs hd) =
    step x z (g.comp f) h (ht.trans hs) (he.trans hd) := by
  ext n a
  apply (entry _ _ _ _).injective
  rw [Cx.Hom.comp_f,AddMonoidHom.comp_apply,entry_step,entry_step,entry_step]
  exact DFunLike.congr_fun (Env.push_comp x y z f g hf hg id id hs ht h hd he) (entry s d x n a)

lemma step_cup :
    (mulbox s d x).Comm (mulbox t e y)
      (step x y f hf hs hd) (step x y f hf hs hd) (step x y f hf hs hd) := by
  intro i j k hij a b
  apply (entry _ _ _ _).injective
  rw [entry_step,entry_cup,entry_cup,entry_step,entry_step,map_mul]
  exact congrArg₂ (· * ·)
    (DFunLike.congr_fun (Env.face_push ..).symm _)
    (DFunLike.congr_fun (Env.face_push ..).symm _)

end

def cut : (box s (d+1) x).Hom (box s d x) :=
  step x x (RingHom.id _) (fun _ ↦ rfl) dvd_rfl (Nat.le_succ d)

lemma ses : Cx.SES (inc s d x) (cut s d x) := by
  intro n
  constructor
  · rintro ⟨a⟩ ⟨b⟩ h
    exact congrArg ULift.up ((Env.tube s d x (V n)).inj (congrArg ULift.down h))
  · rintro ⟨z⟩
    constructor
    · intro h
      obtain ⟨w, hw⟩ := (Env.exact_cut s d x (V n) z).2 (congrArg ULift.down h)
      exact ⟨⟨w⟩, congrArg ULift.up hw⟩
    · rintro ⟨⟨w⟩, h⟩
      exact congrArg ULift.up ((Env.exact_cut s d x (V n) z).1 ⟨w, congrArg ULift.down h⟩)
  · rintro ⟨a⟩
    obtain ⟨b,hb⟩ := Env.cut_surj s d x (V n) a
    exact ⟨⟨b⟩,congrArg ULift.up hb⟩

def dgMap : (dg s d x).Hom (dg s d y) (Red.push x y f hf dvd_rfl) where
  g _ := Env.push x y f hf id dvd_rfl le_rfl
  over _ := Env.red_push x y f hf id dvd_rfl le_rfl
  natural α := Env.face_push x y f hf α dvd_rfl le_rfl

def transport : (grade s d x).Hom (grade s d y) := (dgMap s d x y f hf).chain

lemma inc_transport (n a) :
    (inc s d y).f n ((transport s d x y f hf).f n a) =
    (step x y f hf dvd_rfl le_rfl).f n ((inc s d x).f n a) := rfl

lemma transport_id :
    transport s d x x (RingHom.id _) (fun _ ↦ rfl) = Cx.id _ := by
  ext n a
  apply (ses s d x n).inj
  rw [inc_transport,step_id]
  rfl

lemma transport_comp (h : ∀ r, g.comp f (x r) = z r) :
    (transport s d y z g hg).comp (transport s d x y f hf) = transport s d x z (g.comp f) h := by
  ext n a
  apply (ses s d z n).inj
  rw [Cx.Hom.comp_f,AddMonoidHom.comp_apply,inc_transport,inc_transport,inc_transport,
      ← AddMonoidHom.comp_apply,← Cx.Hom.comp_f,step_comp _ _ _ _ hf _ hg _ _ _ _ h]

/-- Scalar action on graded cohomology. -/
def action (q : ℕ) : A →+* AddMonoid.End ((grade s d x).H q) :=
  ((dg s d x).rho q).comp (Red.mk s x)

lemma transport_action (q) (a : A) (z) :
    (transport s d x y f hf).H q (action s d x q a z) =
    action s d y q (f a) ((transport s d x y f hf).H q z) :=
  (dgMap s d x y f hf).rho q (Red.mk s x a) z

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf
