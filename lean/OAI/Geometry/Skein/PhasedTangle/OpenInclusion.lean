import OAI.Geometry.LittleDisks
import OAI.Geometry.Skein.PhasedTangle.Insertion

/-!
Restriction and extension of phase fields along open embeddings and rescalings.
-/

namespace OAI.Geometry.Skein.PhasedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily

variable {k l m n : ℕ} {A : OpenManifold m} {B : OpenManifold n} {C : OpenManifold k}

instance : Add (Fiber A) := ⟨fun a b => ⟨a.frame + b.frame, a.phase * b.phase⟩⟩

instance : Neg (Fiber A) := ⟨fun a => ⟨-a.frame, a.phase⁻¹⟩⟩

instance : AddCommGroup (Fiber A) where
  add_assoc _ _ _ := Fiber.ext (add_assoc ..) (mul_assoc ..)
  zero_add _ := Fiber.ext (zero_add _) (one_mul _)
  add_zero _ := Fiber.ext (add_zero _) (mul_one _)
  neg_add_cancel _ := Fiber.ext (neg_add_cancel _) (inv_mul_cancel _)
  add_comm _ _ := Fiber.ext (add_comm ..) (mul_comm ..)
  nsmul := nsmulRec
  zsmul := zsmulRec

namespace Field
variable (a b : Field A)

theorem frame_add : Field.frame (a+b) = a.frame + b.frame := rfl

theorem frame_sub : Field.frame (a-b) = a.frame - b.frame := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; rfl

theorem phase_add : Field.phase (a+b) = a.phase * b.phase := rfl

theorem phase_sub : Field.phase (a-b) = a.phase / b.phase := by
  rw [sub_eq_add_neg, div_eq_mul_inv]; rfl

end Field

def pull (A : OpenManifold m) {B : OpenManifold n} (f : A.X → B.X) : Field B →+ Field A where
  toFun a := makeField (pullFrame A f a.frame) (a.phase ∘ f)
  map_zero' := Field.ext rfl rfl
  map_add' _ _ := Field.ext rfl rfl

theorem gaugePull_one (f : A.X → B.X) (b : Field B) :
    gaugePull A f 1 b = pull A f b :=
  Field.ext rfl (div_one _)

theorem gaugePull_sub (f : A.X → B.X) (g : A.X → Circle) (b c : Field B) :
    gaugePull A f g b - gaugePull A f g c = pull A f (b - c) := by
  rw [map_sub]
  refine Field.ext rfl ?_
  rw [Field.phase_sub, Field.phase_sub]
  exact div_div_div_cancel_right ..

section
variable {f : A.X → B.X} {g : B.X → C.X} {x : A.X}

lemma pull_id (a : Field A) : pull A id a = a := Field.ext (pullFrame_id _) rfl

lemma pull_comp_at (hf : SmoothAt A B f x) (hg : SmoothAt B C g (f x)) (c : Field C) :
    pull A f (pull B g c) x = pull A (g ∘ f) c x :=
  Fiber.ext (hf.pullFrame_comp hg _) rfl

lemma pull_comp (hf : ∀ x, SmoothAt A B f x) (hg : ∀ y, SmoothAt B C g y) (c : Field C) :
    pull A f (pull B g c) = pull A (g ∘ f) c :=
  funext fun _ => pull_comp_at (hf _) (hg _) c

lemma pull_mono {b c : Field B} (e : b (f x) = c (f x)) :
    pull A f b x = pull A f c x :=
  Fiber.ext (pullFrame_mono (congrArg Fiber.frame e)) (without_expected_type congrArg Fiber.phase e)

lemma pull_zero {b : Field B} (e : b (f x) = 0) : pull A f b x = 0 :=
  (pull_mono (c := 0) e).trans (by rw [map_zero]; rfl)

lemma pull_cancel {b c : Field B} (hf : Surjective (derivAt A B f x)) :
    pull A f b x = pull A f c x ↔ b (f x) = c (f x) := by
  rw [← gaugePull_one, ← gaugePull_one]
  exact gaugePull_cancel hf

end

/-- An open embedding of underlying smooth manifolds. -/
structure OpenInclusion (A : OpenManifold m) (B : OpenManifold n) where
  f : A.X → B.X
  smoothAt (x) : LocalDiffeoAt A B f x
  inj : Injective f

namespace OpenInclusion
variable (e : OpenInclusion A B)

lemma ext {a b : OpenInclusion A B} (h : ∀ x, a.f x = b.f x) : a = b := by
  cases a; cases b; cases funext h; rfl

lemma smooth (x) : SmoothAt A B e.f x := (e.smoothAt x).smoothAt

lemma lift {b c : Field B} (he : pull A e.f b = pull A e.f c)
    (ho : ∀ y ∉ range e.f, b y = c y) : b = c := by
  funext y
  by_cases h : y ∈ range e.f
  · obtain ⟨x, rfl⟩ := h
    exact (pull_cancel (e.smoothAt x).bij.2).mp (congrFun he x)
  · exact ho y h

open scoped Classical in
private def extendField (a : Field A) : Field B :=
  fun y => if h : y ∈ range e.f then pull B (e.smoothAt h.choose).inv a y else 0

private theorem pull_extendField (a : Field A) : pull A e.f (extendField e a) = a := by
  funext x
  rw [← gaugePull_one]
  apply (gaugePull_inverse (e.smoothAt x) (e.smoothAt x).left).mpr
  have h : e.f x ∈ range e.f := ⟨x, rfl⟩
  rw [show ((1 : A.X → Circle) ∘ (e.smoothAt x).inv)⁻¹ = 1 from inv_one,
      gaugePull_one, extendField, dite_eq_left h]
  exact (congrArg (fun t => pull B (e.smoothAt t).inv a (e.f x)) (e.inj h.choose_spec)).symm

private theorem extendField_off (a : Field A) {y : B.X} (h : y ∉ range e.f) :
    extendField e a y = 0 := by unfold extendField; rw [dite_eq_right h]

/-- Pushforward with zero extension. -/
def push : Field A →+ Field B where
  toFun := extendField e
  map_zero' := e.lift (by rw [pull_extendField, map_zero]) fun _ h => extendField_off e _ h
  map_add' a b := e.lift (by rw [map_add, pull_extendField, pull_extendField, pull_extendField]) fun _ h => by
    rw [Pi.add_apply, extendField_off e _ h, extendField_off e _ h, extendField_off e _ h, zero_add]

theorem pull_push (a : Field A) : pull A e.f (e.push a) = a := pull_extendField e a

theorem push_off (a : Field A) {y : B.X} (h : y ∉ range e.f) :
    e.push a y = 0 := extendField_off e a h

theorem eq_send {b : Field B} {a : Field A} (he : pull A e.f b = a)
    (ho : ∀ y ∉ range e.f, b y = 0) : b = e.push a :=
  e.lift (he.trans (e.pull_push a).symm) fun _ h => (ho _ h).trans (e.push_off a h).symm

theorem push_mono {a b : Field A} {x} (h : a x = b x) :
    e.push a (e.f x) = e.push b (e.f x) :=
  (pull_cancel (e.smoothAt x).bij.2).mp (by rw [pull_push, pull_push, h])

theorem push_zero {a : Field A} {x} (h : a x = 0) : e.push a (e.f x) = 0 :=
  (e.push_mono (b := 0) h).trans (by rw [map_zero]; rfl)

def comp (i : OpenInclusion B C) : OpenInclusion A C :=
  ⟨i.f ∘ e.f, fun x => (i.smoothAt _).comp (e.smoothAt x), i.inj.comp e.inj⟩

def refl (A : OpenManifold m) : OpenInclusion A A := ⟨id, fun _ => localDiffeoAt_id, injective_id⟩

theorem push_refl (a : Field A) : (refl A).push a = a :=
  (pull_id _).symm.trans ((refl A).pull_push a)

theorem push_seq (i : OpenInclusion B C) (a : Field A) :
    (e.comp i).push a = i.push (e.push a) := by
  symm
  apply eq_send
  · change pull A (i.f ∘ e.f) _ = _
    rw [← pull_comp e.smooth i.smooth, pull_push, pull_push]
  · intro z hz
    by_cases h : z ∈ range i.f
    · obtain ⟨y, rfl⟩ := h
      exact i.push_zero (e.push_off _ fun ⟨x, hx⟩ => hz ⟨x, congrArg _ hx⟩)
    · exact i.push_off _ h

lemma push_inv {g : B.X → A.X} (l : LeftInverse g e.f) (r : RightInverse g e.f)
    (a : Field A) :
    e.push a = pull B g a := by
  symm
  apply e.eq_send
  · funext x
    rw [pull_comp_at (e.smooth x) ((e.smoothAt x).of_left (.of_forall l)).smoothAt,
      show g ∘ e.f = id from funext l, pull_id]
  · intro y h
    exact (h ⟨_, r y⟩).elim

section prod
variable {D : OpenManifold l}

def prod (i : OpenInclusion C D) : OpenInclusion (A.prod C) (B.prod D) :=
  ⟨Prod.map e.f i.f, fun x => (e.smoothAt x.1).prod (i.smoothAt x.2),
    fun _ _ h => Prod.ext (e.inj (congrArg Prod.fst h)) (i.inj (congrArg Prod.snd h))⟩

/-- Act in last factor, keeping first coordinate constant. -/
def prodId (Z : OpenManifold k) : OpenInclusion (Z.prod A) (Z.prod B) :=
  (refl _).prod e

theorem prodId_push (Z : OpenManifold k) (a : Field Z) (h : Surjective e.f) :
    (e.prodId Z).push (pull (Z.prod A) Prod.fst a) = pull (Z.prod B) Prod.fst a := by
  symm
  apply eq_send
  · exact pull_comp (prodId e Z).smooth (fun _ => smoothAt_fst) _
  · exact fun y hn => (hn (by obtain ⟨x, h⟩ := h y.2; exact ⟨(y.1, x), Prod.ext rfl h⟩)).elim

end prod

def place {Y Z : Manifold.Collars.OrientedManifold m} (j : Manifold.Collars.OrientedEmbedding Y Z) :
    OpenInclusion Y.toOpenManifold Z.toOpenManifold :=
  ⟨j.f, place_here j, j.inj⟩

/-- Build from a global smooth left inverse. -/
def split {Z : OpenManifold m} (f : A.X → Z.X) (g : Z.X → A.X) (h : LeftInverse g f)
    (hf : ∀ x, SmoothAt A Z f x) (hg : ∀ x, SmoothAt Z A g (f x)) : OpenInclusion A Z :=
  ⟨f, fun x => (hf x).localDiffeoAt_inj (by
    have e := (hg x).d_comp (hf x)
    rw [show g ∘ f = id from funext h, d_id] at e
    exact (show LeftInverse (derivAt Z A g (f x)) (derivAt A Z f x) from
      fun y => congrArg (fun v => v y) e.symm).injective) rfl, h.injective⟩

def scale (g : LittleDisks.Homothety ℝ) : OpenInclusion R R :=
  split g.f g⁻¹.f g.inv_cancel
    (fun _ => (smoothAt_const _).add ((smoothAt_const (B := R) _).smul smoothAt_id))
    (fun _ => (smoothAt_const _).add ((smoothAt_const (B := R) _).smul smoothAt_id))

/-- The scaling operator on full-line data. -/
def stretch (g : LittleDisks.Homothety ℝ) : Field (A.prod R) →+ Field (A.prod R) :=
  ((scale g).prodId A).push

lemma stretch_one (a : Field (A.prod R)) : stretch 1 a = a := by
  rw [stretch, show (scale 1).prodId A = refl (A.prod R) from
    ext fun _ => Prod.ext rfl (LittleDisks.Homothety.one_f (E := ℝ) _), push_refl]

lemma stretch_mul (g h : LittleDisks.Homothety ℝ) (a : Field (A.prod R)) :
    stretch (g*h) a = stretch g (stretch h a) := by
  rw [stretch, show (scale (g*h)).prodId A = ((scale h).prodId A).comp ((scale g).prodId A) from
    ext fun _ => Prod.ext rfl (LittleDisks.Homothety.mul_f g h _), push_seq]
  rfl

lemma stretch_pull (g : LittleDisks.Homothety ℝ) (a : Field (A.prod R)) :
    stretch g a = pull (B := A.prod R) (A.prod R) (Prod.map id g⁻¹.f) a :=
  ((scale g).prodId A).push_inv (g := Prod.map id g⁻¹.f) (fun _ => Prod.ext rfl (g.inv_cancel _))
    (fun _ => Prod.ext rfl (g.f_inv _)) a

lemma stretch_through (g : LittleDisks.Homothety ℝ) (a : Field A) :
    stretch g (pull (A.prod R) Prod.fst a) = pull (A.prod R) Prod.fst a :=
  (scale g).prodId_push A a (fun _ => ⟨_, g.f_inv _⟩)

end OpenInclusion

end

end OAI.Geometry.Skein.PhasedTangle
