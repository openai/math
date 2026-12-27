module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Latch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Pt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Bubble.Tube

/-!
# Input to compact specialization: a model with tube

For the PoGeo arithmetic compact specialization, we work with a
family `Y` over a punctured line (`Latch`); require a model extending
it over 0, still smooth, with central fiber `A`, and with an analytic
`Tube` covering this central fiber.

The model and isomorphisms must be algebraic over the base number
field; but `Tube` itself is only topological.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Metric Filter
open _root_.Topology Topology

namespace BSD.P6.PoGeo.Bubble

open CategoryTheory
open BSD.Common BSD.Plate BSD.Ad.Door
open scoped BSD.Common.Analytic

/-! ## Plane parameter -/

namespace Plane

variable (L : Latch)

/-- Complex points (over the distinguished embedding) of the affine
base including zero. -/
abbrev Base := (Sch.spec L.plus.C).pt L.σ

/-- Parameter for the complex total space over this base. -/
abbrev all : Param L.A (Base L) := .spec L.plus.C L.σ

/-- Projection to the complex plane. -/
def z (r : Base L) : ℂ := r.val L.plus.z

lemma continuous_z : Continuous (z L) :=
  (all L).continuous L.plus.z

lemma injective_z : Function.Injective (z L) :=
  fun x y h ↦ Subtype.ext <|
    L.plus.ext (DFunLike.congr_fun (x.prop.trans y.prop.symm)) h

/-- Center. -/
def zero : Base L :=
  ⟨L.σ.comp L.center, RingHom.ext fun _ ↦ congrArg L.σ (L.center_C _)⟩

lemma z_zero : z L (zero L) = 0 := by
  change L.σ (L.center _) = _
  rw [L.center_z, map_zero]

/-- A point of the punctured base also gives a point of the plus base. -/
def punct (r : L.R →+* ℂ) (h : r.comp L.minus.C = L.σ) : Base L :=
  ⟨r.comp L.delete, RingHom.ext fun _ ↦
    (congrArg r (L.delete_C _)).trans (DFunLike.congr_fun h _)⟩

lemma z_punct {r : L.R →+* ℂ} (h : r.comp L.minus.C = L.σ) :
    z L (punct L r h) = r L.minus.z := congrArg r L.delete_z

def atPoint (s : L.U) : Base L :=
  punct L (L.minus.atPoint s) (RingHom.ext (L.minus.atPoint_C s))

lemma z_atPoint (s : L.U) : z L (atPoint L s) = s :=
  (z_punct L _).trans (L.minus.atPoint_z _)

variable (X : QP L.A)

/-- Projection of model's total space to complex plane. -/
def proj (x : X.space.total (all L)) : ℂ := z L x.1

lemma continuous_proj : Continuous (proj L X) :=
  (continuous_z L).comp (X.space.continuous_projTotal _)

end Plane

/-- Model with tube. -/
structure Model (L : Latch) (Y : QP L.R) (A : QP L.K) where
  /-- Smooth family including over zero. -/
  X : QP L.A
  /-- Agrees with `Y` away from zero. -/
  punct : Y ≅ X.bc L.delete
  /-- Central fiber identified with `A`. -/
  center : A ≅ X.bc L.center
  /-- Tube in the analytic total space. -/
  T : Tube (Plane.proj L X) (A.space.pt L.σ)
  /-- Agreement with identification at zero. -/
  T_center (a) : T.center a = ⟨Plane.zero L, center.hom.hom.app L.σ a⟩

  /-- Tube on any punctured fiber. -/
  sectionAt (s : L.U) :
    T.domain s → Y.space.pt (L.minus.atPoint s)
  T_section (s : L.U) (a) :
    T.τ ⟨(a.1, s), a.2⟩ =
      ⟨Plane.atPoint L s, punct.hom.hom.app _ (sectionAt s a)⟩

namespace Model

variable {L : Latch} {Y : QP L.R} {A : QP L.K} (m : Model L Y A)

/-- Analytic total space. -/
abbrev total := m.X.space.total (Plane.all L)

/-- Plane projection. -/
abbrev p := Plane.proj L m.X

lemma covers : m.T.Covers := by
  rintro ⟨s, x⟩ (hs : Plane.z L s = 0)
  obtain rfl := Plane.injective_z L (hs.trans (Plane.z_zero L).symm)
  obtain ⟨a, rfl⟩ : ∃ a, m.center.hom.hom.app L.σ a = x := by
    classical
    let e := (QP.ptFunctor L.σ).mapIso m.center
    exact (TopCat.isIso_iff_isHomeomorph e.hom).mp inferInstance |>.surjective x
  exact ⟨_, m.T_center _⟩

variable {r : L.R →+* ℂ}

/-- Inclusion of any punctured fiber. -/
def into (hr : r.comp L.minus.C = L.σ) (y : Y.space.pt r) : m.total :=
  ⟨Plane.punct L r hr, m.punct.hom.hom.app _ y⟩

lemma p_into (hr : r.comp L.minus.C = L.σ) (y : Y.space.pt r) :
    m.p (m.into hr y) = r L.minus.z :=
  Plane.z_punct L hr

lemma isEmbedding_into (hr : r.comp L.minus.C = L.σ) : IsEmbedding (m.into hr) :=
  let e := (QP.ptFunctor r).mapIso m.punct
  (m.X.space.isEmbedding_incl (Plane.all L) (Plane.punct L r hr)).comp
    (((TopCat.isIso_iff_isHomeomorph e.hom).mp inferInstance).isEmbedding)

lemma into_sectionAt (s : L.U) (hr) (a) :
    m.into hr (m.sectionAt s a) = m.T.τ ⟨(a.1, s), a.2⟩ :=
  (m.T_section _ _).symm

lemma continuous_sectionAt (s : L.U) : Continuous (m.sectionAt s) := by
  apply (m.isEmbedding_into (RingHom.ext <| L.minus.atPoint_C s)).continuous_iff.mpr
  simp only [Function.comp_def, m.into_sectionAt]
  fun_prop

lemma isOpenEmbedding_sectionAt (s : L.U) : IsOpenEmbedding (m.sectionAt s) := by
  let r := L.minus.atPoint s
  have hr : r.comp L.minus.C = L.σ := RingHom.ext (L.minus.atPoint_C s)
  let f : m.T.domain s → {w : A.space.pt L.σ × ℂ // ‖w.2‖ < m.T.radius w.1} :=
    fun a ↦ ⟨(a.1, s), a.2⟩
  have t : TopPB (m.sectionAt s) f (m.into hr) m.T.τ := {
    continuous_fst := m.continuous_sectionAt s
    continuous_snd := by fun_prop
    continuous_right := (m.isEmbedding_into hr).continuous
    continuous_bottom := m.T.continuous_τ
    w := m.into_sectionAt s hr
    exists_lift := by
      rintro y ⟨⟨a, z⟩, h⟩ h'
      obtain rfl : z = (s : ℂ) :=
        (m.T.over _).symm.trans <|
          (congrArg m.p h'.symm).trans (Plane.z_atPoint L s)
      exact ⟨⟨a, h⟩, (m.isEmbedding_into hr).injective
        ((m.into_sectionAt s hr _).trans h'.symm), rfl⟩
    ext _ e := Subtype.ext (congrArg (fun w ↦ w.1.1) e)
    continuous _ hg := continuous_induced_rng.mpr
      (continuous_subtype_val.comp hg).fst }
  exact t.isOpenEmbedding_fst m.T.isOpenEmbedding

end Model

/-! ## Topological pullbacks of model -/

private lemma topPB_post
    {P X Y Z W : Type}
    [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace W]
    {a : P → X} {b : P → Y} {p : X → Z} {q : Y → Z}
    (h : TopPB a b p q)
    {f : Z → W} (hf : Continuous f) (hi : Function.Injective f) :
    TopPB a b (f ∘ p) (f ∘ q) where
  continuous_fst := h.continuous_fst
  continuous_snd := h.continuous_snd
  continuous_right := hf.comp h.continuous_right
  continuous_bottom := hf.comp h.continuous_bottom
  w u := congrArg _ (h.w u)
  exists_lift x y e := h.exists_lift x y (hi e)
  ext := h.ext
  continuous := h.continuous

namespace Model

variable {L : Latch} {Y : QP L.R} {A : QP L.K} (m : Model L Y A)
variable {B : Type} [TopologicalSpace B]

section Plus

variable (σ : Param L.A B) (hσ : ∀ b, (σ b).comp L.plus.C = L.σ)

def down (hσ : ∀ b, (σ b).comp L.plus.C = L.σ)
    (x : m.X.space.total σ) : m.total :=
  ⟨⟨_, hσ x.1⟩, x.2⟩

lemma down_sq {z : B → ℂ} (hz : ∀ b, σ b L.plus.z = z b) :
    TopPB (m.down σ hσ) (m.X.space.projTotal σ) m.p z := by
  let f : B → Plane.Base L := fun b ↦ ⟨_, hσ b⟩
  have hf : Continuous f := Sch.continuous_spec_iff.mpr σ.continuous
  rw [← show Plane.z L ∘ f = z from funext hz]
  exact topPB_post
    (TopPB.of_right (m.X.space.topPB_backTotal σ)
      (m.X.space.topPB_backTotal (Plane.all L)) hf (fun _ ↦ rfl))
    (Plane.continuous_z _) (Plane.injective_z _)

end Plus

section Minus

variable (τ : Param L.R B) (hτ : ∀ b, (τ b).comp L.minus.C = L.σ)

def lower (hτ : ∀ b, (τ b).comp L.minus.C = L.σ)
    (y : Y.space.total τ) : m.total :=
  m.into (hτ y.1) y.2

lemma lower_sq {z : B → ℂ} (hz : ∀ b, τ b L.minus.z = z b) :
    TopPB (m.lower τ hτ) (Y.space.projTotal τ) m.p z := by
  let σ := τ.pre L.delete
  let r b := Plane.punct L _ (hτ b)
  have hσ b : (σ b).comp L.plus.C = L.σ := (r b).2
  let e := (QP.totalFunctor τ).mapIso m.punct
  have h : TopPB e.hom (Y.space.projTotal τ) (m.X.space.projTotal σ) id :=
    TopPB.of_isHomeomorph (m.X.space.continuous_projTotal _)
      ((TopCat.isIso_iff_isHomeomorph _).mp inferInstance) .id (fun _ ↦ rfl)
  exact h.paste_horiz (m.down_sq σ hσ
    (fun b ↦ (Plane.z_punct L (hτ b)).trans (hz b)))

end Minus

end Model
end BSD.P6.PoGeo.Bubble

end OAI.NumberTheory.BirchSwinnertonDyer
