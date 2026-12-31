module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Play
public import OAI.NumberTheory.Langlands.FRep.Geo
public import OAI.NumberTheory.Langlands.GeoWeightsPurity
public import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.FRepSimple

/-! # Removing weights via the thermal operator -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse

open FRep

set_option autoImplicit false

variable {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
  {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {X Y Z : FRep (QpBar p) (AbsGal F)}

variable {z : (QpBar p)ˣ}

/-- Thermal operator, restores the scalar z^w on summands of geometric weight w. -/
def Thermal (ι : QpBar p ≃+* ℂ) (z : (QpBar p)ˣ) (X : FRep (QpBar p) (AbsGal F))
    (T : X ≃ₗ[QpBar p] X) : Prop :=
  ∀ (Y : FRep (QpBar p) (AbsGal F)) (w : ℤ), Y.HasWeight ι w →
  ∀ (f : Y.Hom X) (y : Y), T (f y) = (z.val ^ w) • f y

def heat (ι : QpBar p ≃+* ℂ) (z : (QpBar p)ˣ) (X : FRep (QpBar p) (AbsGal F)) :
    X ≃ₗ[QpBar p] X := by
  classical exact if h : ∃ T, Thermal ι z X T then h.choose else .refl ..

private theorem uniform {w : ℤ} (hw : X.HasWeight ι w) :
    ∃ T, Thermal ι z X T := by
  refine ⟨(z ^ w) • (LinearEquiv.refl ..), ?_⟩
  intro Y u hu f y
  by_cases e : u = w
  · subst u; simp
  rw [hu.hom_eq_zero hw e f]
  simp

private theorem iso (e : X.Equiv Y) :
    (∃ T, Thermal ι z X T) → (∃ T, Thermal ι z Y T) := by
  rintro ⟨T,h⟩
  refine ⟨(e.symm.toLinearEquiv.trans T).trans e.toLinearEquiv, ?_⟩
  intro U w hw f y
  have a : T (e.symm (f y)) = _ := h _ _ hw (e.symm.toIntertwiningMap.comp f) y
  change e (T (e.symm (f y))) = _
  rw [a]
  simp

private theorem prod :
    (∃ T, Thermal ι z X T) → (∃ T, Thermal ι z Y T) → (∃ T, Thermal ι z (X.prod Y) T) := by
  rintro ⟨T,h⟩ ⟨U,k⟩
  refine ⟨T.prodCongr U, ?_⟩
  intro Z w hw f y
  exact Prod.ext (h _ _ hw ((X.fst Y).comp f) y) (k _ _ hw ((X.snd Y).comp f) y)

variable [PeriodRings] [GeoAPI] [GeoWeightPurity]

theorem heat_thermal (hX : Eligible X) :
    Thermal ι z X (heat ι z X) := by
  suffices h : ∃ T, Thermal ι z X T by
    simpa [heat,h] using h.choose_spec
  obtain ⟨hg,hs⟩ := hX
  revert hg
  apply hs.induction (P := fun Y => Y.Geometric → ∃ T, Thermal ι z Y T)
  · intro X Y e ih hg; exact iso e.some (ih (e.geometric_iff.mpr hg))
  · exact fun _ => uniform (w := 0) (hasWeight_zero ..)
  · intro X Y hs _ ih hg
    obtain ⟨a,b⟩ := geometric_prod_iff.mp hg
    obtain ⟨_,hw⟩ := a.simple_weight hs ι
    exact prod (uniform hw) (ih b)

omit [GeoWeightPurity] in
/-- Additive induction on vectors from simple geometric reps of pure weight. -/
theorem vector_induction {P : X → Prop} (hX : Eligible X) (x : X)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (step : ∀ (Y : FRep (QpBar p) (AbsGal F)),
      Y.Geometric → Y.Simple → ∀ (f : Y.Hom X) y, P (f y)) :
    P x := by
  obtain ⟨hg,hs⟩ := hX
  have main (Y : FRep (QpBar p) (AbsGal F)) (hy : Y.Semisimple) :
      Y.Geometric → ∀ (f : Y.Hom X) y, P (f y) := by
    apply hy.induction (P := fun Y => Y.Geometric → ∀ (f : Y.Hom X) y, P (f y))
    · intro Y Z e ih hz f v
      obtain ⟨e⟩ := e
      obtain ⟨v,rfl⟩ := e.surjective v
      exact ih ((Iso.geometric_iff ⟨e⟩).mpr hz) (f.comp e.toIntertwiningMap) v
    · intro _ f v
      rw [Subsingleton.elim v 0, map_zero]; exact zero
    · intro Y Z sy _ ih h f v
      obtain ⟨a,b⟩ := geometric_prod_iff.mp h
      obtain ⟨y,z⟩ := v
      rw [show (y,z) = (y,0)+(0,z) by simp, map_add]
      exact add _ _ (step _ a sy (f.comp (Y.inl Z)) y) (ih b (f.comp (Y.inr Z)) z)
  exact main X hs hg 1 x

theorem heat_natural (hX : Eligible X) (hY : Eligible Y) (f : X.Hom Y) (x : X) :
    heat ι z Y (f x) = f (heat ι z X x) := by
  refine vector_induction (P := fun u => heat ι z Y (f u) = f (heat ι z X u)) hX x (by simp)
    (fun x y hx hy => by simp [hx, hy]) ?_
  intro Z hg hs g u
  obtain ⟨w, hw⟩ := hg.simple_weight hs ι
  rw [heat_thermal hX _ _ hw g u, map_smul]
  exact heat_thermal hY _ _ hw (f.comp g) u

open scoped TensorProduct

theorem heat_tensor (hX : Eligible X) (hY : Eligible Y) (hZ : Eligible (X.tensor Y))
    (x : X) (y : Y) :
    heat ι z (X.tensor Y) (x ⊗ₜ y) =
    (heat ι z X x) ⊗ₜ[QpBar p] (heat ι z Y y) := by
  induction x using vector_induction hX
  · simp
  · rename_i x u hx hu; rw [TensorProduct.add_tmul, map_add, map_add, hx, hu, TensorProduct.add_tmul]
  rename_i U hg hs f u
  induction y using vector_induction hY
  · simp
  · rename_i y v hy hv; rw [TensorProduct.tmul_add, map_add, map_add, hy, hv, TensorProduct.tmul_add]
  rename_i V ig is g v
  obtain ⟨w, hw⟩ := hg.simple_weight hs ι
  obtain ⟨t, ht⟩ := ig.simple_weight is ι
  have ha := heat_thermal (z := z) hZ _ _ (hw.tensor ht) (f.tensor g) (u ⊗ₜ v)
  rw [heat_thermal hX _ _ hw, heat_thermal hY _ _ ht]
  rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, ← zpow_add₀ z.ne_zero]
  exact ha

theorem heat_restrict (hX : Eligible X) (a : ClosureHom F E) (hy : Eligible (X.galRes a))
    (x : X) : heat ι z (X.galRes a) x = heat ι z X x := by
  induction x using vector_induction hX with
  | zero => simp
  | add x y h k => rw [map_add, map_add, h, k]
  | step Y hg hs f y =>
    obtain ⟨_,hw⟩ := hg.simple_weight hs ι
    rw [heat_thermal hX _ _ hw]
    exact heat_thermal hy _ _ (hw.galRes hg.2 a) ((Y.compHom X _).toFun f) y

end OAI.NumberTheory.Langlands.BlochKato.GCC.Pulse
