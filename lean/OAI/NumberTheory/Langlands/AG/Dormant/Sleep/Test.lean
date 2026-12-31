module

public import OAI.NumberTheory.Langlands.AG.Dormant.Sleep.Moon
public import OAI.NumberTheory.Langlands.AG.FlatCover.PMDesc
public import OAI.NumberTheory.Langlands.AG.QCFlat

/-!
# Testing QC modules at the moon
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Dormant.Sleep

open Space

variable {k : Type} [Field k]
variable {X Y : Space k} {A B : CommAlgCat.{0} k}

variable {x : X A} (M : QC X)

lemma fp_test (xs : FpqcSurj (ofPoint x))
    (m : Module.FinitePresentation A (M.obj x)) : M.IsFP := by
  intro B y
  obtain ⟨d,h⟩ := (xs y).exists_cover
  apply d.finitePresentation_desc (fun i => M.isBC (d.f i) (x := y) rfl)
  intro i
  obtain ⟨φ,e⟩ := h i
  let := φ.hom.toRingHom.toAlgebra
  exact Module.FinitePresentation.of_equiv
    (IsBC.fromTensor (R := A) (S := d.B i) (M.isBC φ e))

lemma bundle_test (xs : FpqcSurj (ofPoint x))
    (m : FiniteProjective A (M.obj x)) : M.IsBundle := by
  intro B y
  obtain ⟨d,h⟩ := (xs y).exists_cover
  apply d.finiteProjective_desc (fun i => M.isBC (d.f i) (x := y) rfl)
  intro i
  obtain ⟨φ,e⟩ := h i
  exact m.baseChange (M.isBC φ e)

lemma inj_test {M N : QC X} {f : M ⟶ N} (xs : Moon x)
    (h : Function.Injective (f.app x))
    {y : X B} (hy : Flat (ofPoint y)) : Function.Injective (f.app y) :=
  QC.injective_of_flat_cover (fun t =>
    let ⟨_,e⟩ := xs.surj.pt t
    ⟨_,x,xs.flat, ⟨_,(ptMap_ofPoint ..).symm.trans e⟩,h⟩) hy

variable [AtlasInput k]

lemma len_test (xs : Moon x) {n}
    (m : PerfLength A n (M.obj x))
    {y : X B} (hy : Flat (ofPoint y)) : PerfLength B n (M.obj y) := by
  obtain ⟨d,h⟩ := AtlasInput.through xs.flat xs.surj hy
  apply d.perfLength_desc (fun i => M.isBC (d.f i) (x := y) rfl)
  intro i
  obtain ⟨φ,f,e⟩ := h i
  exact m.baseChange f (M.isBC φ e)

variable [ChartedAPI k] [ChartedExtra k]

lemma clear_test (hx : Charted X) {s : Set X.Pt} (c : IsClosed s)
    (m : ∀ ⦃A⦄ (x : X A), Flat (ofPoint x) →
      (∀ p, point x p ∉ s) → FiniteProjective A (M.obj x)) :
    ∀ ⦃A⦄ (x : X A), (∀ p, point x p ∉ s) → FiniteProjective A (M.obj x) := by
  let i := (X.onSet sᶜ).ι
  have a : OpenImm i := openImm_onSet c.isOpen_compl
  obtain ⟨_,x,h⟩ := moon (hx.openImm a)
  have b := bundle_test ((QC.pull i).obj M) h.surj
    (m (i.app x) (Flat.ofPoint (a.locally _) h.flat) x.property)
  intro B y p
  exact b ⟨y,p⟩

end OAI.NumberTheory.Langlands.AG.Dormant.Sleep
