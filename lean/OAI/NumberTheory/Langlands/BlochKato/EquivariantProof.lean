module

public import OAI.NumberTheory.Langlands.BlochKato.Order
public import OAI.NumberTheory.Langlands.BlochKato.Harmonic
public import OAI.NumberTheory.Langlands.DualityAPI
public import OAI.NumberTheory.Langlands.GeoAPI

import OAI.NumberTheory.Langlands.FRep.GlobalDescent
import OAI.NumberTheory.Langlands.FRep.Geo
import OAI.NumberTheory.Langlands.FRep.ScalarBasic

/-!
# Equivariant order formulas reduced to scalar formulas
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato

open Langlands

variable [PeriodRings]

/-- Finiteness in the equivariant formulas. The smoothness statement is
`FRep.smooth_selmerTower`; admissibility implies it also on restriction,
hence finite multiplicities. For the zero-degree tower see
`FRep.admissible_towerZero`. -/
def AdmissibleSelmer : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)}, X.Geometric →
    ∀ (T : Finset (FinPlace F)), (X.selmerTower p T).Admissible

theorem admissibleSelmer [GeoAPI] [FiniteSelmer] : AdmissibleSelmer :=
  fun {_} _ _ {_} _ {X} hX T => X.admissible_selmerTower _ T
    fun l => (hX.galRes l.emb).finite_selmer _

variable [LocalWDData]

section Orders

variable [GeoAPI] {R : ℤ → ℤ → Prop}

theorem AllOrdersWith.virtual [AnalyticOrders] (h : AllOrdersWith R) : VirtualWith R := by
  intro F K _ _ _ _ p _ X hX ι T i τ hτ
  rw [selmerTower_multIn X i hτ T, towerZero_multIn X i hτ]
  have g := hτ.geometric.linHom (hX.galRes i)
  have gd : (τ.linHom (X.galRes i)).dagger.Geometric := g.dual.tate 1
  rw [← (gd.normalization ι).iso (eval_dagger_iso ..)]
  exact h g _ _

theorem CentralWith.genuine (h : CentralWith R) : GenuineWith R := by
  intro F K _ _ _ _ p _ X ι hX hw i τ hτ
  rw [selmerTower_multIn X i hτ ∅, FinPlace.above_empty, (eval_iso X i τ).hSelmer]
  have wt : τ.HasWeight ι 0 := τ.hasWeight_of_finite (by
    simpa using hτ.finite_image isCompact_univ)
  apply h ((hX.galRes i).tensor hτ.geometric.dual)
  simpa using (hw.galRes hX.finitelyRamified i).tensor wt.dual

end Orders

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]

section Harmonic

variable {Z H : Type*} [Group Z] [AddCommGroup H] [Module ℂ H]
  {π : Z →* AbsGal F} (hπ : Function.Surjective π) {σ : Representation ℂ Z H}
  {X : FRep (QpBar p) (AbsGal F)} {ι : QpBar p ≃+* ℂ}
  {R : FRep ℂ Z}

theorem HarmonicInput.of_genuine (h : HarmonicInput π σ X ι R)
    (hX : X.Geometric) (hw : X.HasWeight ι (-1)) (ha : AdmissibleSelmer)
    (hg : Genuine) : HarmonicComparison π hπ σ X ι R := by
  apply h.comparison hπ hX hw (ha hX _) hg
  intro τ hτ
  refine ⟨τ.map ι.symm.toRingHom, hτ.map _, .symm ((τ.map_map ..).trans ?_)⟩
  have : ι.toRingHom.comp ι.symm.toRingHom = RingHom.id ℂ :=
    RingHom.ext (fun x => ι.apply_symm_apply x)
  rw [this]
  exact τ.map_id

end Harmonic

section Integers

open Langlands.FinPlace Langlands.FRep

variable [GeoAPI] [AnalyticOrders] {R : ℤ → ℤ → Prop}
  {Y : FRep (QpBar p) (AbsGal F)}
  {K : Type} [Field K] [NumberField K]

theorem VirtualWith.integer (hv : VirtualWith R)
    (hY : Y.Geometric) (ι : QpBar p ≃+* ℂ) (T : Finset (FinPlace F))
    (i : ClosureHom F K) (a : ℤ) {τ : FRep (QpBar p) (AbsGal K)} (hτ : τ.OpenKer) :
    let B := Y.dual.tate (1-a)
    R ((τ.multIn ((B.selmerTower p T).along i.galMap.toMonoidHom) : ℤ) -
        τ.multIn (B.towerZero.along i.galMap.toMonoidHom))
      ((((Y.galRes i).tensor τ).L ι (above i.base T)).ord a) := by
  intro B
  have hb : B.Geometric := hY.dual.tate _
  have y := (hY.galRes i).tensor hτ.geometric
  have e : (((Y.galRes i).tensor τ).tate a).Iso ((B.dagger.galRes i).tensor τ) := by
    refine (tate_tensor_first ..).trans ?_
    have : B = (Y.tate a).dagger := by simp [B, dagger, dual_tate, sub_eq_add_neg, add_comm]
    rw [← galRes_tate, this]
    exact ((dagger_dagger _).symm.galRes _).tensor (.refl _)
  have v := hv hb ι T i hτ
  rw [← ((y.tate a).normalization ι).iso e, ordL, (y.normalization ι).tate] at v
  simpa using v

theorem VirtualWith.integer_finite (hv : VirtualWith R)
    (hY : Y.Geometric) (ι : QpBar p ≃+* ℂ) (T : Finset (FinPlace F))
    (i : ClosureHom F K) (a : ℤ) {D : Type} [Field D] [NumberField D]
    (j : ClosureHom K D) (h : j.base.IsGalois)
    (τ : FRep (QpBar p) j.base.Gal) :
    let B := Y.dual.tate (1-a)
    R ((τ.multIn ((B.galRes i).selmerGal p (above i.base T) j h) : ℤ) -
        τ.multIn ((B.galRes i).invariantsGal j h))
      ((((Y.galRes i).tensor (τ.inflateGal j h)).L ι (above i.base T)).ord a) := by
  intro B
  rw [selmerGal_multIn, invariantsGal_multIn]
  exact hv.integer hY ι T i a (τ.openKer_inflateGal j h)

end Integers

end OAI.NumberTheory.Langlands.BlochKato
