module

import OAI.NumberTheory.Langlands.Intrinsic
import OAI.NumberTheory.Langlands.Place.RatEquiv
public import OAI.NumberTheory.Langlands.Prime
public import OAI.NumberTheory.Langlands.PlacesGalois
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.Galois.Profinite
public import OAI.NumberTheory.Langlands.MotionProjection
public import OAI.NumberTheory.Langlands.PlacePt.PointRational
import OAI.NumberTheory.Langlands.MotionDensity
import OAI.NumberTheory.Langlands.Slice
import OAI.NumberTheory.Langlands.Conjugacy.Rigid
import OAI.NumberTheory.Langlands.ProlongExists

/-!
# Galois uniqueness by Frobenius slices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open _root_.NumberField

variable (K L : Type)
  [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [Group L] [TopologicalSpace L] [GalCompact L] [Stabilizers L]



open _root_.Filter _root_.Topology

/-- Lifts of arithmetic Frobenius along our standard localization at a finite place:
local Weil elements of degree one projected to the absolute Galois group. -/
def arFrob (v : FinPlace ℚ) : Set (AbsGal ℚ) :=
  let u := Place.finite v
  {σ | ∃ w : LocalWeil u.Comp, (LocalWeil.ntime _ w).toAdd = u.period ∧
    u.loc.galMap (LocalWeil.toGalois _ w) = σ}

/-- Frobenius compatibility of FC:rec:galois. Note this predicate doesn't use gal of K
itself; just the places and rational labels (recoverable by stabilizer times). -/
def FrobeniusRule (f : TimeGroup K →ₜ* AbsGal ℚ) : Prop :=
  ∀ (E : Type) [Group E] [TopologicalSpace E] [DiscreteTopology E] [Finite E]
    (r : AbsGal ℚ →ₜ* E),
  ∀ᶠ v : FinPlace ℚ in cofinite, ∀ (x : PlacePt K), x.rational = v →
    ∀ z ∈ x.D, z.1.toAdd = (Place.finite v).period →
      ∀ σ ∈ arFrob v,
        IsConj (r (f z)) (r σ)

/-- The recovered property holds exactly for conjugates of gal, a surjection. -/
def GaloisCharacterization : Prop :=
  ∀ (f : TimeGroup K →ₜ* AbsGal ℚ), FrobeniusRule K f ↔
    ∃ g : AbsGal ℚ, ∀ z, f z = g * TimeGroup.gal K z * g⁻¹


open FiniteGaloisIntermediateField in
private theorem isConj_finite {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsGalois k Ω]
    (g h : Gal(Ω/k))
    (H : ∀ (E : Type) [Group E] [TopologicalSpace E] [DiscreteTopology E] [Finite E]
      (r : Gal(Ω/k) →ₜ* E), IsConj (r g) (r h)) :
    IsConj g h := by
  refine Conjugacy.isConj_global _ _ fun F => ?_
  exact H _ ⟨AlgEquiv.restrictNormalHom F, InfiniteGalois.restrictNormalHom_continuous F.1⟩

variable [StabProjection K]
include K

theorem arFrob_nonempty (v : FinPlace ℚ) : (arFrob v).Nonempty := by
  let P := Prolong.std K (.id ℚ) v
  obtain ⟨z, hz, ht⟩ := (P.pt.place_times (.id ℚ) (Place.finite v).period).mp (by
    rw [P.place]; exact Place.period_mem_times _)
  exact ⟨_, P.toWeil ⟨z, hz⟩, by rw [P.ntime_toWeil]; exact ht, rfl⟩

variable [PrimeDistribution K]

theorem gal_rule : FrobeniusRule K (TimeGroup.gal K) := by
  intro E _ _ _ _ r
  let f := r.comp (ZF.gal K (.id ℚ))
  have h := PrimeDistribution.small (K := K) (.id ℚ) (U := {k | f (1, k) = 1})
    ((isOpen_discrete {1}).preimage (f.continuous.comp
      (continuous_const.prodMk continuous_id)) |>.mem_nhds (map_one f))
  filter_upwards [h] with v hv
  rintro x hx z hz ht _ ⟨w, hw, rfl⟩

  obtain ⟨z, rfl⟩ := ZF.subtype_surjective K (.id ℚ) z
  let P := Prolong.std K (.id ℚ) v
  obtain ⟨y, hy, hty⟩ := P.exists_toGal_time w
  have H : P.loc = (Place.finite v).loc := Prolong.std_loc ..
  rw [← ZF.galMap_gal, ClosureHom.id_galMap_apply, ← H, ← hy, P.galMap_toGal]
  exact isConj_map_frobs f.toMonoidHom hv ⟨ht, x, hx, hz⟩
    ⟨(congrArg Multiplicative.toAdd hty).trans hw, P.pt, P.place, y.property⟩

theorem galois_characterization : GaloisCharacterization K := by
  intro f
  constructor
  · intro hf
    refine Conjugacy.rigid _ f.toMonoidHom (TimeGroup.gal_surjective K) fun z =>
      isConj_finite (TimeGroup.gal K z) (f z) ?_
    intro E _ _ _ _ r
    let g := ((r.comp (TimeGroup.gal K)).prod (r.comp f)).comp (ZF.subtype K (.id ℚ))
    obtain ⟨z, rfl⟩ := ZF.subtype_surjective K (.id ℚ) z
    have H := horizonHits_frobs (K := K) (ι := .id ℚ)
      (degreeOne_le_cofinite ((gal_rule K E r).and (hf E r)))
    have hz := H.range_subset_closure_image g (Set.mem_range_self z)
    rw [(isClosed_discrete _).closure_eq] at hz
    obtain ⟨y, hy, he⟩ := hz
    obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hy
    obtain ⟨⟨h1, h2⟩, ht, x, hx, hx'⟩ := Set.mem_iUnion.mp hv
    obtain ⟨σ, hσ⟩ := arFrob_nonempty K v
    change IsConj (g z).1 (g z).2
    rw [← he]
    exact (h1 x hx _ hx' ht σ hσ).trans (h2 x hx _ hx' ht σ hσ).symm
  · rintro ⟨g, hg⟩ E _ _ _ _ r
    filter_upwards [gal_rule K E r] with v hv
    intro x hx z hz ht σ hσ
    refine IsConj.trans (IsConj.symm ?_) (hv x hx z hz ht σ hσ)
    rw [hg, map_mul, map_mul, map_inv]
    exact isConj_iff.mpr ⟨r g, rfl⟩

variable {K L}

omit [StabProjection K] [PrimeDistribution K] in
theorem same_rational (e : TimeGroup K ≃ₜ* TimeGroup L) (p : PlacePt K ≃ₜ PlacePt L)
    (time : ∀ z, (e z).1 = z.1) (act : ∀ z x, p (z • x) = e z • p x)
    (x) : (p x).rational = x.rational := by
  apply Place.times_injective
  ext t
  rw [PlacePt.rational_times, PlacePt.rational_times, e.surjective.exists]
  simp only [PlacePt.mem_D, time, ← act, p.injective.eq_iff]

theorem conjugate_gal [StabProjection L] [PrimeDistribution L]
    (e : TimeGroup K ≃ₜ* TimeGroup L) (p : PlacePt K ≃ₜ PlacePt L)
    (time : ∀ z, (e z).1 = z.1) (act : ∀ z x, p (z • x) = e z • p x) :
    ∃ g : AbsGal ℚ, ∀ z, TimeGroup.gal L (e z) = g * TimeGroup.gal K z * g⁻¹ := by
  apply (galois_characterization K ((TimeGroup.gal L).comp ⟨e.toMonoidHom, e.continuous⟩)).mp
  intro E _ _ _ _ r
  filter_upwards [gal_rule L E r] with v hv
  intro x hx z hz ht
  apply hv (p x) ((same_rational e p time act x).trans hx) (e z)
  · rw [PlacePt.mem_D, ← act, (show z • x = x from hz)]
  · rwa [time]

omit [PrimeDistribution K] in
theorem same_abv (e : TimeGroup K ≃ₜ* TimeGroup L) (p : PlacePt K ≃ₜ PlacePt L)
    (act : ∀ z x, p (z • x) = e z • p x)
    (gal : ∀ z, TimeGroup.gal L (e z) = TimeGroup.gal K z)
    (x) : (p x).abv = x.abv := by
  refine (PlacePt.abv_unique (fun r => ((p x).rational_abv _).symm) ?_).symm
  intro z hz
  rw [← gal]
  apply PlacePt.abv_gal
  rw [PlacePt.mem_D, ← act, (show z • x = x from hz)]

end OAI.NumberTheory.Langlands.FundamentalCurve
