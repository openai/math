module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Atlas
public import OAI.NumberTheory.Langlands.FinPlace.Relative
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Archive
import OAI.NumberTheory.Langlands.Witt.FrobFixed
import OAI.NumberTheory.Langlands.MaxK
import Mathlib.Analysis.Matrix.Normed

/-!
# Existence of arithmetic indexing

Descent and gauge arguments adapted from `LatticeModifications.Rep` ScalarDescent, MatchEquiv,
WeakApprox; here applied directly to the axes at each place.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Archive

open ArithmeticGeometry.Langlands

open _root_.OAI.NumberTheory.Langlands.Witt Matrix MGL LatticeModifications
open scoped Laurent.PAdic

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}

open IntermediateField in
private lemma separator :
    ∃ t : F, Function.Injective (fun σ : Axis F p => point σ t) := by
  obtain ⟨t,ht⟩ := Field.exists_primitive_element ℚ F
  refine ⟨t, fun σ τ h => injective_point _ _ (AlgHom.ext (fun x => ?_))⟩
  have e : (point σ).comp (ℚ⟮t⟯.val) = (point τ).comp (ℚ⟮t⟯.val) :=
    adjoin_algHom_ext ℚ (by rintro _ rfl; exact h)
  exact DFunLike.congr_fun e ⟨x, by rw [ht]; trivial⟩

private lemma descend (x : Axis F p → CpUnram p)
    (hx : ∀ σ, Laurent.frob (x σ) = x (perm F p σ)) :
    ∃ y : Π v : AbovePrime F p, v.1.Comp, ∀ σ : Axis F p, σ.2 (y σ.1) = x σ := by
  let := Fintype.ofFinite (Axis F p)
  obtain ⟨t,ht⟩ := separator (F := F) (p := p)
  let I := Fin (Fintype.card (Axis F p))
  let e : I ≃ Axis F p := (Fintype.equivFin _).symm
  obtain ⟨c,hc,hc'⟩ : ∃! c : I → CpUnram p,
      ∀ σ, (∑ j : I, point σ t ^ j.1 * c j) = x σ := by
    let g : GL I (CpUnram p) :=
      .mkOfDetNeZero (vandermonde (fun i => point (e i) t))
        (det_vandermonde_ne_zero_iff.mpr (ht.comp e.injective))
    refine ⟨(g⁻¹).val *ᵥ (x ∘ e), ?_, ?_⟩
    · intro σ
      obtain ⟨i,rfl⟩ := e.surjective σ
      change (g.val *ᵥ ((g⁻¹).val *ᵥ _)) i = _
      rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
      rfl
    · intro c hc
      have : g.val *ᵥ c = x ∘ e := funext fun i => hc (e i)
      rw [← this, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
  have hf : (fun i => Laurent.frob (c i)) = c := by
    refine hc' _ fun σ => ?_
    obtain ⟨σ,rfl⟩ := (perm F p).surjective σ
    rw [← hx, ← hc σ, map_sum]
    simp_rw [map_mul, map_pow, frob_point]
  choose a ha using fun i => (Laurent.frob_fixed_iff (c i)).mp (congrFun hf i)
  refine ⟨fun _ => ∑ i : I, algebraMap F _ t ^ i.1 * algebraMap _ _ (a i), fun σ => ?_⟩
  rw [map_sum]
  simp_rw [map_mul, map_pow, AlgHom.commutes, ha]
  exact hc σ

open scoped Matrix.Norms.Operator in
private lemma glVal_open {ι L : Type} [Fintype ι] [DecidableEq ι]
    [NontriviallyNormedField L] [CompleteSpace L] :
    Topology.IsOpenEmbedding (fun x : GL ι L => x.val) := by
  let : CompleteSpace (Matrix ι ι L) := FiniteDimensional.complete L _
  exact Units.isOpenEmbedding_val

variable (n : ℕ)

private def scan (g : AtPrime n F p) (σ : Axis F p) : MGL n (CpUnram p) :=
  GeneralLinearGroup.map σ.2.toRingHom (g σ.1)

private lemma scan_cont (σ : Axis F p) (i j) :
    Continuous (fun g => (scan n g σ).val i j) :=
  (isometry_emb σ.1 σ.2).continuous.comp
    ((Units.continuous_val.comp (continuous_apply σ.1)).matrix_elem i j)

private def probe : AtPrime n F p →* J p.val (Base p) n (perm F p) where
  toFun g := J.mk (scan n g) (by
    funext σ
    obtain ⟨σ,rfl⟩ := (perm F p).surjective σ
    rw [Gauge.shiftMap_apply, Equiv.symm_apply_apply]
    rfl)
  map_one' := J.ext (funext fun σ => map_one (GeneralLinearGroup.map σ.2.toRingHom))
  map_mul' g h := J.ext (funext fun σ =>
    map_mul (GeneralLinearGroup.map σ.2.toRingHom) (g _) (h _))

private lemma probe_entry (g) (σ : Axis F p) (i j) :
    (J.gauge (probe n g) σ).val i j = σ.2 ((g σ.1).val i j) := rfl

variable (h : ∀ v : AbovePrime F p, v.1.ramIdx ℚ = 1)
include h

private lemma probe_bij : Function.Bijective (probe (F := F) (p := p) n) := by
  constructor
  · intro g g' e
    funext v
    obtain ⟨σ,rfl⟩ := axes_over h v
    refine Units.ext (Matrix.ext fun i j => (isometry_emb σ.1 σ.2).injective ?_)
    rw [← probe_entry, ← probe_entry, e]
  · intro x
    choose m hm using fun i j => descend _ (fun σ => J.fixed_entry x σ i j)
    let M v := of (fun i j => m i j v)
    have e (σ : Axis F p) : σ.2.toRingHom.mapMatrix (M σ.1) =
        (J.gauge x σ).val := Matrix.ext (fun i j => hm i j σ)
    have hd (v) : (M v).det ≠ 0 := by
      obtain ⟨σ,rfl⟩ := axes_over h v
      intro hz
      apply (GeneralLinearGroup.det (J.gauge x σ)).ne_zero
      change (J.gauge x σ).val.det = 0
      rw [← e, ← RingHom.map_det, hz, map_zero]
    exact ⟨fun v => .mkOfDetNeZero _ (hd v), J.ext (funext fun σ => Units.ext (e σ))⟩

private def testProbe : AtPrime n F p ≃ₜ* J p.val (Base p) n (perm F p) :=
  let f := MulEquiv.ofBijective (probe n) (probe_bij n h)
  { f with
    continuous_toFun := by
      let : NontriviallyNormedField (CpUnram p) := {
        (inferInstance : NormedField (CpUnram p)) with
        non_trivial := ⟨(p.val : CpUnram p)⁻¹, by
          rw [norm_inv, Laurent.norm_p, inv_inv]
          exact_mod_cast p.property.one_lt⟩ }
      change Continuous (probe (F := F) (p := p) n)
      apply J.embedding_gauge.continuous_iff.mpr
      change Continuous (scan (F := F) (p := p) n)
      refine continuous_pi fun σ => ?_
      apply glVal_open.isEmbedding.continuous_iff.mpr
      exact continuous_matrix fun i j => scan_cont n σ i j
    continuous_invFun := by
      refine continuous_pi fun v => glVal_open.isEmbedding.continuous_iff.mpr
        (continuous_matrix fun i j => ?_)
      obtain ⟨σ,rfl⟩ := axes_over h v
      apply (isometry_emb σ.1 σ.2).isEmbedding.continuous_iff.mpr
      refine (J.continuous_entry σ i j).congr (fun x => ?_)
      change (J.gauge x σ).val i j = σ.2 ((f.symm x σ.1).val i j)
      rw [← probe_entry, show probe n (f.symm x) = x from f.apply_symm_apply x] }

private lemma fil (g : AtPrime n F p) :
    (Gauge.matrix (J.gauge (testProbe n h g))).Fil 0 ↔
      ∀ v i j, ‖(g v).val i j‖ ≤ 1 := by
  rw [(axes_over h).forall]
  refine forall_congr' fun σ => forall_congr' fun i => forall_congr' fun j => ?_
  change (σ.2 ((g σ.1).val i j)).Fil 0 ↔ _
  rw [Laurent.fil_iff_norm_le, Laurent.radius_coe, neg_zero, zpow_zero,
    (isometry_emb _ σ.2).norm_map_of_map_zero (map_zero _)]

private lemma unit (j) :
    (testProbe n h).symm j ∈ AtPrime.maxK n F p ↔ j ∈ J.unit _ _ _ _ := by
  obtain ⟨g,rfl⟩ := (testProbe n h).surjective j
  rw [ContinuousMulEquiv.symm_apply_apply]
  simp only [AtPrime.maxK, Subgroup.mem_pi, Set.mem_univ, forall_true_left,
    MGL.mem_maxK_iff, forall_and, J.mem_unit, Gauge.Bounded, neg_zero]
  rw [← map_inv J.gauge, ← map_inv, fil, fil]
  rfl

theorem _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.atlasExists : ∃ l : Atlas F p n, l.Complete := by
  have c (σ : Axis F p) :
      resCard σ.1.1.Comp = p.val ^ Function.minimalPeriod (perm F p) σ := by
    rw [card, period_axis h]
  choose res range digit using fun σ : Axis F p => exists_res σ.1 σ.2
  let l : Atlas F p n := {
    Emb := Axis F p
    perm := perm F p
    above := Sigma.fst
    surjective := axes_over h
    above_eq_iff := fiber h
    card := c
    emb := Sigma.snd
    isometry_emb := fun σ => isometry_emb _ σ.2
    rise := testProbe n h
    unit := unit n h
    gauge_rise := fun _ _ => rfl
    res := res
    digit_zero := digit
    range_res := fun σ => by rw [← c]; exact range σ
  }
  exact ⟨l, point_bijective h, axes_count h, frob_point⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Archive

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

/-- Also recording the base-field convention. -/
theorem ground_field (p : Nat.Primes) : IsAlgClosed (Base p) ∧ CharP (Base p) p.val :=
  ⟨inferInstance, inferInstance⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
