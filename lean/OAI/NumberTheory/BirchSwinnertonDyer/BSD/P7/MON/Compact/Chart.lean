module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Compact.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Compact.Lie.Lie
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Compact: placing a connected group into a saturated model
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology MeasureTheory
open scoped Matrix.Norms.Frobenius Matrix RealInnerProductSpace

namespace BSD.P7.MON.Compact

variable {n : Type} [Fintype n] [DecidableEq n]

/-- A matrix identification with a model, with the additional property
that the fitted diagonal subspace is saturated. -/
structure Chart (K : Subgroup (G n)) (E : Submodule ℝ (V n)) where
  m : Model E
  b : G n
  chart : ∀ k, act b k ∈ m.K ↔ k ∈ K
  sat {a : V n} : (∀ s : ℝ, tor (s • a) ∈ m.K) → a ∈ E

namespace Chart

variable {K : Subgroup (G n)} {E : Submodule ℝ (V n)}

def equiv (c : Chart K E) : K ≃ₜ* c.m.K :=
  actOn c.b c.chart

lemma back (c : Chart K E) (k : G n) : act c.b⁻¹ k ∈ K ↔ k ∈ c.m.K := by
  rw [← c.chart, act_act_inv]

lemma trace_equiv (c : Chart K E) (k : K) :
    Matrix.trace (c.equiv k).val.val = Matrix.trace k.val.val :=
  trace_adj c.b _

lemma scalar (c : Chart K E) (hs : ScalarOnly K) : ScalarOnly c.m.K := by
  intro y hy
  have h (k) (hk : k ∈ K) : Commute (adj c.b⁻¹ y) k.val := by
    have := hy _ ((c.chart _).mpr hk)
    have e := this.map (adj c.b⁻¹)
    rwa [act_val, adj_inv_adj] at e
  obtain ⟨z, hz⟩ := hs _ h
  exact ⟨z, by rw [← adj_adj_inv c.b y, hz, map_smul, map_one]⟩

/-! ### Finding a regular element -/

private def centralizer (x : M n) : Submodule ℂ (M n) :=
  LinearMap.ker (LieAlgebra.ad ℂ (M n) x)

variable {x y : M n}

private lemma faithful (hx : star x = x) (h : ⁅x, ⁅x, y⁆⁆ = 0) : ⁅x, y⁆ = 0 := by
  have e := hs_sq ⁅x, y⁆
  rw [star_lie, hx, trace_lie, h, mul_zero, Matrix.trace_zero] at e
  simpa using e.symm

/-- For a small nonzero perturbation by a commuting matrix the
centralizer can only shrink (the double-bracket test stays injective). -/
private lemma shrink (hx : star x = x) (hc : ⁅x, y⁆ = 0) :
    ∃ s : ℝ, centralizer (x + s • y) ≤ centralizer x ⊓ centralizer y := by
  let R := LinearMap.range (LieAlgebra.ad ℂ (M n) x)
  let S : Set (M n) := Metric.sphere 0 1 ∩ (R : Set (M n))
  have : CompactSpace S := isCompact_iff_compactSpace.mp
    ((isCompact_sphere _ _).inter_right R.closed_of_finiteDimensional)
  let bad : Set (ℝ × S) := {p | ⁅x + p.1 • y, p.2.val⁆ = 0}
  have closed : IsClosed (Prod.fst '' bad) := by
    apply isClosedMap_fst_of_compactSpace
    simp only [bad, Ring.lie_def]
    exact isClosed_eq (by fun_prop) continuous_const
  have not0 : (0 : ℝ) ∉ Prod.fst '' bad := by
    rintro ⟨⟨s, z, hnorm, t, ht⟩, h, eq⟩
    change ⁅x, t⁆ = z at ht
    change s = 0 at eq
    change ⁅x + s • y, z⁆ = 0 at h
    rw [eq, zero_smul, add_zero, ← ht] at h
    rw [← ht, faithful hx h] at hnorm
    simp at hnorm
  obtain ⟨s, hs, s0⟩ := (show ∀ᶠ s in 𝓝[≠] (0 : ℝ), s ∉ Prod.fst '' bad ∧ s ≠ 0 from
    (eventually_nhdsWithin_of_eventually_nhds (closed.isOpen_compl.mem_nhds not0)).and
      self_mem_nhdsWithin).exists
  refine ⟨s, fun z hz => ?_⟩
  change ⁅x + s • y, z⁆ = 0 at hz
  have e : ⁅x + s • y, ⁅x, z⁆⁆ = 0 := by
    have f : ⁅x + s • y, x⁆ = 0 := by
      rw [← lie_skew, lie_add, lie_self, lie_smul, hc]; simp
    rw [leibniz_lie, hz, f]; simp
  have ex : ⁅x, z⁆ = 0 := by
    by_contra ne
    let w := ‖⁅x, z⁆‖⁻¹ • ⁅x, z⁆
    have hw : w ∈ S := by
      constructor
      · rw [Metric.mem_sphere, dist_zero_right]
        unfold w
        rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr ne)]
      · exact R.smul_of_tower_mem _ ⟨z, rfl⟩
    apply hs
    refine ⟨(s, ⟨w, hw⟩), ?_, rfl⟩
    change ⁅x + s • y, w⁆ = 0
    rw [show w = _ from rfl, lie_smul, e, smul_zero]
  rw [add_lie, ex, zero_add, smul_lie] at hz
  exact ⟨ex, (smul_eq_zero.mp hz).resolve_left s0⟩

private lemma regular (L : Submodule ℂ (M n)) (str : ∀ y ∈ L, star y ∈ L) :
    ∃ x ∈ L, star x = x ∧ ∀ y ∈ L, ⁅x, y⁆ = 0 → centralizer x ≤ centralizer y := by
  classical
  let size (z : M n) := Module.finrank ℂ (centralizer z)
  have seed : ∃ d, ∃ z ∈ L, star z = z ∧ size z = d := ⟨_, 0, L.zero_mem, star_zero _, rfl⟩
  obtain ⟨x, hx, sx, eq⟩ := Nat.find_spec seed
  have aux (y : M n) (hy : y ∈ L) (sy : star y = y) (c : ⁅x, y⁆ = 0) :
      centralizer x ≤ centralizer y := by
    obtain ⟨s, h⟩ := shrink sx c
    have ae : centralizer (x + s • y) = centralizer x := by
      refine Submodule.eq_of_le_of_finrank_le (le_trans h inf_le_left) ?_
      change size x ≤ _
      rw [eq]
      exact Nat.find_min' seed
        ⟨_, L.add_mem hx (L.smul_of_tower_mem s hy), by simp [sx, sy], rfl⟩
    rw [← ae]
    exact le_trans h inf_le_right
  refine ⟨x, hx, sx, fun y hy c z hz => ?_⟩
  have c' : ⁅x, star y⁆ = 0 := by
    nth_rw 1 [← sx]
    rw [← star_lie, ← lie_skew y x, c, neg_zero, star_zero]
  have e : ⁅y + star y, z⁆ = 0 :=
    aux _ (L.add_mem hy (str y hy)) (by rw [star_add, star_star, add_comm])
      (by rw [lie_add, c, c', add_zero]) hz
  have f : ⁅Complex.I • (y - star y), z⁆ = 0 :=
    aux _ (L.smul_mem Complex.I (L.sub_mem hy (str y hy)))
      (by rw [star_smul, skew_sub_star, Complex.star_def, Complex.conj_I, neg_smul_neg])
      (by rw [lie_smul, lie_sub, c, c', sub_self, smul_zero]) hz
  rw [smul_lie, sub_lie, smul_eq_zero, or_iff_right Complex.I_ne_zero, sub_eq_zero] at f
  rw [add_lie, ← f, ← two_smul ℂ] at e
  exact (smul_eq_zero.mp e).resolve_left (by norm_num)

private lemma diag_of_comm (h : ∀ d : V n, ⁅y, D d⁆ = 0) : y.IsDiag := by
  intro i j hij
  let d : V n := WithLp.toLp 2 (fun k => if i = k then 1 else 0)
  have e : ⁅D d, y⁆ = 0 := by rw [← lie_skew, h, neg_zero]
  have h' := Matrix.ext_iff.mpr e i j
  rw [D_lie_apply] at h'
  simpa [d, hij] using h'

variable [CompactSpace K] [ConnectedSpace K]

private lemma fit (hu : K ≤ U n)
    (hx : x ∈ Lie.alg K) (reg : ∀ y ∈ Lie.alg K, ⁅x, y⁆ = 0 → centralizer x ≤ centralizer y)
    (b : G n) (hb : b ∈ U n) (v : V n) (hv : adj b x = D v) :
    ∃ E, ∃ c : Chart K E, c.b = b := by
  let L := Submodule.comap (adj b⁻¹).toLinearEquiv.toLinearMap (Lie.alg K)
  let E := Submodule.comap D.toLinearMap (L.restrictScalars ℝ)
  have move (z : M n) : adj b z ∈ L ↔ z ∈ Lie.alg K := by
    change adj b⁻¹ (adj b z) ∈ Lie.alg K ↔ _
    rw [adj_inv_adj]
  let m : Model E := {
    L := L
    Lstar := by
      intro z hz
      change adj b⁻¹ (star z) ∈ Lie.alg K
      rw [adj_star ((U n).inv_mem hb)]
      exact Lie.alg_star hu hz
    br := by
      intro y z hy hz
      change adj b⁻¹ ⁅y, z⁆ ∈ Lie.alg K
      rw [adj_lie]
      exact Lie.alg_br hy hz
    D_mem := Iff.rfl
    regular := by
      intro y hy cy
      have test (z) : ⁅x, adj b⁻¹ z⁆ = 0 ↔ Commute (D v) z := by
        rw [← (adj b).injective.eq_iff, adj_lie, adj_adj_inv, hv, map_zero,
          Ring.lie_def, sub_eq_zero]; rfl
      have e := reg (adj b⁻¹ y) hy ((test _).mpr
        (cy v (show D v ∈ L by rw [← hv, move]; exact hx)))
      apply diag_of_comm
      intro d
      apply (adj b⁻¹).injective
      rw [adj_lie, map_zero]
      exact e (show adj b⁻¹ (D d) ∈ centralizer x from
        (test _).mpr (commute_diag (D_diag v) (D_diag d)))
  }
  have fwd : K ≤ m.K.comap (act b) := by
    apply Lie.le_of_ex hu _ ((closed m.K).preimage (map_continuous (act b)))
    intro z hz
    change act b (ex z) ∈ m.K
    rw [← ex_adj]
    exact m.ex_mem ((move _).mpr (Lie.of_real hz)) ((Lie.skew hu hz).adj_mem hb)
  have bwd : m.K ≤ K.comap (act b⁻¹) := by
    apply m.K_le ((closed K).preimage (map_continuous (act b⁻¹)))
    intro z hz sz
    change act b⁻¹ (ex z) ∈ K
    rw [← ex_adj]
    exact Lie.ex_mem (Lie.real_of hu hz (sz.adj_mem ((U n).inv_mem hb)))
  refine ⟨E, ⟨m, b, ?_, ?_⟩, rfl⟩
  · intro k
    refine ⟨fun h => ?_, fun h => fwd h⟩
    rw [← act_inv_act b k]
    exact bwd h
  · intro a ha
    change D a ∈ L
    apply (L.smul_mem_iff Complex.I_ne_zero).mp
    change adj b⁻¹ (Complex.I • D a) ∈ Lie.alg K
    apply Lie.of_real
    apply Lie.of_ex
    intro s
    rw [← adj_real, smul_comm s Complex.I, ← map_smul, ex_adj]
    exact bwd (ha s)

/-- There is a chart whose basis can subsequently be permuted arbitrarily. -/
lemma find (hu : K ≤ U n) :
    ∃ E, ∃ c : Chart K E, ∀ p : Equiv.Perm n,
      ∃ E', ∃ c' : Chart K E', c'.b = pm p * c.b := by
  obtain ⟨x, hx, sx, reg⟩ := regular (Lie.alg K) (fun _ => Lie.alg_star hu)
  have h : x.IsHermitian := sx
  let b := Unitary.toUnits (star h.eigenvectorUnitary)
  have hb : b ∈ U n := (star h.eigenvectorUnitary).property
  let v : V n := WithLp.toLp 2 h.eigenvalues
  have hv : adj b x = D v := h.conjStarAlgAut_star_eigenvectorUnitary
  obtain ⟨E, c, eq⟩ := fit hu hx reg b hb v hv
  refine ⟨E, c, fun p => ?_⟩
  rw [eq]
  exact fit hu hx reg _ ((U n).mul_mem (pm_unitary p) hb) (pv p v)
    (by rw [adj_mul, hv, D_pv])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Compact.Chart
