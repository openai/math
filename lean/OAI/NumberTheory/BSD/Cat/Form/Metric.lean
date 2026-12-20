module

public import OAI.NumberTheory.BSD.C03.Form.Basic
public import OAI.NumberTheory.BSD.Cat.Form.PoleDefs
import OAI.NumberTheory.BSD.Cat.Form.Pole
import OAI.NumberTheory.BSD.Cat.Exact
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Form metric

Extended distance: sum of poles of identity both ways.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj Function Filter Topology
open scoped ENNReal

namespace OAI.NumberTheory.BSD.AC.Form

variable {A : AC} {X : A.G.Obj} {L M : A.Form X} {a b : ℝ}

/-- Directed pole. -/
def charge (L M : A.Form X) : ℝ≥0∞ :=
  L.bundle.pole M.bundle X.id

@[simp] lemma charge_eq_zero : L.charge M = 0 ↔ L ≤ M :=
  L.bundle.pole_eq_zero _ _

lemma charge_ne_top : L.charge M ≠ ∞ ↔ L.bundle.Rational M.bundle X.id :=
  L.bundle.pole_ne_top _ _

lemma charge_triangle (L M N : A.Form X) : L.charge N ≤ L.charge M + M.charge N := by
  rw [add_comm]
  exact Bundle.pole_comp_le L.bundle M.bundle N.bundle X.id X.id

instance : EMetricSpace (A.Form X) where
  edist L M := L.charge M + M.charge L
  edist_self L := by rw [charge_eq_zero.mpr (le_refl L), zero_add]
  edist_comm _ _ := add_comm _ _
  edist_triangle L M N := by
    rw [add_add_add_comm (charge L M), add_comm (charge M L)]
    exact add_le_add (charge_triangle _ _ _) (charge_triangle _ _ _)
  eq_of_edist_eq_zero {L M} h := by
    rw [add_eq_zero, charge_eq_zero, charge_eq_zero] at h
    exact le_antisymm h.1 h.2

lemma edist_def (L M : A.Form X) : edist L M = L.charge M + M.charge L := rfl

lemma charge_le (L M : A.Form X) : L.charge M ≤ edist L M := le_self_add

lemma charge_le_ofReal (ha : 0 ≤ a) :
    L.charge M ≤ ENNReal.ofReal a ↔ L.bundle.Paid M.bundle X.id a :=
  L.bundle.pole_le_ofReal _ _ ha

lemma paid_swap (h : L.bundle.Paid M.bundle X.id a) :
    M.bundle.Paid L.bundle X.id (a + (M.mass - L.mass)) := by
  have t := Bundle.Paid.symm (B := L.bundle) (D := M.bundle) (e := Obj.Iso.refl X) h
  rw [Iso.symm_refl X] at t
  exact t

lemma charge_finite_swap (h : L.charge M ≠ ∞) : M.charge L ≠ ∞ :=
  charge_ne_top.mpr (paid_swap (charge_ne_top.mp h).paid).rational

lemma edist_ne_top_iff_charge :
    edist L M ≠ ∞ ↔ L.charge M ≠ ∞ := by
  rw [edist_def, ENNReal.add_ne_top]
  exact and_iff_left_of_imp charge_finite_swap

lemma edist_ne_top_iff_rational :
    edist L M ≠ ∞ ↔ L.bundle.Rational M.bundle X.id :=
  edist_ne_top_iff_charge.trans charge_ne_top

lemma charge_ne_top_of_edist (h : edist L M ≠ ∞) : L.charge M ≠ ∞ :=
  edist_ne_top_iff_charge.mp h

lemma charge_swap (h : edist L M ≠ ∞) :
    (M.charge L).toReal = (L.charge M).toReal + (M.mass - L.mass) := by
  have t := Bundle.Rational.pole_symm (B := L.bundle) (D := M.bundle)
    (e := Obj.Iso.refl X) (edist_ne_top_iff_rational.mp h)
  rw [Iso.symm_refl X] at t
  exact t

lemma edist_toReal (h : edist L M ≠ ∞) :
    (edist L M).toReal = (L.charge M).toReal + (M.charge L).toReal :=
  ENNReal.toReal_add (charge_ne_top_of_edist h)
    (charge_finite_swap (charge_ne_top_of_edist h))

lemma edist_of_le (h : L ≤ M) :
    edist L M = ENNReal.ofReal (M.mass - L.mass) := by
  have he := charge_eq_zero.mpr h
  have hf : edist L M ≠ ∞ := edist_ne_top_iff_charge.mpr (by rw [he]; simp)
  rw [← ENNReal.ofReal_toReal hf, edist_toReal hf, charge_swap hf, he,
      ENNReal.toReal_zero, zero_add, zero_add]

lemma edist_le_paid (h : L.bundle.Paid M.bundle X.id a) (g : M.bundle.Paid L.bundle X.id b) :
    edist L M ≤ ENNReal.ofReal (a + b) := by
  rw [edist_def, ENNReal.ofReal_add h.nonneg g.nonneg]
  exact add_le_add h.pole_le g.pole_le

lemma paid_of_edist_le (ha : 0 ≤ a) (h : edist L M ≤ ENNReal.ofReal a) :
    L.bundle.Paid M.bundle X.id a :=
  (charge_le_ofReal ha).mp ((charge_le ..).trans h)

lemma paid_edist (h : edist L M ≠ ∞) :
    L.bundle.Paid M.bundle X.id (edist L M).toReal :=
  paid_of_edist_le ENNReal.toReal_nonneg (by rw [ENNReal.ofReal_toReal h])

lemma lipschitz_of_directed (g : A.Form X → ℝ)
    (hg : ∀ L M, edist L M ≠ ∞ → g L ≤ g M + (edist L M).toReal) :
    LipschitzWith 1 g := by
  refine LipschitzWith.of_edist_le fun L M => ?_
  by_cases h : edist L M = ∞
  · rw [h]; exact le_top
  rw [edist_dist, Real.dist_eq]
  apply ENNReal.ofReal_le_of_le_toReal
  refine abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr (hg L M h), ?_⟩
  rw [edist_comm]
  exact sub_le_iff_le_add'.mpr (hg M L (by rwa [edist_comm]))

lemma lipschitz_mass : LipschitzWith 1 (mass : A.Form X → ℝ) :=
  lipschitz_of_directed _ fun _ _ h => (paid_edist h).mass_le bijective_id

@[fun_prop] lemma continuous_mass : Continuous (mass : A.Form X → ℝ) :=
  lipschitz_mass.continuous

lemma le_iff_edist_le :
    L ≤ M ↔ edist L M ≤ ENNReal.ofReal (M.mass - L.mass) := by
  refine ⟨fun h => (edist_of_le h).le, fun h => ?_⟩
  rcases le_total (M.mass - L.mass) 0 with hd | hd
  · rw [ENNReal.ofReal_of_nonpos hd, nonpos_iff_eq_zero, edist_eq_zero] at h
    exact h.le
  have hf : edist L M ≠ ∞ := (h.trans_lt ENNReal.ofReal_lt_top).ne
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [edist_toReal hf, charge_swap hf, ENNReal.toReal_ofReal hd] at h'
  rw [← charge_eq_zero, ← ENNReal.ofReal_toReal (charge_ne_top_of_edist hf)]
  exact ENNReal.ofReal_of_nonpos (by linarith only [h'])

instance : OrderClosedTopology (A.Form X) where
  isClosed_le' := by
    simp only [le_iff_edist_le]
    exact isClosed_le (continuous_fst.edist continuous_snd)
      (ENNReal.continuous_ofReal.comp ((continuous_mass.comp continuous_snd).sub
        (continuous_mass.comp continuous_fst)))

lemma cauchySeq_iff_paid {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {L : ι → A.Form X} :
    CauchySeq L ↔
      ∀ a > 0, ∃ N, ∀ i ≥ N, ∀ j ≥ N, (L i).bundle.Paid (L j).bundle X.id a := by
  rw [EMetric.cauchySeq_iff]
  constructor
  · intro h a ha
    obtain ⟨N,hN⟩ := h _ (ENNReal.ofReal_pos.mpr ha)
    exact ⟨N, fun i hi j hj => paid_of_edist_le ha.le (hN i hi j hj).le⟩
  · intro h ε hε
    obtain ⟨a,-,ha,ha'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
    obtain ⟨N,hN⟩ := h _ (half_pos (ENNReal.ofReal_pos.mp ha))
    refine ⟨N, fun i hi j hj => ?_⟩
    have t := edist_le_paid (hN i hi j hj) (hN j hj i hi)
    rw [add_halves] at t
    exact t.trans_lt ha'

lemma tendsto_of_graph {ι : Type*} {l : Filter ι} {L : ι → A.Form X}
    (hm : Tendsto (fun i => (L i).mass) l (𝓝 M.mass))
    (hp : ∀ a > 0, ∀ᶠ i in l, (L i).bundle.Paid M.bundle X.id a) :
    Tendsto L l (𝓝 M) := by
  refine EMetric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨a,-,ha,ha'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have ha3 : 0 < a / 3 := div_pos (ENNReal.ofReal_pos.mp ha) (by norm_num)
  filter_upwards [hp _ ha3, hm.eventually_const_lt (sub_lt_self _ ha3)] with i hi gi
  refine (edist_le_paid hi (paid_swap hi)).trans_lt ?_
  refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) ha'
  linarith only [gi]

lemma complete_of_cauchy
    (h : ∀ L : ℕ → A.Form X, CauchySeq L →
      (∀ m n, (L m).bundle.Rational (L n).bundle X.id) →
      ∃ M, Tendsto L atTop (𝓝 M)) :
    CompleteSpace (A.Form X) := by
  refine EMetric.complete_of_cauchySeq_tendsto fun L hc => ?_
  obtain ⟨N,hN⟩ := cauchySeq_iff_paid.mp hc _ zero_lt_one
  obtain ⟨M,hl⟩ := h _ (hc.comp_tendsto (tendsto_add_atTop_nat N)) fun m n =>
    (hN _ (Nat.le_add_left ..) _ (Nat.le_add_left ..)).rational
  exact ⟨M,(tendsto_add_atTop_iff_nat N).mp hl⟩

end OAI.NumberTheory.BSD.AC.Form
