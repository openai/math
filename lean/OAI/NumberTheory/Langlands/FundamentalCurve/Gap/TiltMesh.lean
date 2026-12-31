module

public import OAI.NumberTheory.Langlands.Degree.DegreeRefine
import OAI.NumberTheory.Langlands.PairInd
import OAI.NumberTheory.Langlands.ScoreDegree
import OAI.NumberTheory.Langlands.Degree.CompatBounds
import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Fuel bound on tilted meshes
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.Gap

open scoped BigOperators


open MeasureTheory Topology
open scoped ENNReal

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] (F : Score2 L)

private theorem slice_pair {a b : L} (h : a ≤ b) (x : RankIcc h) :
    (F.slice2 h).pair (.ind x) = F.pair (.ind x.val) - F.pair (.ind a) := by
  change (F.slice h).pair _ = _
  have law : F.cutLaw x.val = F.cutLaw a + (F.slice h).cutLaw x := by
    apply Score.cutLaw_eq; intro t
    rw [measureReal_add_apply, Score.cutLaw_real_Ici, Score.cutLaw_real_Ici, Score.ge_slice,
      RankIcc.rk_eq, RankIcc.val_inf, RankIcc.val_cut, sup_comm, sup_inf_assoc_of_le _ x.lower,
      inf_assoc, inf_eq_right.mpr x.upper]
    have e := rk_sup_add_rk_inf (F.ge t ⊓ x.val) a
    rw [inf_assoc, inf_eq_right.mpr x.lower, sup_comm] at e
    linarith
  rw [Score.pair_ind, Score.pair_ind, Score.pair_ind, law,
    integral_add_measure (F.l2.l1.integrable_cutLaw _) ((F.l2.l1.slice h).integrable_cutLaw _),
    add_sub_cancel_left]

variable {D : Degree L}

omit [CutOK L] in
private theorem of_tight {a} (ha : (D + F.degree).Tight a) : D a ≠ ⊥ := by
  intro h; apply ha.ne_bot; simp [h]

private theorem slice_tilt {a b : L} (h : a ≤ b)
    (ha : (D + F.degree).Tight a) (hb : (D + F.degree).Tight b) :
    D.slice h (of_tight F ha) (of_tight F hb) + (F.slice2 h).degree =
      (D + F.degree).slice h ha.ne_bot hb.ne_bot := by
  ext x
  rw [Degree.add_apply, Degree.slice_apply, Degree.slice_apply, Degree.add_apply, Degree.add_apply,
    Score.degree_apply (F.slice2 h).l2.l1, Score.degree_apply F.l2.l1, Score.degree_apply F.l2.l1]
  rw [EReal.add_sub_add_comm (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _)),
    slice_pair, EReal.coe_sub]

private theorem aligned {k} {G : FlagChain L k} (hm : D.Mesh G) : G.Aligned D.hn := by
  intro i t
  rcases hm i with h|h|⟨s,hs⟩
  · exact .inl (h.le.trans bot_le)
  · exact .inr (le_top.trans h.ge)
  rcases lt_or_ge s t with h|h
  · exact .inr (hs.anti (D.opt_hn_ge _) h)
  · exact .inl (hs.le_hn_ge.trans (D.hn.ge_antitone h))

variable (hd : D.hn.L2)
include hd

private theorem cellFuel_le {a b : L} (h : a ≤ b)
    (ha : (D + F.degree).Tight a) (hb : (D + F.degree).Tight b) :
    cellFuel D.rawP D.rawD h ≤
      ENNReal.ofReal (dist ((D.prox F).slice2 h) (F.slice2 h) ^ 2) := by
  let E := D.slice h (of_tight F ha) (of_tight F hb)
  have ht := D.tilt_l2 hd F
  have e : (E + (F.slice2 h).degree).hn = ((D.prox F).slice2 h).toScore := by
    rw [slice_tilt F h ha hb, Degree.hn_slice h ha hb]
    change _ = (D + F.degree).hn2.slice h
    rw [Degree.hn2_eq _ ht]
  have l2 : (E + (F.slice2 h).degree).hn.L2 := e.symm ▸ Score2.l2 _
  have p : E.prox (F.slice2 h) = (D.prox F).slice2 h :=
    Score2.toScore_injective ((Degree.hn2_eq _ l2).trans e)
  rw [D.cellFuel_eq_energy h (of_tight F ha) (of_tight F hb), ← p]
  exact E.energy_le_dist_sq_prox (E.hn_l2_of_tilt _ l2) _

theorem tilt_mesh {ε : ℝ} (hε : 0 < ε) :
    ∃ b : Score2 L, dist b (D.prox F) ≤ ε ∧
    ∃ (k : ℕ) (G : FlagChain L k), Set.range b.ge ⊆ Set.range G.cut ∧
      (∀ i, D (G.cut i) ≠ ⊥) ∧
      G.chainFuel D.rawP D.rawD ≤ ENNReal.ofReal (dist (D.prox F) F ^ 2) := by
  obtain ⟨j,hj⟩ := (Metric.tendsto_nhds.mp (D.prox F).tendsto_binApprox ε hε).exists
  have ht := D.tilt_l2 hd F
  obtain ⟨k,G,s,hm,_,_,he⟩ := Degree.exists_mesh_binApprox _ ht j
  refine ⟨G.point s, by rw [he]; exact hj.le, k,G,G.range_ge_point_subset s,
    fun i => of_tight F (hm.tight i), ?_⟩
  have al : G.Aligned (D.prox F).toScore := by
    rw [Degree.prox, Degree.hn2_eq _ ht]
    exact aligned hm
  rw [G.dist_sq_sum_slice _ _ al, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  exact Finset.sum_le_sum fun i _ => cellFuel_le F hd _ (hm.tight _) (hm.tight _)

theorem prox_dist_bound {r : ℝ} (hr : D.lovasz F = ↑r) {t : ℝ} (ht : 0 < t) :
    dist (D.prox F) F ^ 2 ≤
      t * dist F 0 ^ 2 + (1 + t⁻¹) * D.energy.toReal - 2 * r := by
  have h := D.prox_ineq hd F F
  rw [hr, pairing_self, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  have h' := D.lovasz_le_pairing hd (D.prox F)
  rw [D.lovasz_prox hd F, EReal.coe_le_coe_iff, pairing_comm F] at h'
  have h'' := h'.trans ((abs_le.mp (abs_pairing_le _ _)).2.trans
    (mul_le_mul_of_nonneg_left (dist_triangle _ F _) dist_nonneg))
  let d := dist (D.prox F) F
  let x := dist F 0
  let a := dist D.hn2 0
  have ed : d ^ 2 ≤ a * (d + x) - r := by
    unfold d a x
    rw [dist_sq_eq]
    linarith only [h,h'']
  have ta : 2 * a * x ≤ t * x ^ 2 + t⁻¹ * a ^ 2 := by
    field_simp
    linarith only [sq_nonneg (t*x - a)]
  rw [D.energy_toReal_dist hd]
  change d ^ 2 ≤ t * x ^ 2 + (1 + t⁻¹) * a ^ 2 - 2*r
  linarith only [ed,ta,sq_nonneg (a-d)]

end OAI.NumberTheory.Langlands.FundamentalCurve.Gap
