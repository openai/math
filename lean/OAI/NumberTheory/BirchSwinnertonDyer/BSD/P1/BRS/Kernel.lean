module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS.Modular.KArc

/-!
# The BRS kernel: global continuation

We use the kernel of Bondarenko, Radchenko and Seip
(arXiv:2005.02996v3, §§3–4). Translation by 2 and inversion across
the unit arc extend the kernel to the upper half-plane. Given the
modular data, `exists_solution` proves the transformation laws and
a bound on `Region` uniform over compact subsets of the parameter strip.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS

open Complex Filter Topology Set

namespace Modular
variable (M : Modular) {z s : ℂ}

/-- Pair sides by translation and pair across the arc by inversion. -/
private def G (s z : ℂ) : ℂ :=
  let w := fold z
  if _ : 0 < w.im ∧ ‖w‖ < 1 then
    phi s w - phi 1 w * (G s (S w) - phi s (S w))
  else if ‖w‖ = 1 then phi s w + arc s w (-(1/2))
  else arc s w 0
termination_by depth z
decreasing_by
  exact (depth_S_lt ‹_ ∧ _›.1 ‹_ ∧ _›.2).trans_eq (depth_fold z)

private theorem G_periodic (s : ℂ) : Function.Periodic (G s) 2 := by
  intro z
  conv_rhs => rw [G]
  rw [G, fold_periodic z]

private theorem G_inner (s : ℂ) (hz : 0 < z.im) (hn : ‖z‖ < 1) :
    G s z = phi s z - phi 1 z * (G s (S z) - phi s (S z)) := by
  rw [G, fold_eq (abs_re_lt_one hz hn.le)]
  exact _root_.dite_eq_left ⟨hz, hn⟩

private theorem G_unit (s : ℂ) (hz : 0 < z.im) (hn : ‖z‖ = 1) :
    G s z = phi s z + arc s z (-(1/2)) := by
  rw [G, fold_eq (abs_re_lt_one hz hn.le)]
  simp [hn]

include M

private theorem G_fold (s : ℂ) (hn : 1 < ‖fold z‖) : G s z = arc s z 0 := by
  rw [G]
  simp only [not_lt.mpr hn.le, and_false, ↓reduceDIte, _root_.ite_eq_right hn.ne']
  exact apply_fold (M.arc_periodic s 0) z

private theorem G_arc (s : ℂ) (hz : Region z) (hn : 1 < ‖z‖) :
    G s z = arc s z 0 :=
  M.G_fold s ((norm_fold hz.re).symm ▸ hn)

private theorem G_invert (s : ℂ) (hz : 0 < z.im) :
    G s z = phi s z - phi 1 z * (G s (S z) - phi s (S z)) := by
  rcases lt_trichotomy ‖z‖ 1 with h | h | h
  · exact G_inner s hz h
  · rw [G_unit s hz h, G_unit s (im_S_pos hz) (by rw [norm_S, h, inv_one]),
      add_sub_cancel_left, M.arc_S s hz, sub_neg_eq_add]
  · rw [G_inner s (im_S_pos hz) (by rw [norm_S]; exact inv_lt_one_of_one_lt₀ h), S_S]
    linear_combination -(G s z - phi s z) * phi_one_mul_S hz

private theorem G_near (hs : s ∈ strip) (hz : Region z)
    (ht : -(1/2) < (tau z).re) :
    G s z = phi s z + arc s z (-(1/2)) := by
  rcases hz.one.lt_or_eq with h | h
  · rw [M.G_arc s hz h]
    exact M.deform hs hz ⟨ht, (M.tau_neg hz.im).mpr h⟩
  · exact G_unit s hz.im h.symm

private theorem G_unit_analytic (hs : s ∈ strip) (hz : Region z) (hn : ‖z‖ = 1) :
    AnalyticAt ℂ (G s) z := by
  have near {p : ℂ} (hp : 0 < p.im) (hn : ‖p‖ = 1) :
      ∀ᶠ w in 𝓝 p, 1 ≤ ‖w‖ → G s w = phi s w + arc s w (-(1/2)) := by
    have ht : -(1/2) < (tau p).re := by rw [(M.tau_zero hp).mpr hn]; norm_num
    filter_upwards [eventually_upper hp, continuous_re.abs.continuousAt.eventually
      (ge_mem_nhds (abs_re_lt_one hp hn.le)),
      (continuous_re.continuousAt.comp (M.tau_analytic hp).continuousAt).eventually
        (lt_mem_nhds ht)]
      with w hw hr ht hn
    exact M.G_near hs ⟨hw, hr, hn⟩ ht
  have sep : -(1/2) ≠ (tau z).re := by rw [(M.tau_zero hz.im).mpr hn]; norm_num
  apply ((analyticAt_phi s hz.im).add (M.arc_analytic hs hz (by norm_num) sep)).congr
  apply EventuallyEq.symm
  filter_upwards [eventually_upper hz.im, near hz.im hn,
    (analyticAt_S hz.im).continuousAt.eventually
      (near (im_S_pos hz.im) (by rw [norm_S, hn, inv_one]))]
    with w hw direct via
  rcases le_or_gt 1 ‖w‖ with h | h
  · exact direct h
  · have h' : 1 ≤ ‖S w‖ := by
      rw [norm_S]
      exact ((one_lt_inv₀ (norm_pos_iff.mpr (upper_ne hw))).mpr h).le
    rw [G_inner s hw h, via h', add_sub_cancel_left, M.arc_S s hw, sub_neg_eq_add]
    rfl

private theorem G_analytic (hs : s ∈ strip) (hz : 0 < z.im) :
    AnalyticAt ℂ (G s) z := by
  induction z using WellFounded.induction (measure depth).wf with
  | h z ih =>
    apply analyticAt_of_fold (G_periodic s)
    let w := fold z
    have hw : 0 < w.im := hz
    rcases lt_trichotomy ‖w‖ 1 with h | h | h
    · have hi := ih (S w) ((depth_S_lt hw h).trans_eq (depth_fold z)) (im_S_pos hw)
      apply ((analyticAt_phi s hw).sub ((analyticAt_phi 1 hw).mul
        ((hi.sub (analyticAt_phi s (im_S_pos hw))).comp (analyticAt_S hw)))).congr
      filter_upwards [eventually_upper hw] with y hy using (M.G_invert s hy).symm
    · exact M.G_unit_analytic hs ⟨hw, abs_re_fold z, h.ge⟩ h
    · apply (M.arc_analytic hs ⟨hw, abs_re_fold z, h.le⟩
        (by norm_num) ((M.tau_neg hw).mpr h).ne').congr
      have hw' : 1 < ‖fold w‖ := by simpa [w, fold_fold]
      filter_upwards [continuous_norm_fold.continuousAt.eventually (lt_mem_nhds hw')]
        with y hy using (M.G_fold s hy).symm

private theorem G_solution : Solution G where
  periodic _ := G_periodic _
  analytic := M.G_analytic
  inversion {s z} _ hz := by
    rw [M.G_invert s hz, mul_sub, phi_mul_S s hz]
    ring
  arc_eq _ := M.G_arc _
  integrable := M.integrable_diff
  bound hk hK := by
    obtain ⟨P, hp, ph⟩ := phi_bound hk hK
    obtain ⟨C, hc, bd⟩ := M.arc_bound hk hK (ε := 1/4) (by norm_num)
    refine ⟨P + C, by positivity, fun s hs z hz => ?_⟩
    rcases le_total (tau z).re (-(1/4)) with h | h
    · rw [M.G_arc s hz ((M.tau_neg hz.im).mp (by linarith))]
      refine (bd _ hs _ hz 0 (by norm_num) ?_).trans (le_add_of_nonneg_left hp.le)
      apply le_trans _ (le_abs_self _)
      linarith
    · rw [M.G_near (hK hs) hz (by linarith)]
      refine (norm_add_le ..).trans (add_le_add (ph _ hs _ hz.one)
        (bd _ hs _ hz _ (by norm_num) ?_))
      apply le_trans _ (neg_le_abs _)
      linarith

end Modular

theorem exists_solution (M : Modular) : ∃ G : ℂ → ℂ → ℂ, Solution G :=
  ⟨_, M.G_solution⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS
