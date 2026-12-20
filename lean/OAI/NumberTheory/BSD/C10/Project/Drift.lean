module
public import OAI.NumberTheory.BSD.C10.Project.Glance
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Recovery tolerances

A bookkeeping lemma reducing recovery in the completed visible lattice
to the finite-tolerance outputs of the template construction on stages.
The construction controls both
* trace loss, at most a certain `bill` divided by 1−2κ, and
* rank distance to a fixed earlier template.

Crucially we may request the cap levels in `bill`, then take templates
as close as necessary. Rank distance feeds the cap bound (giving part of
`Glance`), and in the site-basis case, additionally gives proximity of
the captured template itself. In general the produced derivative matrix
needn't be associated with a visible template, so there is no such
captured output to demand.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Topology Set OAI.NumberTheory.HeckeWeil.AR
open scoped Matrix Matrix.Norms.Frobenius Quaternion

namespace OAI.NumberTheory.BSD.C10.Project

def bill (κ K u w V : ℝ) (f : ℝ → ℝ) : ℝ :=
  (1 + κ) * f u + K * (f w - f u) + 3 * κ * V

variable {I J : Type} [Fintype J] [DecidableEq J]
  {L : Type*} [RankLat L]
  (W : QCol I → ℝ → Penalty L → ℝ) (Y : Matrix I J ℍ)

def capSum (a : L) (u : ℝ) : ℝ :=
  ∑ j, capCost len (W (Y * QCol.e j)) a u u

/-- Finite-tolerance output. The `want` field (via `b`) is used for the
captured template, in the site-basis case only. In other cases `b` can
just be `z`. `z` will be represented by a fixed early template; `d` will
be a local rank distance to that template. -/
structure Glint (want : L → QHerm J → Prop) (κ B : ℝ) (z : L) (r : ℝ)
    (b : L) (Q : QHerm J) (d : ℝ) : Prop where
  goal : want b Q
  trace : -B ≤ (1 - 2 * κ) * Q.trace
  nonpos : Q ≤ 0
  eval (x : QCol J) (u : ℝ) (hu : 0 ≤ u) :
    Q.eval x ≤ -capCost len (W (Y * x)) z u u + u * d
  near : dist b z ≤ d
  bound : d ≤ r

/-- Local availability of snapshots at templates. A fixed template
may be chosen to benchmark distances. -/
def Shots (want : L → QHerm J → Prop) (tpl : Set L) (V : ℝ) : Prop :=
  ∀ κ, 0 < κ → 2 * κ < 1 → ∃ K, 0 ≤ K ∧ ∀ u, 0 ≤ u → ∀ z ∈ tpl,
  ∀ δ, 0 < δ → ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ w ≥ u, ∀ a' ∈ tpl,
    let B := bill κ K u w V (capSum W Y a')
    ∃ b Q d, Glint W Y want κ B z (dist a' z + s * B + δ) b Q d


private theorem budget {L : Type*} [TopologicalSpace L] (F : L → ℝ → ℝ) (a : L)
    (hc : ∀ u, 0 ≤ u → Continuous (fun x => F x u))
    (H V : ℝ) (hl : Tendsto (F a) atTop (𝓝 H))
    (hb : ∀ u, 0 ≤ u → F a u ≤ H)
    (e : ℝ) (he : 0 < e) :
    ∃ κ, 0 < κ ∧ 2 * κ < 1 ∧ ∀ K, 0 ≤ K → ∃ u, 0 ≤ u ∧ ∀ w ≥ u,
      ∀ᶠ a' in 𝓝 a, bill κ K u w V (F a') < (1 - 2 * κ) * (H + e) := by
  have hev : ∀ᶠ κ in 𝓝 (0 : ℝ), (1 + κ) * H + 3 * κ * V < (1 - 2 * κ) * (H + e) :=
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simpa using he)
  obtain ⟨κ, ⟨hk, hk'⟩, h⟩ := ((show ∀ᶠ κ in 𝓝[>] (0 : ℝ), κ ∈ Ioo 0 (1 / 2) from
    Ioo_mem_nhdsGT (by norm_num)).and (hev.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨κ, hk, by cash only [hk'], fun K hK => ?_⟩
  have ht := ((hl.const_mul (1 + κ)).add ((hl.const_sub H).const_mul K)).add_const (3 * κ * V)
  rw [sub_self, mul_zero, add_zero] at ht
  obtain ⟨u, hu, h⟩ := ((eventually_ge_atTop 0).and (ht.eventually (gt_mem_nhds h))).exists
  refine ⟨u, hu, fun w hw => ?_⟩
  have hg : Continuous (fun x => bill κ K u w V (F x)) :=
    ((continuous_const.mul (hc u hu)).add
      (continuous_const.mul ((hc w (hu.trans hw)).sub (hc u hu)))).add continuous_const
  refine (isOpen_lt hg continuous_const).mem_nhds (x := a) ?_
  change bill _ _ _ _ _ _ < _
  unfold bill
  refine lt_of_le_of_lt ?_ h
  gcongr
  exact hb w (hu.trans hw)

variable {W Y}

theorem Shots.glance {want : L → QHerm J → Prop} {tpl : Set L} {V : ℝ}
    (hs : Shots W Y want tpl V) (hw : ∀ x, PressureOK len (W x)) {a : L}
    (ha : a ∈ closure tpl) (hf : ∀ j, CapFinite len (W (Y * QCol.e j)) a)
    {e : ℝ} (he : 0 < e) :
    ∃ b Q, want b Q ∧ dist b a ≤ e ∧ Glance W a Y e Q := by
  let H := ∑ j, capSup len (W (Y * QCol.e j)) a
  obtain ⟨κ, hk, hk', hkB⟩ := budget (capSum W Y) a
    (fun u hu => continuous_finsetSum _ fun _ _ => continuous_capCost (hw _) hu)
    H V (tendsto_finsetSum _ fun j _ => (hf j).tendsto (hw _))
    (fun u hu => Finset.sum_le_sum fun j _ => (hf j).le hu) e he
  obtain ⟨K, hK, h⟩ := hs κ hk hk'
  obtain ⟨u, hu, hub⟩ := hkB K hK
  have he' : 0 < e / 8 := by positivity
  obtain ⟨z, hz, haz⟩ := Metric.mem_closure_iff.mp ha _ he'
  let C := (1 - 2 * κ) * (H + e)
  have small : ∀ᶠ s in 𝓝[>] (0 : ℝ), s * C < e / 8 :=
    (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const C)).eventually
      (gt_mem_nhds (by simpa using he'))
  obtain ⟨s, hs0, hsm, w, hw', hp⟩ :=
    ((show ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s from self_mem_nhdsWithin).and
      (small.and (h u hu z hz _ he'))).exists
  have near : ∀ᶠ a' in 𝓝 a, dist a' a < e / 8 := Metric.ball_mem_nhds _ he'
  obtain ⟨a', ha', ha'a, hB⟩ :=
    ((mem_closure_iff_frequently.mp ha).and_eventually (near.and (hub w hw'))).exists
  obtain ⟨b, Q, d, hg⟩ := hp a' ha'
  change _ < C at hB
  have hd : d + dist a z ≤ e := by
    cash -zeta only [hg.bound, dist_triangle a' a z, ha'a, haz,
      mul_lt_mul_of_pos_left hB hs0, hsm, he]
  refine ⟨b, Q, hg.goal, (dist_triangle_right b a z).trans
    ((add_le_add_left hg.near _).trans hd), hg.nonpos, ?_, ?_⟩
  · rw [Finset.sum_neg_distrib]
    change -H - e ≤ _
    unfold C at hB
    cash -zeta only [hk', hg.trace, hB]
  · intro x u hu
    have h : |capCost len (W (Y * x)) a u u - capCost len (W (Y * x)) z u u| ≤ u * dist a z := by
      rw [← Real.dist_eq]
      exact (lipschitz_capCost (hw _) hu).dist_le_mul a z
    cash only [h, hu, hg.eval x u hu, hd]


section Bookends

/-- Distance estimate from final restored join and rank inequalities.
Inputs have the following roles:
* `v z` template points in the visible lattice;
* `r`, `j`: final rank and join-with-`z` rank;
* `hz`: local shift loss on `z` is ≤ δ / 2.
-/
theorem bill_dist {v z : L} {κ K u w V : ℝ} {f : ℝ → ℝ}
    {s r j loss δ : ℝ}
    (lo : len v - s * ((1 + κ) * f u + K * (f w - f u) + κ * V) ≤ r)
    (hi : j ≤ len (v ⊔ z) + s * κ * V + loss)
    (hz : loss ≤ δ / 2) :
    2 * j - r - len z ≤ dist v z + s * bill κ K u w V f + δ := by
  rw [dist_eq_d1, d1_eq_sub]
  unfold bill
  cash only [len_val v z, lo, hi, hz]

/-- Trace estimate from segment secant. -/
theorem bill_trace {κ K u w V : ℝ} {f : ℝ → ℝ}
    (hk : 0 ≤ κ) (hv : 0 ≤ V)
    {s b r l t : ℝ} (hs : 0 < s)
    (lo : b - s * ((1 + κ) * f u + K * (f w - f u) + κ * V) ≤ r)
    (hi : l ≤ b + s * κ * V)
    (hd : r - l ≤ (s - κ * s - κ * s) * t) :
    -bill κ K u w V f ≤ (1 - 2 * κ) * t := by
  unfold bill
  cash only [hk, hv, hs, lo, hi, hd]

end Bookends
end OAI.NumberTheory.BSD.C10.Project
