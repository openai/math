module
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Pressure
import OAI.NumberTheory.BSD.RADCOM.Pressure.Clamped
import OAI.NumberTheory.BSD.RADCOM.Pressure.Optimizer

namespace OAI.NumberTheory.BSD.RADCOM.C10.Transfer
open OAI.NumberTheory.HeckeWeil.AR Set Filter
open scoped Topology DistRank
noncomputable section

variable {L : Type*} [ValLat L] [OrderBot L] [LenZero L]
  {H V : Deg L ℝ} {vis : L → Prop}


section
variable {ι : Type} [Fintype ι] {p : Pens ι L}

def defect (H : Deg L ℝ) (p : Pens ι L) (s m : ℝ) (x : L) : ℝ :=
  H.P p (s+m) + H.P p (s-m) - 2 * H.pObj p s x

lemma clamped_lower (h : H.Feasible) (p : Pens ι L) (s m : ℝ) (c : L)
    {x : L} (hx : H.Reg x) :
    H.pObj p s x - m * d1 x c ≤ H.clamped p s c c m := by
  rw [← Deg.clampedObj_diag]
  exact h.clampedObj_le p s c c m hx

lemma clamped_upper (h : H.Sortable) (hp : p.Nonneg) (s : ℝ) {m : ℝ} (hm : 0 ≤ m)
    (d : L) {x : L} (hx : H.Reg x) :
    H.clamped p s d d m ≤ H.pObj p s x - m * d1 x d + defect H p s m x := by
  refine h.clamped_le_iff.mpr fun y hy => ?_
  rw [Deg.clampedObj_diag, defect]
  linarith only [mul_le_mul_of_nonneg_left (d1_triangle x y d) hm,
    h.d1_le_P hp hx hy s m]

lemma close (h : H.Sortable) (v : V.Feasible) (hp : p.Nonneg)
    {s m : ℝ} (hm : 0 < m) {c : L} (rep : CanReplay vis H V p s m c)
    {x y : L} (hx : H.Reg x) (hy : V.Reg y)
    {ε : ℝ} (he : defect H p s m x + defect V p s m y / 2 < m * ε) :
    ∃ d, vis d ∧ d1 x d ≤ d1 x c + d1 y c + ε := by
  obtain ⟨d,hd,hrep⟩ := rep _ (sub_pos.mpr he)
  refine ⟨d, hd, le_of_mul_le_mul_left ?_ hm⟩
  have hu := clamped_upper h hp s hm.le d hx
  unfold defect at hrep hu
  linear_combination hu +
    clamped_lower h.toFeasible p s m c hx + clamped_lower v p s m c hy + hrep

end

/-! Endpoint-penalized defect at the interval lo. -/

variable [MetricSpace L] [DistRank L] [IicComplete L] {a b : L}

def pens (a b : L) (R : ℝ) : Pens ((Empty ⊕ Unit) ⊕ Unit) L :=
  (Pens.empty.push R a).push R b

def cut (H : Deg L ℝ) (a b : L) := H.restrict (· ∈ Icc a b)

omit [OrderBot L] [LenZero L] [IicComplete L] in
lemma cut_closed (h : H.ClosedLaw) (ha : H.Reg a) (hab : a ≤ b) :
    (cut H a b).ClosedLaw :=
  h.restrict_Icc ⟨a,ha,le_rfl,hab⟩

lemma lo_small (h : H.ClosedLaw) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in 𝓝[>] t,
      defect H .empty (-t - (u-t)/2) ((u-t)/2) (H.lo t) < (u-t)/2 * ε := by
  have lim := (hasDerivWithinAt_iff_tendsto_slope' (by simp : t ∉ Ioi t)).mp
    (h.hasDerivWithinAt_H_right t)
  have lt : -len (H.lo t) < -len (H.lo t) + ε/2 := by linarith
  filter_upwards [self_mem_nhdsWithin, lim.eventually (gt_mem_nhds lt)] with u hu hs
  change slope H.H t u < _ at hs
  rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hu)] at hs
  have hop := (h.lo_opt t).2
  rw [Deg.score] at hop
  rw [defect, sub_add_cancel, show -t - (u-t)/2 - (u-t)/2 = -u by ring,
    Deg.P_empty, Deg.P_empty, neg_neg, neg_neg, Deg.pObj_empty]
  linarith only [hs, hop]

omit [IicComplete L] in
lemma lim_penalty (h : H.ClosedLaw) (ha : H.Reg a) (hb : H.Reg b) (hab : a ≤ b)
    (s m : ℝ) {x : L} (hx : x ∈ Icc a b) :
    Tendsto (fun R => defect H (pens a b R) (s+R) m x) atTop
      (𝓝 (defect (cut H a b) .empty s m x)) := by
  have lim (w : ℝ) : Tendsto (H.clamped .empty w a b) atTop
      (𝓝 ((cut H a b).P .empty w)) :=
    h.tendsto_clamped ha hb hab (fun i => i.elim) w
  refine (((lim (s+m)).add (lim (s-m))).sub_const (2 * H.pObj .empty s x)).congr'
    (Eventually.of_forall fun R => ?_)
  rw [← Deg.clampedObj_mem H .empty s R hx]
  simp only [Deg.clamped, Deg.clampedObj, defect, pens,
    add_right_comm s R m, show s + R - m = s - m + R by ring]
  ring

lemma both_small (h : H.ClosedLaw) (ha : H.Reg a) (hb : H.Reg b)
    (v : V.ClosedLaw) (va : V.Reg a) (vb : V.Reg b) (hab : a ≤ b)
    (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R s m, 0 ≤ R ∧ 0 < m ∧
      defect H (pens a b R) s m ((cut H a b).lo t) +
      defect V (pens a b R) s m ((cut V a b).lo t) / 2 < m * ε := by
  have hh := cut_closed h ha hab
  have vv := cut_closed v va hab
  obtain ⟨u, hu, h₁, h₂⟩ := ((eventually_mem_nhdsWithin (s := Ioi t) (a := t)).and
    ((lo_small hh t (half_pos hε)).and (lo_small vv t hε))).exists
  let m := (u-t)/2
  let s := -t - m
  have lim := (lim_penalty h ha hb hab s m (hh.lo_opt t).1.2).add
    ((lim_penalty v va vb hab s m (vv.lo_opt t).1.2).div_const 2)
  obtain ⟨R,hR,hl⟩ := ((eventually_ge_atTop 0).and
    (lim.eventually (gt_mem_nhds (a := m * ε) (by dsimp [s,m]; linarith only [h₁,h₂])))).exists
  exact ⟨R, s+R, m, hR, half_pos (sub_pos.mpr hu), hl⟩

lemma prefix_distance {out : L → Prop} (rep : Replay vis out H V)
    (h : H.ClosedLaw) (ha : H.Reg a) (hb : H.Reg b)
    (v : V.ClosedLaw) (va : V.Reg a) (vb : V.Reg b) (hab : a ≤ b)
    (vis_a : vis a) (vis_b : vis b)
    (cl : ∀ d, vis d → vis ((d ⊔ a) ⊓ b)) :
    H.PrefixDistance V vis out a b := by
  intro t x y c _ hc ε hε
  obtain ⟨R,s,m,hR,hm,he⟩ := both_small h ha hb v va vb hab t hε
  have hp : (pens a b R).Nonneg := by
    rintro ((i|_)|_)
    · exact i.elim
    · exact hR
    · exact hR
  have hv : ∀ i, vis ((pens a b R).tgt i) := by
    rintro ((i|_)|_)
    · exact i.elim
    · exact vis_a
    · exact vis_b
  have hx := ((cut_closed h ha hab).lo_opt t).1
  have hy := ((cut_closed v va hab).lo_opt t).1
  obtain ⟨d, hd, he'⟩ := close h.toSortable v.toFeasible hp hm
    (rep hp hv s hm hc) hx.1 hy.1 he
  refine ⟨_, ⟨le_inf le_sup_right hab, inf_le_right⟩, cl d hd, ?_⟩
  rw [DistRank.eq, DistRank.eq, DistRank.eq]
  have hid : (x ⊔ a) ⊓ b = x := by
    have hx' : _ ∧ x ∈ Icc a b := hx
    rw [sup_eq_left.mpr hx'.2.1, inf_eq_left.mpr hx'.2.2]
  refine le_trans ?_ he'
  conv_lhs => rw [← hid]
  exact (d1_inf_right_le ..).trans (d1_sup_right_le ..)

end

public theorem Replays.inside {G : Sheet} [G.Ab] [G.Length] [G.Complete]
    {X : G.Ob} {h v vis out} (r : Replays X h v vis out) :
    ReplayInside h v vis out := by
  intro a b hab ha hb ha' hb' ha'' hb''
  exact prefix_distance r.replay r.full_h.closedLaw ha' hb'
    r.full_v.closedLaw ha'' hb'' hab ha hb fun _ hd => r.inf (r.sup hd ha) hb

end OAI.NumberTheory.BSD.RADCOM.C10.Transfer
