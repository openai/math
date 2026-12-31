module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedImplicit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Inverting a drift for strip offsets

For a strip of optical patches at tile scale we wish to use displaced
rays on a short portal `[-P, P]`, while defining degree-one periodic
coordinate transformations. Here is the smooth sawtooth used in
continuing around the offset circle: it's the identity on the portal
and returns to zero with negative slopes individually of size at most
`16 P`, keeping all positive slopes at most one. Thus even substantial
distortion incurred on the portal can be paid back gradually.

If a drift has a suitable leading approximation built using this
fold-back, we construct its inverse and show what joint widths are
available. The construction is over the zoom field, with real renderer.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens

set_option autoImplicit false
set_option genInjectivity false

noncomputable section
open scoped KArith
section
namespace FoldBack
open ZoomCalc Ultra Set

variable [Zoom]

private def bump (s : K) : K :=
  K.smoothTransition (3-s) * K.smoothTransition (3+s)

private def bar (s : K) : K :=
  ∫ᶻ x in 0..s, bump x

private def line (P s : K) : K :=
  P * (bar (s/P) - 2 * bar (8*s) + bar (16*s))

/-- Fold-back on the whole circle. -/
public def fold (P s : K) : K :=
  line P (s - K.floor (s + 1/2))

private def rbar (s : ℝ) : ℝ :=
  Render.intervalIntegral 0 s fun x =>
    Real.smoothTransition (3-x) * Real.smoothTransition (3+x)

/-- Real fold renderer. -/
public def render (P s : ℝ) : ℝ :=
  let t := s - ↑⌊s + 1/2⌋
  P * (rbar (t/P) - 2 * rbar (8*t) + rbar (16*t))

variable {s P : K}

open ZoomCalc.K.smoothTransition in
private theorem bump_mem (x) : bump x ∈ Icc (0 : K) 1 :=
  ⟨mul_nonneg (nonneg _) (nonneg _), (mul_le_of_le_one_left (nonneg _) (le_one _)).trans (le_one _)⟩

open ZoomCalc.K.smoothTransition in
private theorem bump_one (hs : |s| ≤ 2) : bump s = 1 := by
  obtain ⟨a, b⟩ := abs_le.mp hs
  rw [bump, one_of_one_le (by karith [b]), one_of_one_le (by karith [a]), mul_one]

private theorem bump_zero (hs : 3 ≤ |s|) : bump s = 0 := by
  rcases le_abs.mp hs with h | h
  · rw [bump, K.smoothTransition.zero_of_nonpos (by karith [h]), zero_mul]
  · exact mul_eq_zero_of_right _ (K.smoothTransition.zero_of_nonpos (by karith [h]))

private theorem lift_bump {U} : LiftsOn bump U :=
  ((LiftsOn.const _).sub .id).smoothTransition.mul
    ((LiftsOn.const _).add .id).smoothTransition

private theorem bar_eq (hs : |s| ≤ 2) : bar s = s := by
  refine (integralZ_congr (g := fun _ => 1) ?_).trans ?_
  · rw [boxZ_set_k]
    intro x hx
    exact bump_one <| abs_le.mpr <| (uIcc_subset_Icc (by constructor <;> karith) (abs_le.mp hs)) hx
  · rw [integralZ_const, boxZ_mass_k, sub_zero, smul_eq_mul, mul_one]

private theorem read_bar [RenderIntegrationTheory] {x : Hy ℝ}
    (h : Reads s x) : Reads (bar s) (rbar x) :=
  render_boxZ_k .zero h fun _ _ _ hy =>
    ((Reads.ofNat 3).sub hy).smoothTransition.mul
      ((Reads.ofNat 3).add hy).smoothTransition

variable [IntegrationTheory]

private theorem dif_bar (s) : HasDifZ bar s 1 (bump s) :=
  hasDifZ_primitive lift_bump (subset_univ _) .univ

private theorem lift_bar {U} : LiftsOn bar U :=
  liftsOn_boxZ (.const 0) .id (LiftsOn.id.snd.post lift_bump)

private theorem bar_above (h : 3 ≤ s) : bar s = bar 3 := by
  refine eq_of_hasDifZ_zero lift_bar ?_
  rw [uIoo_of_le h]
  intro x hx
  exact bump_zero (hx.1.le.trans (le_abs_self _)) ▸ dif_bar x

private theorem bar_below (h : s ≤ -3) : bar s = bar (-3) := by
  refine eq_of_hasDifZ_zero lift_bar ?_
  rw [uIoo_of_ge h]
  intro x hx
  exact bump_zero (s := x) (le_abs.mpr (.inr (by karith [hx.2]))) ▸ dif_bar x

private theorem bar_bound (s : K) : |bar s| ≤ 3 := by
  have lip (a b) (hab : a < b) : |bar b - bar a| ≤ b - a := by
    obtain ⟨x, -, e⟩ := mean_valueZ hab lift_bar fun x _ => dif_bar x
    have m := bump_mem x
    rw [e, abs_mul, abs_of_nonneg m.1, abs_of_pos (sub_pos.mpr hab)]
    karith [m.2 * hab]
  have z := bar_eq (s := 0) (by simp)

  have aux (x) (lo : -3 ≤ x) (hi : x ≤ 3) : |bar x| ≤ 3 := by
    rcases lt_trichotomy x 0 with h | rfl | h
    · have g := lip x 0 h
      rw [z, zero_sub, abs_neg] at g
      karith [g, lo]
    · rw [z, abs_zero]; karith
    · have g := lip 0 x h
      rw [z, sub_zero] at g
      karith [g, hi]
  rcases le_total 3 s with h | h
  · rw [bar_above h]; exact aux _ (by karith) le_rfl
  rcases le_total s (-3) with g | g
  · rw [bar_below g]; exact aux _ le_rfl (by karith)
  exact aux _ g h

private theorem line_small (p : 0 < P) (s) : |line P s| ≤ 100 * P := by
  rw [line, abs_mul, abs_of_pos p, mul_comm _ P]
  refine mul_le_mul_of_nonneg_left (abs_le.mpr ?_) p.le
  obtain ⟨a, b⟩ := abs_le.mp (bar_bound (s/P))
  obtain ⟨c, d⟩ := abs_le.mp (bar_bound (8*s))
  obtain ⟨e, f⟩ := abs_le.mp (bar_bound (16*s))
  exact ⟨by karith [a, d, e], by karith [b, c, f]⟩

private theorem line_zero (p : 0 < P) (q : P ≤ 1/100)
    (h : 3/8 ≤ |s|) : line P s = 0 := by
  rcases le_abs.mp h with h|h
  · rw [line, bar_above ((le_div_iff₀ p).mpr (by karith [q, h])),
        bar_above (s := 8*s) (by karith [h]), bar_above (s := 16*s) (by karith [h])]
    karith

  · rw [line, bar_below ((div_le_iff₀ p).mpr (by karith [q, h])),
        bar_below (s := 8*s) (by karith [h]), bar_below (s := 16*s) (by karith [h])]
    karith

private theorem fold_eq (p : 0 < P) (q : P ≤ 1/100) {i : K}
    (hi : IntK i) (hs : |s-i| ≤ 3/5) : fold P s = line P (s-i) := by
  unfold fold
  have a := IntK.floor (s+1/2)
  have b := K.floor_le (s+1/2)
  have c := K.lt_floor_add_one (s+1/2)
  generalize K.floor (s+1/2) = j at *
  obtain ⟨l, u⟩ := abs_le.mp hs
  rcases lt_trichotomy i j with h|rfl|h
  · have h' := hi.add_one_le a h
    rw [line_zero p q (le_abs.mpr (.inr (by karith [u, h'])))]
    exact (line_zero p q (le_abs.mpr (.inl (by karith [b, h'])))).symm
  · rfl
  · have h' := a.add_one_le hi h
    rw [line_zero p q (le_abs.mpr (.inl (by karith [l, h'])))]
    exact (line_zero p q (le_abs.mpr (.inr (by karith [c, h'])))).symm

public theorem small (p : 0 < P) (s : K) : |fold P s| ≤ 100 * P :=
  line_small p _

public theorem periodic (p : 0 < P) (q : P ≤ 1/100) : PeriodicZ (fold P) := by
  intro s i hi
  rw [fold_eq p q ((IntK.floor (s+1/2)).add (cartInt_k.mp hi))]
  · rw [add_sub_add_right_eq_sub, fold]
  · exact abs_le.mpr ⟨by karith [K.floor_le (s+1/2)], by karith [K.lt_floor_add_one (s+1/2)]⟩

public theorem portal (p : 0 < P) (q : P ≤ 1/100)
    (h : |s| ≤ 2 * P) : fold P s = s := by
  obtain ⟨a, b⟩ := abs_le.mp h
  rw [fold_eq p q IntK.zero (abs_le.mpr ⟨by karith [a, q], by karith [b, q]⟩),
    sub_zero, line, bar_eq, bar_eq, bar_eq]
  · karith [div_mul_cancel₀ s p.ne']
  · exact abs_le.mpr ⟨by karith [a, q], by karith [b, q]⟩
  · exact abs_le.mpr ⟨by karith [a, q], by karith [b, q]⟩
  · rwa [abs_div, abs_of_pos p, div_le_iff₀ p]

omit [IntegrationTheory] in
private theorem read_floor {x : Hy ℝ} (h : Reads s x) :
    ∃ b, IntK b ∧ b ≤ s ∧ s ≤ b+1 ∧ Reads b ↑⌊x⌋ := by
  -- As in IntK.exists_floor.
  have hm : Moderate ↑⌊x⌋ := by
    have : Moderate (x - ↑⌊x⌋) :=
      (Moderate.const 1).of_bound (.of_le
        (.of_forall (sub_nonneg.mpr (Int.floor_le _)))
        (.of_forall (sub_le_iff_le_add'.mpr (Int.lt_floor_add_one _).le)))
    simpa only [sub_sub_cancel] using h.moderate.sub this
  obtain ⟨b, hb⟩ := hm.exists_value
  exact ⟨b, ⟨_, hb⟩, hb.le h (.of_forall (Int.floor_le _)),
    h.le (hb.add .one) (.of_forall (Int.lt_floor_add_one _).le), hb⟩

public theorem reads [RenderIntegrationTheory] (p : 0 < P) (q : P ≤ 1/100)
    {u v : Hy ℝ} (hp : Reads P u) (hs : Reads s v) :
    Reads (fold P s) (render u v) := by
  obtain ⟨i, hi, a, b, h⟩ :=
    read_floor (hs.add (show Reads (1/2 : K) (1/2) from Reads.one.div (Reads.ofNat 2) (by norm_num)))
  rw [fold_eq p q hi (abs_le.mpr ⟨by karith [a], by karith [b]⟩)]
  have hr := hs.sub h
  exact hp.mul (((read_bar (hr.div hp p.ne')).sub
    ((Reads.ofNat 2).mul (read_bar ((Reads.ofNat 8).mul hr)))).add
      (read_bar ((Reads.ofNat 16).mul hr)))

private theorem arc_bar [ElemTheory] {f : K → K} (h : Arc f)
    (hm : ∀ t ∈ delta, Price 0 (f t - f 0)) :
    Arc (fun t => bar (f t)) := by
  refine arc_boxZ (f := fun _ => bump) (.const 0) h (fun _ _ => lift_bump) ?_
  intro x hx
  rw [unitZ_set_k] at hx
  have hp := Price.one.of_le hx.1 hx.2
  change Arc (fun t => bump (0 + (f t - 0)*x))
  simp only [sub_zero, zero_add, bump]
  refine (((Arc.const 3).sub (h.mul (.const x))).smoothTransition ?_).mul
    (((Arc.const 3).add (h.mul (.const x))).smoothTransition ?_)
  · intro t ht
    rw [sub_sub_sub_cancel_left, ← sub_mul]
    simpa only [add_zero] using (hm t ht).sub_symm.mul hp
  · intro t ht
    rw [add_sub_add_left_eq_sub, ← sub_mul]
    simpa only [add_zero] using (hm t ht).mul hp

private theorem fold_local (p : 0 < P) (q : P ≤ 1/100) {t}
    (ht : High 0 (t-s)) :
    fold P t = line P (t - K.floor (s+1/2)) := by
  have h := ht.abs_lt (show Low 0 (1/10 : K) by zprice [])
  rw [abs_of_pos (show (0 : K) < 1/10 by karith)] at h
  obtain ⟨a, b⟩ := abs_lt.mp h
  exact fold_eq p q (.floor _) (abs_le.mpr
    ⟨by karith [a, K.floor_le (s+1/2)], by karith [b, K.lt_floor_add_one (s+1/2)]⟩)

private theorem line_arc [ElemTheory] {e : ℝ} (he : 0 ≤ e) (hl : Low e P)
    {f : K → K} (h : Arc f) (hm : ∀ t ∈ delta, Price e (f t - f 0)) :
    Arc (fun t => line P (f t)) := by
  have hq : Arc (fun t => f t / P) := by
    simp only [div_eq_mul_inv]
    exact h.mul (.const _)
  refine (Arc.const P).mul (((arc_bar hq ?_).sub ((Arc.const 2).mul
    (arc_bar ((Arc.const 8).mul h) ?_))).add (arc_bar ((Arc.const 16).mul h) ?_))
  · intro t ht
    rw [← sub_div]
    simpa only [sub_self] using (hm t ht).div hl
  all_goals
    intro t ht
    rw [← mul_sub]
    zprice [hm t ht, he]

public theorem hol [ElemTheory] (p : 0 < P) (q : P ≤ 1/100)
    {e : ℝ} (he : 0 ≤ e) (hl : Low e P) (s : K) :
    Hol (fold P) (disc e s) := by
  intro f h hm
  refine (line_arc he hl (h.sub (.const (K.floor (s+1/2)))) ?_).congr fun t ht =>
    (fold_local p q ((mem_disc.mp (hm ht)).mono he)).symm
  intro t ht
  rw [sub_sub_sub_cancel_right]
  exact ((mem_disc.mp (hm ht)).sub_trans (mem_disc.mp (hm zero_mem_delta)).sub_symm).price

private theorem dif_line (p : 0 < P) (s : K) :
    HasDifZ (line P) s 1
      (bump (s/P) + (16*P)*(bump (16*s)-bump (8*s))) := by
  have h₀ : HasDifZ (fun t => bar (t/P)) s 1 (P⁻¹*bump (s/P)) := by
    refine ((dif_bar (s/P)).dir_smul P⁻¹).congr_line (Filter.Eventually.of_forall fun t => ?_)
    congr 1
    simp only [smul_eq_mul, div_eq_mul_inv]
    karith
  have h (c : K) : HasDifZ (fun t => bar (c*t)) s 1 (c*bump (c*s)) := by
    refine ((dif_bar (c*s)).dir_smul c).congr_line (Filter.Eventually.of_forall fun t => ?_)
    congr 1
    simp only [smul_eq_mul]
    karith
  have d := (HasDifZ.const P).mul ((h₀.sub ((HasDifZ.const 2).mul (h 8))).add (h 16))
  simp only [zero_mul, zero_add] at d
  rw [show bump (s/P) + (16*P)*(bump (16*s)-bump (8*s)) =
    P * (P⁻¹*bump (s/P) - 2*(8*bump (8*s)) + 16*bump (16*s)) by
      karith [mul_inv_cancel₀ p.ne' * (bump (s/P))]]
  exact d

public theorem rate (p : 0 < P) (q : P ≤ 1/100) (s : K) :
    difZ (fold P) s 1 ∈ Icc (-16*P) 1 := by
  let i := K.floor (s+1/2)
  have e : ∀ᶠ t : K in nhdsZ 0, line P (s-i+t • (1 : K)) = fold P (s+t • (1 : K)) := by
    filter_upwards [disc_mem_nhdsZ 0] with t ht
    have h : High 0 ((s+t)-s) := by
      simpa only [add_sub_cancel_left, sub_zero] using mem_disc.mp ht
    rw [smul_eq_mul, mul_one, fold_local p q h, sub_add_eq_add_sub]
  rw [((dif_line p _).congr_line e).difZ]
  generalize s-i = x
  rcases le_total 3 |x/P| with h | h
  · rw [bump_zero h, zero_add]
    obtain ⟨a, b⟩ := bump_mem (16*x)
    obtain ⟨c, d⟩ := bump_mem (8*x)
    exact ⟨by karith [p*a, p*d], by karith [p*b, p*c, q]⟩
  · rw [abs_div, abs_of_pos p, div_le_iff₀ p] at h
    obtain ⟨a, b⟩ := abs_le.mp h
    have h₁ : |16*x| ≤ 2 := abs_le.mpr ⟨by karith [a, q], by karith [b, q]⟩
    have h₂ : |8*x| ≤ 2 := abs_le.mpr ⟨by karith [a, q], by karith [b, q]⟩
    rw [bump_one h₁, bump_one h₂, sub_self, mul_zero, add_zero]
    obtain ⟨m, n⟩ := bump_mem (x/P)
    exact ⟨by karith [p, m], n⟩

end FoldBack
end

namespace Offset
open ZoomCalc Ultra Set

variable [Zoom]

@[expose] public section

/-- Sufficient condition for a good drift. Where full geometry is in use,
`k+1` will be a determinant ratio. We respond to `k≈-1` by not letting the
slope exceed one in continuation; we respond to large `k` by negative slopes
only of size `16 P`. -/
structure Good (e : ℝ) (d : K → K) : Prop where
  nonneg : 0 ≤ e
  lifts : Lifts d
  hol (z) : Hol d (disc e z)
  main : ∃ (P k : K) (p : ℝ), 0 < P ∧ P ≤ 1/10^6 ∧ Low e P ∧
    -1 + 10^6*P ≤ k ∧ 10^6*P*k ≤ 1 ∧
    2*e < p ∧ ∀ z, Price p (d z - k * FoldBack.fold P z)

def send (d : K → K) (z : K) : K := z + d z

@[no_expose] def undo (d : K → K) (z : K) : K :=
  Function.invFun (send d) z - z

def recv (d : K → K) (z : K) : K := z + undo d z

end

namespace Good

variable [IntegrationTheory] {d : K → K} {e : ℝ}

public theorem small (h : Good e d) (z : K) : |d z| ≤ 1/10 := by
  obtain ⟨P, k, p, hP, u, _, m, M, he, H⟩ := h.main
  have t := ((H z).high (show 0 < p by karith [he, h.nonneg])).abs_lt
    (show Low 0 (1/100 : K) by zprice [])
  rw [abs_of_pos (show (0 : K) < 1/100 by karith)] at t
  obtain ⟨a, b⟩ := abs_lt.mp t
  obtain ⟨c, f⟩ := abs_le.mp (FoldBack.small hP z)
  rcases le_total 0 k with n | n
  · exact abs_le.mpr ⟨by karith [a, n*c, M], by karith [b, n*f, M]⟩
  have l : -1 ≤ k := by karith [m, hP]
  exact abs_le.mpr ⟨by karith [a, n*f, hP*l, u], by karith [b, n*c, hP*l, u]⟩

private theorem price (h : Good e d) (z : K) : Price 0 (d z) :=
  Price.one.of_abs_le (by rw [abs_one]; karith [h.small z])

variable [ArcTheory]

private theorem upper (h : Good e d) (z : K) : Price (-e) (1 + difZ d z 1) := by
  refine (Price.one.mono (by karith [h.nonneg])).add ?_
  simpa only [add_zero, zero_sub] using
    (h.hol z).price_difZ_disc (fun y _ => h.price y) mem_disc_self Price.one

variable [ElemTheory]

private theorem lower (h : Good e d) (z : K) :
    0 < 1 + difZ d z 1 ∧ Low e (1 + difZ d z 1) := by
  obtain ⟨P, k, p, hP, u, L, m, M, he, H⟩ := h.main
  have u' : P ≤ 1/100 := by karith [u]
  have g := FoldBack.hol hP u' h.nonneg L z
  have v := ((h.hol z).sub ((Hol.const k).mul g)).price_difZ_disc
    (fun y _ => H y) mem_disc_self Price.one
  have d₁ := (show HolAt d z from ⟨_, h.hol z⟩).hasDifZ 1
  have d₂ := (show HolAt _ _ from ⟨_, g⟩).hasDifZ 1
  rw [(d₁.sub ((HasDifZ.const k).mul d₂)).difZ, zero_mul, zero_add] at v
  obtain ⟨a, b⟩ := FoldBack.rate hP u' z
  have t := (v.high (show e < _ by karith [he])).abs_lt L
  rw [abs_of_pos hP] at t
  have lo : P ≤ 1 + difZ d z 1 := by
    rcases le_total 0 k with hk | hk
    · karith [(abs_lt.mp t).1, hk*a, M, u]
    · karith [(abs_lt.mp t).1, hk*b, m, hP]
  exact ⟨hP.trans_le lo, L.of_abs_le (by rw [abs_of_pos hP]; exact lo.trans (le_abs_self _))⟩

omit [ArcTheory] [IntegrationTheory] [ElemTheory] in
private theorem lift (h : Good e d) {U} : LiftsOn (send d) U :=
  .add .id (h.lifts.mono (subset_univ _))

omit [ElemTheory] in
private theorem sec (h : Good e d) (v w : K) :
    ∃ z ∈ uIcc v w, send d w - send d v = (1 + difZ d z 1) * (w-v) := by
  have hd (z : K) : HasDifZ (send d) z 1 (1 + difZ d z 1) :=
    .add .id ((show HolAt d z from ⟨_, h.hol z⟩).hasDifZ 1)
  rcases lt_trichotomy v w with g | rfl | g
  · obtain ⟨z, hz, H⟩ := mean_valueZ g h.lift (fun z _ => hd z)
    rw [uIcc_of_le g.le]
    exact ⟨_, Ioo_subset_Icc_self hz, H⟩
  · exact ⟨v, left_mem_uIcc, by karith⟩
  · obtain ⟨z, hz, H⟩ := mean_valueZ g h.lift (fun z _ => hd z)
    rw [uIcc_of_ge g.le]
    exact ⟨_, Ioo_subset_Icc_self hz, by karith [H]⟩

public theorem mono (h : Good e d) : StrictMono (send d) := by
  intro v w g
  obtain ⟨z, -, H⟩ := h.sec v w
  karith [H, (h.lower z).1*g]

omit [ArcTheory] [ElemTheory] in
public theorem send_recv (h : Good e d) (z : K) : send d (recv d z) = z := by
  rw [recv, undo, add_sub_cancel]
  refine Function.rightInverse_invFun ?_ z
  intro w
  have m : w ∈ Icc (send d (w-1)) (send d (w+1)) :=
    ⟨by unfold send; karith [(abs_le.mp (h.small (w-1))).2],
      by unfold send; karith [(abs_le.mp (h.small (w+1))).1]⟩
  obtain ⟨x, -, eq⟩ := intermediate_valueZ h.lift (Icc_subset_uIcc m)
  exact ⟨_, eq⟩

public theorem recv_send (h : Good e d) (z : K) : recv d (send d z) = z :=
  h.mono.injective (h.send_recv _)

omit [ElemTheory] in
public theorem send_sec (h : Good e d) (v w : K) :
    Price (-e) ((send d v - send d w) / (v-w)) := by
  rcases eq_or_ne v w with rfl|n
  · rw [sub_self, zero_div]
    exact .zero
  obtain ⟨z, -, H⟩ := h.sec w v
  rw [H, mul_div_cancel_right₀ _ (sub_ne_zero.mpr n)]
  exact h.upper z

public theorem recv_sec (h : Good e d) (v w : K) :
    Price (-e) ((recv d v - recv d w) / (v-w)) := by
  rcases eq_or_ne v w with rfl|n
  · rw [sub_self, zero_div]
    exact .zero
  obtain ⟨z, -, H⟩ := h.sec (recv d w) (recv d v)
  rw [h.send_recv, h.send_recv] at H
  have E := (div_eq_iff (sub_ne_zero.mpr n)).mpr
    (show recv d v - recv d w = (1 + difZ d z 1)⁻¹ * (v-w) by
      rw [H, inv_mul_cancel_left₀ (h.lower z).1.ne'])
  rw [E]
  exact (h.lower z).2.inv

public theorem period (h : Good e d) {k : K} (hk : ∀ z, d (z+k) = d z) (z : K) :
    undo d (z+k) = undo d z := by
  have H : recv d (z+k) = recv d z + k := by
    apply h.mono.injective
    rw [h.send_recv, send, hk]
    karith [show recv d z + d (recv d z) = z from h.send_recv z]
  unfold recv at H
  karith [H]

end Good

/-! ## Rendering the inverse

For inversion of even a map with no real monotonicity, use a supremum.
Through the renderer, the supremum is pinned down by the strict
inequalities on either side of the zoom root.
-/

private def pre (D : ℝ → ℝ) (x : ℝ) : Set ℝ :=
  {y | y ∈ Icc (-1) 1 ∧ y + D (x+y) ≤ 0}

public def render (D : ℝ → ℝ) (x : ℝ) : ℝ :=
  sSup (pre D x)

omit [Zoom] in
private theorem sup_le {D x} (h : (pre D x).Nonempty) :
    render D x ≤ 1 :=
  csSup_le h fun _ hy => hy.1.2

omit [Zoom] in
private theorem le_sup {D x y} (h : y ∈ pre D x) :
    y ≤ render D x :=
  le_csSup ⟨1, fun _ hy => hy.1.2⟩ h

private theorem moderate_unit {x : Hy ℝ} (h : Ev (x ∈ Icc (-1) 1)) : Moderate x :=
  (Moderate.const 1).of_bound (.of_abs_le (h.mono fun hx =>
    (abs_le.mpr hx).trans (le_abs_self _)))

variable [IntegrationTheory] [ArcTheory] [ElemTheory] {d : K → K} {e : ℝ}

public theorem Good.reads (h : Good e d) {D : Hy (ℝ → ℝ)} (hD : Models d D) {z}
    {x : Hy ℝ} (hx : Reads z x) : Reads (undo d z) (render D x) := by
  have rr {v} {y : Hy ℝ} (hy : Reads v y) :
      Reads (v+d (z+v)) (y + D (x+y)) :=
    hy.add (models_iff.mp hD (hx.add hy))
  have eq : undo d z + d (z + undo d z) = 0 := by
    have := h.send_recv z
    unfold recv send at this
    karith [this]
  have m : StrictMono (fun v => v + d (z+v)) := by
    intro a b hab
    have := h.mono (show z+a < z+b by karith [hab])
    unfold send at this
    karith [this]
  obtain ⟨l, u⟩ := abs_le.mp (h.small (z + undo d z))
  have seed : Ev (-1 ∈ pre D x) := by
    have h' := m (show -1 < undo d z by karith [eq, u])
    simp only [eq] at h'
    exact ((rr (Reads.one.neg)).ev_lt .zero h').mono fun ht =>
      ⟨⟨le_rfl, by karith⟩, ht.le⟩
  have bd : Ev (render D x ∈ Icc (-1) 1) :=
    seed.mono fun h' => ⟨le_sup h', sup_le ⟨_, h'⟩⟩
  obtain ⟨v, hv⟩ := (moderate_unit bd).exists_value
  suffices undo d z = v by rwa [this]
  apply le_antisymm
  · by_contra! g
    obtain ⟨w, i, j⟩ := exists_between g
    obtain ⟨y, hy⟩ := exists_reads w
    have l' : -1 ≤ v := Reads.one.neg.le hv (bd.mono fun hh => hh.1)
    have m' := m j
    simp only [eq] at m'
    apply i.not_ge
    refine hy.le hv ?_
    filter_upwards [Reads.one.neg.ev_lt hy (l'.trans_lt i), hy.ev_lt .one (by karith [j, l, eq]),
      (rr hy).ev_lt .zero m'] with _ a b c
    exact le_sup ⟨⟨a.le, b.le⟩, c.le⟩
  · by_contra! g
    obtain ⟨w, i, j⟩ := exists_between g
    obtain ⟨y, hy⟩ := exists_reads w
    apply j.not_ge
    refine hv.le hy ?_
    have hall : Ev (∀ t, t ∈ pre D x → t ≤ y) := by
      refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
      obtain ⟨a, ha⟩ := (moderate_unit (ht.mono fun hh => hh.1)).exists_value
      have b := (rr ha).le Reads.zero (ht.mono fun hh => hh.2)
      rw [← eq] at b
      exact (ha.ev_lt hy ((m.le_iff_le.mp b).trans_lt i)).mono fun hh => hh.le
    exact (seed.and hall).mono fun hh => csSup_le ⟨_, hh.1⟩ hh.2

/-! ## Inverse regularity

Globally the forward and backward secants can have some distortion.
We pick a disc, and (by comparing the drift rate through that disc)
an exact valuation for the secants there. The implicit arc lemma will
then apply.
-/

private theorem Good.cost {g : K → K} {v : K} {q : ℝ}
    (h : Good e d) (i : Good e g) (h₀ : ExactPrice q (1+difZ d v 1))
    (hm : ∀ w, High (20*e) (g w - d w)) {w} (hw : w ∈ disc (10*e) v) :
    ExactPrice q (1 + difZ g w 1) := by
  have ql := (h.upper v).le h₀.low
  have qu := h₀.price.le (h.lower v).2
  rcases h.nonneg.eq_or_lt with he | he
  · exact ⟨(i.upper w).mono (by karith [he, qu]), (i.lower w).2.mono (by karith [he, ql])⟩

  have a : High q (difZ g v 1 - difZ d v 1) := by
    have p := ((i.hol v).sub (h.hol v)).price_difZ_disc (fun x _ => (hm x).price)
      mem_disc_self Price.one
    have d₁ := (show HolAt g v from ⟨_, i.hol v⟩).hasDifZ 1
    have d₂ := (show HolAt d v from ⟨_, h.hol v⟩).hasDifZ 1
    rw [(d₁.sub d₂).difZ] at p
    exact p.high (by karith [he, qu])
  have fair : FairZ e v g :=
    ⟨i.nonneg, i.hol v, fun y _ => (i.price y).mono (by karith [he])⟩
  have b : High q (difZ g w 1 - difZ g v 1) :=

    ((fair.dif Price.one).high_sub (disc_anti (by karith [he]) hw)
      (mem_disc.mp hw)).mono (by karith [he, qu])
  simpa only [add_assoc, add_sub_cancel] using h₀.add (b.sub_trans a)

private theorem Good.semantics {g : K → K} {z z' v : K} {q : ℝ}
    (h : Good e d) (i : Good e g) (h₀ : ExactPrice q (1+difZ d v 1))
    (hm : ∀ w, High (20*e) (g w - d w))
    (hz : send d v = z) (hmz : High (20*e) (z' - z))
    {w} (hw : w ∈ disc (10*e) v) :
    Price (10*e+q) (send g w - z') ∧
    ∀ s > 0, Price (10*e+q+s) (send g w - z') → Price (10*e+s) (recv g z' - w) := by
  let y := recv g z'
  have hy : send g y = z' := i.send_recv _
  have hy' : y ∈ disc (10*e) v := by
    have p : High (20*e) (z' - send g v) :=
      hmz.sub_trans (by rw [← hz, send, send, add_sub_add_left_eq_sub]; exact (hm v).sub_symm)
    obtain ⟨t, -, eq⟩ := i.sec v y
    rw [hy] at eq
    have l := (i.lower t).2
    have a := p.div l
    rw [eq, mul_div_cancel_left₀ _ l.ne_zero] at a
    exact a.mono (by karith [h.nonneg])
  obtain ⟨t, ht, eq⟩ := i.sec y w
  have a := (mem_disc.mp hw).sub_trans (mem_disc.mp hy').sub_symm
  have c := h.cost i h₀ hm (disc_subset hy' (a.of_abs_le (abs_sub_left_of_mem_uIcc ht)))
  rw [hy] at eq
  rw [eq]
  refine ⟨(c.price.mul a.price).mono (by karith), fun s _ p => ?_⟩
  have b := p.div c.low
  rw [mul_div_cancel_left₀ _ c.low.ne_zero] at b
  exact b.sub_symm.mono (by karith)

public theorem arc_undo {D : K → K → K} (h : ∀ t ∈ delta, Good e (D t))
    (har : ∀ (v : K) (y : K → K), Arc y → MapsTo y delta (disc e v) →
      Arc (fun t => D t (y t)))
    (hm : ∀ t ∈ delta, ∀ w, High (20*e) (D t w - D 0 w))
    {z : K → K} (hz : Arc z) (hmz : ∀ t ∈ delta, High (20*e) (z t - z 0)) :
    Arc (fun t => undo (D t) (z t)) := by
  have i := h 0 zero_mem_delta
  let v := recv (D 0) (z 0)
  obtain ⟨q, hq⟩ := between (i.upper v) (i.lower v).2
  suffices Arc (fun t => recv (D t) (z t)) by
    simpa only [recv, add_sub_cancel_left] using this.sub hz
  refine arc_implicit (10*e) (10*e+q) (fun t w => send (D t) w - z t) (.const v)
    mem_disc_self (fun t ht => sub_eq_zero.mpr ((h t ht).send_recv _)) ?_
    (fun t ht w hw => (i.semantics (h t ht) hq (hm t ht) (i.send_recv _) (hmz t ht) hw).1)
    (fun t ht w hw => (i.semantics (h t ht) hq (hm t ht) (i.send_recv _) (hmz t ht) hw).2)
  intro y hy hmy
  exact (hy.add (har v y hy fun t ht => disc_anti (by karith [i.nonneg]) (hmy t ht))).sub hz

variable {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]

/-- Analyticity of the inverse drift, jointly with other parameters.
Budget for room `20e` in both kinds of variables. -/
public theorem hol_undo {D : X → K → K} {p b r : ℝ}
    (h : ∀ x, Good e (D x))
    (hh : ∀ v x, Hol (fun y : K × X => D y.2 y.1) (disc e v ×ˢ disc p x))
    (hb : p + 20*e ≤ b) (hr : 20*e ≤ r) (v x) :
    Hol (fun y : K × X => undo (D y.2) y.1) (disc r v ×ˢ disc b x) := by
  intro y hy hm
  have pb : p ≤ b := by karith [hb, (h x).nonneg]
  have md : MapsTo (fun t => (y t).2) delta (disc p x) :=
    fun _ ht => disc_anti pb (hm ht).2
  refine arc_undo (D := fun t => D (y t).2) (fun _ _ => h _)
    (fun w _ hz hzm => hh w x (hz.pair hy.snd) fun _ ht => ⟨hzm ht, md ht⟩)
    ?_ hy.fst ?_
  · intro t ht w
    have a : Hol (fun z => D z w) (disc p x) := fun _ hg hgm =>
      hh w x ((Arc.const w).pair hg) fun _ hd => ⟨mem_disc_self, hgm hd⟩
    exact (a.high_sub_disc (fun z _ => (h z).price w) (md ht) (md zero_mem_delta)
      ((mem_disc.mp (hm ht).2).sub_trans
        (mem_disc.mp (hm zero_mem_delta).2).sub_symm)).mono (by karith [hb])
  · intro t ht
    exact ((mem_disc.mp (hm ht).1).sub_trans (mem_disc.mp (hm zero_mem_delta).1).sub_symm).mono hr

end Offset

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens
