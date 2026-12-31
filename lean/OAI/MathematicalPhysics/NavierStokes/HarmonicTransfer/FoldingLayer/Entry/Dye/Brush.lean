module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Entry.Dye.Filament
import OAI.Analysis.AsymptoticField.Step

/-!
# Painting between sheets

Define the baseline line field in slope form on the folding
plane. Off the sheets we interpolate in normalized vertical position,
but remain vertically constant near either sheet, quantifiably.

There could be very many strips on which formulas are given. For
nearly-internal gluing one has to check the family too. Instead of
controlling the choice of bracket directly we exploit the symmetries:
it suffices to saturate three opens under deck shifts.
-/

open OAI.Analysis.AsymptoticField.ConormalBounds
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open Set Filter
open scoped Topology

namespace HarmonicTransfer.FoldingLayer.Entry
open Analysis.AsymptoticField Meridian

namespace Dye

variable [Scale]

/-- Symmetric transition constant near either edge. -/
def fade (x : 𝓡) := cstep (3 * x - 1)

theorem fade_regular : Regular fade := by unfold fade; fun_prop

theorem fade_swap (x) : fade (1 - x) = 1 - fade x := by
  rw [fade, fade, ← cstep_one_sub]
  congr 1
  ring

theorem fade_zero {x} (h : ‖x‖ < 1) : fade x = 0 :=
  cstep_zero_of_nonpos (sub_nonpos.mpr (col_lt zero_le_one (by trop [h])).le)

/-! ## Defining the slope -/

variable [Canal]

abbrev slope (d : Shift) := deriv (sheet d)

/-- Vertical fraction between two lifts. -/
def ratio (d e : Shift) (p : Plane) := rise d p / slit d e p.1

def mix (d e : Shift) (p : Plane) :=
  slope d p.1 + fade (ratio d e p) * (slope e p.1 - slope d p.1)

def strip (d e : Shift) : Set Plane :=
  {p | sheet d p.1 < p.2 ∧ p.2 < sheet e p.1}

theorem mem_strip {d e p} :
    p ∈ strip d e ↔ 0 < rise d p ∧ rise e p < 0 := by
  rw [rise, rise, sub_pos, sub_neg]; rfl

def Right (p : Plane) (a : 𝓡) :=
  (∀ d, sheet d p.1 = p.2 → a = slope d p.1) ∧
  (∀ d e, Adj d e → p ∈ strip d e → a = mix d e p)

open Classical in
/-- Baseline. -/
def ink (p : Plane) := Classical.epsilon (Right p)

variable {d e : Shift}

theorem slit_pos (a : Adj d e) (u) : 0 < slit d e u := sub_pos.mpr (a.lt u)

theorem mix_swap (a : Adj d e) (p) : mix e d p = mix d e p := by
  have h : ratio e d p = 1 - ratio d e p := by
    have n := (slit_pos a p.1).ne'
    rw [ratio, ratio, show slit e d p.1 = -slit d e p.1 from (neg_sub ..).symm, div_neg]
    field_simp
    simp only [rise, slit]
    ring
  rw [mix, mix, h, fade_swap]
  ring

theorem same_mix {d' e'} (hd : sheet d = sheet d') (he : sheet e = sheet e') (p) :
    mix d e p = mix d' e' p := by
  simp only [mix, slope, ratio, rise, slit, hd, he]

theorem below {p} (a : Adj d e) (b : p ∈ strip d e) (c) (h : sheet c p.1 ≤ p.2) :
    sheet c p.1 ≤ sheet d p.1 :=
  a.prev _ (h.trans_lt b.2)

theorem higher {p} (a : Adj d e) (b : p ∈ strip d e) (c) (h : p.2 ≤ sheet c p.1) :
    sheet e p.1 ≤ sheet c p.1 :=
  a.next _ (b.1.trans_le h)

variable [Setting] [MovingLoop] [MovingLoop.Wind] [Dug]

theorem disposition (p : Plane) :
    (∃ d, sheet d p.1 = p.2) ∨ ∃ d e, Adj d e ∧ p ∈ strip d e :=
  or_iff_not_imp_left.mpr (fun h => adjacent (not_exists.mp h))

theorem right (p) : Right p (ink p) := by
  apply Classical.epsilon_spec
  have no (c) (hc : sheet c p.1 = p.2) (d e) (a : Adj d e) (b : p ∈ strip d e) : False :=
    (b.1.trans_eq hc.symm).not_ge (below a b c hc.le)
  rcases disposition p with ⟨c, h⟩ | ⟨d, e, a, b⟩
  · refine ⟨slope c p.1, fun d hd => ?_, fun d e a b => (no c h d e a b).elim⟩
    rw [slope, touch (h.trans hd.symm)]
  · refine ⟨mix d e p, fun c h => (no c h d e a b).elim, fun g f a' b' => ?_⟩
    exact same_mix (touch ((below a' b' _ b.1.le).antisymm (below a b _ b'.1.le)))
      (touch ((higher a b _ b'.2.le).antisymm (higher a' b' _ b.2.le))) p

theorem ink_sheet {p} (h : sheet d p.1 = p.2) : ink p = slope d p.1 :=
  (right p).1 d h

theorem ink_strip {p} (a : Adj d e) (b : p ∈ strip d e) : ink p = mix d e p :=
  (right p).2 d e a b

omit [Setting] [MovingLoop] [MovingLoop.Wind] [Dug] in
theorem edge_mix {c p} (h : Edge c p)
    (same : sheet c = sheet d) (other : sheet d ≠ sheet e) :
    mix d e p = slope c p.1 := by
  have he : sheet c ≠ sheet e := same.symm ▸ other
  have r : ‖ratio c e p‖ < 1 := by
    rw [ratio]
    trop [h e he]
  rw [same_mix same.symm (Eq.refl (sheet e)), mix, fade_zero r, zero_mul, add_zero]

theorem ink_edge {c p} (h : Edge c p) : ink p = slope c p.1 := by
  rcases disposition p with ⟨d, s⟩ | ⟨d, e, a, b⟩
  · have same : sheet c = sheet d := by
      by_contra n
      have v := h d n
      rw [slit, s, rise] at v
      exact lt_irrefl _ v
    exact ink_sheet (same.symm ▸ s)
  rw [ink_strip a b]
  -- A uniquely close sheet must be one of the bracketing pair.
  rcases le_total (sheet c p.1) p.2 with l | l
  · refine edge_mix h ?_ a.ne
    by_contra n
    exact (h d n).not_ge (norm_mono (sub_nonneg.mpr (below a b _ l))
      (sub_le_sub_right b.1.le _))
  · rw [← mix_swap a]
    refine edge_mix h ?_ a.ne.symm
    by_contra n
    apply (h e n).not_ge
    rw [slit, norm_sub_rev, rise, norm_sub_rev p.2]
    exact norm_mono (sub_nonneg.mpr (higher a b _ l)) (sub_le_sub_left b.2.le _)

theorem between_plus {p} (b : p ∈ strip d e) {s : Shift} (h : s.s = 1) :
    s.act p ∈ strip (s * d) (s * e) := by
  simpa only [mem_strip, rise_act, h, one_mul] using b

theorem between_minus {p} (b : p ∈ strip d e) {s : Shift} (h : s.s = -1) :
    s.act p ∈ strip (s * e) (s * d) := by
  rw [mem_strip]
  simpa [rise_act, h] using (mem_strip.mp b).symm

theorem slope_act (s d : Shift) (u) :
    slope (s * d) (s.fst u) = slope d u := by
  have a (d u) : HasDerivAt (sheet d) (slope d u) u :=
    (sheet_regular d).atPoint.diff.hasDerivAt
  have l := (a (s * d) _).comp u (s.deriv_fst u)
  rw [show sheet (s * d) ∘ s.fst = _ from funext (acts s d)] at l
  exact mul_right_cancel₀ s.ne ((l.unique (((a d u).const_mul _).add_const _)).trans (mul_comm ..))

theorem mix_act (s d e : Shift) (p) : mix (s * d) (s * e) (s.act p) = mix d e p := by
  have r : ratio (s * d) (s * e) (s.act p) = ratio d e p := by
    rw [ratio, ratio, rise_act, Shift.fst_act, slit, acts, acts,
      add_sub_add_right_eq_sub, ← mul_sub, mul_div_mul_left _ _ s.ne]
    rfl
  rw [mix, r, Shift.fst_act, slope_act, slope_act]
  rfl

theorem ink_fixed : Fixed ink := by
  intro s p
  rcases disposition p with ⟨d, h⟩ | ⟨d, e, a, b⟩
  · have h' : sheet (s * d) (s.act p).1 = (s.act p).2 := by rw [Shift.fst_act, acts, h]; rfl
    rw [ink_sheet h, ink_sheet h', Shift.fst_act, slope_act]
  rw [ink_strip a b]
  rcases s.sign with h | h
  · rw [ink_strip (a.plus h) (between_plus b h), mix_act]
  · rw [ink_strip (a.minus h) (between_minus b h), mix_act, mix_swap a]

/-! ## Regularity via finite recentering -/

theorem slope_regular (d) : Regular (slope d) := regular_deriv (sheet_regular d)

theorem ratio_regular (a : Adj d e) : Regular (ratio d e) :=
  (rise_regular d).div ((slit_regular d e).after RegularOn.id.fst)
    (fun _ _ => (slit_pos a _).ne')

theorem mix_regular (a : Adj d e) : Regular (mix d e) :=
  ((slope_regular d).after RegularOn.id.fst).add ((fade_regular.after (ratio_regular a)).mul
    (((slope_regular e).after RegularOn.id.fst).sub ((slope_regular d).after RegularOn.id.fst)))

theorem strip_open (d e) : OpenRep (strip d e) := by
  rw [show strip d e = {p | 0 < rise d p ∧ rise e p < 0} from Set.ext fun _ => mem_strip]
  exact ((OpenRep.Ioi 0).preimage (rise_regular d).ni).inter
    ((OpenRep.Iio 0).preimage (rise_regular e).ni)

theorem strip_reg (a : Adj d e) : RegularOn ink (strip d e) :=
  (mix_regular a).onSet.congr (fun _ b => ink_strip a b)

theorem extend_up (d : Shift) {T} (ht : OpenRep T) (rt : RegularOn ink T) :
    ∃ U, OpenRep U ∧ RegularOn ink U ∧ T ⊆ U ∧ ∀ e, Adj d e → strip d e ⊆ U := by
  by_cases h : ∃ e, Adj d e
  · obtain ⟨e, a⟩ := h
    refine ⟨_, ht.union (strip_open d e), rt.union (strip_reg a) ht (strip_open ..),
      subset_union_left, ?_⟩
    intro c b p hp
    exact Or.inr ⟨hp.1, by rw [a.unique_up b]; exact hp.2⟩
  · exact ⟨_, ht, rt, Subset.rfl, fun e a => (h ⟨e, a⟩).elim⟩

def light (d) := (rise d) ⁻¹' Metric.ball 0 (scalePowerNorm (-1.2))

theorem light_open (d) : OpenRep (light d) := (OpenRep.ball ..).preimage (rise_regular d).ni

omit [Setting] [MovingLoop] [MovingLoop.Wind] [Dug] in
theorem light_zero {p} (h : rise d p = 0) : p ∈ light d :=
  mem_ball_zero_iff.mpr (by rw [h, norm_zero]; trop [])

variable [Params] [MovingLoop.Room]

theorem light_eq {p} (h : p ∈ light d) : ink p = slope d p.1 :=
  ink_edge (edge (mem_ball_zero_iff.mp h))

theorem ink_regular : Regular ink := by
  have r : RegularOn ink (light 1) :=
    ((slope_regular 1).after RegularOn.id.fst).onSet.congr (fun _ h => light_eq h)
  obtain ⟨T, ht, rt, lt, up⟩ := extend_up 1 (light_open 1) r
  obtain ⟨U, hu, ru, lu, reflected⟩ := extend_up .refl ht rt
  refine (ink_fixed.extend hu ru).mono ?_
  intro p _
  rcases disposition p with ⟨d, h⟩ | ⟨d, e, a, b⟩
  · refine ⟨d, _, lu (lt (light_zero ?_)), d.act_inv p⟩
    rw [← inv_mul_cancel d, rise_act, rise, h, sub_self, mul_zero]
  · -- Normalize the lower endpoint to one of two representatives, using
    -- only orientation-preserving shifts so the order doesn't change.
    suffices ∀ g : Shift, g.s = d.s → (∀ c, Adj g c → strip g c ⊆ U) → p ∈ saturate U by
      rcases d.sign with h | h
      · exact this 1 h.symm fun _ h => (up _ h).trans lu
      · exact this .refl h.symm reflected
    intro g hg hr
    have h : (g * d⁻¹).s = 1 := by rw [Shift.s_mul, Shift.s_inv, hg, Shift.mul_s]
    have a' := a.plus h
    have b' := between_plus b h
    rw [inv_mul_cancel_right] at a' b'
    exact ⟨_, _, hr _ a' b', (g * d⁻¹).inv_act p⟩

end Dye

variable [Scale]

namespace Dye

/-! ## Unit jets after stretching

Subtracting a reference slope is important for charging vertical
derivatives and for reading back estimates.
-/

theorem fade_jet (x) : JetBound (costs 1) fade x 1 :=
  (cjet_cstep _).comp ((unit_id.const_smul 3 (fun _ h => by simpa [costs])).sub_const _)

variable [Canal]

/-- Stretch vertical offsets by a **fixed** denominator, adapted to one
point. Thus only the base sheet slope enters the chart derivative. -/
def tab (d : Shift) (D : 𝓡) (x : Plane) : Plane := (x.1, sheet d x.1 + D * x.2)

def rest (d : Shift) (D : 𝓡) (x : Plane) := ink (tab d D x) - slope d x.1

structure Stretch (p : Plane) (d : Shift) (D : 𝓡) (x : Plane) : Prop where
  room : scalePowerNorm (-1.2) ≤ ‖D‖
  loc : tab d D x = p
  jet : JetBound (costs 1) (ink ∘ tab d D) x 1
  delta : JetBound (costs 1) (rest d D) x ‖D‖

variable [Setting] [MovingLoop] [MovingLoop.Wind] [Dug]

theorem tab_regular (d D) : Regular (tab d D) :=
  RegularOn.id.fst.prod (((sheet_regular d).after RegularOn.id.fst).add
    ((RegularOn.const D).mul RegularOn.id.snd))

theorem projected (d x) : JetBound (costs 1) (fun p : Plane => slope d p.1) x 1 :=
  (cost_deriv (sheet_jet d _)).comp (unit_pair x).fst

variable [Params] [MovingLoop.Room]
variable {p : Plane} {d e : Shift}

theorem stretch_light (h : sheet d p.1 = p.2) :
    Stretch p d 1 (p.1, 0) := by
  let x : Plane := (p.1, 0)
  have loc : tab d 1 x = p := by simp [tab, x, h]
  have t := (tab_regular d 1).atPoint.diff.continuousAt (x := x)
  have eq : (ink ∘ tab d 1) =ᶠ[𝓝 x] fun y => slope d y.1 := by
    have l : tab d 1 x ∈ light d := by rw [loc]; exact light_zero (by rw [rise, h, sub_self])
    filter_upwards [t.eventually ((light_open _).isOpen.eventually_mem l)] with y hy
    exact light_eq hy
  have j := (projected d x).congr eq
  exact ⟨by trop [], loc, j, (j.sub (projected d x)).mono (by simp)⟩

variable [Tour] [Rich]

theorem stretch_strip (a : Adj d e) (b : p ∈ strip d e) :
    Stretch p d (slit d e p.1) (p.1, ratio d e p) := by
  let D := slit d e p.1
  let x : Plane := (p.1, ratio d e p)
  have hd : 0 < D := slit_pos a _
  have hx : ‖x.2‖ ≤ 1 := by
    have l : rise d p ≤ D := sub_le_sub_right b.2.le _
    change ‖rise d p / D‖ ≤ _
    trop [norm_mono (mem_strip.mp b).1.le l]
  have loc : tab d D x = p := by
    refine Prod.ext rfl ?_
    change sheet d p.1 + D * ((p.2 - sheet d p.1) / D) = p.2
    rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
  have gap := slit_jet d e x.1
  have r : JetBound (costs 1) (fun y : Plane => D * y.2 / slit d e y.1) x 1 := by
    have num := (JetBound.const D).mul ((unit_pair x).snd.cjet hx)
    rw [mul_one] at num
    have z := num.div (gap.comp (unit_pair x).fst) hd.ne' le_rfl
    exact z.mono (div_self (norm_ne_zero_iff.mpr hd.ne')).le
  have j := (fade_jet _).comp r.map
  let f (y : Plane) := fade (D * y.2 / slit d e y.1) * (slope e y.1 - slope d y.1)
  have eq : rest d D =ᶠ[𝓝 x] f := by
    have t : Tendsto (tab d D) (𝓝 x) (𝓝 p) :=
      loc ▸ (tab_regular d D).atPoint.diff.continuousAt
    filter_upwards [t ((strip_open d e).isOpen.mem_nhds b)] with y hy
    unfold rest f
    rw [ink_strip a hy, mix, ratio, rise]
    simp only [tab, add_sub_cancel_left]
  -- The slope difference has both unit jets and jets costing the slit.
  have se : (fun u => slope e u - slope d u) = deriv (slit d e) :=
    funext fun u => (deriv_fun_sub (sheet_regular e).atPoint.diff
      (sheet_regular d).atPoint.diff).symm
  have s : JetBound (costs 1) (fun u => slope e u - slope d u) x.1 ‖D‖ :=
    se.symm ▸ cost_deriv gap.map
  have delta := ((j.mul (s.comp (unit_pair x).fst)).mono (one_mul _).le).congr eq
  refine ⟨slit_min a.ne _, loc, ?_, delta⟩
  have delta1 : JetBound (costs 1) (rest d D) x 1 :=
    ((j.mul ((projected e x).sub (projected d x))).mono (by simp)).congr eq
  have fold : ink ∘ tab d D = fun y => rest d D y + slope d y.1 := by
    funext; rw [rest, sub_add_cancel]; rfl
  change JetBound _ (ink ∘ tab d D) x _
  rw [fold]
  exact (delta1.add (projected d x)).mono (by simp)

theorem stretch (p) : ∃ d D x, Stretch p d D x := by
  rcases disposition p with ⟨d, h⟩ | ⟨d, e, a, b⟩
  · exact ⟨_, _, _, stretch_light h⟩
  · exact ⟨_, _, _, stretch_strip a b⟩

end Dye

/-!
## Conormal descent

Using the tool `CoSubmersion` (estimates push forward along a map),
complete the baseline slope estimates: work in the stretched charts,
send back to eigenplane.

These are pointwise sharp expenses through all derivative orders.

In stretched coordinates the target tangent vector is the horizontal
word plus a vertical one whose coefficient is bounded in unit jets
thanks to charging the slope difference. Thus send unit estimates.
-/

namespace Dye

variable [Setting] [Canal] [MovingLoop] [MovingLoop.Wind] [Dug]

theorem dtab (d D x v) :
    HasRegularDerivAlongAt x v (tab d D) (v.1, v.1 * slope d x.1 + D * v.2) := by
  have s := (sheet_regular d).atPoint.cdat (x := x.1) v.1
  rw [dirDerivWithin_as_smul_deriv, smul_eq_mul] at s
  have f : HasRegularDerivAlongAt x v Prod.fst v.1 := HasRegularDerivAlongAt.id.fst
  exact HasRegularDerivAlongAt.id.fst.prod ((HasRegularDerivAlongAt.comp (f := Prod.fst) s f).add
    (((HasRegularDerivAlongAt.const D).mul HasRegularDerivAlongAt.id.snd).of_eq (by simp)))

theorem tab_cv (v : Plane) (d D x) :
    cv (fun _ => v) (tab d D) x = (v.1, v.1 * slope d x.1 + D * v.2) := by
  rw [cv, ← dirDerivWithin_univ]
  exact (dtab ..).eqn

abbrev P := constFields (costs 1 : Set Plane)

variable {p x : Plane} {d : Shift} {D : 𝓡}

omit [Setting] [MovingLoop] [MovingLoop.Wind] [Dug] in
theorem nz (h : Stretch p d D x) : D ≠ 0 :=
  norm_ne_zero_iff.mp (by trop [h.room])

variable [Params] [FarApart] [Tour]

theorem sends (h : Stretch p d D x) :
    CoSubmersion P (glyphs ink) (tab d D) x := by
  refine ⟨(tab_regular d D).atPoint, ?_, ?_⟩
  · refine ⟨fun y => (y.1, (y.2 - sheet d y.1) / D), ?_, ?_, ?_⟩
    · exact RegularAt.id.fst.prod ((RegularAt.id.snd.sub
        ((sheet_regular d).atPoint.comp RegularAt.id.fst)).div (.const D) (nz h))
    · simp [tab, nz h]
    · exact Eventually.of_forall fun y => by simp [tab, mul_div_cancel₀ _ (nz h)]
  have axes {v : Plane} (hv : ‖v‖ ≤ 1) :
      Spanned P (tab d D) x (cv (fun _ => v) (tab d D)) :=
    spans ⟨v, hv, rfl⟩
  have vy := axes norm_dy.le
  rintro v (rfl | rfl)
  · have c : CoAt P (fun y => D⁻¹ * rest d D y) x 1 :=
      ((co_const D⁻¹).mul (CJet.coAt h.delta)).mono (by trop [])
    refine ((axes norm_dx.le).add (CoSpan.smul c vy)).congr ?_
    filter_upwards with y
    simp [tab_cv, along, dx, dy]
    rw [mul_right_comm, inv_mul_cancel₀ (nz h), one_mul, rest, add_sub_cancel]
  · refine (CoSpan.smul (coAt_const (y := fee⁻¹ * D⁻¹) (by trop [norm_fee, h.room]))
      vy).congr ?_
    filter_upwards with y
    simp [tab_cv, dy, nz h]

variable [MovingLoop.Room]

omit [FarApart] [Tour] in
theorem rest_dirDerivWithin (d D y) :
    dirDerivWithin univ dy (rest d D) y = D * dirDerivWithin univ dy ink (tab d D y) := by
  have hx : HasRegularDerivAlongAt y dy (tab d D) (D • dy) := (dtab ..).of_eq (by simp [dy])
  have hs : HasRegularDerivAlongAt y dy (fun x : Plane => slope d x.1) 0 :=
    ((HasRegularDerivAlongAt.id.fst (x := y) (v := dy)).after _ (slope_regular d).atPoint).of_eq
      (by simp [dirDerivWithin_univ])
  unfold rest
  rw [((hx.after ink ink_regular.atPoint).sub hs).eqn, sub_zero,
    dirDerivWithin_univ, map_smul, smul_eq_mul, dirDerivWithin_univ]

theorem cheap_tab (h : Stretch p d D x) :
    CoAt (glyphs ink) ink p 1 ∧ CoAt (glyphs ink) (dirDerivWithin univ dy ink) p 1 := by
  rw [← h.loc]
  refine ⟨CoAt.of_comp (CJet.coAt h.jet) (sends h), CoAt.of_comp ?_ (sends h)⟩
  have e : (fun y => dirDerivWithin univ dy ink (tab d D y)) =
      (fun y => D⁻¹ * dirDerivWithin univ dy (rest d D) y) :=
    funext fun _ => by rw [rest_dirDerivWithin, inv_mul_cancel_left₀ (nz h)]
  rw [e]
  have j := h.delta.cd (show dy ∈ costs 1 from norm_dy.le)
  exact ((co_const D⁻¹).mul (CJet.coAt j)).mono (by trop [])

variable [Rich]

theorem wash : Wash ink := by
  refine ⟨ink_fixed, ⟨ink_regular, fun p => ?_⟩, ⟨ink_regular.cd uniqueDiffOn_univ dy, fun p => ?_⟩⟩
  · obtain ⟨_, _, _, h⟩ := stretch p
    exact (cheap_tab h).1
  · obtain ⟨_, _, _, h⟩ := stretch p
    exact (cheap_tab h).2

/-- Equivariant baseline with gap control to build on. -/
public theorem exists_stripe : ∃ _ : Stripe, Striped := by
  let : Stripe := ⟨sheet 1, ink⟩
  exact ⟨inferInstance, {
    inj := keel_injective
    keel := fun x => (keel_sheet x).symm
    reg := sheet_regular _
    jet := sheet_jet _
    wash := wash
    exact := fun hp => ink_edge (Z_edge hp)
  }⟩

end Dye

end HarmonicTransfer.FoldingLayer.Entry

end

end OAI.MathematicalPhysics.NavierStokes
