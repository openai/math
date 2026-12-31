module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Plateau.Hub
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Force.Initial

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.Average

/-!
# Plateau gradient and comparison

Following ADS Y leak, we prove the nonlinear gradient estimates and
the high/low multiplier work comparison. We use the **secant**
between the solution and a target (low model, or slice). When one of
the slots -- difference of fields or test -- is high enough:

* Up to the already paid squared-error bill we only need the
  effective quadratic surface on the slots.
* We drop the corrections from differentiating the tie (the quadratic
  change of variables): all tie terms at this stage are negligible,
  by pitch separation.

On the surface the bills depend on **weak** costs. The high-high work
is paid for by a skew defect estimate there; on the surface we compare
two quadratic works to avoid an issue with overlapping cuts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Plateau

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped FilterAll Ultra.Auction
open Ultra Micro RM Years Action Front Null

theorem Vapor.cbra_gap' [Request] [Design] [Scene] [DimAPI] [BaseAPI]
    {I : Type} [Fintype I] [Swap I] {x y : Hy (CField I)} {p q : Hy ℝ}
    (lx : Loud q x) (dy : Dim p y) (gap : p ≺[faint] q)
    (hx : BL x) (hy : BL y) : Vapor (cbra x y) :=
  (Vapor.cbra_gap dy lx gap hy hx).congr
    (filter_all _ => Fits.cbra_comm_one ¡(hy.fits) ¡(hx.fits))

variable [Request] [Design] [Scene] [Pace] [Span]

/-! ## Preparations -/

abbrev Boot (i : HPane) {I : Type} (x : Hy (CField I)) :=
  Bw (bootP (mark i)) (bootP (mark i)) x

theorem boot [BandAPI] {i : HPane} {I : Type} [Fintype I] {x : Hy (CField I)} {l : Hy ℝ}
    (h : Bw l (bootP (mark i)) x) : Boot i x :=
  let ⟨_, s, b⟩ := h.reg_width
  Band.of_reg ⟨h.axes.p_lo, h.axes.p_hi, h.axes.p_lo, h.axes.p_hi⟩ h.conorm b s

section
variable [Kit] [RawKit] [Stage] [Tie]

/-- Local data for the nonlinear gradient analysis:
a depot of pair estimates plus an effective quadratic surface. At
significant panes, the force also admits a single-scale Boot representative. -/
structure Platform (i : HPane) (f : Hy ℝ) (u : Slide) (x w z : Hy RunField)
    (F v : Hy RawField) : Prop extends Depot i f u x w z where
  surf : Surface i v
  model : Ev (v = lp (gray i) (tied (injectPair x)))
  exact_sol : ∀ a : Hy RawField, Conorm a → Ev (rawVar F (tied (injectPair x)) a = 0)
  force : Motif 4 F
  local_force : Significant i → ∃ y : Hy RawField, Boot i y ∧ Agree F y i

open scoped Years.TimePrice in
theorem platform [Dial] [Fleet] [Vessel] [Cargo] [Tow] [Strip.Seed]
    [Voyage] [Shot] [GoodSpan] [GoodShot] [CargoOn]
    [GalaxyAPI] [BrightSky] [BaseAPI] [RoughAPI] [BandAPI]
    [Force.Lit] [RawStation] [RawCost] [Timing] [RatioAPI]
    {i : HPane} {f : Hy ℝ} {u : Slide} {w z : Hy RunField}
    (m : Manifest) (h : Depot i f u pairX w z) :
    Platform i f u pairX w z rawF (proxy i) := by
  have v_eq : Ev (rawV = tied (injectPair pairX)) := by
    filter_upwards [m.v, m.inject] with _ e g
    rw [g, e]
  refine ⟨h, surface_proxy i, v_eq.mono fun e => congrArg _ e,
    ?_, CargoOn.f.lower (by decide), ?_⟩
  · intro a ha
    filter_upwards [CargoOn.var, v_eq, ha.l2] with _ he e l
    rw [← e]
    exact he _ l
  intro hi
  have c := Force.Lit.holds
  have e := CargoOn.agree hi
  have p := RatioAPI.boot_axes (mark i)
  by_cases hg : Halo 0 i
  · refine ⟨incoming, boot (c.bw.widen ⟨c.bw.axes.l_lo, c.bw.axes.l_hi,
      p.p_lo, p.p_hi⟩ .rfl ?_), e⟩
    have pr := RatioAPI.P_flow.halo hg
    simp only [mark_zero] at pr
    unfold bootP
    price [pr]
  exact ⟨0, .zero ⟨p.p_lo, p.p_hi, p.p_lo, p.p_hi⟩, e.trans (c.near.around.away hg)⟩

end

/-! ## Flattening out the tie on the effective surface -/

section

variable {i : HPane} {x y z : Hy RawField}

section

variable [GoodSpan] [Tie] [TieTransferAPI]

theorem tie_drop (hz : Boot i z) (hx : BL x) (lx : Loud (red i) x) :
    Moot (tie z x) :=
  tie_moot hz hx (boot_gray i) (lx _ (gray_red i))

theorem tie_bl (hz : Boot i z) (hx : BL x) :
    BL (tie z x) :=
  (tie_low hz hx).oball

theorem tie_dim [BandAPI] [DimAPI] (hz : Boot i z) (hx : BL x) :
    Dim (gray i) (tie z x) :=
  (Dim.of_bw (tie_low hz hx).bw).mono (by aprice [boot_gray i])

end

theorem flank_K [Kit] [KitCost] [Timing] [GoodSpan] [RoughAPI] (i : HPane) :
    Flank (gray i) 1 1 opK :=
  Flank.of_zero (gray_large i) .rfl (KitCost.k.mono_budget (Budget.base_le _)) le_rfl

variable [Kit] [RawKit] [Stage]

def page [UIdx] (i : Pane) (v x y : RawField) : ℂ :=
  cbra y (opK x) + surf i v x y

theorem linear_page [UIdx] (i : Pane) (v : RawField) : Laws₂ (page i v) where
  one := (linear_cbra.two.comp linear_ap).add (linear_surf i v).one
  two := linear_cbra.one.add (linear_surf i v).two

namespace Surface

variable [GoodSpan] [Timing] [RoughAPI] [RawStation] [KitCost] {v : Hy RawField}
  (h : Surface i v)
include h

theorem page_drop (hx : Moot x) (hy : BL y) :
    Vapor (page i v x y) :=
  (Vapor.cbra_moot' hy (BOp.moot (flank_K i).bound hx)).add (h.moot₁ hx hy)

theorem page_drop' (hx : BL x) (hy : Moot y) :
    Vapor (page i v x y) :=
  (Vapor.cbra_moot hy (BOp.bl (flank_K i).bound hx)).add (h.moot₂ hx hy)

variable [DimAPI]

theorem page_gap (hx : BL x) (hy : BL y) (lx : Loud (red i) x) (dy : Dim (gray i) y) :
    Vapor (page i v x y) :=
  (Vapor.cbra_gap dy ((flank_K i).loud₀ (gray_red i) hx lx) (gray_red i)
    hy (BOp.bl (flank_K i).bound hx)).add (h.gap .rfl (gray_red i) lx dy hx hy)

variable [BaseAPI] [RawBasic]

theorem page_gap' (hx : BL x) (hy : BL y) (dx : Dim (gray i) x) (ly : Loud (red i) y) :
    Vapor (page i v x y) :=
  (Vapor.cbra_gap' ly ((flank_K i).dim₀ .rfl hx dx) (gray_red i)
    hy (BOp.bl (flank_K i).bound hx)).add (h.gap' .rfl (gray_red i) dx ly hx hy)

variable [Tie] [TieTransferAPI] [BandAPI]

theorem untie (hz : Boot i z) (hx : BL x) (hy : BL y)
    (high : Loud (red i) x ∨ Loud (red i) y) :
    Vapor (page i v (tieDeriv z x) (tieDeriv z y) - page i v x y) := by
  have bx := tie_bl hz hx
  have by' := tie_bl hz hy
  have a := high.elim (fun l => h.page_drop (tie_drop hz hx l) hy)
    (h.page_gap' bx hy (tie_dim hz hx))
  have b := high.elim (fun l => h.page_gap hx by' l (tie_dim hz hy))
    (fun l => h.page_drop' hx (tie_drop hz hy l))
  have c := high.elim (fun l => h.page_drop (tie_drop hz hx l) by')
    (fun l => h.page_drop' bx (tie_drop hz hy l))
  have d := (a.add b).add (c.add c)
  refine (d.add d).congr (.of_forall ?_)
  intro
  simp only [tieDeriv, two_smul, (linear_page ..).one.map_add, (linear_page ..).two.map_add]
  abel

theorem flatten [GalaxyAPI] [BrightSky] [ExtractionCost]
    (hz : Boot i z) (hx : BL x) (hy : BL y) (ny : RM.Near y i)
    (high : Loud (red i) x ∨ Loud (red i) y) :
    Vapor (hess v (tieDeriv z x) (tieDeriv z y) - cbra y (opK x) - surf i v x y) := by
  have nx := tie_bl hz hx
  have ly := tie_bl hz hy
  have nt := tie_transfer.near hz.oball hy (.inr ny)
  have e : Vapor (rawB v (tieDeriv z x) (tieDeriv z y) - surf i v (tieDeriv z x) (tieDeriv z y)) :=
    h.at_pane ExtractionCost.phase_deep
      (by simp only [tieDeriv, two_smul]; exact hx.add (nx.add nx))
      (by simp only [tieDeriv, two_smul]; exact hy.add (ly.add ly))
      (by simp only [tieDeriv, two_smul]; exact ny.add (nt.add nt))
  exact (e.add (h.untie hz hx hy high)).congr (.of_forall (by
    intro
    unfold hess page
    abel))

end Surface
end

/-! ## Pricing the effective background -/

section

variable [RoughAPI] [GalaxyAPI] [BrightSky]
  {i : HPane} {A : Hy ℝ}

omit [Pace] [Span] in
theorem Voucher.low [FlashGate] {x : Hy RawField}
    (hx : Voucher 4 i x A) {r : Hy ℝ} (hr : 1 ≺[faint] r) :
    Voucher 4 i (lp r x) A := by
  obtain ⟨u, e, n, B, b, t, m⟩ := hx.proxy
  have bu := (motifOf m b).ball
  exact ⟨motif_lp _ hx.whole, _, (tether_lp hr).agree hx.whole.ball bu e,
    (tether_lp hr).around bu n, B, b, t, motif_lp _ m⟩

omit [Pace] [Span] in
theorem Voucher.inj [ConAPI] [Kit] [RunAPI] {x : Hy RunField}
    (hx : Voucher 5 i x A) : Voucher 4 i (injectPair x) A := by
  obtain ⟨u, e, n, B, b, t, m⟩ := hx.proxy
  have mu := motifOf m b
  exact ⟨motif_inj hx.whole, _,
    agree_inj (hx.whole.lower (by decide)) (mu.lower (by decide)) e,
    n.op_high deep_injectPair omb_inj mu.temp (by norm_num) (by norm_num),
    B, b, t, motif_inj m⟩

variable [Tie] [TieAPI] [GoodSpan] [Timing] [TieTransferAPI] [FlashGate] [BandAPI] [DimAPI]

theorem model_price {x z : Hy RawField} {f : Hy ℝ} (hf : Tight f)
    (hz : Boot i z) (bz : Voucher 4 i z (freight i))
    (hx : Voucher 4 i (x-z) (grub f i)) :
    Voucher 4 i (lp (gray i) (tied x) - tied z) (freight i ^ 2 * grub f i) := by
  have c := ((freight_ok i).tied_diff bz (hf.affordable i) hx).low (gray_large i)
  have w : Boot i (tied z) := hz.add (tie_transfer.bw hz hz).bw
  have e := low_lp (Dim.of_bw w) w.oball (gray_large i) (boot_gray i)
  have m := w.motif 4
  have d := (Voucher.zero (by aprice [freight_poly i, hf.grub_poly i]) :
    Voucher (I := Ix.State) 4 i 0 (freight i ^ 2 * grub f i)).replace (agree_of_moot e)
      (m.sub (motif_lp _ m))
  exact (c.sub d).congr (.of_forall (by
    intro
    rw [map_sub, sub_sub_sub_cancel_right]))

end

variable [Kit] {i : HPane} {f : Hy ℝ} {u : Slide} {x w z : Hy RunField}

namespace Depot

variable [GoodSpan] [Timing] [RoughAPI] [SplitAPI] [ConAPI]
  (h : Depot i f u x w z)
include h

theorem q : Motif 6 (Wide i x - z) :=
  motifOf h.good.motif (h.fee.grub_poly i)

theorem d : Motif 6 (Wide i (x-w)) :=
  motifOf h.good_d.motif (h.fee.grub_poly i)

variable [GalaxyAPI]

theorem voucher_z : Voucher 5 i z (freight i) :=
  .direct (freight_poly i) (h.big.motif.lower (by decide)) h.around

variable [BrightSky]

theorem voucher_of {y : Hy RunField} (b : Beacon 27 y)
    (c : Ticket (.sob 6) faint (Wide i y - z) (grub f i)) :
    Voucher 5 i (y-z) (grub f i) :=
  (Voucher.direct (h.fee.grub_poly i) (c.motif.lower (by decide))
    ((around_Wide i b.ball).sub h.around)).replace
    ((agree_Wide i b.ball).symm.sub .rfl)
    ((b.motif.sub h.bz.motif).lower (by decide))

theorem voucher_x : Voucher 5 i (x-z) (grub f i) :=
  h.voucher_of h.bx h.good

theorem voucher_w : Voucher 5 i (w-z) (grub f i) :=
  h.voucher_of h.bw h.good_w

end Depot

/-! ## Exchanges -/

section

omit [Pace] [Span]

/-- A test slot at the pane; billing after pair injection. -/
structure Label (i : HPane) (t : Hy RunField) (T : Hy ℝ) : Prop where
  motif : Motif 5 t
  near : RM.Near t i
  poly : T ≐[coarse] 1
  cost : OBall faint 1 (injectPair t) T

theorem Label.postage [GalaxyAPI] [BrightSky] [RunAPI] [RoughAPI] [ConAPI]
    {t : Hy RunField} {T : Hy ℝ} (ht : Label i t T) :
    Postage 4 i (injectPair t) T :=
  .direct ht.poly (motif_inj ht.motif)
    (near_inj (ht.motif.lower (by decide)) ht.near) ht.cost

end

section

omit [Kit]
variable [UIdx]

def damage (f T : ℝ) (i : Pane) := freight i ^ 10 * grub f i ^ 2 * T

end

omit [Kit] in
theorem Tight.damage_poly [Timing] [GoodSpan]
    (hf : Tight f) {T : Hy ℝ} (hp : T ≐[coarse] 1) :
    damage f T i ≐[coarse] 1 := by
  unfold damage
  aprice [hp, hf.grub_poly i, freight_poly i]

namespace Platform

variable [RawKit] [Stage] [Tie] {F v : Hy RawField}
  (h : Platform i f u x w z F v)
  {t : Hy RunField} {T : Hy ℝ}
include h

variable [GoodSpan] [GalaxyAPI] [BrightSky] [DimAPI] [BandAPI]
  [BaseAPI] [RoughAPI] [ConAPI] [RunAPI]

/-- The model gradient on high tests. -/
theorem model_test [FormAPI] (hi : Significant i)
    (ht : Label i t T) (lt : Loud (red i) t) : Vapor (gForce F z t) := by
  obtain ⟨G, bg, e⟩ := h.local_force hi
  obtain ⟨y, by', ey⟩ := FormAPI.gForce_bw bg (boot h.broad)
  have vy : Vapor (gForce G z t) :=
    (Vapor.cbra_gap' lt (Dim.of_bw by')
      (by aprice [boot_gray i, gray_red i]) ht.motif.ball by'.oball).congr
        ((ey _ ht.motif.conorm).mono Eq.symm)
  have mz := motif_inj (k := 4) (h.broad.motif 5)
  have d : Vapor (gForce F z t - gForce G z t) := by
    unfold gForce
    exact FormAPI.gGrad_agree h.force (bg.motif 4) mz mz ht.postage.whole
      ht.postage.here e .rfl
  exact d.of_sub vy

variable [Timing] [SplitAPI] [KitCost] [ExtractionCost]
  [FlashGate] [RawBasic] [RawStation] [RawFormAPI] [TieAPI] [TieTransferAPI]

/-- Secant between solution and another nearby field y.
`d` represents the increment (solution minus y); it needn't coincide
outside the galaxy. -/
theorem exchange {y d : Hy RunField}
    (hy : Voucher 5 i (y-z) (grub f i))
    (md : Motif 5 d) (ed : Agree (x-y) d i)
    (ht : Label i t T)
    (high : Loud (red i) d ∨ Loud (red i) t) :
    Paid (gForce F x t - gForce F y t - board i v d t) (damage f T i) := by
  have vz := h.voucher_z.inj
  have vx := h.voucher_x.inj.congr (.of_forall (map_sub ..))
  have vy := hy.inj.congr (.of_forall (map_sub ..))
  have bz : Boot i (injectPair z) :=
    (boot h.broad).rough₁ (rough_injectPair.mono_budget faint.base_le)
  have hv := (model_price h.fee bz vz vx).congr
    (h.model.mono fun e => congrArg (· - _) e.symm)
  have mt := ht.motif.lower (j := 1) (by decide)
  have nd := md.lower (j := 1) (by decide)
  have delta := (h.voucher_x.sub hy).whole.congr (.of_forall (sub_sub_sub_cancel_right ..))
  have gd := (agree_inj (delta.lower (by decide)) nd ed).congr
    (.of_forall (map_sub ..)) (.of_forall rfl)
  have post := ht.postage
  have budget := (freight_ok i).secant (h.fee.grub_poly i) (h.fee.affordable i)
    vz hv (motif_inj md) gd vx vy h.exact_sol post
  have cut := h.surf.flatten bz (bl_inj nd) post.whole.ball post.here
    (high.imp (loud_inj nd (red_large i)) (loud_inj mt (red_large i)))
  unfold gForce board
  exact budget.link (cut.pay (h.fee.damage_poly (i := i) ht.poly).2)

/-- Reading on high test slots. -/
theorem one [FormAPI] (hi : Significant i) (ht : Label i t T) (lt : Loud (red i) t) :
    Paid (gForce F x t - board i v (Wide i x - z) t) (damage f T i) := by
  have dz : Voucher 5 i (z-z) (grub f i) :=
    (Voucher.zero (h.fee.grub_poly i)).congr (.of_forall (sub_self z).symm)
  have p := h.exchange dz (h.q.lower (by decide))
    ((agree_Wide i h.bx.ball).symm.sub .rfl) ht (.inr lt)
  exact (p.add ((h.model_test hi ht lt).pay (h.fee.damage_poly ht.poly).2)).congr
    (.of_forall (by intro; abel))

/-- Comparing with the slice. -/
theorem two (ht : Label i t T) :
    Paid (gForce F x t - gForce F w t - board i v (Wide i (x-w)) t) (damage f T i) :=
  h.exchange h.voucher_w (h.d.lower (by decide))
    (agree_Wide i (h.bx.sub h.bw).ball).symm ht (.inl (h.loud_d.mono (by aprice [red_seam i u])))

end Platform

namespace Platform

variable [RawKit] [Stage] [Tie] {F v : Hy RawField}
  (h : Platform i f u x w z F v)
  [GoodSpan] [RunAPI] [RoughAPI] [ConAPI] [SplitAPI]
include h

omit [GoodSpan] in
theorem injected : BL (injectPair x) :=
  bl_inj (h.bx.motif.lower (by decide))

variable [TieTransferAPI]
  {t : Hy RunField} (ht : Motif 1 t)
include ht

theorem actual :
    Ev (gForce F x t = -cbra (injectPair t) (opK (injectPair x))) := by
  have a := motif_inj (k := 0) ht
  have b := tie_transfer.motif h.injected a.ball 0
  have c : Conorm (tieDeriv (injectPair x) (injectPair t)) := by
    simp only [tieDeriv, two_smul]
    exact (a.add (b.add b)).conorm
  filter_upwards [h.exact_sol _ c] with _ e
  rw [gForce, gGrad, e, zero_sub]

variable [Timing] [KitCost]

theorem crude : ‖gForce F x t‖ ≲[coarse] 1 := by
  have e := h.actual ht
  have k : ‖cbra (injectPair t) (opK (injectPair x))‖ ≲[coarse] 1 * 1 :=
    (cbOne (bl_inj ht)).pair_one (BOp.bl (flank_K i).bound h.injected)
  have q := e.mono fun g => (congrArg norm g).trans (norm_neg _)
  aprice [k, q]

theorem haze (mt : Moot t) : Vapor (gForce F x t) :=
  (Vapor.cbra_moot (moot_inj ht mt) (BOp.bl (flank_K i).bound h.injected)).neg.congr
    ((h.actual ht).mono Eq.symm)

end Platform

/-! ## Reading label costs -/

namespace Label

variable [RunAPI] [RoughAPI] {t : Hy RunField} {A : Hy ℝ}

omit [Pace] [Span] in
theorem half (pa : A ≐[coarse] 1) (mt : Motif 5 t) (nt : RM.Near t i)
    (ct : OBall faint (temp 0.5) t A) : Label i t A :=
  ⟨mt, nt, pa, (omb_inj.ap ct).trans (by aprice [])⟩

variable [SplitAPI] [ConAPI]

theorem prepared [GoodSpan] [Timing] [RatioAPI] [DimAPI]
    (ht : Prepared i u t) (pa : A ≐[coarse] 1)
    (ct : DNorm t ≲[faint] A) : Label i t (freight i * A) := by
  have dt : Beacon 8 t := Ticket.make ht.motif ht.full (by exact_mod_cast ht.sob)
  have bl : OBall faint (Lane.T.wt 0) t A := by
    simpa only [Lane.wt_zero] using (Ticket.of_dn dt.ok ct).l2
  have e := seam_big u (mark i)
  have b := RatioAPI.seam_lt_P u (mark i)
  have c := ht.dim.dim_temp (t := 0.5) (by aprice [e])
    (by aprice [b, P_freight i, freight_poly i]) bl pa.2
    (by norm_num) (by norm_num) ht.motif.temp
  have s : Ev (0 < seam u (mark i)) := .of_forall (seam_pos ..)
  exact half (by aprice [freight_poly i, pa]) (ht.motif.lower (by decide)) ht.near
    (c.trans (by aprice [s, e, b, P_freight i]))

omit [Pace] [Span]

theorem sob (bt : Beacon 8 t) (nt : RM.Near t i) (pa : A ≐[coarse] 1)
    (ct : Ticket (.sob 1) faint t A) : Label i t A :=
  ⟨bt.motif.lower (by decide), nt, pa, (motif_inj (k := 0) ct.motif).ball⟩

omit [SplitAPI] in
theorem absent (mt : Motif 8 t) (nt : RM.Near t i) (pa : A ≐[coarse] 1)
    (vt : Moot t) : Label i t A :=
  ⟨mt.lower (by decide), nt, pa,
    negligible_to_faint (moot_inj (mt.lower (by decide)) vt) pa.2⟩

theorem elliptic [GalaxyAPI] [BrightSky] [SplitDeepAPI] {t : Hy EllField} {p : Hy ℝ}
    (hm : Motif 8 t) (hn : RM.Near t i) (hl : Loud p t)
    (hb : OBall faint (temp 0.5) t 1) :
    Label i (ellPart† t) 1 ∧ Loud p (ellPart† t) ∧ Timed 0.5 (ellPart† t) 1 := by
  have op : Rough faint 1 0 .T .T ellPart† :=
    ((smooth_sumRight.tt le_rfl).mono_budget faint.base_le).dag
  have m := hm.rough₁ (op.mono_budget faint_le)
  refine ⟨half (by aprice []) (m.lower (by decide)) (Tether.right.adj.near hm.ball hn) ?_,
    loud_parts.mpr ?_, m.conorm, ?_, ?_⟩
  · have c := op.shift.bound 0.5
    simp only [add_zero] at c
    exact (c.ap hb).trans (by aprice [])
  · simp only [ellPart, wavePart, sumLeft_sumRight, sumRight_sumRight]
    exact ⟨.zero, hl⟩
  · simp only [ellPart, wavePart, sumLeft_sumRight]; exact .zero
  · simpa only [ellPart, sumRight_sumRight]

end Label

/-! ## Plateau estimates -/

variable [Timing] [GoodSpan]

open scoped Years.TimePrice in
omit [Kit] in
theorem Tight.damage (hf : Tight f) {T : Hy ℝ} (ht : T ≲[faint] freight i) :
    damage f T i ≲[faint] credit * bill f i := by
  unfold Plateau.damage credit grub
  price [ht, hf.gain i, hf.bill_pos i, freight_large i]

namespace Platform

variable [RawKit] [Stage] [Tie]
  [RunAPI] [RoughAPI] [SplitAPI] [ConAPI] [GalaxyAPI] [BrightSky]
  [BandAPI] [KitCost] [BaseAPI] [ExtractionCost] [FlashGate]
  [RawBasic] [RawStation] [RawFormAPI] [TieAPI] [TieTransferAPI] [DimAPI]
  {F v : Hy RawField}
  (h : Platform i f u x w z F v)
include h

theorem below [RatioAPI] {t : Hy RunField} {s : Slide} (hs : s < u)
    (hp : Prepared i s t) (hb : DNorm t ≲[faint] 1) :
    W (mark i) * ‖gForce F x t - gForce F w t‖ ≲[faint] credit * f := by
  have e := h.surf.flank_left (h.d.lower (by decide)) (hp.motif.lower (by decide))
    h.loud_d hp.dim (by aprice [gray_red i, red_seam i s]) (RatioAPI.seam_lt hs (mark i))
  have label := Label.prepared hp (by aprice []) hb
  have total := (h.two label).of_sub (e.pay (h.fee.damage_poly label.poly).2)
  have b := (total.weaken (h.fee.damage (by aprice []))).bound
  aprice [b, h.fee.tail i]

variable [FormAPI]

theorem above [SplitDeepAPI] {t : Hy EllField}
    (hm : Motif 8 t) (hn : RM.Near t i) (hl : Loud (seam u (mark i)) t)
    (hb : OBall faint (temp 0.5) t 1) :
    W (mark i) * ‖gForce F x (ellPart† t)‖ ≲[faint] credit * f := by
  obtain ⟨p, l, c⟩ := Label.elliptic hm hn hl hb
  have m := p.motif.lower (j := 1) (by decide)
  by_cases hi : Significant i
  · have seamGap := red_seam i u
    have a := h.surf.above (h.q.lower (by decide)) m h.weak (h.fee.bill_poly i).2 l c seamGap
    have e := h.one hi p (l.mono (by aprice [seamGap]))
    have b := ((e.weaken (h.fee.damage (freight_large i))).of_sub a).bound
    aprice [b, h.fee.tail i]
  aprice [W_moot i hi, h.crude m, credit_poly, h.fee.regular]

/-- Work comparison on each pane, in any turn.
`t` tests the original nonlinear gradient; `s` the difference with
the sliced one. -/
theorem work [RatioAPI] {a : Slide} {r : Hy ℝ} {t s : Hy RunField}
    (g : Turn i f r u a x w z t s) (pr : r ≐[coarse] 1) (floor : f ≲[faint] r) :
    Paid (gForce F x t + (gForce F x s - gForce F w s)) (credit * r^2) := by
  have mq := h.q.lower (j := 1) (by decide)
  have md := h.d.lower (j := 1) (by decide)
  have mt := g.beacon.motif.lower (j := 1) (by decide)
  have ms := g.prep.motif.lower (j := 1) (by decide)
  have j := freight_large i
  by_cases hi : Significant i
  · have pw := W_poly i hi
    have seamGap := red_seam i u

    -- Price each exchange with the current bill.
    have pt := Label.sob g.beacon g.near (by aprice [pw, h.fee.grub_poly i]) (g.cost_t hi)
    have ps := Label.prepared g.prep (by aprice [pw, pr]) (g.cost_s hi).dn
    have l := (h.one hi pt (g.high.mono (by aprice [seamGap]))).weaken (B := credit * r^2)
      (by unfold damage; aprice [h.fee.cube i, floor, j])
    have both := l.add ((h.two ps).weaken (by unfold damage; aprice [h.fee.square i, floor, j]))

    -- The leftover pair together is paid via the skew defect.
    have cn := doublet_norm (i := i)
    obtain ⟨e, me, we, le, dx, ds⟩ := g.lump
    have p := h.surf.work seamGap (h.fee.bill_poly i).2 (by aprice [pw, cn])
      chime_coat mq md me h.weak_d we h.loud_d le dx mt ms g.high g.close ds
    exact (both.add (p.weaken (by aprice [cn, h.fee.tail i, floor]))).congr
      (.of_forall (by intro; abel))

  · obtain ⟨vt, vs⟩ := g.gone hi
    have s₀ : 1 ≲[coarse] credit * r^2 := by aprice [pr, credit_poly]
    have ps := Label.absent (A := r^2) g.prep.motif g.prep.near (by aprice [pr]) vs
    refine ((h.haze mt vt).pay s₀).add ?_
    refine ((h.two ps).weaken ?_).of_sub ((h.surf.erase md ms vs).pay s₀)
    unfold damage
    aprice [h.fee.spare i, h.fee.affordable i, j]

end Platform

end
section
open Ultra Micro RM Years Action Front Null

/-! ## Summation and conclusions -/

variable [Request] [Design] [Scene] [GalaxyAPI] [Sparse]

theorem Paid.panes {A : Hy ℝ} {b : Family (Pane → ℂ)}
    (h : ∀ i : HPane, Paid (b i) A) : Paid (∑ i, b i) A :=
  Budget.Bound.norm_sum' fun i _ =>
    (show (Finset.univ (α := Pane)).card ≲[faint] (1 : Hy ℝ) by
      simpa [Pane] using paneCount_faint).mul_left (h i).bound

variable [Pace] [Tie] [Kit] [Stage] [RawKit]

theorem total [Span]
    {x w : Hy RunField} {F : Hy RawField} {Q : Hy (COp WaveIx WaveIx)} {A : Hy ℝ}
    (h : ∀ i : HPane,
      Paid (gForce F x (jab Q i (x-w)) +
        (gForce F x (jab Q i w) - gForce F w (jab Q i w))) A) :
    Paid (gForce F x (rock Q x) - gForce F w (rock Q w)) A := by
  refine (Paid.panes (b := fun i => gForce F x (jab Q i (x-w)) +
    (gForce F x (jab Q i w) - gForce F w (jab Q i w))) h).congr (.of_forall ?_)
  intro
  simp only [jab, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← linear_gForce.map_sum,
    ← MatOp.sum_ap, sum_pane, MatOp.one_ap, linear_ap.map_sub, linear_gForce.map_sub]
  abel

variable [Dial] [Fleet] [Vessel] [Bench] [Cargo] [Tow] [Meter] [Strip.Seed]
  [RunAPI] [RoughAPI] [SplitAPI] [ConAPI] [BrightSky]
  [BandAPI] [Timing] [KitCost] [BaseAPI] [ExtractionCost] [FlashGate]
  [RawBasic] [RawStation] [RawFormAPI] [TieAPI] [TieTransferAPI] [DimAPI]
  [AlignedAPI] [JointAPI] [GraphAPI] [SplitDeepAPI] [MirrorOK] [PitchAPI]
  [CombAPI] [RatioAPI] [MeterAPI] [FloorAPI] [CargoOK] [RawCost] [Force.Lit] [FormAPI]

theorem report [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Sharp]
    {f : Hy ℝ} (hf : Wager f) (u : Slide) : Report f u := by
  have m := FloorAPI.manifest
  choose z h using warehouse m hf u
  exact {
    aligned := (h 0).aw
    motif := (h 0).bw.motif.lower (by decide)
    cap := fun i => (h i).cap_w.dn
    dim := fun i => (h i).dim_w
    loud := fun i => (h i).loud_d
    tail := fun i => (h i).tail_cost
    preview := fun {i} _ => ⟨_, z i, (h i).preview⟩
    below := fun {i _ _} => (platform m (h i)).below
    above := fun {i _} => (platform m (h i)).above }

variable [KitBasic] [SymbolAPI]

theorem tilt [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Sharp]
    {f r : Hy ℝ} (hf : Wager f) (ht : Tab f r) (u : Slide)
    {a : Slide} {Q : Hy (COp WaveIx WaveIx)} (hq : WaveOK none a Q) :
    Tilt r u a Q := by
  have m := FloorAPI.manifest
  choose z h using warehouse m hf u
  have e := Engine.make hq
  have echo (i : HPane) : Echo i (slice u pairX) r := by
    refine ⟨ht.poly, fun a' => ?_⟩
    obtain ⟨y, c, d, b, _, s⟩ := ht.memo i a' u
    exact ⟨y, c, d, b, s⟩
  have g (i : HPane) := e.turn (h i) (echo i)
  have rx := (h 0).ax.mono fun c => c.real
  have rw := (h 0).aw.mono fun c => c.real
  exact {
    motif := (e.beacon_rock (h 0).bx rx).motif.lower (by decide)
    still := e.still (h 0).bx.ball rx
    wave := e.cbar_rock (h 0).bx.ball rx
    wave_sliced := e.cbar_rock (h 0).bw.ball rw
    ready := fun i => (g i).ready
    cost := fun {i} hi => ((g i).cost_s hi).dn
    gone := fun {i} hi => ((g i).gone hi).2
    variation := total fun i => (platform m (h i)).work (g i) ht.poly ht.floor }

theorem results : TailAPI where
  report := report
  tilt := tilt

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Leak.Plateau.results

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Plateau
