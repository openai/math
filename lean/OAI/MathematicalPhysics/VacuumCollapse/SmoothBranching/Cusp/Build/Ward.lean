module

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cusp.Build.Audit

/-!
# Recovering the differentiated indicial identity by testing

The identity concerns Eulerian variation, formulated after aligning the
derivatives as though Taylor truncation commuted with a changing
coordinate system (modulo high gain). Instead of doing this
formally, we follow the actual wave defect on packets at increasingly
late page origins. It and its tangent are tiny by the finite-dimensional
estimate. On the other hand applying the fixed packet formula, now
to the variation words as well, reads off precisely the differentiated
indicial expression, again up to a tiny remainder. Testing on
profiles this accurately detects all terms of low gain.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cusp.Build

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

section

open SmoothBranching.Frame Weyl EAlg Set Filter WJ Ultra
open Ground (Span)
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed Cusp.Fast Weyl.Fast
sb_fix_matrix

open SmoothBranching.Extensions Ultra.Extensions
open scoped Ultra.UPar
open scoped Weyl.Fast Quick
open Indicial hiding base
open Ultra.Budget (base)

variable {θ : Turf} (hθ : θ.Valid)

/-! ## Test separation -/

lemma norm_detect {E I F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : I → E →ₗ[ℝ] F) (h : ∀ e, (∀ i, L i e = 0) → e = 0)
    {x : Hy E} {A : Hy ℝ} (hx : ∀ i, ‖L i x‖ ≲[base] A) :
    ‖x‖ ≲[base] A := by
  by_cases hz : Ev (x = 0)
  · exact .trans (.norm_ev_eq hz) .norm_zero_bound
  let y : Hy E := ‖x‖⁻¹ • x
  have s : Ev (y ∈ Metric.sphere 0 1) := (ev_not.mpr hz).mono (fun nx => by simp [y, norm_smul, nx])
  obtain ⟨e, he, ne⟩ := (isCompact_sphere ..).exists_near s
  have nz : e ≠ 0 := fun eq => by simp [eq] at he
  obtain ⟨i, hi⟩ := not_forall.mp (mt (h e) nz)
  obtain ⟨a, ha, hm⟩ := exists_between (norm_pos_iff.mpr hi)
  have g := ((ne.map_nhds (L i).continuous_of_finiteDimensional.continuousAt).norm).mem (lt_mem_nhds hm)
  refine .norm_of_le ?_ (.mul_left (.const a⁻¹) (hx i))
  filter_upwards [ev_not.mpr hz, g] with _ nz g
  change a < ‖L i (_ • x)‖ at g
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at g
  rw [le_inv_mul_iff₀ ha, mul_comm]
  exact (lt_inv_mul_iff₀ (norm_pos_iff.mpr nz)).mp g |>.le

lemma trimPage {x : V 3} (hx : Page.ann 2 ∈ 𝓝 x) (p : Page) :
    ∃ q : Page, tsupport q ⊆ Page.ann 2 ∧ x ∉ tsupport (p - q : Page) := by
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hx
  let b : ContDiffBump x := ⟨r / 2, r, by linarith, by linarith⟩
  let q := (b.hasCompactSupport.smul_right).toSchwartzMap (b.contDiff.smul (p.smooth _))
  refine ⟨q, ?_, ?_⟩
  · exact (tsupport_smul_subset_left b p).trans (b.tsupport_eq.subset.trans hs)
  rw [notMem_tsupport_iff_eventuallyEq]
  filter_upwards [b.eventuallyEq_one] with z hz
  change p z - b z • p z = 0
  rw [hz, Pi.one_apply, one_smul, sub_self]

lemma pageDetect (l : ℕ) (w : Word)
    (h : ∀ p, Page.In 2 p → ∀ x, w.act (Dv l p) x = 0) :
    w = 0 := by
  apply WOp.ext_symbol (x := 1) (ξ := 1) one_ne_zero
  have ha : Page.ann 2 ∈ 𝓝 1 :=
    (continuous_pi (fun i : Fin 2 => continuous_apply i.succ)).norm.continuousAt
      (Icc_mem_nhds (by change 2⁻¹ < ‖(1 : V 2)‖; norm_num) (by change ‖(1 : V 2)‖ < 2; norm_num))
  let k := l + w.depth
  have hk : w.depth ≤ k := by unfold k; omega
  have hz : ∀ᶠ z : V 3 × V 3 in 𝓝 (1, 1), z.2 0 ≠ 0 :=
    ((continuous_apply _).comp continuous_snd).continuousAt.eventually_ne one_ne_zero
  filter_upwards [hz, continuousAt_fst.eventually (eventually_eventually_nhds.mpr ha)] with ⟨x, ξ⟩ hz hx
  refine Matrix.ext_of_mulVec_single (fun i => ?_)
  obtain ⟨p, -, hj⟩ := exists_symbol_test x ξ (Pi.single i 1 : Fin 2 → ℝ)
  obtain ⟨q, hq, he⟩ := trimPage hx p
  have hp : Page.In 2 (Dv w.depth q) := subset_closure.trans ((tsupport_Dv_subset ..).trans hq)
  have hw : w.act (Dv k q) x = 0 := by rw [Dv_add]; exact h _ hp x
  have g := image_eq_zero_of_notMem_tsupport (mt (@WOp.tsupport_act_Dv_subset _ _ _ _ _ _ hk _ x) he)
  rw [map_sub, map_sub, _root_.sub_apply, hw, sub_zero] at g
  apply smul_right_injective _ (pow_ne_zero k hz)
  dsimp only
  rw [← WOp.act_symbol_test hk x ξ hz _ p hj, g, ← WOp.act_symbol_test (W := 0) (N := k) (by simp) x ξ hz _ p hj]
  simp

lemma pageTicket {d : ℕ} (l : ℕ) {w : Hy Word} {A : Hy ℝ} (hd : Ev (w.depth ≤ d))
    (h : ∀ p, Page.In 2 p → ∀ x, ‖w.act (Dv l p) x‖ ≲[base] A) :
    Ticket d A w := by
  let L (z : {p // Page.In 2 p} × V 3) : WOp.box SymIx (Fin 2) d →ₗ[ℝ] Ten ℝ := {
    toFun := fun e => e.val.act (Dv l z.1) z.2
    map_add' := by intros; rw [Submodule.coe_add, WOp.act_add]; rfl
    map_smul' := by intros; rw [Submodule.coe_smul_of_tower, WOp.act_smul]; rfl }
  let y : Hy (WOp.box SymIx (Fin 2) d) := WOp.boxProj d w
  have eq : Ev (y.val = w) := hd.mono (fun h => WOp.boxProj_eq h)
  suffices ‖y‖ ≲[base] A from ⟨hd, .trans (.norm_ev_eq (eq.mono Eq.symm)) this⟩
  refine norm_detect L (fun e he => Subtype.ext (pageDetect l e.val (fun p hp x => he (⟨p, hp⟩, x)))) ?_
  rintro ⟨⟨p, hp⟩, x⟩
  refine .trans (.norm_ev_eq ?_) (h p hp x)
  filter_upwards [eq] with _ eq
  rw [← eq]; rfl

/-! ## Inverse estimate at infinite delay -/

lemma undo_lon : undo * lon = 1 := by
  rw [lon, undo, WOp.letter, WOp.letter, WOp.single_mul_deriv_right _ (by rfl),
     ← Mono.long_one, ← Mono.long_add, neg_add_cancel, one_mul, Mono.long_zero]
  rfl

def pedestal (r : Rates) (T : ℝ) := r.vol T * Real.exp (T * r.κ)

lemma pedestal_pos (r T) : 0 < pedestal r T :=
  mul_pos (by rw [vol_eq]; positivity) (Real.exp_pos _)

lemma pedestal_pow (r : Rates) (o t g) :
    pedestal r (o - t) * r.d o t ^ g = r.d o t ^ (r.m - 1 + g) := by
  rw [pedestal, vol_eq, Rates.d_eq, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]; ring_nf

variable {t : ℝ} {o : Hy ℝ}

lemma delay_power {r : Rates} (hr : 0 < r.κ) {g q c : ℝ} (ho : Near atTop (o - t)) (hc : 0 < c)
    (h : r.d o t ^ q * c ≲[base] r.d o t ^ g) : g ≤ q := by
  obtain ⟨C, -, e⟩ := Budget.bound_base.mp h
  by_contra! bad
  have lim : Tendsto (fun T => Real.exp (-T * (r.κ * (g - q))) * C) atTop (𝓝 0) := by
    simpa only [zero_mul, Function.comp_apply] using (Real.tendsto_exp_atBot.comp
     (tendsto_neg_atTop_atBot.atBot_mul_const (mul_pos hr (sub_pos.mpr bad)))).mul_const C
  have m := (ho.map lim).mem (gt_mem_nhds hc)
  have : Ev False := by
    filter_upwards [m, e] with _ m e
    have pd (q : ℝ) := Real.rpow_pos_of_pos (r.d_pos o t) q
    rw [abs_of_pos (mul_pos (pd _) hc), abs_of_pos (pd _)] at e
    refine (mul_lt_mul_of_pos_left (show _ < c from m) (pd q)).not_ge (e.trans_eq ?_)
    rw [← mul_assoc, mul_comm C, Rates.d_eq, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]; ring_nf
  exact this.exists.choose_spec

lemma shrink {a} {r : Rates} (hr : r.Valid a) (ho : Near atTop (o - t)) (x : V 3) :
    Near (𝓝 0) (r.dil (-(o - t)) * x) := by
  refine ho.map (f := fun T => r.dil (-T) * x) (tendsto_pi_nhds.mpr (fun i => ?_))
  have e := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_mul_const (hr.speed_pos i))).mul_const (x i)
  rw [zero_mul] at e
  exact e

lemma inverse_test {r : Rates} (hr : r.Valid θ.a) {g : ℝ} (w : Word) (ho : Near atTop (o - t))
    (h : ∀ p, Page.In 2 p → ∀ y : Hy (V 3), Near (𝓝 0) y →
       ‖screen θ 1 r (o - t) p y w‖ ≲[base] pedestal r (o - t) * r.d o t ^ g) :
    w.On (Height r g) := by
  let T : Hy ℝ := o - t
  let w' : Hy Word := lon * r.moveIn T w
  have hw : Ticket (lon.depth + w.depth) (r.d o t ^ g) w' := by
    refine pageTicket θ.L
      (.of_forall (by intro; simpa only [Rates.depth_moveIn] using WOp.depth_mul_le lon (r.moveIn T w))) ?_
    intro p hp x
    have ny := shrink hr ho x
    refine Budget.Bound.cancel_left (.trans (.of_ev_eq ?_) (h p hp _ ny)) (.of_forall (pedestal_pos ..).ne')
    have sm := ny.norm.mem (ge_mem_nhds (show ‖(0 : V 3)‖ < 1 / 2 by norm_num))
    filter_upwards [sm] with _ sm
    rw [screen, mask_one one_pos sm, one_mul, ← mul_assoc (r.dil _), ← r.dil_add, add_neg_cancel,
      Rates.dil_zero, one_mul, norm_smul, Real.norm_eq_abs, ← pedestal, abs_of_pos (pedestal_pos ..)]
  have v := ((Ticket.const undo).mul hw).mul (ticket_rot r T)
  have b : ‖w.scale (T • r.speed)‖ ≲[base] r.d o t ^ g := by
    simp only [one_mul, mul_one] at v
    simp only [w', ← WOp.mul_assoc, undo_lon, WOp.one_mul] at v
    simp only [Rates.moveIn_def, WOp.mul_assoc, ← WOp.C_mul, Rates.rot_neg_mul, WOp.C_one, WOp.mul_one] at v
    exact v.bound
  intro m hm
  have v := nsMap (WOp.coeffL m) b
  refine delay_power hr.κ_pos ho (norm_pos_iff.mpr hm) (.trans (.of_ev_eq ?_) v)
  · refine .of_forall ?_
    intro
    rw [WOp.coeffL_apply, WOp.coeff_scale, norm_smul]
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← move_factor hr]
    rfl

/-! ## The tangent screen -/

variable {i v : Input θ} {T : Set ℝ} {l m : Letter}

structure Dressing (i : Input θ) (t : ℝ) (l g : Letter) : Prop where
  here : slice t l =ᶠ[𝓝 (site (study i t))] slice t g
  cd : ContDiff ℝ (depth θ) (slice t l)
  thin (c : ℝ) : Thin θ base (c, slice t l) 1

lemma dress (hl : ContDiffAt ℝ (depth θ) (slice t l) (site (study i t))) :
    ∃ m, Dressing i t m l := by
  let x := site (study i t)
  let C := jnorm (depth θ) (slice t l) x + 1
  have j := hl.continuousAt_jnorm.eventually (ge_mem_nhds (show _ < C from lt_add_one _))
  obtain ⟨δ, hδ, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ((hl.eventually (by simp)).and j)
  have q : Cheap θ δ x (slice t l) C := fun _ hy => ⟨(h hy).1, jnorm_le_iff.mp (h hy).2⟩
  let m : Letter := fun z => cloth δ x (slice t l) (sp z)
  have eq : slice t m = cloth δ x (slice t l) := by funext; simp [m, slice]
  refine ⟨m, ?_, ?_, fun c => ?_⟩ <;> rw [eq]
  · exact cloth_here hδ ..
  · exact q.cd hδ
  · have e := thin_cloth (c := c) hδ (.of_forall q)
    exact ⟨e.1.trans (.const _), fun x => (e.2 x).mono (.const _)⟩

lemma Dressing.charge (h : Dressing i t l m) (W) :
    Build.charge i t l W = Build.charge i t m W := by
  have e : i.matchAt t l m := by rw [Input.matchAt, show sp (i.tip t) = site (study i t) from sp_tx ..]; exact h.here
  rw [Build.charge, slate, script_congr _ _ e]; rfl

lemma drender_packet [Engine] [FlashAPI] {z}
    (hf : (i.view (z 0)).Fine) (hr : v.r = 0)
    {cut : ℝ} (hc : 0 < cut) (hz : ‖loc i z‖ < cut / 2) (o p) (hθ : θ.Valid) :
    drender i v (flash θ cut o p) z =
    i.packet cut o (i.cam o (i.dcenter v)) (Dv θ.L p) z := by
  have h : mask cut =ᶠ[𝓝 (loc i z)] (fun _ => 1) :=
    (continuous_norm.continuousAt.eventually (ge_mem_nhds hz)).mono (fun _ hx => mask_one hc hx)
  have e (s : Slot θ.a) : dmask cut s ((i.view (z 0)).frame.inv (sp z)) = 0 := by
    change dmask _ _ (loc i z) = 0
    rw [dmask, h.fderiv_eq]; simp
  rw [drender, Input.sampleZ, Input.delta, FlashAPI.fd hθ _ _ _ _ hf hr]
  rw [View.spot, View.spot, hit, hit, e, zero_mul, zero_smul, add_zero]
  rfl

variable [Engine] (hT : Span T) (hi : i.Motion T) (hv : i.DMotion v T) (ht : t ∈ T) (hr : v.r = 0)
include hθ hi ht

lemma dload_packet [FlashAPI] [LocatorAPI]
    (hT : Span T) (hv : i.DMotion v T) (hr : v.r = 0)
    {x} (hx : ‖loc i (tx t x)‖ < 1 / 2) (o p) :
    fderiv ℝ (loadJet hθ t 1 o p) (x, study i t) (0, dstudy i v t) =
    j2 (i.packet 1 o (i.cam o (i.dcenter v)) (Dv θ.L p)) (tx t x) := by
  have ht : (tx t x) 0 ∈ T := by rw [tx_zero]; exact ht
  have hf : (i.view ((tx t x) 0)).Fine := hi.view ht
  have c : ContinuousAt (loc i) (tx t x) := (cd_unchart (hi.qclass.fclass _ ht) hf.ok).sp.continuousAt
  have s := (view_valid hθ hi ht).continuousAt.comp_of_eq ((continuous_apply _).continuousAt (x := tx t x)) rfl
  rw [dload_render hθ hT hi hv (by simpa using ht)]
  apply j2_congr
  filter_upwards [c.norm.eventually (gt_mem_nhds hx), s.eventually hf.eventually] with z hz hf
  exact drender_packet hf hr one_pos hz o p hθ

lemma dresses (hv : i.DMotion v T) :
    (∃ l, Dressing i t l i.lc) ∧ ∃ m, Dressing i t m (i.dlc v) :=
  have := cover hθ
  have h : depth θ + 3 ≤ buffer θ := by omega
  let ⟨a, b⟩ := cd_slice_d (at_tip h hi.reg i ht) (hi.good _ ht) (at_tip h hv.reg i ht)
  ⟨dress a, dress b⟩

omit hi ht in
lemma Dressing.ribbon [AlignAPI] [LocatorAPI] (h : Dressing i t l m) (s : Instant i t) :
    RibbonBound i t l 1 := by
  have := enough hθ
  refine s.align hθ (fun x _ => ?_)
  have j : JetAt base (depth θ) 1 (paper θ (slice t l)) x := (h.thin 0).2 x
  rw [paper_id h.cd] at j
  exact j.of_le (.of_forall (by omega))

include hv in
lemma dShelf [TransportAPI] [SupportAPI] :
    Shelf (broad θ) (-1) i t (i.dcenter v) := by
  have c := clean_dcenter hθ hi hv ht
  exact ⟨.of_forall (by intros; exact View.depth_dcenter ..), .of_forall c,
    .of_forall (by intros; exact SupportAPI.dcenter hi.bright.valid rfl _ _),
    .of_near (c.cam i t).cd (Near.const _)⟩

def tariff (θ : Turf) (T : ℝ) := fee θ T (θ.S + extra θ)

variable [TransportAPI] [SupportAPI] [AlignAPI] [LocatorAPI] [LiftAPI] [RowAPI] [FlashAPI] [FlowAPI]

omit hi ht in
lemma fault_ticket (hl : Dressing i t l m) (c) {p} (hp : Page.In 2 p) {x : Hy (V 3)}
    (ho : Late (o - t)) (hw : SumView ((x, study i t))) :
    JetAt base 1 (tariff θ (o - t)) (fault hθ t 1 o p (c, slice t l)) (x, study i t) :=
  ((audit (R := 2) (p := p) hθ one_pos (by norm_num) (.of_forall (by intro; exact hp)) ho (hl.thin c) hw).mono
     (.mul_left .rfl (.mul_right .rfl (.const _)))).of_le (.of_forall (by intro; unfold seek; omega))

include hT hv hr
lemma pair_actual
    (hl : Dressing i t l i.lc) (hm : Dressing i t m (i.dlc v)) {p} (hp : Page.In 2 p) (ho : Late (o - t))
    {x : Hy (V 3)} (hw : SumView ((x, study i t))) (hx : Ev (‖loc i (tx t x)‖ < 1 / 2)) :
    ‖actual i t 1 o p x l (i.dcenter v) + actual i t 1 o p x m i.center‖ ≲[base] tariff θ (o - t) := by
  let d : Scan θ := (0, dstudy i v t)
  have j := (fault_ticket hθ hl 1 hp ho hw).fderiv (k := 0)
  have a := (nsClm j.val (.const ‖d‖)).trans (.mul_right .rfl .rfl)
  refine .trans (.norm_ev_eq ?_) (a.norm_add (fault_ticket hθ hm 0 hp ho hw).val)
  filter_upwards [hx] with _ hx
  rw [dfault_eq hθ hi ht hl.cd hl.here hv hm.cd hm.here, dload_packet hθ hi ht hT hv hr hx, load_packet hθ hT hi ht]
  rfl

def pair (i v : Input θ) (t : ℝ) : Word :=
  charge i t i.lc (i.dcenter v) + charge i t (i.dlc v) i.center

lemma pair_read {p} (hp : Page.In 2 p) (ho : Late (o - t)) {y : Hy (V 3)} (ny : Near (𝓝 0) y) :
    ‖screen θ 1 i.r (o - t) p y (pair i v t)‖ ≲[base] tariff θ (o - t) := by
  obtain ⟨⟨l, hl⟩, m, hm⟩ := dresses hθ hi ht hv
  let x : Hy (V 3) := (i.frame t).X y
  have e : Ev (loc i (tx t x) = y) :=
    .of_forall (by intro; rw [loc, unchart, tx_zero, sp_tx, sp_tx]; exact (hi.view ht).ok.inv_X _)
  have s : Instant i t := ⟨.of_forall ⟨_, hT, hi, ht⟩, _, hi.lens ht, Near.const _⟩
  have c : ContDiffAt ℝ 1 ((i.frame t).X) 0 := Slot.cd_X contDiffAt_const contDiffAt_id
  have w := s.scan (Budget.bound_base.mpr (near_bound (ny.map_nhds c.continuousAt).norm))
  have a := pair_actual hθ hT hi hv ht hr hl hm hp ho w
    (((ny.congr (e.mono Eq.symm)).norm).mem (gt_mem_nhds (show ‖(0 : V 3)‖ < 1 / 2 by norm_num)))
  have z := s.zoom ho
  have h := (read_price hθ s z one_pos le_rfl (dShelf hθ hi hv ht) le_rfl (hl.ribbon hθ s) p x).norm_add
    (read_price hθ s z one_pos (by unfold broad; omega) (s.center hθ) (by norm_num) (hm.ribbon hθ s) p x)
  have g : tint θ i.r o t ≲[base] tariff θ (o - t) :=
    (s.fee hθ ho).trans (ho.fee_fixed hθ (by unfold extra burst N; upar at hθ.tower))
  refine .trans (.norm_ev_eq ?_) (a.norm_sub (h.trans (.mul_left .rfl (.mul_right g (.const _)))))
  filter_upwards [e] with _ e
  rw [← add_sub_add_comm, sub_sub_cancel, read, read, e, hl.charge, hm.charge, pair, screen_add]

def reservePlus (θ : Turf) : ℝ := 2 * Cusp.reserve θ (N θ)

lemma pair_height :
    (pair i v t).On (Height i.r (reservePlus θ)) := by
  obtain ⟨o, hn⟩ := exists_near (atTop (α := ℝ))
  have n := hn.map (tendsto_atTop_add_const_right _ (-t) tendsto_id)
  have ho : Late (o - t) := late (n.mem (mem_atTop (0 : ℝ)))
  apply inverse_test hi.bright.valid _ (t := t) (o := o) n
  intro p hp y ny
  simp only [pedestal_pow]
  obtain ⟨l, u⟩ := hi.bright.m_bounds
  refine (pair_read hθ hT hi hv ht hr hp ho ny).trans ((ho.access hθ (.of_forall hi.bright) ?_).2 ?_)
  all_goals refine .of_forall ?_; intro; unfold reservePlus Cusp.reserve N
  · rw [abs_le]; constructor <;> upar at hθ.tower [l, u]
  · unfold extra burst N; upar at hθ.tower [u]

lemma pair_full (d0) :
    (Indicial.apply i.r (i.script (N θ) d0 i.lc t) (i.dcenter v) t +
       Indicial.apply i.r (i.script (N θ) d0 (i.dlc v) t) i.center t).On
      (Height i.r (reservePlus θ)) := by
  let u := fun _ : ℝ => (1 : ℝ)
  rw [script_rescale i _ d0 u i.lc _ one_ne_zero, script_rescale i _ d0 u (i.dlc v) _ one_ne_zero,
    smul_apply, smul_apply, ← smul_add]
  exact (pair_height hθ hT hi hv ht hr).smul _

omit hθ hT hi hv ht hr

theorem make_ward : WardAPI where
  zero hθ _ hT _ hi _ ht _ hn tr o d0 _ hl := center_ward hθ hT hi ht hn tr o d0 hl
  dzero hθ _ hT _ _ hi hv hr _ ht _ hn tr o d0 _ hl _ hd :=
   reduce_dward hθ hi hv ht hn tr o d0 hl hd
    (relax (pair_full hθ hT hi hv ht hr d0) (by unfold reservePlus; linarith [(deep hθ).large]))

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Cusp.Build.make_ward

/-!
# Elevation of a homogeneous remainder

A component of gain g has natural Floquet growth bounded by
exp (−gκ P) per cycle, if the lower gains and forcing are zero. At
equality we use the additional decay on gauge modes. Thus if the
components up through a target growth are gauge or absent as
appropriate, the remainder automatically vanishes up to the precision
of the equation.

We apply this argument to a compensated variation with fixed rates,
whose low components we check directly. This prepares the production
of smooth playback modes.
-/

open SmoothBranching.Frame Weyl EAlg Set Filter WJ Ultra
open Ground (Span)
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed Cusp.Fast Weyl.Fast
sb_fix_matrix

open scoped Weyl.Fast Quick
open Indicial hiding base
open Ultra.Budget (base)

variable {θ : Turf} (hθ : θ.Valid)

/-! ## Elevation -/

variable {i : Input θ} {C P : ℝ}

def vec (x : V 2) : Mat 10 2 →L[ℝ] V 10 :=
  LinearMap.toContinuousLinearMap {
    toFun A := A *ᵥ x
    map_add' _ _ := Matrix.add_mulVec ..
    map_smul' _ _ := Matrix.smul_mulVec .. }

def matrix {n} (x : Mat n 2) : Mat 10 n →L[ℝ] Mat 10 2 :=
  LinearMap.toContinuousLinearMap {
    toFun A := A * x
    map_add' _ _ := Matrix.add_mul ..
    map_smul' _ _ := Matrix.smul_mul .. }

lemma lim_mul {n} {f : ℝ → Mat 10 n} (h : Tendsto f atTop (𝓝 0)) (x : Mat n 2) :
    Tendsto (fun t => f t * x) atTop (𝓝 0) := by
  have e := (matrix x).continuous.continuousAt.tendsto.comp h
  rw [map_zero] at e
  exact e

lemma transport_K (hc : i.Cool C) {A : ℝ → Mat 10 2}
    (h : ∀ t, HasDerivAt A (i.R t * A t) t) (s t) :
    i.K s t * A s = A t := by
  refine Matrix.ext_of_mulVec_single (fun j => ?_); rw [← Matrix.mulVec_mulVec]
  exact Micro.ampAlong_mulVec isPreconnected_univ hc.cont_R.continuousOn
     (g := fun u => A u *ᵥ Pi.single j 1)
     (fun u _ => HasDerivAt.hasDerivWithinAt (by
       rw [Matrix.mulVec_mulVec]; exact (vec (Pi.single j 1)).hasFDerivAt.comp_hasDerivAt u (h u)))
     (mem_univ s) (mem_univ t)

variable {A : ℝ → Word} {m : Mono} {G : ℝ}

lemma transport_coeff (hc : i.Cool C) (ha : ∀ t, Clean A t)
    (h : ∀ t, (diff i.r A t - WOp.C (i.R t) * A t).On (Height i.r G))
    (hm : m.gain i.r.weight < G) (s t) :
    (A t).coeff m = i.K s t * (i.r.moveIn (t - s) (A s)).coeff m := by
  let B u := (i.cam t A u).coeff m
  rw [show (A t).coeff m = B t by simp [B, Input.cam]]
  refine (transport_K hc (A := B) (fun u => ?_) s t).symm
  have e : (i.r.moveIn (t - u) (diff i.r A u - WOp.C (i.R u) * A u)).coeff m = 0 := by
    by_contra ne
    exact hm.not_ge (((i.r.on_moveIn ..).mpr (h u)) m ne)
  rw [map_sub, Rates.moveIn_mul', WOp.scale_C, WOp.coeff_sub, WOp.coeff_C_mul, sub_eq_zero] at e
  change (i.cam t (diff i.r A) u).coeff m = i.R u * B u at e
  rw [← e]
  obtain ⟨_, f⟩ := (ha u).finite
  exact (WOp.coeffL m).hasFDerivAt.comp_hasDerivAt u (hdr_cam i t (ha u).d f)

def tone (r : Rates) (g t : ℝ) := Real.exp (-g * r.κ * t)

lemma tone_pos (r g t) : 0 < tone r g t := Real.exp_pos _

lemma tone_add (r g s t) : tone r g (s + t) = tone r g s * tone r g t := by
  rw [tone, mul_add, Real.exp_add]; rfl

def Gray (i : Input θ) (t : ℝ) (a : Mat 10 2) : Prop := ∃ b, a = i.gauge t * b

lemma gray_zero (i : Input θ) (t) : Gray i t 0 := ⟨0, (Matrix.mul_zero ..).symm⟩

lemma decay_coeff (hc : i.Cool C) {d s : ℝ} (hr : 0 < i.r.κ)
    (hd : 0 ≤ d) {a} (gray : d = 0 → Gray i s a) :
    Tendsto (fun T => tone i.r d T • (i.K s (s + T) * a)) atTop (𝓝 0) := by
  rcases hd.eq_or_lt with rfl | hd
  · obtain ⟨b, rfl⟩ := gray rfl
    simp only [tone, neg_zero, zero_mul, Real.exp_zero, one_smul, ← Matrix.mul_assoc]
    have u : Tendsto (fun T => i.K s (s + T) * i.gauge s) atTop (𝓝 0) := by
     refine squeeze_zero_norm' ?_ (show Tendsto (fun T : ℝ => C * Real.exp (-10 * T)) atTop (𝓝 0) from ?_)
     · filter_upwards [eventually_ge_atTop 0] with T hT
       simpa using hc.gauge_decay _ _ (le_add_of_nonneg_right (a := s) hT)
     · simpa [Function.comp_def] using (Real.tendsto_exp_atBot.comp
         (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-10 : ℝ) < 0))).const_mul C
    exact lim_mul u _
  simp only [← Matrix.smul_mul]
  have v : Tendsto (fun T => tone i.r d T • i.K s (s + T)) atTop (𝓝 0) := by
    have e : Tendsto (tone i.r d) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (mul_neg_of_neg_of_pos (neg_neg_of_pos hd) hr))
    refine squeeze_zero_norm' (a := fun T => tone i.r d T * C) ?_ (by simpa using e.mul_const C)
    filter_upwards [eventually_ge_atTop 0] with T hT
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (tone_pos ..)]
    exact mul_le_mul_of_nonneg_left (hc.K_bound _ _ (le_add_of_nonneg_right hT)) (tone_pos ..).le
  exact lim_mul v _

variable {g : ℝ}

/-- Pointwise information at and below growth tone. -/
structure Edge (i : Input θ) (A : ℝ → Word) (g : ℝ) : Prop where
  on (t) : (A t).On (Height i.r g)
  edge (t m) (he : m.gain i.r.weight = g) : Gray i t ((A t).coeff m)

def Tune (i : Input θ) (A : ℝ → Word) (g P : ℝ) : Prop := ∀ t, A (t + P) = tone i.r g P • A t

lemma Tune.nmul (h : Tune i A g P) (n : ℕ) : Tune i A g (n * P) := by
  induction n with
  | zero => intro; simp [tone]
  | succ n ih =>
    intro; rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, h, ih, tone_add, mul_comm _ (tone _ _ _), mul_smul]

lemma tuned_height (hr : i.r.Valid θ.a) (hc : i.Cool C) (hp : 0 < P)
    (ha : ∀ t, Clean A t) (he : Edge i A g) (ht : Tune i A g P)
    (h : ∀ t, (diff i.r A t - WOp.C (i.R t) * A t).On (Height i.r G))
    (s) :
    (A s).On (Height i.r G) := by
  intro m hne
  have hm := he.on s m hne
  by_contra! low
  change ¬ G ≤ m.gain i.r.weight at low
  let a := (A s).coeff m
  let d := m.gain i.r.weight - g
  have D := decay_coeff hc hr.κ_pos (d := d) (sub_nonneg.mpr hm) (fun eq => he.edge s m (sub_eq_zero.mp eq))
  have lim := D.norm.const_mul 2
  rw [norm_zero, mul_zero] at lim
  have L : Tendsto (fun n : ℕ => (n : ℝ) * P) atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const hp
  obtain ⟨n, hn⟩ := (L.eventually (lim.eventually (gt_mem_nhds (norm_pos_iff.mpr hne)))).exists
  let T : ℝ := n * P
  suffices a = (tone i.r d T • (i.K s (s + T) * a)) * i.r.rot (-T) by
    exact lt_irrefl ‖a‖ (((congrArg norm this).le.trans (i.r.norm_mul_rot ..)).trans_lt hn)
  have eq := transport_coeff hc ha h (lt_of_not_ge low) s (s + T)
  rw [ht.nmul n, WOp.coeff_smul, add_sub_cancel_left, Rates.coeff_moveIn, Matrix.mul_smul, ← Matrix.mul_assoc] at eq
  apply smul_right_injective _ (tone_pos i.r g T).ne'
  refine eq.trans ?_
  dsimp only
  rw [Matrix.smul_mul, smul_smul, hr.moveFactor_eq]
  congr 1
  simp only [tone, d, ← Real.exp_add]; ring_nf

lemma elevate [Engine] [LocatorAPI] [AlignAPI] [SupportAPI] [TransportAPI] (hi : i.Motion univ)
    (hp : i.Prepared P) (ha : ∀ t, Clean A t) (he : Edge i A g) (ht : Tune i A g P)
    (h : ∀ t, (Indicial.apply i.r (pitch i t) A t).On (Height i.r G)) (hθ : θ.Valid) :
    ∀ t, (A t).On (Height i.r G) := by
  obtain ⟨_, hc, -⟩ := TransportAPI.cool hθ hp.toLamp hp.pos hp.periodic hp.damped
  let step := 0.47 * θ.α
  have sp : 0 < step := by unfold step Turf.α; positivity
  suffices ∀ n : ℕ, ∀ t, (A t).On (Height i.r (min G (g + n * step))) by
    obtain ⟨n, hn⟩ := exists_nat_gt ((G - g) / step)
    exact fun t => relax (this n t) (le_min le_rfl (by linarith [(div_lt_iff₀ sp).mp hn]))
  intro n
  induction n with
  | zero => simpa using fun t => relax (he.on t) (min_le_right G g)
  | succ n ih =>
     refine tuned_height hi.bright.valid hc hp.pos ha he ht (fun t => ?_)
     have a := h t
     rw [pitch_base, add_apply, base_apply] at a
     have b := height_apply (height_M hθ hi (mem_univ t)) ih t
     have le : min G (g + ↑(n + 1) * step) ≤ step + min G (g + n * step) := by
       rw [add_min, Nat.cast_add, Nat.cast_one]; apply min_le_min <;> linarith
     simpa only [add_sub_cancel_left] using (relax a (min_le_left ..)).sub (relax b le)

/-! ## Companion turn -/

abbrev Token := WOp (Fin 2) (Fin 2)

def escort (i : Input θ) (Z : Token) (A : ℝ → Word) (t : ℝ) := A t * i.r.move t Z

lemma cam_escort (i : Input θ) (Z A o t) :
    i.cam o (escort i Z A) t = i.cam o A t * i.r.move o Z := by
  rw [Input.cam, escort, Rates.moveIn_mul, ← Rates.move_add, sub_add_cancel]; rfl

variable {Z : Token} {t : ℝ}

structure Chime (i : Input θ) (Z : Token) (g : ℝ) : Prop where
  move (t : ℝ) : i.r.move t Z = tone i.r g t • Z
  lower : -1 ≤ g
  upper : g ≤ 0
  high : Z.On (Height i.r g)
  shallow : Z.depth ≤ θ.a + 1

lemma Chime.height (h : Chime i Z g) (t) : (i.r.move t Z).On (Height i.r g) :=
  (i.r.on_move ..).mpr h.high

lemma Chime.clean (h : Chime i Z g) (c : Clean A t) :
    Clean (escort i Z A) t := by
  obtain ⟨n, f⟩ := c.finite
  have d (s) : (i.r.move s Z).depth ≤ Z.depth := (i.r.depth_move ..).le
  refine ⟨WOp.contDiffAt_mul c.cd ?_ (.of_forall f) (.of_forall d), n + Z.depth,
    fun s => (WOp.depth_mul_le ..).trans (Nat.add_le_add (f s) (d s))⟩
  simp_rw [h.move, tone]
  exact (contDiffAt_const.mul contDiffAt_id).exp.smul contDiffAt_const

lemma diff_escort (a : DifferentiableAt ℝ A t) {n} (ha : ∀ s, (A s).depth ≤ n)
    (b : DifferentiableAt ℝ (escort i Z A) t) {m} (hb : ∀ s, (escort i Z A s).depth ≤ m) :
    diff i.r (escort i Z A) t = escort i Z (diff i.r A) t := by
  have u := hdr_cam i t b hb
  rw [show i.cam t (escort i Z A) = _ from funext (cam_escort i Z A t)] at u
  have d := WOp.hasDerivAt_mul (hdr_cam i t a ha) (hasDerivAt_const t (i.r.move t Z))
     (.of_forall fun s => by rw [Input.cam, Rates.depth_moveIn]; exact ha s)
     (.of_forall fun _ => (i.r.depth_move ..).le)
  simpa [Input.cam, escort] using u.unique d

lemma Chime.apply (h : Chime i Z g) (c : ∀ t, Clean A t) (M t) :
    Indicial.apply i.r M (escort i Z A) t = Indicial.apply i.r M A t * i.r.move t Z := by
  obtain ⟨n, ha⟩ := (c t).finite
  obtain ⟨m, hb⟩ := (h.clean (c t)).finite
  have e : diff i.r (escort i Z A) = escort i Z (diff i.r A) :=
    funext fun s => diff_escort (c s).d ha (h.clean (c s)).d hb
  have d := diff_escort (i := i) (Z := Z) ((c t).dd i.r) (depth_diff ha i.r)
    (e ▸ (h.clean (c t)).dd i.r) (e ▸ depth_diff hb i.r)
  rw [Indicial.apply, e, d, Indicial.apply]
  simp only [escort, WOp.add_mul, WOp.mul_assoc]

lemma script_zero (i : Input θ) (n d0 t) : i.script n d0 0 t = 0 := by
  have z : (fun y => i.al (0 : Letter) (tx t y)) = (fun _ => 0) := by
    funext y; rw [Input.al, Pi.zero_apply]
    rw [show (0 : LC SymIx ℝ) = (0 : ℝ) • 0 from (zero_smul ..).symm, LC.smul_push]; simp
  rw [Input.script, z, write_eq_code _ _ contDiffAt_const, Jar.jar_zero]
  exact (lin_code ..).map_zero

def duet (i v : Input θ) (Z : Token) := i.dcenter v + escort i Z i.center

lemma Chime.tune (h : Chime i Z g) (hp : i.Prepared P) {v : Input θ}
    (hv : v.shift P = tone i.r g P • v) (hθ : θ.Valid) : Tune i (duet i v Z) g P := by
  intro t
  simp only [duet, escort, Pi.add_apply, Input.dcenter, Input.center]
  rw [← Input.view_shift, ← Input.dview_shift, hp.periodic.shift_eq, hv,
      show i.dview (_ • v) t = _ from (i.lin_dview t).map_smul ..,
      (View.lin_dcenter (q_sizes hθ).1 (hp.ok t trivial)).map_smul, smul_add]
  rw [h.move, h.move, tone_add, mul_comm (tone _ _ t), mul_smul, WOp.mul_smul]

variable [Engine] [TransportAPI] {v : Input θ}

/-- Ingredients to the elevation of a compensated variation. -/
structure Bell (i v : Input θ) (P : ℝ) (Z : Token) (g : ℝ) : Prop extends Chime i Z g where
  dm : i.DMotion v univ
  rates : v.r = 0
  shift : v.shift P = tone i.r g P • v
  silent (t : ℝ) : i.matchAt t (i.dlc v) 0
  edge : Edge i (duet i v Z) g

variable (hi : i.Motion univ) (hp : i.Prepared P)
include hθ hi

lemma Bell.clean_duet (h : Bell i v P Z g) (t) : Clean (duet i v Z) t :=
  (clean_dcenter hθ hi h.dm (mem_univ t)).add (h.toChime.clean (clean_center hθ hi trivial))

variable [SupportAPI] [AlignAPI] [LocatorAPI] [LiftAPI] [RowAPI] [FlashAPI] [FlowAPI]
include hp

lemma Bell.high_duet (h : Bell i v P Z g) :
    ∀ t, (duet i v Z t).On (High θ i.r (N θ)) := by
  refine elevate (G := Cusp.reserve θ (N θ)) hi hp (h.clean_duet hθ hi) h.edge
    (h.toChime.tune hp h.shift hθ) (fun t => ?_) hθ
  have a := pair_full hθ .univ hi h.dm (mem_univ t) h.rates (rootDenom i)
  have e : Indicial.apply i.r 0 i.center t = 0 := by simp [Indicial.apply]
  rw [script_congr _ _ (h.silent t), script_zero, e, add_zero] at a
  have c := fun s => clean_center hθ hi (mem_univ s)
  rw [duet, apply_add (clean_dcenter hθ hi h.dm trivial) (h.toChime.clean (c t)), h.toChime.apply c]
  have r := (deep hθ).large
  exact (relax a (by unfold reservePlus; linarith)).add
    (relax (height_mul (full_gain hθ .univ hi trivial _) (h.toChime.height t))
      (by linarith [burst_reserve hθ, h.lower]))

lemma Bell.clip (h : Bell i v P Z g) (n) (hn : Deep θ n) (tr t) :
    (i.dclip v n tr t + i.clip n tr t * i.r.move t Z).On (High θ i.r n) := by
  have a := relax (h.high_duet hθ hi hp t) (reserve_mono hn.le)
  have b := relax (trim_dcenter hθ hi.bright.valid hn v tr t) (show Cusp.reserve θ n ≤ _ by linarith [hn.large])
  have c := height_mul (trim_center hθ hi.bright.valid hn tr t) (h.toChime.height t)
  have u := a.sub (b.add (relax c (by linarith [hn.large, h.lower])))
  rw [WOp.sub_mul, duet, Pi.add_apply, escort, add_sub_add_comm, sub_sub_cancel, sub_sub_cancel] at u
  exact u

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cusp.Build
