module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Logs
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayWedgeRegularity
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayWedgePortable
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.AlmanacLoader
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take.SeamLoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetInterpolation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Probe

open scoped Names

open_stabilization_methods

/-!
# Regularity of actual probes

Choose one wedge for the chart and use individual-shot regularity in its
interior. High-order physical jets for *positive cube coefficients* there
are polynomial by the doubling argument in `Eliminate`. For the board
estimates through the tip we invoke the base-budget seam law after a
polynomial dilation.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Generic SmoothBranching.Generic.Waves
open SmoothBranching.Ultra Branching.Stab SmoothBranching.Stab Set Filter Topology Branching.Wedge SmoothBranching.Wedge Branching.EAlg SmoothBranching.EAlg Cal
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.Weyl.Fast

sb_fix_matrix

variable [Tracks] [Stage] [Cusp.Engine] [Gear.Climate]

structure Kit (e : Env) (s : Console e.θ) {n : ℕ} {B : Finset Meter} (R : ℝ)
    (a : Atelier e.θ n B) (M : Mold) where
  U : Set (Stab.View B)
  W : Set (Stab.View B)
  chart : a.Chart s R U W
  tuned : s.Tuned s.cmd.rack
  rendered : Rendered e false s.toShow
  nudge (p : Hy Page) : Near (𝓝 0) p → Port.Nudge e s.toShow (send a p).toShow
  room : Vocal s.toShow s.toTake M
  Q : ℝ
  pos : 0 < Q
  boxed : ∀ x ∈ U, tsupport (a.play x).tape ⊆ Page.box Q
  clears : ∀ p : Page, tsupport p ⊆ Page.box Q → Clears s.rates M.lo p

variable {e : Env} {s : Console e.θ} {n : ℕ} {B : Finset Meter}
  {R : ℝ} {a : Atelier e.θ n B} {M : Mold}

lemma makeKit [Wedge.StageAPI]
    (hs : Rendered e false s.toShow) (ht : s.Tuned s.cmd.rack)
    {U W} (hc : a.Chart s R U W)
    (hn : ∀ p : Hy Page, Near (𝓝 0) p → Port.Nudge e s.toShow (send a p).toShow) :
    ∀ᶠ hi in atTop, ∀ᶠ lo in atBot, ∀ ε > 0,
      ∃ M, Nonempty (Kit e s R a M) ∧ M.hi = hi ∧ M.lo = lo ∧
        M.rad < ε ∧ M.R < ε ∧ M.Tight s.ref ε ∧
        ∀ x, M.f x ≤ 2 → SmoothBranching.rad (sp x) < 0.122 := by
  obtain ⟨Q,hQ,hp⟩ := hc.primitives
  filter_upwards [hs.exists_vocal] with hi late
  have hw : s.rates.Weights := ht.aligned.valid.weights
  filter_upwards [late, clears_eventually hQ hw] with lo read clean
  intro ε he
  obtain ⟨M, hv, mh, ml, hh⟩ := read ε he
  refine ⟨M, ⟨U,W,hc,ht,hs,hn,hv,Q,hQ,?_,by rw [ml]; exact clean.self_of_nhds⟩, mh, ml, hh⟩
  intro x hx
  obtain ⟨q,hq,eq⟩ := hp x hx
  rw [← eq]
  exact (Page.tsupport_long ..).trans (closure_minimal hq (Page.isClosed_box _))

omit [Tracks] [Stage] [Cusp.Engine] [Gear.Climate] in
lemma nil_page {p : Hy Page} (hp : Near (𝓝 0) p) (j : ℕ) :
    p ≲g[Page.gauge j] 1 := by
  obtain ⟨C,_,h⟩ := (hp.map_nhds
    ((Weyl.size_withSeminorms _ _).continuous_seminorm j).continuousAt).bounded
  exact ⟨C, h.mono (fun hi => (le_abs_self _).trans hi.le), .const _⟩

namespace Kit

variable (k : Kit e s R a M) {p : Hy Page}

lemma inside (hp : Near (𝓝 0) p) : Ev ((p,0) ∈ k.U) :=
  (hp.prodMk (.const 0)).open k.chart.open_u k.chart.zero

include k

lemma near (hp : Near (𝓝 0) p) : s.Near (send a p).toTake :=
  (k.chart.close_zero (hp.prodMk (.const 0))).near

lemma rows (hp : Near (𝓝 0) p) : Ev (Row s.toTake (send a p).toTake) :=
  (k.inside hp).mono fun hx => by
    have h := row k.chart k.chart.zero hx
    rw [k.chart.play_zero] at h
    exact h

lemma rack (hp : Near (𝓝 0) p) :
    Ev ((send a p).tune s.cmd.rack = 0 ∧
      s.cmd.rack.Admit e.θ (send a p).P (send a p).k (send a p).I) :=
  (k.inside hp).mono fun hx => by
    rw [← (k.chart.cast _ hx).rack]
    exact ⟨(k.chart.air hx).tune_zero (k.chart.play_cold hx), (k.chart.air hx).admit⟩

lemma point (hp : Near (𝓝 0) p) :
    Shot.Boxed .base (Box.unit ∅) (send a p) :=
  k.chart.play_box (.of_forall (by simp [Box.dim, Box.unit]))
    ((k.inside hp).mono (fun hx _ _ => hx))
    ⟨fun j => (nil_page hp j).const_box (pg_valid j) _,
      GBound.const_box (gbound_ofNorm_iff.mpr (.const ‖(0 : Volts B)‖))
        (Ev.of_forall Gauge.ofNorm_valid) _⟩

lemma support (hp : Near (𝓝 0) p) : Ev (tsupport (send a p).tape ⊆ Page.box k.Q) :=
  (k.inside hp).mono fun hx => k.boxed _ hx

lemma clear (hp : Near (𝓝 0) p) : Ev (Clears (send a p).rates M.lo (send a p).tape) := by
  filter_upwards [k.rows hp, k.support hp] with _ r h
  rw [r.rates]
  exact k.clears _ h

lemma tape (hp : Near (𝓝 0) p) :
    Taped .base (send a p).rates M.lo 1 (fun _ => (send a p).tape) where
  box := ⟨k.Q,k.pos,(k.support hp).mono fun h _ => h⟩
  clears := (k.clear hp).mono fun h _ => h
  size j _ _ := by
    obtain ⟨r,he,hr⟩ := ((k.point hp).tape j).vertex (s := ∅) (.of_forall (fun [_] => Finset.empty_subset _))
    have h : Ev (|Weyl.size j (send a p).tape| ≤ |r|) :=
      he.mono fun hi => (abs_of_nonneg (apply_nonneg ..)).trans_le (hi.trans (le_abs_self _))
    change Weyl.size j (send a p).tape ≲[.base] 1
    ugrow [h, hr]

lemma vocal (hp : Near (𝓝 0) p) : Vocal s.toShow (send a p).toTake M where
  built := k.room.built
  west := k.room.west
  base := ⟨_, k.tuned, ((k.rows hp).and (k.rack hp)).mono fun h => ⟨h.1.off,h.2.1⟩⟩
  on := (k.rows hp).mono fun h => h.on
  near := k.near hp
  wires j := (k.room.wires j).congr ((k.rows hp).mono fun h => by rw [h.setup])
  tape := k.tape hp

lemma echo [PortableAPI] [Wedge.StageAPI] (hp : Near (𝓝 0) p) :
    Ev (let t := send a p; Vocal t.toShow t.toTake M) := by
  have hn := k.nudge p hp
  have he := k.rendered.port k.room.built hn ((k.rows hp).mono fun h => ⟨h.P,h.rates⟩)
  filter_upwards [he, hn.render, k.clear hp] with i hv hr hc
  exact hr.vocal hv hc

/-! ## Individual fields inside the wedge -/

variable {x : V 4} {y : Hy (V 4)}

lemma weights : s.rates.Weights := k.tuned.aligned.valid.weights

lemma slot_ok (t) : (s.frame t).OK := (k.tuned.aligned.good t).ok

lemma coord (hp : Near (𝓝 0) p) (hy : Near (𝓝 x) y) :
    Near (𝓝 (s.view.coord x)) ((send a p).view.coord y) := by
  have hf : Near (𝓝 (s.frame (x 0))) ((send a p).frame (y 0)) :=
    ((k.nudge _ hp).frame (x 0) trivial).tendsto.comp (hy.apply 0).index_pair
  exact (hf.prodMk (hy.map_nhds continuous_sp.continuousAt)).map_nhds
    (Frame.Slot.cd_inv (k := 0) contDiffAt_fst contDiffAt_snd (k.slot_ok _)).continuousAt

lemma persist (hp : Near (𝓝 0) p) (hx : x ∈ M.D s.view 2 2) (hy : Near (𝓝 x) y) :
    Ev (y ∈ M.D (send a p).view 2 2) := by
  obtain ⟨hx, hv⟩ := (M.mem_D ..).mp hx
  have hcap : Ev (y ∈ M.cap 2) :=
    (hy.map_nhds k.room.built.smooth.continuous.continuousAt).ev_lt (.const _) hx
  have hc := k.coord hp hy
  rcases lt_or_ge M.rad ‖s.view.coord x‖ with gt | le
  · filter_upwards [hcap, (Near.const _).ev_lt hc.norm gt] with _ h gt
    exact (M.mem_D ..).mpr ⟨h, fun le => (gt.not_ge le).elim⟩
  have hd : 0 ≤ M.δ := by
    rw [k.room.built.δ]; exact mul_nonneg (by norm_num) (Frame.common_pos _).le
  have hr : Near (𝓝 (s.view.ρ x)) ((send a p).view.ρ y) :=
    ((k.nudge _ hp).rates.prodMk (hc.map_nhds continuous_sp.continuousAt)).map_nhds
      (k.weights.continuousAt_rho _)
  have hm := hr.mul ((Near.const (M.hi+2)).sub
    (hr.map_nhds (continuousAt_id.rpow_const (.inr hd))))
  filter_upwards [hcap, (hc.apply 0).ev_lt hm (hv le)] with _ h h'
  exact (M.mem_D ..).mpr ⟨h, fun _ => h'⟩

lemma zero : send a 0 = ⟨s,0,0⟩ := send_zero k.chart.toBasic

lemma open_D : IsOpen (M.D s.view 2 2) :=
  isOpen_iff_mem_nhds.mpr fun _ hx =>
    eventually_iff_near.mpr fun _ hy => by
      simpa only [k.zero] using! k.persist (.const 0) hx hy

lemma away (hx : x ∈ M.D s.view 2 2) : 0 < ‖s.view.coord x‖ := by
  rw [norm_pos_iff]
  intro hz
  have h := ((M.mem_D ..).mp hx).2 (by rw [hz,norm_zero]; exact k.room.built.rad_pos.le)
  simp [Wedge.View.v, Wedge.View.ρ, hz] at h

lemma allJet [RegularityAPI] (hp : Near (𝓝 0) p)
    (hx : x ∈ M.D s.view 2 2) (hy : Near (𝓝 x) y) :
    AllJetAt .base 1 (send a p).u.uncurry y := by
  apply (k.vocal hp).sounds.away.jet_coord (k.persist hp hx hy)
  obtain ⟨c,hc,hx⟩ := exists_between (k.away hx)
  have h := (Near.const c).ev_lt (k.coord hp hy).norm hx
  ugrow [hc,h]

lemma smooth [PortableAPI] [Wedge.StageAPI] [RegularityAPI]
    (hp : Near (𝓝 0) p) (hx : x ∈ M.D s.view 2 2) (hy : Near (𝓝 x) y) :
    Ev (ContDiffAt ℝ ∞ (send a p).u.uncurry y) := by
  filter_upwards [k.echo hp, k.persist hp hx hy] with i hv hd
  exact hv.sounds.away.std_contDiffAt hd

/-! ## Boost to positive cube coefficients -/

open SmoothBranching.Generic.Waves.Eliminate

omit k [Tracks] [Stage] [Cusp.Engine] [Gear.Climate] in
lemma coeff_ground (b : Box) (S) (u : Cu Field) (y : V 4) :
    (b.coeff S u).uncurry y = b.coeff S (u.uncurry y) := by
  simp only [Ground.uncurry, Box.coeff, Pi.smul_apply, cdif_apply]

lemma calm (y : Hy (V 4)) {t : Hy ℝ} (ht : Ev (0 < t)) (hs : t ≺[poly] 1) :
    Calm (PageOK R) t (fun p => (send a p).u.uncurry y) := by
  obtain ⟨b,hb⟩ : ∃ b : Hy Box, Ev (b.axes = three ∧ b.len = fun _ => t) := by
    apply (ev_exists (P := fun b : Box => b.axes = three ∧ b.len = fun _ => t)).mp
    have he : Ev (t < 1) := by ugrow [hs]
    filter_upwards [ht,he] with i hi he
    exact ⟨⟨_,_,fun _ => hi,fun _ => he.le⟩,rfl,rfl⟩
  have ha := hb.mono fun h => h.1
  have hl := hb.mono fun h => h.2
  apply Calm.of_box hl
  intro u v w hu hv hw S hS
  have hd : Ev (b.dim ≤ 6) := ha.mono fun h => by rw [Box.dim,h]; decide
  obtain ⟨r,he,hr⟩ := (send_boxed k.chart hd (jump_message hs ha hl hu hv hw)).u.coeff
    (s := S) (ha.mono fun h => by rw [h]; exact hS)
  unfold Modest
  refine gbound_ofNorm_iff.mp ?_
  refine ⟨r,he.mono (fun h => ?_),hr⟩
  dsimp only
  rw [← coeff_ground b S (send a (jump t u v w)).u y]
  exact Ground.Iso_eval h (t := y 0) trivial (sp y)

lemma high [RegularityAPI] {l r : Hy Single} (hl : PageOK R l.1) (hr : PageOK R r.1)
    (hx : x ∈ M.D s.view 2 2) (hy : Near (𝓝 x) y) {S} (hS : S ⊆ two) :
    AllJetAt poly 1 (coef S (send a (pages l r)).u.uncurry) y := by
  let F := fun p => (send a p).u.uncurry
  have hb : ∀ t : Hy ℝ, t ≺[poly] 1 → ∀ u : Hy Page, PageOK R u → ∀ z, Generic.Close z y →
      AllJetAt poly 1 (F (t • u)) z := by
    intro t ht u hu z hz
    have h : Near (𝓝 x) z := by
      apply hy.trans_dist
      rw [Near, Metric.tendsto_nhds]
      intro ε hε
      change Ev (dist (dist y z) 0 < ε)
      have he : Ev (‖z-y‖ < ε) := by unfold Generic.Close at hz; ugrow [hz,hε]
      exact he.mono fun hi => by
        rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg dist_nonneg, dist_comm, dist_eq_norm]
        exact hi
    exact (k.allJet (hu.near ht) hx h).mono_budget poly.base_le
  have gain {u v : Hy Page} := boost (PageOK R) F (fun _ _ => PageOK.add) hb (fun _ h ht z _ => k.calm z h ht)
    (u := u) (v := v)
  change AllJetAt poly 1 (coef S (F (pages l r))) y
  rcases axes_cases hS with rfl|rfl|rfl|rfl
  · simp only [coef_empty]
    change AllJetAt poly 1 (F (vertex ∅ (pages l r))) y
    simp only [pages_root]
    exact (k.allJet (.const 0) hx hy).mono_budget poly.base_le
  · exact (gain hl hr).1.congr (.of_forall (EventuallyEq.of_eq (send_coeffs F _ _).1))
  · exact (gain hr hl).1.congr (.of_forall (EventuallyEq.of_eq (send_coeffs F _ _).2.1))
  · exact (gain hl hr).2.congr (.of_forall (EventuallyEq.of_eq (send_coeffs F _ _).2.2))

end Kit

/-! ## Desk estimates by dilation -/

section
omit [Stage] [Cusp.Engine] [Gear.Climate]

variable {θ : Turf} {P : ℝ} {h : ℕ}

lemma price_poly {τ : Hy (Take θ)} (v : Take.Priced .base P τ h) :
    Take.Priced poly P τ h where
  period := v.period
  venue := v.venue
  desk haz ha hj hR := by
    obtain ⟨m,hm,e⟩ := v.desk haz ha hj hR
    exact ⟨m,hm.mono poly.base_le,e⟩
  ice := by
    obtain ⟨i,m,hm,e⟩ := v.ice
    exact ⟨i,m,hm.mono poly.base_le,e⟩

variable [StateAPI]

lemma desk_undilate {τ : Cu (Take θ)} {b : Box} {fb : Bool} {L a z j r m : ℝ}
    (hl : 1 ≤ L) (h : Take.DeskBox P (b.dilate L) τ fb a z j r m) :
    Take.DeskBox P b τ fb a z j r (L^b.dim * m) where
  nonneg := mul_nonneg (pow_nonneg (zero_le_one.trans hl) _) h.nonneg
  bound hs hd hx := by
    have mono := fun i (_ : i ∈ (b.dilate L).axes) => b.len_dilate_ge hl i
    obtain ⟨hb,hx⟩ := h.bound hs (volume_valid.box_grow hd Subset.rfl mono)
      (st_valid.box_grow hx Subset.rfl mono)
    rw [mul_assoc]
    exact ⟨Body.volume_valid.box_undilate hb hl, fun t ht => st_valid.box_undilate (hx t ht) hl⟩

lemma undilate {τ : HC (Take θ)} {L : Hy ℝ} (hl : Ev (1 ≤ L)) (hs : L ≲[poly] 1)
    (v : Take.Board .base P ((box two).dilate L) τ h) :
    Take.Board poly P (box two) τ h where
  dim := v.dim
  price S hS := price_poly (v.price S hS)
  deskBox haz ha hj hr := by
    obtain ⟨m,hm,e⟩ := v.deskBox haz ha hj hr
    refine ⟨L^two.card * m, ?_, (hl.and e).mono fun h => desk_undilate h.1 h.2⟩
    rw [show two.card = 2 from by decide]
    ugrow [hs,hm]

end

section
omit [Tracks] [Stage] [Cusp.Engine] [Gear.Climate]

/-- Sufficiently large polynomial dilation factors. -/
def Wide (P : Hy ℝ → Prop) : Prop :=
  ∃ A : Hy ℝ, A ≲[poly] 1 ∧ ∀ L : Hy ℝ, Ev (1 ≤ L) → Ev (A ≤ L) → P L

lemma Wide.and {P Q} (hp : Wide P) (hq : Wide Q) : Wide (fun l => P l ∧ Q l) := by
  obtain ⟨a,ha,h⟩ := hp
  obtain ⟨b,hb,g⟩ := hq
  refine ⟨max a b, ?_, fun l pos hi =>
    ⟨h l pos (hi.mono fun w => le_trans (le_max_left ..) w),
     g l pos (hi.mono fun w => le_trans (le_max_right ..) w)⟩⟩
  exact ha.max hb

lemma Wide.exists {P} (hp : Wide P) : ∃ L : Hy ℝ, Ev (1 ≤ L) ∧ L ≲[poly] 1 ∧ P L :=
  let ⟨a,ha,h⟩ := hp
  have hpos : Ev (1 ≤ max a 1) := .of_forall (le_max_right ..)
  ⟨max a 1,hpos,ha.max .rfl,h _ hpos (.of_forall (le_max_left ..))⟩

lemma wide {E : Type*} [AddCommGroup E] [Module ℝ E] {g : Gauge E} (hg : g.Valid)
    {x : HC E} (hx : x ≲g[poly, g.box (box two)] 1)
    (hv : ∀ t : Hy (Finset ℕ), vertex t x ≲g[g] 1) :
    Wide (fun l => x ≲g[g.box ((box two).dilate l)] 1) := by
  obtain ⟨a,he,ha⟩ := hx
  refine ⟨a,ha,fun l hp hl => GBound.box_dilate ?_ (Ev.of_forall hg) ?_ hp (fun t _ => hv t)⟩
  · exact ⟨_, (he.and hl).mono (fun h => (hg.box _).mono h.1 (by rw [one_mul]; exact h.2)), .rfl⟩
  · exact Budget.PowClosed.const two.card

end

section
omit [Tracks] [Stage] [Gear.Climate]

omit [Cusp.Engine] in
lemma profile {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Ground E}
    {n : ℕ∞} (h : Ha.Profile ⊤ f) : Ha.Profile n f :=
  ⟨h.cd.of_le (WithTop.coe_le_coe.mpr le_top), h.per⟩

lemma live {θ : Turf} {τ : Take θ} (h : τ.On) {n} : τ.Live n := by
  have a := h.studio.setup.smooth
  have b := h.studio.paint
  refine { h.toLive with studio := { h.studio with
    setup := { h.studio.setup with smooth := ?_ }
    paint := ⟨profile b.dell, profile b.lam, profile b.recv, profile b.send⟩ }}
  exact ⟨profile a.localS, fun _ => profile (a.recvX _), fun _ => profile (a.sendX _),
    fun _ => profile (a.recvC _), fun _ => profile (a.sendC _),
    fun _ => profile (a.recvA _), fun _ => profile (a.sendA _)⟩

omit [Cusp.Engine] in
lemma ink {p : Cu Page} {b : Box} {j : ℕ} {c : ℝ}
    (h : (Page.gauge j).box b p c) {Q : ℝ} (hs : b.At (tsupport p ⊆ Page.box Q)) :
    (Page.ink j Q).box b p c :=
  let ⟨_,hi⟩ := (Page.ink_valid j Q).box_mem_iff (b := b) (x := p) |>.mpr
    (fun _ ht => Page.ink_mem.mpr (fun _ hx => (hs ht (subset_closure hx)).1))
  fun f hf => ⟨(hi f hf).1, h f hf⟩

end

namespace Kit

variable (k : Kit e s R a M)
include k

lemma valid : e.θ.Valid := k.tuned.valid

lemma check [FamiliarAPI] {p : Hy Page} (hp : Near (𝓝 0) p)
    {q : Props} {c : ℝ} (h : s.Loaded s.cmd.rack q c) :
    Ev (CheckB q (send a p).toTake c) :=
  h.check ⟨(k.near hp).familiar k.valid, live k.tuned.toPlaying,
      (k.rows hp).mono fun r => live r.on⟩
    ((k.rack hp).mono fun h => h.2) (.inl ((k.rows hp).mono fun h => h.off))

lemma wideBoard [FamiliarAPI] [LoaderAPI] [Take.Loom] (p : HC Page)
    (hp : ∀ t : Hy (Finset ℕ), Near (𝓝 0) (vertex t p))
    {b : Hy Box} (hd : Ev (b.dim ≤ 10))
    (hu : (send a p).u ≲g[(Ground.Iso (e.θ.S - 100) univ).box b] 1)
    (hs : (send a p).slots ≲g[(Gauge.ofNorm.cube e.θ.pitch univ).box b] 1)
    (hr : (send a p).rem ≲g[(Ground.Wave e.θ.crown univ).box b] 1)
    (ht : (send a p).tape ≲g[(Page.gauge (e.θ.S ^ 4)).box b] 1) :
    Take.Board .base s.P b (send a p).toTake e.θ.roof := by
  obtain ⟨q,c,h⟩ := k.tuned.toMellow.exists_loaded (live k.tuned.toPlaying)
  let τ : HC (Take e.θ) := (send a p).toTake

  have ha : Ev (∀ t, Row s.toTake (vertex t τ) ∧ CheckB q (vertex t τ) c ∧
      tsupport (vertex t τ).tape ⊆ Page.box k.Q) :=
    ev_forall.mpr fun t => (k.rows (hp t)).and ((k.check (hp t) h).and (k.support (hp t)))
  have hv := k.valid
  have d : 10 ≤ e.θ.B := by upar at hv.tower
  have loss : e.θ.sound ≤ e.θ.S - 100 := by unfold Turf.sound; upar at hv.tower
  have u : τ.u ≲g[(Ground.Iso e.θ.sound univ).box b] 1 :=
    hu.map (.of_forall (fun _ h f hf => Ground.Iso_of_le (h f hf) loss))
  refine Take.Loom.board (p := q) (σ := τ) ?_ hd
    (ha.mono fun w _ _ => (w bits).1.P) u hs hr
  refine Take.Loom.build k.tuned.toPlaying ⟨_,h.base⟩ (hd.mono fun i => i.trans d) k.pos
    (fun t _ => k.near (hp t)) (ha.mono fun w _ _ => (w bits).1.on.toBasic)
    (ha.mono fun w _ _ => (w bits).2.1) (ha.mono fun w => ⟨0,0,fun _ _ => .inl (w bits).1.off⟩)
    ?_ ?_ u hs ?_ ?_
  · refine GBound.box_congr (GBound.const_box (gbound_ofNorm_iff.mpr (.const ‖(0:ℝ)‖))
      (Ev.of_forall Gauge.ofNorm_valid) _) (ha.mono fun w _ _ => ?_)
    have : τ.k = 0 := (w bits).1.off
    dsimp only; rw [this,inv_zero]
  · let : AddCommGroup (ℕ → Ground Ha.Setup.Wire) := inferInstance
    refine GBound.box_congr (x := s.setup.wires) ?_
      (ha.mono fun w _ _ => congrArg Ha.Setup.wires (w bits).1.setup.symm)
    refine GBound.const_box (k.room.wires _) ?_ _
    exact Ev.of_forall (Gauge.pi_valid fun _ => Ground.Iso_valid)
  · exact GBound.box_congr (GBound.const_box (gbound_ofNorm_iff.mpr (.const ‖s.rates‖))
      (Ev.of_forall Gauge.ofNorm_valid) _) (ha.mono fun w _ _ => (w bits).1.rates.symm)
  · exact ht.map (ha.mono fun w _ h => ink h (fun _ _ => (w bits).2.2))

theorem board [FamiliarAPI] [LoaderAPI] [Take.Loom] [StateAPI]
    (p : HC Page) (hp : Message (box two) 0 p) :
    Take.Board poly s.P (box two) (send a p).toTake e.θ.roof := by
  have hd : Ev ((box two).dim ≤ 6) := .of_forall (by intro; change two.card ≤ 6; decide)
  have H := send_boxed k.chart hd hp
  have V := fun t => k.point (hp.near t)
  have m : Ev (∅ ⊆ (Box.unit ∅).axes) := .of_forall (by intro; exact Finset.empty_subset _)
  have w₁ := wide Ground.Iso_valid H.u (fun t => (V t).u.vertex m)
  have w₂ := wide (Gauge.ofNorm_valid.cube _ _) H.slots (fun t => (V t).slots.vertex m)
  have w₃ := wide Ground.Wave_valid H.rem (fun t => (V t).rem.vertex m)
  have w₄ := wide (Page.gauge_valid _) (H.tape (e.θ.S ^ 4)) (fun t => ((V t).tape _).vertex m)
  obtain ⟨L,hl,hs,u,v,r,t⟩ := (w₁.and (w₂.and (w₃.and w₄))).exists
  exact undilate hl hs (k.wideBoard p hp.near (hd.mono fun i => i.trans (by decide)) u v r t)

end Kit

/-! ## Nonlinear decoding on a positive face -/

namespace Edge

omit [Tracks] [Stage] [Cusp.Engine] [Gear.Climate]

variable {X E F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Positive (n : ℕ) (u : HC (X → E)) (x : Hy X) (d : Hy ℝ) : Prop where
  vertex (t : Finset ℕ) : t ⊆ two → JetAt .base n 1 (vertex t u) x
  coef (t : Finset ℕ) : t ⊆ two → t.Nonempty → JetAt poly n d (coef t u) x

def slope [UIdx] (a b : E) : E := step⁻¹ • (a-b)

variable [ProperSpace E] [CompleteSpace F]
variable {u v : Hy (X → E)} {x : Hy X} {d : Hy ℝ} {k : ℕ} {f : E → F}

omit [CompleteSpace F] in
lemma loc (hf : ContDiff ℝ ∞ f) (hu : JetAt .base k 1 u x) :
    JetAt .base k 1 (fun y => f (u y)) x := by
  obtain ⟨r,_,h⟩ := Budget.bound_base.mp hu.val
  refine hu.comp_left (.of_compact (isCompact_closedBall 0 r)
    (fun _ _ => hf.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) ?_) (.const _)
  exact h.mono fun hi => by simpa [Metric.mem_closedBall] using hi

omit [ProperSpace E] [CompleteSpace F] in
lemma smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (chord f) :=
  contDiff_iff_contDiffAt.mpr fun (_,_) => contDiffAt_chord
    (fun _ _ => by simpa using hf.contDiffAt) (by simp)

omit [ProperSpace E] in
lemma eq [UIdx] (hf : ContDiff ℝ ∞ f) (a b : E) :
    slope (f a) (f b) = chord f (a,b) (slope a b) := by
  unfold slope
  rw [map_smul, chord_apply_sub (fun _ _ => hf.contDiffAt.of_le (by simp))]

lemma once (hf : ContDiff ℝ ∞ f) (hu : JetAt .base k 1 u x) (hv : JetAt .base k 1 v x)
    (h : JetAt poly k d (fun y => slope (u y) (v y)) x) :
    JetAt poly k d (fun y => slope (f (u y)) (f (v y))) x := by
  have w := (loc (smooth hf) (hu.prodMk hv)).mono_budget poly.base_le
  simp only [eq, hf]
  simpa only [one_mul] using w.clm_apply h (.const _)

omit [ProperSpace E] in
lemma twice_eq [UIdx] (hf : ContDiff ℝ ∞ f) (a b c d : E) :
    slope (slope (f a) (f b)) (slope (f c) (f d)) =
    chord f (a,b) (slope (slope a b) (slope c d)) +
      slope (chord f (a,b)) (chord f (c,d)) (slope c d) := by
  rw [eq hf a, eq hf c]
  simp only [slope, map_smul, map_sub, smul_apply,
    sub_apply, smul_sub]
  abel

omit [ProperSpace E] in
lemma swap [UIdx] (a b c d : E) :
    slope a c = step • slope (slope a b) (slope c d) + slope b d := by
  rw [slope, slope, smul_inv_smul₀ step_pos.ne']
  simp only [slope, smul_sub]
  abel

omit [ProperSpace E] [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma single [UIdx] (q : Cu (X → E)) (i : ℕ) :
    coef {i} q = fun y => slope (vertex {i} q y) (vertex ∅ q y) := by
  funext; simp [coef_eq,cdif_singleton,slope]

omit [ProperSpace E] [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma pair [UIdx] (q : Cu (X → E)) :
    coef two q = fun y => slope (slope (vertex two q y) (vertex {0} q y))
      (slope (vertex {1} q y) (vertex ∅ q y)) := by
  funext; simp [coef_eq,two,cdif_insert,cdif_singleton,cshift,vertex,slope,
    ← smul_sub,smul_smul,sq]
  congr 1
  congr 5
  decide

lemma twice (hf : ContDiff ℝ ∞ f) (hd : d ≲[poly] 1) {a b c o : Hy (X → E)}
    (ha : JetAt .base k 1 a x) (hb : JetAt .base k 1 b x)
    (hc : JetAt .base k 1 c x) (ho : JetAt .base k 1 o x)
    (h₁ : JetAt poly k d (fun y => slope (b y) (o y)) x)
    (h₂ : JetAt poly k d (fun y => slope (c y) (o y)) x)
    (h : JetAt poly k d (fun y => slope (slope (a y) (b y)) (slope (c y) (o y))) x) :
    JetAt poly k d (fun y =>
      slope (slope (f (a y)) (f (b y))) (slope (f (c y)) (f (o y)))) x := by
  have w := (loc (smooth hf) (ha.prodMk hb)).mono_budget poly.base_le
  have h₃ : JetAt poly k d (fun y => slope (a y) (c y)) x := by
    have hs : step ≲[poly] 1 := by ugrow [step_tiny]
    have r := h.const_smul hs
    simp only [one_mul] at r
    exact (r.add h₁).congr (.of_forall (Eventually.of_forall fun y => swap ..))
  simp only [twice_eq, hf]
  have g := once (smooth hf) (ha.prodMk hb) (hc.prodMk ho) (h₃.prodMk h₁)
  simpa only [one_mul] using
    (w.clm_apply h (.const _)).add ((g.mono hd).clm_apply h₂ (.const _))

lemma Positive.comp {q : HC (X → E)} (hp : Positive k q x d) (hd : d ≲[poly] 1)
    (hf : ContDiff ℝ ∞ f) :
    Positive k (fun y => f (q y)) x d where
  vertex t ht := loc hf (hp.vertex t ht)
  coef t ht hn := by
    have hb : {0} ⊆ two := by decide
    have hc : {1} ⊆ two := by decide
    have b := hp.vertex _ hb
    have c := hp.vertex _ hc
    have o := hp.vertex ∅ (Finset.empty_subset _)
    have h₁ := hp.coef _ hb (by simp)
    have h₂ := hp.coef _ hc (by simp)
    have h := hp.coef two Subset.rfl (by decide)
    simp only [single,pair] at h₁ h₂ h
    rcases axes_cases ht with rfl|rfl|rfl|rfl
    · simp at hn
    · simp only [single]
      exact once hf b o h₁
    · simp only [single]
      exact once hf c o h₂
    · simp only [pair]
      exact twice hf hd (hp.vertex two Subset.rfl) b c o h₁ h₂ h

end Edge

/-! ## Local all-order controls -/

section
open SmoothBranching.Ultra.Extensions
omit [Tracks] [Stage] [Cusp.Engine] [Gear.Climate]
open SmoothBranching.Distr

variable {X E F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Nice (b : Budget) (f : Hy (X → E)) (x : Hy X) : Prop where
  smooth : Ev (ContDiffAt ℝ ∞ f x)
  jet : AllJetAt b 1 f x

variable {f g : Hy (X → E)} {b : Budget} {x : Hy X}

lemma Nice.add (hf : Nice b f x) (hg : Nice b g x) : Nice b (f+g) x :=
  ⟨(hf.smooth.and hg.smooth).mono (fun h => h.1.add h.2),hf.jet.add hg.jet⟩

lemma Nice.sub (hf : Nice b f x) (hg : Nice b g x) : Nice b (f-g) x :=
  ⟨(hf.smooth.and hg.smooth).mono (fun h => h.1.sub h.2),hf.jet.sub hg.jet⟩

lemma Nice.congr (hf : Nice b f x) (h : Ev (g =ᶠ[𝓝 x] f)) : Nice b g x :=
  ⟨(hf.smooth.and h).mono (fun h => h.1.congr_of_eventuallyEq h.2),hf.jet.congr h⟩

lemma Nice.map (hf : Nice b f x) (L : E →L[ℝ] F) : Nice b (fun y => L (f y)) x :=
  ⟨hf.smooth.mono (fun h => L.contDiff.comp_contDiffAt x h),
    by simpa only [one_mul] using hf.jet.clm_comp (L := L) (.const _)⟩

variable {x : X} {U : Set X}

lemma nice_CB_ball {r : ℝ} (hr : 0 < r)
    (h : ∀ z : Hy X, Ev (z ∈ Metric.closedBall x r) → Nice b f z) :
    CB b f x 1 := by
  refine ⟨⟨Metric.ball x r, Metric.ball_mem_nhds _ hr, ?_⟩, Metric.closedBall x r,
    Metric.closedBall_mem_nhds _ hr,fun y hy i => ((h y hy).jet i).bound⟩
  have s : Ev (∀ z ∈ Metric.closedBall x r, ContDiffAt ℝ ∞ f z) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => (h z hz).smooth
  exact s.mono fun hi z hz =>
    (Metric.isOpen_ball.eventually_mem hz).mono fun w hw => hi w (Metric.ball_subset_closedBall hw)

lemma nice_CB [ProperSpace X] (hU : U ∈ 𝓝 x)
    (h : ∀ y ∈ U, ∀ z : Hy X, Near (𝓝 y) z → Nice b f z) : CB b f x 1 :=
  let ⟨_,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  nice_CB_ball hr fun _ hz =>
    let ⟨_,hy,g⟩ := (isCompact_closedBall _ _).exists_near hz; h _ (hs hy) _ g

lemma improved {r : ℝ} (hr : 0 < r)
    (h : ∀ z : Hy X, Ev (z ∈ Metric.closedBall x r) → AllJetAt poly 1 f z ∧ ‖f z‖ ≺[poly] 1) :
    ∃ d : Hy ℝ, d ≺[poly] 1 ∧ ∀ z : Hy X, Ev (z ∈ Metric.closedBall x r) →
      AllJetAt poly d f z := by
  obtain ⟨δ,ht,hp,ha⟩ := poly.uniform_little (· ∈ Metric.closedBall x r)
    (fun z => ‖f z‖) 1 (fun z hz => by change ‖f z‖ ≺₀[poly] 1; ugrow [(h z hz).2])
  have hv : ∀ z : Hy X, Ev (z ∈ Metric.closedBall x r) → ‖f z‖ ≲[poly] 1 * δ :=
    fun z hz => Budget.Bound.of_abs_le (by
      filter_upwards [ha,hz] with i ha hz
      simpa using (ha z hz).trans (le_abs_self _))
  refine ⟨1 * δ ^ (1/2:ℝ), ?_, fun z hz =>
    ((InterpCone.of_closedBall hz).scale (by ugrow [hr])).all_gain hv (fun _ h' => (h _ h').1)
      (hp.mono fun hi => hi.le) (by norm_num) (by norm_num)⟩
  simp only [one_mul, ← Real.sqrt_eq_rpow]
  ugrow [ht,hp]

variable [ProperSpace X]

lemma nice_silent (hU : U ∈ 𝓝 x)
    (h : ∀ y ∈ U, ∀ z : Hy X, Near (𝓝 y) z → Nice poly f z ∧ ‖f z‖ ≺[poly] 1) :
    ∃ d : Hy ℝ, d ≺[poly] 1 ∧ CB poly f x d := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  obtain ⟨d,hd,gain⟩ := improved (x := x) (f := f) hr (fun _ hz =>
    let ⟨_,hy,he⟩ := (isCompact_closedBall _ _).exists_near hz
    let ⟨hn,ht⟩ := h _ (hs hy) _ he; ⟨hn.jet,ht⟩)
  exact ⟨d,hd,(nice_CB hU (fun y hy _ hz => (h y hy _ hz).1)).hsm,
    _,Metric.closedBall_mem_nhds x hr,fun _ hz i => (gain _ hz i).bound⟩

lemma nice_transfer (hU : U ∈ 𝓝 x)
    (h : ∀ y ∈ U, ∀ z : Hy X, Near (𝓝 y) z →
      Nice poly f z ∧ AllJetAt .base 1 g z ∧ Generic.Close (f z) (g z)) :
    CB .base f x 1 := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  have H := fun (z : Hy X) (hz : Ev (z ∈ Metric.closedBall x r)) =>
    let ⟨_,hy,he⟩ := (isCompact_closedBall _ _).exists_near hz; h _ (hs hy) z he
  obtain ⟨d,hd,gain⟩ := improved (x := x) (f := f-g) hr (fun _ hz =>
    let ⟨hn,hb,ht⟩ := H _ hz; ⟨hn.jet.sub (hb.mono_budget poly.base_le),ht⟩)
  refine nice_CB_ball hr fun z hz => ⟨(H z hz).1.smooth, fun i => ?_⟩
  have hi := gain z hz i
  have bi : JetAt .base i 1 (fun y => f y - g y) z :=
    ⟨hi.cd, by change jnorm i (f-g) z ≲[.base] 1; ugrow [hi.bound,hd]⟩
  simpa only [sub_add_cancel] using bi.add ((H z hz).2.1 i)

omit [ProperSpace X]
variable {x : Hy X} {j k : ℕ}

def Still (k : ℕ) (f : Hy (X → E)) (x : Hy X) : Prop :=
  ∃ d : Hy ℝ, d ≺[poly] 1 ∧ JetAt poly k d f x

lemma still_iff :
    Still k f x ↔ Ev (ContDiffAt ℝ k f x) ∧ jnorm k f x ≺[poly] 1 :=
  ⟨fun ⟨_,ht,h⟩ => ⟨h.cd,by ugrow [ht,h.bound]⟩,
    fun ⟨hc,ht⟩ => ⟨_,ht,hc,.rfl⟩⟩

lemma Still.zero : Still k (fun _ => (0:E)) x :=
  ⟨0,by ugrow [],JetAt.zero⟩

lemma Still.of_le (h : Still k f x) (hj : j ≤ k) : Still j f x :=
  let ⟨_,ht,h⟩ := h; ⟨_,ht,h.of_le (.of_forall hj)⟩

lemma Still.congr (h : Still k f x) (he : Ev (g =ᶠ[𝓝 x] f)) : Still k g x :=
  let ⟨_,ht,h⟩ := h; ⟨_,ht,h.congr he⟩

lemma Still.val (h : Still k f x) : ‖f x‖ ≺[poly] 1 :=
  let ⟨_,ht,h⟩ := h; by ugrow [ht,h.val]

lemma both {c d : Hy ℝ} (hc : c ≺[poly] 1) (hd : d ≺[poly] 1) :
    ∃ e : Hy ℝ, e ≺[poly] 1 ∧ c ≲[poly] e ∧ d ≲[poly] e := by
  refine ⟨|c| + |d|,?_,?_,?_⟩ <;> ugrow [hc,hd]

lemma Still.add (hf : Still k f x) (hg : Still k g x) : Still k (f+g) x :=
  let ⟨_,ht,h⟩ := hf
  let ⟨_,hs,g⟩ := hg
  let ⟨_,hw,hl,hr⟩ := both ht hs
  ⟨_,hw,(h.mono hl).add (g.mono hr)⟩

lemma Still.map (hf : Still k f x) (L : E →L[ℝ] F) : Still k (fun y => L (f y)) x :=
  let ⟨_,ht,h⟩ := hf
  ⟨_,ht, by simpa only [one_mul] using h.clm_comp (L := L) (.const _)⟩

lemma Still.smul (hf : Still k f x) {c : Hy ℝ} (hc : c ≲[poly] 1) :
    Still k (c • f) x :=
  let ⟨_,ht,h⟩ := hf
  ⟨_,ht, by simpa only [one_mul] using! h.const_smul hc⟩

lemma still_sum {ι : Type} {f : Hy (ι → X → E)} {s : Finset ι}
    (h : ∀ i ∈ s, Still k (f i) x) : Still k (∑ i ∈ s, f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Still.zero
  | @insert i _ hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun _ hm => h _ (Finset.mem_insert_of_mem hm))

end

/-! ## One cube, before and after comparison -/

open SmoothBranching.Bichar EAlg.Reduced

section
omit [Tracks] [Stage] [Cusp.Engine] [Gear.Climate]
variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma smooth_coef [UIdx] {u : Cu (X → E)} {x : X} (h : ∀ t, ContDiffAt ℝ ∞ (vertex t u) x)
    {t} (ht : t ⊆ two) : ContDiffAt ℝ ∞ (coef t u) x := by
  have hs {f g : X → E} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
      ContDiffAt ℝ ∞ (fun y => Edge.slope (f y) (g y)) x :=
    contDiffAt_const.smul (hf.sub hg)
  rcases axes_cases ht with rfl|rfl|rfl|rfl
  · rw [coef_empty]; exact h _
  · rw [Edge.single]; exact hs (h _) (h _)
  · rw [Edge.single]; exact hs (h _) (h _)
  · rw [Edge.pair]; exact hs (hs (h _) (h _)) (hs (h _) (h _))

lemma edge_jet {j : ℕ} {x : Hy X} {u : HC (X → E)}
    (h : Edge.Positive j u x 1) {t} (ht : t ⊆ two) : JetAt poly j 1 (coef t u) x := by
  rcases Finset.eq_empty_or_nonempty t with rfl|hne
  · simp only [coef_empty]
    exact (h.vertex ∅ ht).mono_budget poly.base_le
  · exact h.coef t ht hne

lemma decode_smooth : ContDiff ℝ ∞ decode :=
  contDiff_iff_contDiffAt.mpr fun _ => decode_cd contDiffAt_id

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma coef_app [UIdx] (u : Cu (X → E)) (t : Finset ℕ) (x : X) :
    coef t u x = coef t (u x) := by simp only [coef_eq, Pi.smul_apply, cdif_apply]

lemma coef_uncurry [UIdx] (u : Cu Field) (t : Finset ℕ) :
    coef t u.uncurry = (coef t u).uncurry := by
  funext x
  rw [coef_app]
  exact (Kit.coeff_ground (box t) t u x).symm

lemma iso_jet {b : Budget} {m j : ℕ} (hj : j+1 ≤ m) {u : Hy Field}
    (hu : u ≲g[b, Ground.Iso m univ] 1) (x : Hy (V 4)) :
    JetAt b j 1 u.uncurry x := by
  obtain ⟨_,he,hr⟩ := hu
  refine JetAt.of_bound hr (he.mono fun h => ?_)
  have h := Ground.Iso_of_le h hj
  exact ⟨(Ground.Iso_class h isOpen_univ).at trivial, Ground.Iso_jnorm h isOpen_univ trivial⟩

def West (x : V 4) : Prop := rad (sp x) < 0.133

lemma west_nhds {x} (hx : West x) : {y | West y} ∈ 𝓝 x :=
  (isOpen_lt (continuous_rad.comp continuous_sp) continuous_const).mem_nhds hx

variable {θ : Turf} [UIdx] [CIdx]

def sample (a : Atelier θ n B) (l r : Single) : Show θ :=
  (send a (pages l r)).toShow

def sound (a : Atelier θ n B) (l r : Single) : V 4 → Ten ℝ :=
  (sample a l r).u.uncurry

def film (a : Atelier θ n B) (l r : Single) : Met :=
  (sample a l r).site.i

end

namespace Kit

variable (k : Kit e s R a M)
include k

lemma precision_le : precision e.θ + 1 ≤ e.θ.S - 100 := by
  unfold precision; upar at k.valid.tower

lemma precision_ge : e.θ.a + 30 ≤ precision e.θ := by
  unfold precision; upar at k.valid.tower

lemma cap_west {x : V 4} (hx : x ∈ M.cap 2) : West x :=
  k.room.built.inside _ (show M.f x < _ from hx).le

lemma inside_west {x : Hy (V 4)} (hx : Inside M x) : Ev (West x) :=
  let ⟨_,hu,he⟩ := hx
  he.mono fun h => k.cap_west ((show M.f _ < _ from h).trans (hu.2.trans (by norm_num)))

variable {l r : Hy Single} (hl : PageOK R l.1) (hr : PageOK R r.1)
include hl hr

lemma sound_low (y : Hy (V 4)) : Edge.Positive (precision e.θ) (sound a l r) y 1 where
  vertex t _ := by
    have h := k.point ((pages_message hl hr).near t)
    exact iso_jet k.precision_le
      (h.u.vertex (s := ∅) (.of_forall (fun [_] => Finset.empty_subset _))) _
  coef t ht _ := by
    unfold sound
    simp only [coef_uncurry]
    exact iso_jet k.precision_le ((pages_box k.chart hl hr).u.coeff
      (s := t) (.of_forall (fun [_] => ht))) _

lemma sound_high [RegularityAPI] {x y} (hx : x ∈ M.D s.view 2 2) (hy : Near (𝓝 x) y) (j) :
    Edge.Positive j (sound a l r) y 1 :=
  ⟨fun t _ => k.allJet ((pages_message hl hr).near t) hx hy j,
    fun _ ht _ => k.high hl hr hx hy ht j⟩

variable [PortableAPI] [Wedge.StageAPI] {x : V 4} {y : Hy (V 4)} {t : Finset ℕ}

lemma west : Ev (∀ (x : V 4), West x → ∀ [CIdx],
    film a l r x = decode (sound a l r x) ∧ Reduced.Good (sound a l r x)) := by
  have h : Ev (∀ t x, West x →
      vertex t (film a l r x) = decode (vertex t (sound a l r x)) ∧
      Reduced.Good (vertex t (sound a l r x))) := by
    refine ev_forall.mpr fun t => ?_
    have n := (pages_message hl hr).near t
    filter_upwards [k.echo n, k.rows n] with _ hv hr x hx
    have h := (show rad (sp _) < _ from hx).le
    exact ⟨hv.west h, hr.on.studio.good _ _ h⟩
  exact h.mono fun hi x hx _ => hi bits x hx

lemma negative (t) (hy : Ev (West y)) :
    Ev (coef t (film a l r) =ᶠ[𝓝 y] coef t (fun z => decode (sound a l r z))) := by
  filter_upwards [k.west hl hr, hy] with i h hy
  filter_upwards [west_nhds hy] with z hz
  rw [coef_app, coef_app]
  exact coef_congr (fun _ _ => (h _ hz).1)

lemma film_low (ht : t ⊆ two) (hy : Ev (West y)) :
    JetAt poly (precision e.θ) 1 (coef t (film a l r)) y :=
  (edge_jet ((k.sound_low hl hr y).comp .rfl decode_smooth) ht).congr
    (k.negative hl hr t hy)

variable [RegularityAPI]

lemma sound_smooth (hx : x ∈ M.D s.view 2 2) (hy : Near (𝓝 x) y) :
    Ev (∀ t, ContDiffAt ℝ ∞ (vertex t (sound a l r)) y) :=
  ev_forall.mpr fun t => k.smooth ((pages_message hl hr).near t) hx hy

lemma sound_nice (ht : t ⊆ two) (hx : x ∈ M.D s.view 2 2) (hy : Near (𝓝 x) y) :
    Nice poly (coef t (sound a l r)) y :=
  ⟨(k.sound_smooth hl hr hx hy).mono (fun h => smooth_coef h ht),
    fun j => edge_jet (k.sound_high hl hr hx hy j) ht⟩

lemma film_nice (ht : t ⊆ two) (hx : x ∈ M.D s.view 2 2) (hy : Near (𝓝 x) y) :
    Nice poly (coef t (film a l r)) y := by
  refine Nice.congr ?_ (k.negative hl hr t (hy.mem (west_nhds (k.cap_west hx.1))))
  exact ⟨(k.sound_smooth hl hr hx hy).mono (fun h => smooth_coef (fun _ => decode_cd (h _)) ht),
    fun j => edge_jet ((k.sound_high hl hr hx hy j).comp .rfl decode_smooth) ht⟩

end Kit

section
omit [Tracks] [Stage] [Cusp.Engine] [Gear.Climate]

def part (t : Finset ℕ) (l r : Single) (f : Field) : Field :=
  if t = {0} then l.2 else if t = {1} then r.2 else f

variable {θ : Turf} {t : Finset ℕ}

lemma axes_positive (ht : t ⊆ two) (hn : t.Nonempty) :
    t = {0} ∨ t = {1} ∨ t = two :=
  (axes_cases ht).resolve_left hn.ne_empty

lemma diff_pos (ht : t ⊆ two) (hn : t.Nonempty) (τ : Take θ) (a : Atelier θ n B)
    (l r : Hy Single) (f : Hy Field) [UIdx] :
    diff τ l r f (sample a l r).toTake t =
      (coef t (sample a l r).u - part t l r f, coef t (sample a l r).slots) := by
  have hm : coef t (model τ l r f) = alone θ (part t l r f) := by
    obtain ⟨_,hb,hc,hf⟩ := model_coeffs τ l r f
    rcases axes_positive ht hn with rfl|rfl|rfl <;> assumption
  rw [diff,coef_sub,hm]
  refine (congrArg (fun b : Body θ => b - alone θ (part t l r f))
    (coef_pair t (sample a l r).u (sample a l r).slots)).trans ?_
  exact Prod.ext rfl (sub_zero _)

namespace Hit

variable {τ : Take θ} {a : Atelier θ n B} {l r : Hy Single} {f : Hy Field}

lemma frame (h : Hit R τ M a l r f) (ht : t ⊆ two) (hn : t.Nonempty) (y : Hy ℝ) :
    Still (precision θ) (coef t (sample a l r).frame) y := by
  let L : Cusp.Slots θ →L[ℝ] Frame.Slot θ.a := ContinuousLinearMap.fst ..
  have d : Still (precision θ) (diff τ l r f (sample a l r).toTake t).slots y :=
    still_iff.mpr ((h.quiet t ht).slots trivial)
  refine (d.map L).congr (.of_forall ?_)
  intro i
  rw [diff_pos ht hn]
  refine Eventually.of_forall fun z => ?_
  rw [coef_app]
  exact (coef_map t L ((sample a l r).slots z)).trans
    (congrArg L (coef_app _ t z).symm)

lemma residual (h : Hit R τ M a l r f) (ht : t ⊆ two) (hn : t.Nonempty)
    {y} (hy : Inside M y) :
    Still (precision θ) (coef t (sound a l r) - (part t l r f).uncurry) y := by
  have d : Still (precision θ) (diff τ l r f (sample a l r).toTake t).u.uncurry y :=
    still_iff.mpr ((h.quiet t ht).field hy trivial)
  refine d.congr (.of_forall ?_)
  intro i
  unfold sound
  rw [diff_pos ht hn,coef_uncurry]
  exact EventuallyEq.rfl

end Hit
end

lemma Kit.film_still [PortableAPI] [Wedge.StageAPI] (k : Kit e s R a M)
    {l r : Hy Single} {f : Hy Field} (h : Hit R s.toTake M a l r f)
    {y} (hy : Inside M y)
    (hp : ∀ t ⊆ two, t.Nonempty → Still (precision e.θ) (part t l r f).uncurry y)
    (t) (ht : t ⊆ two) (hn : t.Nonempty) :
    Still (precision e.θ) (coef t (film a l r)) y := by
  have pos t (ht : t ⊆ two) (hn : t.Nonempty) :
      Still (precision e.θ) (coef t (sound a l r)) y :=
    ((h.residual ht hn hy).add (hp _ ht hn)).congr
      (.of_forall (Eventually.of_forall fun _ => (sub_add_cancel _ _).symm))
  obtain ⟨_,t₁,h₁⟩ := pos {0} (by decide) (by decide)
  obtain ⟨_,t₂,h₂⟩ := pos {1} (by decide) (by decide)
  obtain ⟨_,t₃,h₃⟩ := pos two Subset.rfl (by decide)
  obtain ⟨_,tu,u₁,u₂⟩ := both t₁ t₂
  obtain ⟨d,td,u,u₃⟩ := both tu t₃
  have he : Edge.Positive (precision e.θ) (sound a l r) y d := by
    refine ⟨(k.sound_low h.left h.right y).vertex, fun _ hx hn => ?_⟩
    rcases axes_positive hx hn with rfl|rfl|rfl
    · exact h₁.mono (u₁.trans u)
    · exact h₂.mono (u₂.trans u)
    · exact h₃.mono u₃
  exact ⟨_,td, ((he.comp (by ugrow [td]) decode_smooth).coef t ht hn).congr
    (k.negative h.left h.right t (k.inside_west hy))⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Probe
