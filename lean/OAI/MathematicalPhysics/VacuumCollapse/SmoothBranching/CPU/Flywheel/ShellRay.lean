module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Flywheel.ShellDrive
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge.RayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge.PayloadAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUWordJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Local
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith

/-!
# Key identities on the red ray

See Cl, in particular Cl2–4. Supplies `Bridge.Ray`.

* The nominal and differentiated cusp amplitude give the overlay
  decomposition, after spatial masking.
* The read words satisfy indicial transport (to the required, very
  high accuracy). This uses the exact and linearized station equations.
* And the indicial residual estimates the wave equation at packets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Flywheel

set_option autoImplicit false
noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.UPar

open Ultra Feas Low SmoothBranching.Frame Ultra.Frame Cusp Cusp.Indicial Weyl EAlg WJ
open Param Stab Cal Bridge ShellGeo Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
  Cusp.Fast Weyl.Fast
sb_fix_matrix

attribute [local instance] redRead motor screen

/-! ## Photo decomposition

Locally, the physical field is the sum of the replay and a smooth
remainder. `CastAt` provides the nominal and varied station and the
remainder. Here we identify the station contributions exactly as a
sum of `overlay` terms, via the two-channel page calculus (`hit`,
`flash`, `emit`).
-/

lemma fed_base {θ : Turf} {P R : ℝ} (hp : 0 < R) {f : Page}
    (mom : ∀ n, Mom n (Dv θ.L f))
    (h : tsupport (vertHat (Dv θ.L f)) ⊆ bandBox R) :
    Fed θ P (fun _ => f) := by
  have hh := (mom (θ.L + 1)).tsupport_vertHat_primitive.trans h
  rw [primitive_Dv] at hh
  refine ⟨_, hp, _, tape_const ?_ (by norm_num)⟩
  -- Angular support from vertical Fourier support, as in GoodPage.ann.
  intro x hx
  by_contra he
  have hv (t : ℝ) : vertHat f (putV x t) = 0 := by
    by_contra hv
    have := (hh (subset_tsupport _ hv)).2
    apply he
    rw [show angt (putV x t) = angt x from funext (fun i => putV_ne _ _ i.succ_ne_zero)] at this
    exact this
  apply hx
  funext j
  simp only [Pi.zero_apply]
  apply Complex.ofReal_injective
  rw [vertInversion]
  simp [hv]

lemma turn_page {f : Page} {L : ℕ} (h : ∀ n, Mom n (Dv L f)) (w : Cusp.Word) (u) :
    w.act (Dv L ((WOp.turn u L) f)) = (w * u).act (Dv L f) := by
  rw [WOp.act_mul (h _), WOp.Dv_turn]
  obtain ⟨g, e⟩ := h (L + u.depth)
  rw [Dv_add] at e
  exact ⟨g, Dv_injective _ e⟩

def scrim (θ : Turf) (cut : ℝ) (p : View θ × View θ × V 3) : ℝ :=
  dmask cut (p.1.pre p.2.1) (p.1.frame.inv p.2.2)

lemma add_hit (r : Rates) (Δ : ℝ) (y : V 3) (g d : V 3 → ℝ)
    (c e : Cusp.Word) (u) (f : Page) (L : ℕ) (mom : ∀ n, Mom n (Dv L f)) :
    hit r Δ g (r.moveIn Δ (c + e) + r.moveIn Δ c * u) (Dv L f) y +
      d y • r.vol Δ • (r.moveIn Δ c).act (Dv L f) (r.dil Δ * y) =
    hit r Δ g (r.moveIn Δ c) (Dv L f) y +
    ((hit r Δ g (r.moveIn Δ e) (Dv L f) y + hit r Δ d (r.moveIn Δ c) (Dv L f) y) +
      hit r Δ g (r.moveIn Δ c) (Dv L (WOp.turn u L f)) y) := by
  unfold hit
  rw [map_add, WOp.act_add, WOp.act_add, turn_page mom, smul_smul]
  simp only [LinearMap.add_apply, add_apply, smul_add]
  abel

lemma scrim_cd {θ : Turf} (cut : ℝ) (ha : 1 ≤ θ.a)
    {p : View θ × View θ × V 3} (h : p.1.Fine) :
    ContDiffAt ℝ ∞ (scrim θ cut) p := by
  have i := contDiffAt_id (𝕜 := ℝ) (n := ∞) (x := p)
  have b : ContDiffAt ℝ ∞ (fun z => z.1.frame) p := i.fst.snd.fst.fst
  have v : ContDiffAt ℝ ∞ (fun z => z.2.1.frame) p := i.snd.fst.snd.fst.fst
  have y := Slot.cd_inv b i.snd.snd h.ok
  exact (((mask_cd cut).fderiv_right (show ∞+1 ≤ _ from le_rfl)).contDiffAt.comp p y
    |>.clm_apply (Slot.cd_X (Slot.cd_pre ha b v h.ok) y)).neg

lemma dmask_zero {cut : ℝ} (hc : 0 < cut) {y : V 3} (hy : ‖y‖ < cut/2)
    {a} (v : Slot a) : dmask cut v y = 0 := by
  have h : mask cut =ᶠ[𝓝 y] (fun _ => 1) :=
    (continuous_norm.continuousAt.eventually (gt_mem_nhds hy)).mono fun _ e => mask_one hc (le_of_lt e)
  simp [dmask, h.fderiv_eq]

section
variable [Bench] [Scope] [Venue] [Display] [Stock] [Annual]

/-- Aperture motion, in physical coordinates. -/
def curtain : Family (Plate → Song turf → V 4 → ℝ) :=
  fun s w x => scrim turf (take s).cut
    ((inp s).view (x 0), (inp s).dview w.tip (x 0), sp x)

section
variable [UIdx] [Device] [Playback] [Engine]
variable {s : Plate} {bk : Book} {w : Song turf} {x : V 4}

omit [Device] [Playback] [Engine] in
lemma feet_inv : feet s x = ((inp s).view (x 0)).frame.inv (sp x) :=
  sp_tx _ _

omit [Device] [Engine] in
lemma packet_hit (hr : rates s = (inp s).r) (T : ℝ) (W : ℝ → Cusp.Word) (f : Page) :
    Bridge.packet s T W f = (inp s).packet (take s).cut T W f := by
  unfold Bridge.packet vol lam
  rw [hr]
  rfl

omit [Engine] in
lemma one_overlay [FlashAPI] (ht : turf.Valid)
    (hw : ((inp s).view (x 0)).Fine) (hz : w.rates = 0)
    (hr : rates s = (inp s).r) (hp : (take s).P = cal.P)
    (hf : film s = Dv turf.L (take s).tape)
    (hd : w.tape = ((take s).wordDrive bk.pages).tape)
    (mom : ∀ n, Mom n (Dv turf.L (take s).tape)) (j : ℤ) :
    let T := j * (take s).P
    let z := (x, (inp s).view (x 0))
    let f := flash turf (take s).cut T
    overlay s bk (inp s).center ((inp s).dcenter w.tip) (curtain s w) j x =
    f (take s).tape z + (fderiv ℝ (f (take s).tape) z (0, (inp s).dview w.tip (x 0)) +
      f (w.tape j) z) := by
  dsimp only
  rw [hp, FlashAPI.fd ht _ _ _ _ hw hz, hd]
  simp only [overlay, packet_hit hr, cam, body, vol, lam, finger, hf, hr]
  rw [feet_inv]
  unfold Input.packet
  rw [unchart, sp_tx]
  exact add_hit _ _ _ _
    (dmask _ (((inp s).view (x 0)).pre ((inp s).dview w.tip (x 0)))) _ _ _ _ _ mom

lemma overlay_tsum [FlashAPI] [EmitAPI] (h : (take s).Live ⊤)
    (hx : ‖sp x‖ ≤ 0.6) (hz : w.rates = 0)
    (hr : rates s = (inp s).r) (hp : (take s).P = cal.P)
    (hf : film s = Dv turf.L (take s).tape)
    (hd : w.tape = ((take s).wordDrive bk.pages).tape)
    (fed : Fed turf (take s).P w.tape)
    (mom : ∀ n, Mom n (film s))
    {R} (box : 0 < R ∧ tsupport (vertHat (film s)) ⊆ bandBox R) :
    ((take s).cusp + (take s).dcusp w).uncurry x =
    ∑' j : ℤ, overlay s bk (inp s).center ((inp s).dcenter w.tip) (curtain s w) j x := by
  rw [hf] at box mom
  have ok := h.reg.toWell.view (Set.mem_univ (x 0))
  simp_rw [one_overlay h.valid ok.toFine hz hr hp hf hd mom]
  obtain ⟨nom, d⟩ := EmitAPI.sum h.valid h.pos (fed_base box.1 mom box.2) hx ok
  have dp := (EmitAPI.sum h.valid h.pos fed hx ok).1
  have d' := d.map (ContinuousLinearMap.apply ℝ (Ten ℝ) (0, (inp s).dview w.tip (x 0)))
    (ContinuousLinearMap.continuous _)
  rw [Take.dcusp_apply]
  unfold Take.cusp Ground.uncurry
  rw [Pi.add_apply, Pi.add_apply, EmitAPI.play, EmitAPI.dplay h.valid h.pos _ _ ok, tx_sp]
  exact (nom.add (d'.add dp)).tsum_eq.symm
end

variable [Device] [Engine]
section
variable [Scale] {s : Hy Plate} {bk : Hy Book} {w : Family (Song turf)}
variable {x z : Hy (V 4)} {v : Hy Low.Pair} {Y : Hy Fld}

/-! ### Aperture regularity -/

lemma cut_std [StockOK] (h : FrameCase s) : Std YY (take s).cut :=
  (StockOK.std_generic.map Display.cut).congr (filter_all _ => (¡h.same_cut).symm)

lemma dv_jet (h : FrameCase s) (d : Play.CastAt s bk v x w Y) (t : Hy ℝ) :
    VJet sub (kReader+1) (hh ^ ((A : ℝ)-90)) ((inp s).dview w.tip) t :=
  (jet_tilt h (d.bright t)).congr
    (filter_all _ => .of_forall fun _ => (tilt_formula _ _ ¡d.rates _).symm)

lemma curtain_continuous (h : FrameCase s) (d : Play.CastAt s bk v x w Y) (z : Hy (V 4)) :
    Ev (ContinuousAt (curtain s w) z) :=
  filter_all _ => by
    have t := (continuous_apply 0).continuousAt (x := z)
    have f := (¡(jet_view h (z 0)).cd).continuousAt.comp (f := fun y : V 4 => y 0) t
    have g := (¡(dv_jet h d (z 0)).cd).continuousAt.comp (f := fun y : V 4 => y 0) t
    exact (scrim_cd _ ¡head_large ((¡(fine_view h)) _)).continuousAt.comp
      (f.prodMk (g.prodMk continuous_sp.continuousAt))

lemma curtain_vanish (h : FrameCase s) (m : Mic 0 0 (feet s z)) :
    Ev (curtain s w z = 0) := by
  have e := (m.tiny.trans_bound h.cut.2).strict.lt_mul (show 0 < (2:ℝ)⁻¹ by norm_num)
  exact filter_all _ => by
    have p := (¡h.live).reg.pos
    exact dmask_zero p (by simpa [feet_inv, abs_of_pos p, div_eq_inv_mul] using ¡e) _

variable [Fact Scale.Ok]

lemma curtain_spatial [StockOK] (h : FrameCase s) (d : Play.CastAt s bk v x w Y)
    (hz : Ev (‖sp z‖ ≤ 0.6)) :
    Typed 0 0 (fun y => curtain s w (tx (z 0) y)) (sp z) := by
  intro k hk
  rw [Jet.zero_iff]
  simp_rw [Real.rpow_zero, curtain, sp_tx]
  have hd : VWarm YY (fun _ => True) ((inp s).dview w.tip (z 0)) := by
    refine ⟨_, goodTurf.std.vMap (fun θ => (0 : View θ)), .of_forall trivial, ?_⟩
    simp_rw [sub_zero]
    exact ((dv_jet h d _).val.trans_strict (Scale.Ok.strict_rpow Fact.out (by upar)
      (by upar))).antitone level_le_sub
  have y := warm_lim ((Budget.Bound.of_le (.of_forall (norm_nonneg _)) hz).trans (.const _))
  have l := warm_view h (z 0)
  have f := (goodTurf.std.map₂ (cut_std h) Prod.mk).vMap_fun (fun p => scrim p.1 p.2)
  have e := (l.prodMk (hd.prodMk y)).vJet f hk (filter_all _ => fun _ j =>
    (scrim_cd _ ¡head_large j.1).of_le (WithTop.coe_le_coe.mpr le_top))
  exact ((((VJet.const l.lim).prodMk ((VJet.const hd.lim).prodMk (VJet.id y.lim))).mono_budget
    level_le_sub).comp_left (e.mono_budget level_le_sub) (sub_powers hk)).jetAt

omit [Fact Scale.Ok] in
lemma dclip_eq (h : FrameCase s) (d : Play.CastAt s bk v x w Y) :
    Ev (v.2 = (inp s).dclip w.tip spurs true) :=
  filter_all _ => (¡d.read).trans (funext ((¡(halo_song h)) _ ¡d.rates))

variable [Playback] [Play.Plant] [TransportAPI] [StockOK]

lemma realize [SupportAPI] [FlashAPI] [EmitAPI]
    (h : FrameCase s) (f : GoodPage 0 (film s)) (hp : Ev ((take s).P = cal.P))
    (d : Play.CastAt s bk v x w Y) (hx : Inner x) (m : Mic 0 x z) :
    Realization s bk v (uT (ticket s)) Y (inp s).center ((inp s).dcenter w.tip)
      (curtain s w) z := by
  have hz : Ev (‖sp z‖ ≤ 0.6) :=
    filter_all _ => (norm_le_rad _).trans
      ((¡((hx.mic m.sp).lt)).le.trans (by norm_num [Rcpu]))
  have c := jet_center h (z 0)
  have j : Jet (kReader+1) 0 0 ((inp s).dcenter w.tip) (z 0) :=
    ((jet_blackout h (d.bright (z 0))).mono_cost (by upar)).congr
      (filter_all _ => .of_forall fun _ => ((¡(blackout_song h)) _ ¡d.rates _).symm)
  have high : Ev (((inp s).center (z 0) - Motor.center s (z 0)).On (high s photoGain) ∧
      ((inp s).dcenter w.tip (z 0) - v.2 (z 0)).On (high s photoGain)) := by
    have b : Ev (photoGain ≤ 2 * reserve turf spurs) := by unfold reserve; upar
    exact filter_all _ => by
      rw [¡(dclip_eq h d)]
      unfold high
      rw [(¡place_rates) s]
      obtain ⟨e, g, _⟩ := SupportAPI.trim ¡turf_valid ¡(valid_rate h) ¡deep_spurs
        ((inp s).view (z 0)) ((inp s).dview w.tip (z 0)) 0 0 0 0
      exact ⟨e.mono (fun _ => (¡b).trans), g.mono (fun _ => (¡b).trans)⟩
  refine ⟨?_, filter_all _ => ⟨¡(d.continuous z m), (¡c.cd).continuousAt, (¡j.cd).continuousAt,
    ¡(curtain_continuous h d z)⟩, d.spatial z m, by simpa using c.val, by simpa using j.val, ?_,
    (ev_and.mp high).1, (ev_and.mp high).2, curtain_spatial h d hz, curtain_vanish h⟩
  · obtain ⟨_, _, box⟩ := f.box
    exact filter_all _ => (¡(d.image z m)).trans (congrArg (_ + ·)
      (overlay_tsum ¡h.live ¡hz ¡d.rates ((¡place_rates) s) ¡hp
        (congrFun ¡Play.Plant.film s) ¡d.tape ¡d.fed ¡f.mom ¡box))
  · have b : Ev (width turf + turf.a + 2 ≤ photoDepth) := by unfold width N; upar
    exact filter_all _ =>
      ⟨(View.depth_center _).trans (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans ¡b),
       (View.depth_dcenter _ _).trans ¡b⟩
end
end

/-! ## Indicial transport

Split into pure, linear variation, and quadratic variation terms. Work
first in the instantaneous frame; use the station Ward identities to
eliminate all low-gain contributions through first variation. Then
transport to page time.
-/

def reaction (I : Symbols) (P : ℝ → Cusp.Word) (t : ℝ) : Cusp.Word :=
  ∑ j : Fin 3, I j t * iteratedDeriv j.val P t

lemma order_two (j : Fin 3) : (j.val : ℕ∞ω) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ j.isLt

lemma split_reaction {P Q : ℝ → Cusp.Word} {t}
    (hp : ContDiffAt ℝ 2 P t) (hq : ContDiffAt ℝ 2 Q t) (I J : Symbols) :
    reaction (I + J) (P + Q) t =
    reaction I P t + (reaction I Q t + reaction J P t) + reaction J Q t := by
  simp only [reaction, ← Finset.sum_add_distrib, Pi.add_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedDeriv_add (hp.of_le (order_two j)) (hq.of_le (order_two j)), WOp.add_mul,
      WOp.mul_add, WOp.mul_add]
  abel

section
variable [Playback]

def camera : Hy (Plate → ℝ → (ℝ → Cusp.Word) → ℝ → Cusp.Word) :=
  fun s t C y => cam s (t-y) (C y)

lemma rebase [Motor] [UIdx] (s : Plate) (T t : ℝ) (v : Low.Pair)
    (I : Symbols)
    {d : ℕ}
    (cd : ContDiffAt ℝ 2 (camera s t (Motor.center s) + camera s t v.2) t)
    (dep : ∀ᶠ y in 𝓝 t, (camera s t (Motor.center s) y + camera s t v.2 y).depth ≤ d) :
    Bridge.induce s T I (head s T v) t =
      (rates s).moveIn (T-t)
        (reaction I (camera s t (Motor.center s) + camera s t v.2) t) := by
  have h : head s T v = fun y => (rates s).moveIn (T-t)
      ((camera s t (Motor.center s) + camera s t v.2) y) := by
    funext y
    simp only [head, camera, cam, Pi.add_apply, ← map_add, ← Rates.moveIn_add, sub_add_sub_cancel]
  rw [h, reaction, Bridge.induce, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Rates.moveIn_mul', WOp.iteratedDeriv_linearMap (cd.of_le (order_two j)) dep]
  rfl
end

section
variable [Scale] {a e : Hy ℝ}

/-! ### Budgeting -/

structure WordPrice (a : Hy ℝ) (w : Hy Cusp.Word) : Prop where
  val : ‖w‖ ≲[sub] hh ^ a
  depth : Std YY w.depth

structure AmplitudePrice (t a : Hy ℝ) (P : Hy (ℝ → Cusp.Word)) : Prop where
  jet : Jet 2 0 a P t
  dep : Shallow P t

def SymbolPrice (t a : Hy ℝ) (I : Hy Symbols) : Prop :=
  ∀ j : Hy (Fin 3), ‖I j t‖ ≲[sub] hh ^ a ∧ Std YY (I j t).depth

lemma WordPrice.add {w v : Hy Cusp.Word} (h : WordPrice a w) (g : WordPrice a v) :
    WordPrice a (w + v) :=
  ⟨h.val.norm_add g.val, (h.depth.map₂ g.depth max).of_le
    (.of_forall (WOp.depth_add_le (le_max_left _ _) (le_max_right _ _)))⟩

variable [Fact Scale.Ok]

lemma WordPrice.mono {w : Hy Cusp.Word} (h : WordPrice a w) (p : Ev (e ≤ a)) :
    WordPrice e w :=
  ⟨h.val.trans (Scale.Ok.rpow_le Fact.out p), h.depth⟩

lemma SymbolPrice.react {t : Hy ℝ} {I : Hy Symbols} {P : Hy (ℝ → Cusp.Word)}
    (h : SymbolPrice t a I) (g : AmplitudePrice t e P) :
    WordPrice (a+e) (reaction I P t) := by
  have u (j : Hy (Fin 3)) : WordPrice (a+e) (I j t * iteratedDeriv j.val P t) := by
    have d := (g.dep.iteratedDeriv j.val).std
    refine ⟨cost_word_mul Fact.out (h j).1 ?_ (h j).2 d, std_word_mul (h j).2 d⟩
    simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using
      g.jet.iter (j := j.val) (.of_forall (Nat.le_of_lt_succ j.isLt))
  simp_rw [reaction, Fin.sum_univ_three]
  exact ((u 0).add (u 1)).add (u 2)

variable [Device] [Playback] [RatesOk]

lemma AmplitudePrice.camera {t : Hy ℝ} {C : Hy (ℝ → Cusp.Word)} {s : Hy Plate}
    (h : AmplitudePrice t a C) (l : AlivePlate s) :
    AmplitudePrice t a (camera s t C) := by
  refine ⟨?_, h.dep.moveIn (rates s) (fun y => t-y)⟩
  have g : Jet 2 0 0 (fun y => (t-y) - (t-t)) t := by
    simpa using (Jet.id_sub (p := 0) (k := 2) (x := t)).neg
  have hp : ScalePrice 0 ((t-t) • (rates s).speed) C t := fun _ _ _ => by
    simp_rw [sub_self, zero_smul, Mono.zero_gain, neg_zero, Real.exp_zero, Real.rpow_zero]; exact .rfl
  have b := h.jet.word_moveIn h.dep (by upar)
    ((RatesOk.bound l).mono level_le_sub) (τ := fun y => t-y) g hp
  simp_rw [add_zero] at b
  exact b

lemma WordPrice.launch {s : Hy Plate} {T t q g : Hy ℝ} {w : Hy Cusp.Word}
    (h : WordPrice a w) (l : Band s T t q)
    (p : Ev (w.On (high s g))) (r : Ev (e ≤ a + q*g)) :
    ‖(rates s).moveIn (T-t) w‖ ≲[sub] hh ^ e :=
  (cost_word_moveIn Fact.out h.val h.depth (SpotPrice.gain Fact.out (RatesOk.valid l.alive)
    l.amp l.nn p)).trans (Scale.Ok.rpow_le Fact.out r)
end

section
variable [Device] [Playback] [Scale] [Motor]
variable {s : Hy Plate} {t : Hy ℝ} {v : Hy Low.Pair}

/-- Gain info through first variation; both responses evaluated in
the frame of observation. -/
def Cleared (s : Hy Plate) (v : Hy Low.Pair) (t : Hy ℝ) : Prop :=
  Ev (let P := camera s t (Motor.center s)
      let Q := camera s t v.2
      let I := Motor.base s
      let J := Motor.slope s v.1
      (reaction I P t + (reaction I Q t + reaction J P t)).On
        (high s (reserve turf spurs)))

def OnAir (s : Hy Plate) (v : Hy Low.Pair) : Prop :=
  Ev (∀ y, (v.2 y).On (high s (-1)) ∧ (v.2 y).depth ≤ ellDepth)

omit [Device] in
lemma cross_high (h : OnAir s v) (g : VariesAt s v.1 (A-100) t) :
    Ev ((reaction (Motor.slope s v.1) (camera s t v.2) t).On (high s (-2))) :=
  filter_all _ => WOp.on_sum fun j _ =>
    ((¡g.on) j).mul (WOp.on_iteratedDeriv
      (.of_forall fun y => (Rates.on_moveIn ..).mpr ((¡h) y).1) _) (by
        unfold high
        intro a b c ha hb h
        rw [h.gain_eq]
        exact (show (-2 : ℝ) = -1 + -1 by norm_num).trans_le (add_le_add ha hb))

lemma homogeneous [RatesOk] [Fact Scale.Ok] {T q : Hy ℝ}
    (l : Band s T t q) (qb : Ev (b ≤ q))
    (h : Calibrated s) (g : VariesAt s v.1 (A-100) t) (r : PairRead t (A-100) v)
    (sup : OnAir s v) (clean : Cleared s v t) :
    ‖Bridge.induce s T (symbols s v.1) (head s T v) t‖ ≲[sub] hh ^ (1.97 * (A : ℝ)) := by
  have k : Std YY ellDepth := by upar
  have I : SymbolPrice t 0 (Motor.base s) :=
    fun j => ⟨(h.base_jet j t).val,
      k.of_le (filter_all _ => (¡h.base_depth) j t)⟩
  have J : SymbolPrice t (A-100) (Motor.slope s v.1) :=
    fun j => ⟨(g.jet j).val, k.of_le (filter_all _ => (¡g.depth) j)⟩
  have P : AmplitudePrice t 0 (camera s t (Motor.center s)) :=
    AmplitudePrice.camera ⟨(h.center_jet t).of_le (by upar),
      _, k, filter_all _ => .of_forall ¡h.center_depth⟩ l.alive
  have Q : AmplitudePrice t (A-100) (camera s t v.2) :=
    AmplitudePrice.camera ⟨r.2.1.of_le (by upar),
      _, k, filter_all _ => .of_forall fun y => ((¡sup) y).2⟩ l.alive
  have e : Ev (1.97 * (A : ℝ) ≤ 0+0 + q * reserve turf spurs) := by
    have e : Ev (1.97 * (A : ℝ) ≤ 0+0 + b * reserve turf spurs) := by
      unfold reserve; upar
    exact filter_all _ => (¡e).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right ¡qb (by unfold reserve; positivity)))
  have f : Ev (1.97 * (A : ℝ) ≤ (A-100) + (A-100) + q * (-2)) := by
    have e : Ev (1.97 * (A : ℝ) ≤ (A-100) + (A-100) + 1 * (-2)) := by upar
    exact filter_all _ => (¡e).trans (add_le_add le_rfl
      (mul_le_mul_of_nonpos_right ¡l.le (by norm_num)))
  have safe := ((I.react P).add (((I.react Q).mono (by upar)).add
    ((J.react P).mono (by upar)))).launch l clean e
  have cross := (J.react Q).launch l (cross_high sup g) f
  refine (Budget.Bound.of_ev_eq ?_).trans (safe.norm_add cross)
  obtain ⟨_, _, d⟩ := P.dep.add Q.dep
  exact filter_all _ => by
    have cp : ContDiffAt ℝ 2 _ t := ¡P.jet.cd
    have cq : ContDiffAt ℝ 2 _ t := ¡Q.jet.cd
    rw [rebase _ _ _ _ _ (cp.add cq) ¡d, symbols, split_reaction cp cq, map_add]
end

section
open SmoothBranching.Extensions
/-! ### Stamp/script agreement -/

variable [Bench] [Scope] [Venue] [Display] [Stock] [Annual]
variable [Device] [Engine]
section
variable [Scale] {s : Hy Plate} {t a : Hy ℝ} {m : Hy Fld}

lemma ClearInk.script (h : FrameCase s) {f l : Hy Ink}
    (p : ClearInk s f a t)
    (e : Ev (f =ᶠ[𝓝 (tx t 0)] (inp s).al l)) :
    Ev (∀ j, stampOn s f j t = (inp s).script spurs (mixer s) l t j) :=
  filter_all _ => fun j =>
    ((¡(p.as_write h)) j).trans (congrFun (write_congr _ _ _
      ((continuousAt_const.tx continuousAt_id).eventually ¡e)) _)

lemma base_script (h : FrameCase s) (t : Hy ℝ) :
    Ev (∀ j, Motor.base s j t = (inp s).script spurs (mixer s) (inp s).lc t j) :=
  (ink_act h t).script h (filter_all _ => (¡h.agree) _ ¡(dome_zero h t))

lemma slope_script (h : FrameCase s) (p : SlopeInput m a t) :
    Ev (∀ j, Motor.slope s m j t =
      (inp s).script spurs (mixer s) (dlinT (ticket s) m) t j) :=
  (ink_dab h p).script h (h.dab (x := tx t 0) p (dome_zero h t)).1
end

omit [Device] [Engine] in
lemma physical_response [Playback] [UIdx] {s : Plate} {t : ℝ}
    {I : Symbols} {l : Ink} (C : ℝ → Cusp.Word)
    (r : rates s = (inp s).r)
    (e : ∀ j, I j t = (inp s).script spurs (mixer s) l t j) :
    reaction I (camera s t C) t =
    (inp s).playthrough spurs t (mixer s) l ((inp s).cam t C) t := by
  unfold Input.playthrough Indicial.induce
  simp only [sub_self, zero_smul, WOp.zero_scale, reaction, e]
  unfold camera cam
  rw [r]
  rfl

section
variable [Scale] {s : Hy Plate} {t a : Hy ℝ} {bk : Hy Book} {v : Hy Low.Pair}
  {x : Hy (V 4)} {w : Family (Song turf)} {Y : Hy Fld}

omit [Device] in
lemma dmotion (d : Play.CastAt s bk v x w Y) :
    Ev ((inp s).DMotion w.tip Set.univ) := by
  have b : Ev (buffer turf ≤ turf.xt / 100) := by
    unfold buffer N Turf.xt
    simp_rw [Nat.le_div_iff_mul_le (by decide : 0 < 100),
      Nat.le_div_iff_mul_le (by decide : 0 < 100000)]
    upar
  exact filter_all _ =>
    let t := ¡d.tune
    ⟨⟨Ground.Class.zero, t.smooth.of_le ¡b⟩, t.law, t.slots⟩

lemma match_linear (h : FrameCase s) (d : Play.CastAt s bk v x w Y) (t : Hy ℝ) :
    Ev ((inp s).matchAt t (dlinT (ticket s) v.1) ((inp s).dlc w.tip)) :=
  filter_all _ => by
    have foot : sp ((inp s).tip t) ∈ (inp s).footprint (take s).cut t :=
      ⟨0, Metric.mem_closedBall_self (¡h.live).reg.pos.le, (sp_tx ..).symm⟩
    have e := (¡d.linear) (tx t (sp ((inp s).tip t))) (by rw [sp_tx]; exact foot)
    exact (continuousAt_const.tx continuousAt_id).eventually e

variable [Playback] [Play.Plant]

lemma cleared [WardAPI] (h : FrameCase s) (d : Play.CastAt s bk v x w Y)
    (p : SlopeInput v.1 a t) :
    Cleared s v t :=
  filter_all _ => by
    have m0 : (inp s).matchAt t (inp s).lc (inp s).lc := .of_forall fun _ => rfl
    have r := (¡place_rates) s
    have i := ¡(base_script h t)
    have j := ¡(slope_script h p)
    dsimp only
    unfold high
    rw [physical_response _ r i, physical_response _ r i, physical_response _ r j, r,
        ¡(dclip_eq h d)]
    have ht := Set.mem_univ t
    exact (WardAPI.zero ¡turf_valid .univ ¡(motion h) ht ¡deep_spurs true _ _ m0).add
      (WardAPI.dzero ¡turf_valid .univ ¡(motion h) ¡(dmotion d) ¡d.rates ht ¡deep_spurs true _ _
        m0 ¡(match_linear h d t))

lemma air [SupportAPI] (h : FrameCase s) (d : Play.CastAt s bk v x w Y) :
    OnAir s v :=
  filter_all _ => fun y => by
    rw [¡d.read]
    unfold high
    rw [(¡place_rates) s]
    exact ⟨((¡(blackout_high h)) _ _).cut _, (¡depth_brief) _⟩
end

/-! ## Taylor residual

Fold nominal and slope together. Apply `PacketAPI.residual`; its
constant can be a standard-at-YY function of only standard-at-YY
data. The high gain in the last power pays for a large error allowance
in the slice and word seminorms.
-/

abbrev wave : Hy (Plate → Fld → Ink) :=
  fun s m => linT (ticket s) + dlinT (ticket s) m

section
variable [Scale] {s : Hy Plate} {m : Hy Fld} {t : Hy ℝ}

lemma wave_agrees (h : FrameCase s) (p : SlopeInput m (A-100) t)
    {y : Hy (V 3)} (hy : Ev (dome s (tx t y))) :
    Ev (act s + dab s m =ᶠ[𝓝 (tx t y)] (inp s).al (wave s m)) :=
  filter_all _ => (¡((h.dab (x := tx t y) p hy).1)).mono fun _ e => by
    rw [Pi.add_apply, e]
    exact (LC.add_push ..).symm

variable [Fact Scale.Ok]

lemma ink_sum (h : FrameCase s) (p : SlopeInput m (A-100) t) :
    ClearInk s (act s + dab s m) 0 t :=
  ⟨.const _, fun hy => ((ink_act h t).jet hy).add
    (((ink_dab h p).jet hy).mono_cost (by upar))⟩

lemma ink_wave (h : FrameCase s) (p : SlopeInput m (A-100) t) :
    ClearInk s ((inp s).al (wave s m)) 0 t :=
  ⟨.const _, fun hy =>
    ((ink_sum h p).jet hy).congr (filter_all _ => (¡(wave_agrees h p hy)).symm)⟩

lemma wave_script (h : FrameCase s) (p : SlopeInput m (A-100) t) :
    Ev (∀ j, symbols s m j t = (inp s).script spurs (mixer s) (wave s m) t j) := by
  have e := (ink_sum h p).script h (wave_agrees h p (dome_zero h t))
  simp_rw [map_add] at e
  exact e
end

omit [Bench] [Scope] [Venue] [Display] [Stock] [Annual] [Device] [Engine] in
lemma spend [Scale] [Fact Scale.Ok] {x : Hy ℝ} {a : ℝ} (ha : -201 < a)
    (h : x ≲[sub] hh ^ a) : Ev (x ≤ hh ^ (-201 : ℝ)) := by
  have ok : Scale.Ok := Fact.out
  have l := (h.trans_strict ((ok.rpow_lt_rpow (.const _) (.const _)).mpr (.of_forall ha))).strict.lt
  exact filter_all _ => by
    have p := ¡ok.pos
    exact (le_abs_self x).trans ((¡l).le.trans (abs_of_pos (by positivity)).le)

section
variable [Scale] [Fact Scale.Ok] {s : Hy Plate} {m : Hy Fld} {t : Hy ℝ}

lemma slice (h : FrameCase s) (p : SlopeInput m (A-100) t) (y : Hy (V 3)) :
    Ev (‖y‖ ≤ (take s).cut → SliceBound (spurs+1)
      (fun z => (inp s).al (wave s m) (tx t z)) (segment ℝ 0 y) (hh ^ (-201 : ℝ))) := by
  unfold SliceBound
  refine ev_imp.mpr fun hy => ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
  have e : Ev (dome s (tx t z)) := filter_all _ => by
    rw [dome, sp_tx]
    have hy' : y ∈ Metric.closedBall 0 (take s).cut := by simpa using ¡hy
    have hs := (convex_closedBall _ _).segment_subset
      (Metric.mem_closedBall_self (¡h.live).reg.pos.le) hy' ¡hz
    simpa using hs
  have j := ((ink_wave h p).slice e).of_le (j := spurs+1) (by upar)
  refine ev_and.mpr ⟨j.cd, ev_forall.mpr fun k => ev_imp.mpr fun hk => ?_⟩
  exact spend (a := 0) (by norm_num) (by simpa using j.iter hk)
end

omit [Device] [Engine] in
lemma wave_signal [Playback] [UIdx] {s : Plate} {m : Fld} {x : V 4}
    (T : ℝ) (P : ℝ → Cusp.Word) (f : Page)
    (r : rates s = (inp s).r)
    (e : ∀ j, symbols s m j (x 0) = (inp s).script spurs (mixer s) (wave s m) (x 0) j) :
    Bridge.signal s T (Bridge.induce s T (symbols s m) P) f x =
      (inp s).signal (take s).cut T (mixer s)
        ((inp s).playthrough spurs T (mixer s) (wave s m) P) f x := by
  rw [Bridge.signal, packet_hit r, Input.signal]
  unfold Input.packet
  dsimp only
  unfold Bridge.induce Bridge.shift lam
  simp_rw [e, r]
  rfl

end

@[upar_def] def screenDepth : Hy ℕ := giant 1274
@[upar_def] def rebate : Hy ℝ := turf.α * spurs / 2 - 4

lemma rebate_pos : Ev (0 ≤ rebate) := by upar

lemma per_add [Scale] [Fact Scale.Ok] {u v a b : Hy ℝ}
    (hu : u ≲[sub] hh ^ a) (hv : v ≲[sub] hh ^ b) : u * v ≲[sub] hh ^ (a + b) :=
  (hu.mul hv).trans (.of_ev_eq (filter_all _ =>
    (Real.rpow_add ¡(Scale.Ok.pos Fact.out) a b).symm))

variable [Device] [Playback]
section
variable [Scale] [Fact Scale.Ok] {s : Hy Plate} {q T t : Hy ℝ}

lemma d_gain (l : Band s T t q) :
    (rates s).d T t ≲[sub] hh ^ q := by
  refine (Budget.Bound.of_ev_eq ?_).trans
    (l.amp.inv.1.trans (.of_ev_eq ?_))
  · exact .of_forall (by intro; rw [Rates.d_eq, lam, ← Real.exp_neg, ← neg_mul, neg_sub])
  · exact filter_all _ => by rw [Real.rpow_neg (¡(Scale.Ok.pos Fact.out)).le, inv_inv]

lemma d_small (l : Band s T t q) (qb : Ev (b ≤ q)) : Ev ((rates s).d T t ≤ 1) := by
  have ok : Scale.Ok := Fact.out
  have e := (((d_gain l).trans (ok.rpow_le qb)).trans_strict
    (ok.strict_rpow (by upar) (by upar))).strict.lt
  exact filter_all _ => (le_abs_self _).trans (by simpa using (¡e).le)

variable [RatesOk]

omit [Device] [Playback] [Scale] [Fact Scale.Ok] [RatesOk] in
lemma rebate_covers (qb : Ev (b ≤ q)) :
    Ev (q*S + 2*A ≤ 0 + (-201) + (-201) + 0 + (q*S-12) + q * rebate) := by
  have l : Ev (2*(A : ℝ) + 414 ≤ b * rebate) := by upar
  exact filter_all _ => by
    have e := (¡l).trans (mul_le_mul_of_nonneg_right ¡qb ¡rebate_pos)
    linarith only [e]

lemma charge (l : Band s T t q) (qb : Ev (b ≤ q)) (f : GoodPage 0 (film s))
    {C : Hy ℝ} (hc : Std YY C) :
    C * hh ^ (-201 : ℝ) * hh ^ (-201 : ℝ) * Weyl.size (cost spurs screenDepth) (film s) *
      vol s (T-t) * (rates s).d T t ^ rebate ≲[sub] hh ^ (q*S + 2*A) := by
  have ok : Scale.Ok := Fact.out
  have c : C ≲[sub] hh ^ (0 : ℝ) := by simpa using hc.level_bound.mono level_le_sub
  have n := f.fine _ ((show Std YY (cost spurs screenDepth) by unfold cost; upar).map Weyl.size)
  have d : (rates s).d T t ^ rebate ≲[sub] hh ^ (q * rebate) :=
    ((d_gain l).rpow sub_powers (by upar) rebate_pos (filter_all _ => (¡(ok.rpow_pos q)).le)).trans
      (.of_ev_eq (filter_all _ => (Real.rpow_mul (¡ok.pos).le ..).symm))
  exact (per_add (per_add (per_add (per_add (per_add c .rfl) .rfl) n) l.volume) d).trans
    (ok.rpow_le (rebate_covers qb))

lemma bounded (l : Band s T t q) (qb : Ev (b ≤ q)) :
    ∃ R : Hy ℝ, Std YY R ∧ Ev ((rates s).κ ≤ R ∧ (rates s).d T t ≤ R) := by
  obtain ⟨c, hc, _, e⟩ := Budget.bound_level_iff.mp (RatesOk.bound l.alive)
  refine ⟨max c 1, hc.map fun z => max z 1, ?_⟩
  exact filter_all _ => by
    refine ⟨?_, (¡(d_small l qb)).trans (le_max_right ..)⟩
    have n : (rates s).κ ≤ ‖rates s‖ :=
      (le_abs_self _).trans (norm_fst_le (rates s))
    exact n.trans ((show ‖rates s‖ ≤ c by simpa using ¡e).trans (le_max_left ..))
end

variable [Bench] [Scope] [Venue] [Display] [Stock] [Annual]
variable [Engine] [RatesOk] [Play.Plant] [StockOK] [PacketAPI]

lemma estimate [Scale] [Fact Scale.Ok] {s : Hy Plate} {m : Hy Fld} {x : Hy (V 4)} {q T : Hy ℝ}
    (h : FrameCase s) (p : SlopeInput m (A-100) (x 0))
    (l : Band s T (x 0) q) (qb : Ev (b ≤ q)) (f : GoodPage 0 (film s))
    {P : Hy (ℝ → Cusp.Word)}
    (hp : ∀ t : Hy ℝ, Mic 0 (x 0) t →
        Ev ((P t).depth ≤ screenDepth) ∧ Jet 2 0 (-200) P t) :
    ‖(wave s m x).resid (j2 (Bridge.packet s T P (film s)) x)
      - Bridge.signal s T (Bridge.induce s T (symbols s m) P) (film s) x‖
      ≲[sub] hh ^ (q * S + 2 * A) := by
  classical
  have j := (hp _ (.refl ..)).2
  have d : Ev (∀ᶠ y in 𝓝 (x 0), (P y).depth ≤ screenDepth) :=
    Mic.eventually (p := 0) fun t ht => (hp t ht).1
  have u : Ev (∀ k ≤ 2, ‖iteratedDeriv k P (x 0)‖ ≤ hh ^ (-201 : ℝ)) :=
    ev_forall.mpr fun k => ev_imp.mpr fun hk => spend (a := -200) (by norm_num)
      (by simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using j.iter hk)
  have slot := ((h.slots (x 0)).of_le (k := kfield) (by upar : Ev (2 ≤ kfield))).cd
  obtain ⟨R, hs, r⟩ := bounded l qb
  let fac (θ : Turf) (cut : ℝ) (n depth : ℕ) (R : ℝ) :=
    if h : θ.Valid ∧ 0 < cut then
      (PacketAPI.residual (Fin 2) θ h.1 h.2 n depth R).choose else 0
  have hc : Std YY (fac turf (take s).cut spurs screenDepth R) :=
    ((((goodTurf.std.map fac).app (cut_std h)).app (by upar)).app (by upar)).app hs
  refine (Budget.Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans (charge l qb f hc)
  exact filter_all _ => by
    have reg := (¡h.live).reg
    have rr := (¡place_rates) s
    have rd := ¡r
    rw [rr] at rd
    rw [packet_hit rr, wave_signal T P _ rr ¡(wave_script h p)]
    unfold vol lam fac
    rw [dite_eq_left ⟨¡turf_valid, reg.pos⟩, rr]
    exact (PacketAPI.residual _ turf ¡turf_valid reg.pos ..).choose_spec.2 _
      ¡(valid_rate h) rd.1 x T rd.2
      (reg.ok _ (Set.mem_univ _)) (¡slot).fst _ ¡(mix_ne h (x 0)) _ _
      (¡(Scale.Ok.rpow_pos Fact.out (-201))).le
      ¡(slice h p (feet s x)) P ¡j.cd ¡d _ ¡u _ ((¡f.mom) _)

/-! ## Reading the ray -/

variable [TransportAPI] [SupportAPI] [WardAPI] [FlashAPI] [EmitAPI]
variable [Cal.Program] [Built] [AnnualOK] [DrumClean] [Geo] [MotorOK]
variable [DeviceOK] [DatesOk] [Play.Cast]

public theorem ray [FilmOk] : Ray where
  read := by
    intro _ c _ _ alive force book v _ read
    let : Fact Scale.Ok := ⟨alive.ok⟩
    have a := DatesOk.focus_alive alive
    have h := Geo.get a
    have f := FilmOk.good a
    have p {t : Hy ℝ} (n : NearTime c t) : SlopeInput v.1 (A-100) t :=
      ⟨by upar, n.alive alive, fun u hu => (read u (n.trans (.of_lim alive.ok hu))).1⟩
    have x : InCh (tx c 0) :=
      ⟨alive, .of_le (r := 0) (by norm_num [Rcpu]) (.of_forall (by intro; simp))⟩
    obtain ⟨_, _, d⟩ := Play.Cast.atPoint alive force book x (.refl c)
    have sup := air h d
    constructor
    · exact fun _ => filter_all _ => ((¡sup) _).1
    · exact fun n l _ qb =>
        homogeneous l qb (MotorOK.calibrated a) (MotorOK.varies a (p n)) (read _ n)
          sup (cleared h d (p n))
    · intro z _ _ _ _ n l _ qb hp
      exact estimate (x := z) h (p n) l qb f hp
    · intro z u n
      obtain ⟨_, _, e⟩ := Play.Cast.atPoint alive force book u n
      exact ⟨_, _, _, _, fun _ => realize h f (period _) e u.inner⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Flywheel.ray

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Flywheel
