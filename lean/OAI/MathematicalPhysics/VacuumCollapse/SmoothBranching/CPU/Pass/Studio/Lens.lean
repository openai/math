module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Palette
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.FullBVP
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonColors
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonPatch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.JOrder
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps

/-!
# Endpoint alignment through lenses

Clean crossings have BVP certificates. At a focused junction the incoming
and outgoing optical coordinates differ by a discrepancy modeled by a
focus polynomial. This mismatch doesn't vanish, but is small with its
gradient (and one more derivative) near the center.

In particular we get alignment of the endpoint position and frequency for
consecutive passages, through a cost large enough even after taking a
transverse derivative by finite differences.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Studio

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions
open scoped FilterAll Ultra.Grow Ultra.UPar

open Ultra Param FacePatch
open scoped _root_.ContDiff FastInstances FastInstances.Normed
local notation "ly" => Budget.level YY

@[upar_def] def gap : Hy ℝ := 0.1 / Λ
variable [Scale]
def step : Hy ℝ := hh ^ gap
def err : Hy ℝ := step * step

/-! ## Cost scales -/

lemma step_pos (ok : Scale.Ok) : Ev (0 < step) := ok.rpow_pos _

lemma small (ok : Scale.Ok) : step ≺[sub] 1 :=
  ok.strict_rpow (show Std YY gap by upar) (by upar)

lemma le_step (ok : Scale.Ok) : err ≲[sub] step := by
  unfold err
  ugrow [small ok]

lemma le_err (ok : Scale.Ok) {a : Hy ℝ} (h : Ev (gap + gap ≤ a)) :
    hh ^ a ≲[sub] err :=
  (ok.rpow_le h).trans (.of_ev_eq (ok.pos.mono fun e => Real.rpow_add e ..))

lemma tiny (ok : Scale.Ok) {a : Hy ℝ} (h : a ≲[sub] step) : a ≺[ly] 1 :=
  fun g => small ok ((g.mono level_le_sub).trans h)

/-- Our main error relation; quadratic in `step`. -/
def Hits {E : Type*} [NormedAddCommGroup E] (x y : Hy E) : Prop :=
  ‖x - y‖ ≲[sub] err

namespace Hits

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] {x y z : Hy E}

lemma of_eq (h : Ev (x = y)) : Hits x y :=
  (Budget.Bound.of_ev_eq (h.mono fun e => (norm_eq_zero.mpr (sub_eq_zero.mpr e)))).trans .zero

lemma refl (x : Hy E) : Hits x x := of_eq (.of_forall rfl)

lemma symm (h : Hits x y) : Hits y x := lim_symm h
lemma trans (h : Hits x y) (g : Hits y z) : Hits x z := lim_trans h g

lemma bound (h : Hits x y) : ‖x - y‖ ≲[sub] err := h

lemma small (h : Hits x y) (ok : Scale.Ok) : ‖x - y‖ ≺[ly] 1 :=
  tiny ok (h.bound.trans (le_step ok))

lemma prod {v w : Hy F} (h : Hits x y) (g : Hits v w) : Hits (x, v) (y, w) :=
  h.bound.max g.bound

lemma lip {v w : Hy F} (h : Hits x y) (g : ‖v - w‖ ≲[ly] ‖x - y‖) : Hits v w :=
  (g.mono level_le_sub).trans h

variable {n : ℕ}

lemma tx {x y : Hy ℝ} {v w : Hy (V n)} (h : Hits x y) (g : Hits v w) :
    Hits (tx x v) (tx y w) := by
  dsimp [Hits]
  simp only [← tx_sub, norm_tx]
  exact h.bound.max g.bound

lemma sp {x y : Hy (V (n + 1))} (h : Hits x y) : Hits (sp x) (sp y) :=
  h.lip (norm_sp (x - y))

end Hits

/-! ## Jet movement

We will use two successive Lipschitz estimates for jets along a segment.
-/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

lemma jet_step {f : Hy (E → F)} {b : Hy ℝ} {k : ℕ}
    (ok : Scale.Ok)
    (h : ∀ y : Hy E, ‖y‖ ≲[sub] step → JetAt sub (k + 1) b f y)
    (h0 : JetAt sub k (b * step) f 0) :
    ∀ y : Hy E, ‖y‖ ≲[sub] step → JetAt sub k (b * step) f y := by
  intro y hy
  have hw : JetAt sub k 1 (fun z => -y + z) y :=
    .add (.const (by simpa using hy.trans (small ok).bound)) (.id (hy.trans (small ok).bound))
  have hw' : JetAt sub k step (fun z => z - (-y + z)) y := by
    simp only [sub_add_eq_sub_sub_swap, sub_self, zero_sub, neg_neg]
    exact .const hy
  have H : JetAt sub k (b * step) (fun z => f z - f (-y + z)) y := by
    refine hw'.comp_sub (.id (hy.trans (small ok).bound)) hw ?_ (sub_powers (.const _))
    intro z hz
    refine h z (.trans (.of_le (.of_forall (norm_nonneg _)) ?_) hy)
    filter_upwards [hz] with i hi
    rw [neg_add_cancel] at hi
    simpa using segment_subset_closedBall_right _ _ hi
  have h00 : JetAt sub k (b * step) (fun z => f (-y + z)) y :=
    JetAt.comp_add_left (-y) (by simpa using h0)
  simpa only [sub_add_cancel] using H.add h00

end

/-! ## Mismatch at a focused link -/

private def aperture (f : Focus) (p : V 3) : ℝ :=
  focusBase f.D (sp p) + p 0 ^ (2 * f.m) * rad2 (sp p)

omit [Scale] in
private lemma vanish (f : Focus) (hd : 3 ≤ f.D) (hm : 2 ≤ f.m) : JOrder 3 (aperture f) 0 := by
  have power (a : V 3 → ℝ) (ha : ContDiffAt ℝ ∞ a 0) (hv : a 0 = 0) (k) (hk : 3 ≤ k) :
      JOrder 3 (fun p => a p ^ k) 0 :=
    ((JOrder.of_val ha hv).pow k).of_le (by simpa using hk)
  unfold aperture focusBase rad2 sp
  refine JOrder.add (.add (.add (.add ?_ ?_) ?_) ?_) ?_
  · exact power (fun p => p _) (by fun_prop) rfl _ hd
  · exact power (fun p => p _) (by fun_prop) rfl _ hd
  · exact power (fun p => (p _ + p _) / 2) (by fun_prop) (by simp) _ hd
  · exact power (fun p => (p _ - p _) / 2) (by fun_prop) (by simp) _ hd
  · exact (power (fun p => p 0) (by fun_prop) rfl (2 * f.m) (by omega)).mul
      (.of_cd (by fun_prop))

private lemma bare {f : Hy Focus} (hd : Ev (3 ≤ f.D)) (hm : Ev (2 ≤ f.m))
    (hf : Ev (f.defocus = 0)) (hs : f.shift ≲[sub] err) (hdil : f.dil ≲[sub] err)
    (hl : f.lin ≲[sub] err) (hq : f.quad ≲[sub] err) :
    JetAt sub 2 err f.poly 0 := by
  have ap : JetAt sub 2 err (aperture f) 0 := by
    apply JetAt.of_bound .zero
    filter_upwards [hd, hm] with i hd hm
    have h := vanish f hd hm
    exact ⟨h.cd_nat _, (h.jnorm_eq (by decide)).le⟩
  have term (g : V 3 → ℝ) (hg : ContDiffAt ℝ (2:ℕ) g 0) {a : Hy ℝ} (ha : a ≲[sub] err) :
      JetAt sub 2 err (fun p => a * g p) 0 := by
    simpa only [mul_one, smul_eq_mul] using
      (JetAt.of_near hg (x := 0) tendsto_const_nhds).const_smul ha
  apply ((((ap.add (term (fun p => rad2 (sp p)) (by unfold rad2 sp; fun_prop) hq)).add
      (term (fun p => sp p 0) (by unfold sp; fun_prop) hl)).add
      (term (fun _ => 1) contDiffAt_const hs)).add
      (term (fun p => p 0) (by fun_prop) hdil)).congr
  filter_upwards [hf] with i hf
  exact Filter.Eventually.of_forall fun p => by
    unfold Focus.poly aperture sp
    rw [hf]
    ring

omit [Scale] in
lemma j3 : Ev (3 ≤ J) := by upar

private lemma mismatch' {f : Hy Focus} {Ψ : Hy (V 3 → ℝ)} (h : LensLike f Ψ)
    (ok : Scale.Ok) (h0 : JetAt sub 2 err f.poly 0) :
    ∀ y : Hy (V 3), ‖y‖ ≲[sub] step → JetAt sub 1 err Ψ y := by
  have j (y : Hy (V 3)) (hy : ‖y‖ ≲[sub] step) : JetAt sub 3 1 Ψ y := by
    obtain ⟨r, hr, hp, h⟩ := h.near
    exact ((h y ((OnPatch.small_lt (tiny ok hy) hr hp).mono le_of_lt)).of_le j3).mono_budget
      level_le_sub
  have j0 : JetAt sub 2 err Ψ 0 := by
    have d : JetAt sub 2 err (fun x => Ψ x - f.poly x) 0 := by
      apply JetAt.of_bound .zero
      filter_upwards [h.at_zero, j3, h0.cd,
        ((j 0 (by simp only [norm_zero]; exact .zero)).of_le (j := 2)
          (.of_forall (by intro; decide))).cd] with i e hl a b
      exact ⟨b.sub a, (jnorm_mono (show 2 ≤ J by omega)).trans e.le⟩
    simpa only [sub_add_cancel] using d.add h0
  refine jet_step ok ?_ (j0.of_le (.of_forall (by intro; decide)))
  simpa only [one_mul] using jet_step (k := 2) ok j
    (by simpa only [one_mul] using j0.mono (le_step ok))

open Code

section
variable [Built] [Cal.Device] [Cal.Program] {t : Hy Trial} {e : Hy Link}
  {Ψ : Hy (V 3 → ℝ)}

lemma mismatch (ht : Wired t e.src.bank) (he : Ev (e ∈ layout.links))
    (h : LensLike (t.focus e) Ψ) :
    ∀ y : Hy (V 3), ‖y‖ ≲[sub] step → JetAt sub 1 err Ψ y := by
  have live := ht.1
  refine mismatch' h live.ok (bare ?_ (live.shapeOK he).two_le ?_ ?_ ?_ ?_ ?_)
  · filter_upwards [(live.shapeOK he).degree, show Ev (3 ≤ D) by upar] with i e hl
    rwa [e]
  · filter_upwards [live.lens he, ht.2] with i e h
    rwa [e.defocus]
  · exact ((live.shift he).mono level_le_sub).trans (le_err live.ok (by upar))
  · exact ((live.dil he).mono level_le_sub).trans (le_err live.ok (by upar))
  · exact ((live.lin he).mono level_le_sub).trans (le_err live.ok (by upar))
  · exact ((live.quad he).mono level_le_sub).trans (le_err live.ok (by upar))

lemma mismatch_value (ht : Trial.Live t) (he : Ev (e ∈ layout.links))
    (h : LensLike (t.focus e) Ψ) :
    Ev (Ψ 0 = (t.focus e).shift) := by
  filter_upwards [h.at_zero, (ht.shapeOK he).degree] with i e hd
  have hp := (norm_le_jnorm ..).trans e.le
  have h0 := sub_eq_zero.mp (norm_le_zero_iff.mp hp)
  rw [h0]
  have hp : 0 < D := Nat.mul_pos (by decide) (giant_pos _)
  simp [Focus.poly, focusBase, hd, rad2, zero_pow hp.ne']

end

/-! ## The central slice -/

open Bichar

def label (f : Face) (x : V 3) : ℝ := f.phase (tx (f.center 0) x)
def waves (f : Face) : V 3 → V 3 := covGrad f (f.center 0)

/-- Phase-space point on a face (chart input `y`). -/
def spot (f : Face) (y : V 3) : Phase :=
  (f.pos 0 y, waves f (f.pos 0 y))

omit [Scale] in
lemma small0 : 0 ≺[ly] 1 := by ugrow []

section
omit [Scale]
variable {f : Hy Face} {x y : Hy (V 3)}

lemma to_center (hx : ‖x - sp f.center‖ ≺[ly] 1) : ‖tx (f.center 0) x - f.center‖ ≺[ly] 1 := by
  simpa only [tx_sub, tx_sp] using
    small_tx (t := f.center 0 - f.center 0) (by simpa using small0) hx

lemma slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Hy (V 4 → E)} {t : Hy ℝ}
    (h : JetAt ly J 1 g (tx t x)) :
    JetAt ly J 1 (fun x => g (tx t x)) x :=
  h.comp_centered (f := tx t) (by
    simp only [← tx_sub, sub_self]
    exact jet_tx .zero (jet_offset (small_self x).bound)) J_closed

lemma label_jet (hf : SharpFace f) (hx : ‖x - sp f.center‖ ≺[ly] 1) :
    JetAt ly J 1 (label f) x :=
  slice (hf.phase.halo (to_center hx))

lemma label_d (hf : SharpFace f) (hx : ‖x - sp f.center‖ ≺[ly] 1) :
    Ev (DifferentiableAt ℝ (label f) x) :=
  ((label_jet hf hx).of_le one_le_J).cd.mono fun h => h.differentiableAt (by simp)

lemma waves_lip (hf : SharpFace f) (hx : ‖x - sp f.center‖ ≺[ly] 1)
    (hy : ‖y - sp f.center‖ ≺[ly] 1) :
    ‖waves f x - waves f y‖ ≲[ly] ‖x - y‖ := by
  refine halo_lipschitz (fun z hz => JetAt.pi ?_) hx hy
  intro i
  exact ((label_jet hf hz).of_le (j3.mono fun h => Nat.le_trans (by decide) h)).pd i

lemma pos_lip (hf : SharpFace f) (hx : ‖x‖ ≺[ly] 1) (hy : ‖y‖ ≺[ly] 1) :
    ‖f.pos 0 x - f.pos 0 y‖ ≲[ly] ‖x - y‖ := by
  have h := hf.loc_lip (small_tx small0 hx) (small_tx small0 hy)
  simpa [Face.loc_tx, ←tx_sub, norm_tx] using h

lemma spot_lip (hf : SharpFace f) (hx : ‖x‖ ≺[ly] 1) (hy : ‖y‖ ≺[ly] 1) :
    ‖spot f x - spot f y‖ ≲[ly] ‖x - y‖ :=
  let h := pos_lip hf hx hy
  h.max ((waves_lip hf (hf.pos_small small0 hx) (hf.pos_small small0 hy)).trans h)

lemma loc_zero (hf : SharpFace f) (hp : Ev (f.phase f.center = 0)) :
    Ev (f.loc 0 = f.center) := by
  filter_upwards [hf.left.center, hp, hf.side_center] with i e p s
  simpa only [Face.chart, Face.uv, sub_self, p, s, tx_zero_zero] using e

lemma spot_zero (hf : SharpFace f) (hp : Ev (f.phase f.center = 0)) :
    Ev (spot f 0 = (sp f.center, sp f.normal)) := by
  filter_upwards [loc_zero hf hp, (hf.phase.center.of_le one_le_J).cd] with i loc d
  have hp : f.pos 0 0 = sp f.center := by
    simpa only [Face.sp_loc] using! congrArg sp loc
  rw [spot, hp]
  congr 1
  have d' : DifferentiableAt ℝ f.phase (tx (f.center 0) (sp f.center)) := by
    rw [tx_sp]; exact d.differentiableAt (by simp)
  funext j
  simpa only [tx_sp] using! pd_tx_right d' j

end

/-! ## Spot alignment -/

variable {f g : Hy Face} {y : Hy (V 3)}

def conn (f : Face) (x : V 3) : V 3 := f.uv (tx (f.center 0) x)

omit [Scale] in
lemma conn_pos (hf : SharpFace f) (hy : ‖y‖ ≺[ly] 1) :
    Ev (conn f (f.pos 0 y) = y) := by
  simpa using! hf.right_sp.halo_zero (small_tx small0 hy)

lemma label_gap (hf : SharpFace f) (cen : Ev (g.center = f.center)) (hy : ‖y‖ ≺[ly] 1)
    (h : JetAt sub 1 err (f.diff g) y) :
    JetAt sub 1 err (label g - label f) (f.pos 0 y) := by
  have hc := to_center (hf.pos_small small0 hy)
  have j : JetAt sub 1 1 (conn f) (f.pos 0 y) :=
    ((slice (hf.uv.halo hc)).of_le one_le_J).mono_budget level_le_sub
  apply (j.comp_left (h.congr_point ((conn_pos hf hy).mono Eq.symm))
    (sub_powers (.const _))).congr
  have patch : Ev (∀ᶠ z in nhds (tx (f.center 0) (f.pos 0 y)), f.loc (f.chart z) = z) :=
    (OnPatch.germ (p := fun z => f.loc (f.chart z) = z) hf.left).halo hc
  filter_upwards [patch, cen] with i p e
  filter_upwards [(continuous_const.tx continuous_id).continuousAt.eventually p] with z hz
  change f.loc (f.chart (tx (f.center 0) z)) = _ at hz
  rw [Face.chart_tx, sub_self] at hz
  rw [conn, Face.diff, Face.fst_uv, hz, Pi.sub_apply, label, label, e]
  rfl

lemma Hits.small_left {E : Type} [NormedAddCommGroup E] {x y : Hy E}
    (h : Hits x y) (ok : Scale.Ok) (hy : ‖y‖ ≺[ly] 1) : ‖x‖ ≺[ly] 1 := by
  simpa using small_trans (z := 0) (h.small ok) (by simpa using hy)

lemma spot_align (ok : Scale.Ok) (hf : SharpFace f) (hg : SharpFace g)
    (cen : Ev (g.center = f.center)) (side : Ev (g.side = f.side)) (hy : ‖y‖ ≺[ly] 1)
    (h : JetAt sub 1 err (f.diff g) y) :
    Hits (spot g y) (spot f y) := by
  let x : Hy (V 3) := f.pos 0 y
  have xf := hf.pos_small small0 hy
  have xg : ‖x - sp g.center‖ ≺[ly] 1 := small_congr xf (cen.mono (by intro _ he; rw [he]))
  have gap := label_gap hf cen hy h
  have k : Hits (label g x) (label f x) := gap.val
  have coord : Hits (conn g x) y := by
    refine Hits.trans (y := conn f x) ?_ (.of_eq (conn_pos hf hy))
    simp only [conn, Face.uv, sp_tx]
    exact k.tx (.of_eq (side.mono fun he => congrFun he _))
  have hy' := coord.small_left ok hy
  refine (coord.symm.lip (spot_lip hg hy hy')).trans ?_
  have hl : Ev (spot g (conn g x) = (x, waves g x)) := by
    filter_upwards [hg.left_sp.halo (to_center xg)] with i e
    rw [tx_zero, sp_tx, sub_self] at e
    rw [spot, conn, e]
  refine (Hits.of_eq hl).trans ((Hits.refl x).prod ?_)
  have d : JetAt sub 0 err (fun z => fun j => pd j (label g - label f) z) x :=
    .pi fun j => gap.pd j
  refine lim_congr d.val ?_
  filter_upwards [label_d hf xf, label_d hg xg] with i df dg
  congr 1
  funext j
  exact pd_sub dg df

/-! ## BVP ends -/

structure Drop (y : Hy (V 3)) : Prop where
  zero : Ev (y 0 = 0)
  size : ‖y‖ ≲[sub] step

lemma drop_zero : Drop 0 := ⟨.of_forall rfl, by simp only [norm_zero]; exact .zero⟩

lemma Drop.small (h : Drop y) (ok : Scale.Ok) : ‖y‖ ≺[ly] 1 := tiny ok h.size

structure Drops (w : Hy Aim) (y z : Hy (V 3)) : Prop where
  left : Drop y
  right : Drop z
  eq : Ev (w = (y, tx 0 z))

lemma drops_zero : Drops 0 0 0 :=
  ⟨drop_zero, drop_zero, .of_forall (by intro; rw [tx_zero_zero]; rfl)⟩

variable {w : Hy Aim} {z : Hy (V 3)}

namespace Drops
variable (d : Drops w y z)
include d

lemma small (ok : Scale.Ok) : ‖w‖ ≺[ly] 1 :=
  small_congr (show ‖(y, tx 0 z)‖ ≺[ly] 1 by
    vgrow [d.left.small ok, small_tx small0 (d.right.small ok)])
    (d.eq.mono fun h => congrArg _ h.symm)

lemma l (b : Hy Bow) : Ev (b.l w = b.src.center 0) :=
  filter_all _ => by simp only [¡(d.eq), Bow.l, ¡(d.left.zero), add_zero]

lemma r (b : Hy Bow) : Ev (b.r w = b.dst.center 0) :=
  filter_all _ => by simp only [¡(d.eq), Bow.r, tx_zero, add_zero]

variable {b : Hy Bow} {E : Hy ℝ}

lemma start (ok : Scale.Ok) (hf : SharpFace b.src) (hb : OnTarget b 0 E w) :
    Hits (b.start w) (spot b.src y) := by
  have le : hh ^ (1 + overshoot) ≲[sub] err := le_err ok (by upar)
  let y' : Hy (V 3) := tx (b.u w) (sp y)
  have h : Hits y' y := by
    have k : Hits (b.u w) (y 0) :=
      lim_congr (show |b.u w - (sp w.2 0 + 0)| ≲[sub] err by ugrow [hb.label, le])
        (filter_all _ => by
          simp only [¡(d.eq), sp_tx, ¡(d.left.zero), ¡(d.right.zero), add_zero, Real.norm_eq_abs])
    simpa only [tx_sp] using k.tx (.refl (sp y))
  have hy := d.left.small ok
  refine Hits.trans ?_ (h.lip (spot_lip hf (h.small_left ok hy) hy))
  have e : Ev ((b.start w).1 = b.src.pos 0 y') := by
    filter_upwards [d.eq, hb.atLeft, d.left.zero] with i dw hl dy
    rw [hl]
    simp only [y', Bow.inPos, dw, dy]
  refine (Hits.of_eq e).prod ?_
  exact lim_congr (hb.left.trans le) (filter_all _ => by rw [¡(d.l b), ¡e]; rfl)

lemma finish (ok : Scale.Ok) (hb : OnTarget b 0 E w) :
    Hits (b.finish w) (spot b.dst z) := by
  have e : Ev ((b.finish w).1 = b.dst.pos 0 z) :=
    filter_all _ => by rw [¡(hb.atRight)]; simp [Bow.outPos, ¡(d.eq)]
  refine (Hits.of_eq e).prod ?_
  exact lim_congr (hb.right.trans (le_err ok (by upar)))
    (filter_all _ => by rw [¡(d.r b), ¡e]; rfl)

end Drops

/-! ## Shared endpoint -/

omit [Scale] in
lemma spot_echo (f : Face) (t : ℝ) : spot (f.echo t) = spot f := by
  have e : label (f.echo t) = label f := by
    funext x
    simp [label, Face.echo, ← tx_sub]
  have a : waves (f.echo t) = waves f :=
    congrArg (fun g x j => pd j g x) e
  funext y
  rw [spot, a]
  rfl

open Hb (Socket Cord)
open Stab

def mainSocket : Cord → Socket
  | .arm a => .arm a
  | .link e => .link e .stable

omit [Scale] in
lemma cord_main (c : Cord) : (mainSocket c).cord = c := by cases c <;> rfl

section
omit [Scale]

lemma either (s : Hy Socket) :
    Ev (s = mainSocket s.cord) ∨ ∃ e : Hy Link, Ev (s = .link e .unstable) := by
  rw [← ev_exists (P := fun e => s = .link e .unstable), ← ev_or]
  exact .of_forall (by
    intro
    cases s with
    | arm => exact .inl rfl
    | link e d =>
      cases d
      · exact .inl rfl
      · exact .inr ⟨e, rfl⟩)

variable [Built]

lemma main_mem {c : Hy Cord} (h : Ev (c ∈ circuit.cords)) :
    Ev (mainSocket c ∈ circuit.sockets) :=
  filter_all _ => by rw [circuit.mem_sockets, cord_main]; exact ¡h

lemma cord_mem {s : Hy Socket} (h : Ev (s ∈ circuit.sockets)) :
    Ev (s.cord ∈ circuit.cords) :=
  h.mono fun g => circuit.mem_sockets.mp g

end

variable [Built] [Cal.Device] [Cal.Program] [Bench] [Stock] [Colors]

def cut [UIdx] (t : Trial) (s : Socket) (i : ℤ) : Face := Colors.face (factory t.req) s i

def base [UIdx] (t : Trial) (c : Cord) := cut t (mainSocket c) 0

variable [ColorsOK] {t : Hy Trial} {s : Hy Socket} {c : Hy Cord}
section
variable (ht : Trial.Live t)
include ht

lemma sharp_cut (hs : Ev (s ∈ circuit.sockets)) (i : Hy ℤ) : SharpFace (cut t s i) :=
  ((ColorsOK.good ht.tiny).at_cycle i).sharp hs

lemma sharp_base (hc : Ev (c ∈ circuit.cords)) : SharpFace (base t c) :=
  sharp_cut ht (main_mem hc) 0

lemma phase_main (hc : Ev (c ∈ circuit.cords)) (i : Hy ℤ) :
    Ev (let f := cut t (mainSocket c) i; f.phase f.center = 0) := by
  have h := (ColorsOK.good ht.tiny).at_cycle i
  filter_upwards [h.phase_arm, h.phase_stable, hc] with j a b m
  revert m
  cases c with
  | arm => exact fun m => a _ (circuit.arm_mem_cords.mp m)
  | link => exact fun m => b _ (circuit.link_mem_cords.mp m)

lemma phase_base (hc : Ev (c ∈ circuit.cords)) :
    Ev ((base t c).phase (base t c).center = 0) :=
  phase_main ht hc 0

lemma center_cut (hs : Ev (s ∈ circuit.sockets)) (i : Hy ℤ) :
    Ev ((cut t s i).center = (base t s.cord).center + tx (cal.time i) 0) := by
  filter_upwards [ColorsOK.face_echo (factory t.req) s i,
    (ColorsOK.good ht.tiny).timing.center_link, hs] with j h a m
  rw [cut, h, Face.center_echo]
  congr 1
  revert m
  cases s with
  | arm => exact fun _ => rfl
  | link e d =>
    cases d
    · exact fun _ => rfl
    · exact fun m => a _ (circuit.link_mem_sockets.mp m) _

variable {e : Hy Link} (he : Ev (e ∈ circuit.links))
include he

lemma centers_link (i : Hy ℤ) :
    Ev ((cut t (.link e .unstable) i).center = (cut t (.link e .stable) i).center) :=
  filter_all _ => by exact (¡((ColorsOK.good ht.tiny).timing.center_link)) e ¡he i

lemma phase_unstable (i : Hy ℤ) :
    Ev (let f := cut t (.link e .unstable) i; f.phase f.center = (t.focus e).shift) := by
  have h : Ev (.link e ∈ circuit.cords) := he.mono fun h => circuit.link_mem_cords.mpr h
  have loc := loc_zero (sharp_cut ht (main_mem h) i) (phase_main ht h i)
  have g : Ev ((cut t (.link e .stable) i).diff (cut t (.link e .unstable) i) 0 =
      (t.focus e).shift) :=
    mismatch_value ht he ((ColorsOK.focused ht i).lens he)
  filter_upwards [g, loc, centers_link ht he i] with j g l c
  rw [mainSocket] at l
  dsimp only
  rw [c]
  simpa only [Face.diff, tx_zero_zero, l, Pi.zero_apply, sub_zero] using g

end

lemma spot_link {e : Hy Link} (he : Ev (e ∈ circuit.links))
    (h : Wired t e.src.bank) (dy : Drop y) (i : Hy ℤ) :
    Hits (spot (cut t (.link e .unstable) i) y) (spot (cut t (.link e .stable) i) y) := by
  have sh (d : Hb.End) : SharpFace (cut t (.link e d) i) :=
    sharp_cut h.1 (he.mono fun he => circuit.link_mem_sockets.mpr he) i
  have ok := h.1.ok
  refine spot_align ok (sh _) (sh _) (centers_link h.1 he i) ?_ (dy.small ok)
    (mismatch h he ((ColorsOK.focused h.1 i).lens he) y dy.size)
  filter_upwards [((ColorsOK.good h.1.tiny).at_cycle i).side_link, he] with j g he
  exact g e he

lemma spot_main (hs : Ev (s ∈ circuit.sockets)) (h : Wired t (s.bridge circuit).bank)
    (dy : Drop y) (i : Hy ℤ) :
    Hits (spot (cut t s i) y) (spot (base t s.cord) y) := by
  have e : Ev (spot (cut t s i) y = spot (cut t s 0) y) := by
    filter_upwards [ColorsOK.face_echo (factory t.req) s i] with j g
    rw [cut, g, spot_echo]
    rfl
  refine (Hits.of_eq e).trans ?_
  rcases either s with g | ⟨e, g⟩
  · exact Hits.of_eq (g.mono fun he => congrArg (fun s => spot (cut t s 0) y) he)
  have mem : Ev (e ∈ circuit.links) := by
    filter_upwards [hs, g] with _ hs he
    rw [he] at hs
    exact circuit.link_mem_sockets.mp hs
  have he : Wired t e.src.bank := by
    refine ⟨h.1, ?_⟩
    filter_upwards [h.2, g] with _ w he
    rw [he] at w
    exact w
  exact (Hits.of_eq (g.mono fun hg => congrArg (fun s => spot (cut t s 0) y) hg)).trans
    ((spot_link mem he dy 0).trans (Hits.of_eq (g.mono (by intro _ hg; rw [hg]; rfl))))

/-- For a ray end: time given by echo with index `i`; spot given up to
quadratic error at the base face. -/
structure Glazed (t : Hy Trial) (c : Hy Cord) (y : Hy (V 3)) (i : Hy ℤ)
    (a : Hy ℝ) (p : Hy Phase) : Prop where
  time : Ev (a = (base t c).center 0 + cal.time i)
  hit : Hits p (spot (base t c) y)
  mem : Ev (c ∈ circuit.cords)
  drop : Drop y

lemma glazed {f : Hy Face} {i : Hy ℤ} {a : Hy ℝ} {p : Hy Phase}
    (hs : Ev (s ∈ circuit.sockets)) (h : Wired t (s.bridge circuit).bank)
    (dy : Drop y) (he : Ev (f = cut t s i)) (ha : Ev (a = f.center 0))
    (hp : Hits p (spot f y)) :
    Glazed t s.cord y i a p where
  mem := cord_mem hs
  drop := dy
  time := filter_all _ => by
    rw [¡ha, ¡he, ¡(center_cut h.1 hs i), Pi.add_apply, tx_zero]
  hit := hp.trans ((Hits.of_eq (he.mono fun h => congrArg (fun f => spot f y) h)).trans
    (spot_main hs h dy i))

lemma glazing {p : Hy Span} {b : Hy Bow} {E : Hy ℝ} {i j : Hy ℤ} (hp : InkSlot t p)
    (src : Ev (b.src = cut t p.src i)) (dst : Ev (b.dst = cut t p.dst j))
    (d : Drops w y z) (hb : OnTarget b 0 E w) :
    Glazed t p.src.cord y i (b.l w) (b.start w) ∧ Glazed t p.dst.cord z j (b.r w) (b.finish w) := by
  have mem := hp.1.mono Span.Ok.src
  have ok := hp.2.1.ok
  have f := (sharp_cut hp.2.1 mem i).congr (src.mono Eq.symm)
  refine ⟨glazed mem hp.2 d.left src (d.l b) (d.start ok f hb),
    glazed (hp.1.mono Span.Ok.dst) ⟨hp.2.1, ?_⟩ d.right dst (d.r b) (d.finish ok hb)⟩
  filter_upwards [hp.1, hp.2.2] with _ h e
  rw [h.node]
  exact e

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Studio
