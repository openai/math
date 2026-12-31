module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill.Helmet
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill.Periodic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Slot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPlayWedgeSector
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill

/-!
# The shoreline

The top-to-bottom transition used when padding the fill template. We
use the strict upper side of a barrier. All jumps to be gated there
already vanish on an open buffer in the wedge, and *even at red* this
suffices to kill their full jets on the interface, also in parameters.

Here we work out:

* elementary density including the red and moving versions;
* applying it to splice regular fields across this interface;
* preparing a patch, stationary cutoffs and a tighter rim so all this
  can be used with outflow and with exact agreement on the wedge.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped SmoothBranching.RealArith SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open _root_.Filter _root_.Set Branching.Ultra SmoothBranching.Ultra SmoothBranching.Wedge
open scoped _root_.ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {a : ℕ} {R : Ref a} {M N : Mold}

/-! ## The red interface -/

/-- The longitudinal barrier. -/
def sill (M : Mold) (c : View) (w : ℝ) (x : V 4) : ℝ :=
  c.ρ x * (M.hi + w - c.ρ x ^ M.δ)

theorem mem_D {c : View} {u w : ℝ} {x : V 4} :
    x ∈ M.D c u w ↔
    M.f x < u ∧ (‖c.coord x‖ ≤ M.rad → c.v x < sill M c w x) :=
  M.mem_D ..

theorem sill_mono {c : View} (h : c.r.Weights) {w w' : ℝ} (hw : w ≤ w') {x : V 4} :
    sill M c w x ≤ sill M c w' x :=
  mul_le_mul_of_nonneg_left (sub_le_sub (add_le_add le_rfl hw) le_rfl) (h.rho_nonneg _)

/-- The open buffer in the wedge where all jumps already vanish. -/
def Buffer (M : Mold) (c : View) : Set (V 4) :=
  {x | Upper M c x ∧ x ∈ M.D c 0 0.2}

section

variable {X : Type} [TopologicalSpace X]

/-- Crossing criterion with moving frames (or fixed frames). -/
structure Sluice (M : Mold) (c : X → View) (y : X → V 4) (x : X) : Prop where
  weights : (c x).r.Weights
  fixed : ∀ᶠ z in 𝓝 x, (c z).r = (c x).r
  δ : 0 < M.δ
  cap : ContinuousAt (fun z => M.f (y z)) x
  cont : ContinuousAt (fun z => (c z).coord (y z)) x
  opens : 𝓝 ((c x).coord (y x)) ≤ map (fun z => (c z).coord (y z)) (𝓝 x)

variable {c : X → View} {y : X → V 4} {x : X}

namespace Sluice

theorem v (h : Sluice M c y x) :
    ContinuousAt (fun z => (c z).v (y z)) x :=
  (continuous_apply _).continuousAt.comp h.cont

theorem sill_cont (h : Sluice M c y x) (w : ℝ) :
    ContinuousAt (fun z => sill M (c z) w (y z)) x := by
  have hr : ContinuousAt (fun z => (c z).ρ (y z)) x := by
    refine (h.weights.continuous_rho.continuousAt.comp
      (continuous_sp.continuousAt.comp h.cont)).congr ?_
    filter_upwards [h.fixed] with z hz
    rw [View.ρ, hz]; rfl
  exact hr.mul (continuousAt_const.sub (hr.rpow continuousAt_const (.inr h.δ)))

theorem upper (h : Sluice M c y x) (hx : Upper M (c x) (y x)) :
    ∀ᶠ z in 𝓝 x, Upper M (c z) (y z) :=
  (h.sill_cont (-1)).eventually_lt h.v hx

theorem wedge (h : Sluice M c y x) {u w : ℝ} (hx : y x ∈ M.D (c x) u w) :
    ∀ᶠ z in 𝓝 x, y z ∈ M.D (c z) u w := by
  obtain ⟨hf, hv⟩ := mem_D.mp hx
  have hf' := h.cap.eventually_lt continuousAt_const hf
  rcases le_or_gt ‖(c x).coord (y x)‖ M.rad with hc|hc
  · filter_upwards [hf', h.v.eventually_lt (h.sill_cont w) (hv hc)] with z hf hv
      using mem_D.mpr ⟨hf, fun _ => hv⟩
  · filter_upwards [hf', continuousAt_const.eventually_lt h.cont.norm hc] with z hf hc
      using mem_D.mpr ⟨hf, fun hb => (hc.not_ge hb).elim⟩

theorem buffer (h : Sluice M c y x) (hx : y x ∈ Buffer M (c x)) :
    ∀ᶠ z in 𝓝 x, y z ∈ Buffer M (c z) :=
  (h.upper hx.1).and (h.wedge hx.2)

/-- Even at red, the whole relevant part of the interface lies
in closure of the open buffer. -/
theorem freq (h : Sluice M c y x) {w : ℝ} (hw : w ∈ Icc (-1) 0.2)
    (he : sill M (c x) w (y x) = (c x).v (y x))
    (hf : M.f (y x) < 0) :
    ∃ᶠ z in 𝓝 x, y z ∈ Buffer M (c z) := by
  -- Vary w in the interior and the angular coordinate off zero.
  let p := (w, sp ((c x).coord (y x)))
  let U := Ioo (-1 : ℝ) 0.2 ×ˢ {(0 : V 2)}ᶜ
  have hp : p ∈ closure U := by
    rw [closure_prod_eq, closure_Ioo (by norm_num)]
    exact ⟨hw, dense_compl_singleton _ _⟩
  let r := (c x).r.rho
  let g (q : ℝ × V 2) :=
    tx (r q.2 * (M.hi + q.1 - r q.2 ^ M.δ)) q.2
  have hg : Continuous g := by
    have hr : Continuous (fun q : ℝ × V 2 => r q.2) :=
      h.weights.continuous_rho.comp continuous_snd
    exact (hr.mul ((continuous_const.add continuous_fst).sub
      (hr.rpow continuous_const fun _ => .inr h.δ))).tx continuous_snd
  have eq : g p = (c x).coord (y x) := by
    change tx (sill M (c x) w (y x)) _ = _
    rw [he]; exact tx_sp _
  have hc : (c x).coord (y x) ∈ closure (g '' U) := by
    rw [← eq]
    exact image_closure_subset_closure_image hg (mem_image_of_mem g hp)
  have fq := frequently_map.mp
    ((mem_closure_iff_frequently.mp hc).filter_mono h.opens)
  apply (fq.and_eventually (h.fixed.and (h.cap.eventually_lt continuousAt_const hf))).mono
  rintro z ⟨⟨q, ⟨⟨hlo, hhi⟩, hn⟩, e⟩, hz, hcap⟩
  have hr := h.weights.rho_pos (show q.2 ≠ 0 from hn)
  unfold g at e
  refine ⟨?_, mem_D.mpr ⟨hcap, fun _ => ?_⟩⟩
  · rw [Upper, View.ρ, View.v, hz, ← e, sp_tx, tx_zero]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right (by gcongr) _) hr
  · rw [sill, View.ρ, View.v, hz, ← e, sp_tx, tx_zero]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right (by gcongr) _) hr

theorem interface (h : Sluice M c y x)
    (hx : x ∈ frontier {z | Upper M (c z) (y z)})
    (hf : M.f (y x) < 0) :
    ∃ᶠ z in 𝓝 x, y z ∈ Buffer M (c z) := by
  apply h.freq (w := -1) ⟨le_rfl, by norm_num⟩ _ hf
  refine le_antisymm ?_ (not_lt.mp (fun he =>
    hx.2 (mem_interior_iff_mem_nhds.mpr (h.upper he))))
  by_contra! lt
  exact (mem_closure_iff_frequently.mp hx.1)
    ((h.v.eventually_lt (h.sill_cont _) lt).mono fun _ hz => hz.not_gt)

end Sluice
end

theorem shoreline {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {c : X → View} {y : X → V 4} {x : X} {g : X → Y}
    (h : ∀ᶠ z in 𝓝 x, Sluice M c y z) (hf : M.f (y x) < 0)
    (hg : ∀ᶠ z in 𝓝 x, y z ∈ Buffer M (c z) → g z = 0) :
    Shoreline {z | Upper M (c z) (y z)} g x := by
  have hg' : ∀ᶠ z in 𝓝 x, y z ∈ Buffer M (c z) → g =ᶠ[𝓝 z] 0 := by
    filter_upwards [h, hg.eventually_nhds] with z hz hg hb
    exact (hz.buffer hb).mp hg
  have hf' := h.self_of_nhds.cap.eventually_lt continuousAt_const hf
  filter_upwards [h, hf', hg'.eventually_nhds] with z hz hf hg he
  exact ((hz.interface he hf).and_eventually hg).mono fun _ e => e.2 e.1

/-! ## Reference and moving frames -/

theorem coord_periodic (h : R.OK) : Function.Periodic R.view.coord (tx R.P 0) := by
  intro y
  simp only [Ref.view, View.slot]
  rw [Pi.add_apply, tx_zero, h.aligned.periodic, sp_add, sp_tx, add_zero]

theorem coord_continuous (h : R.OK) : Continuous R.view.coord := by
  have hs : Continuous R.s :=
    continuous_iff_continuousAt.mpr fun t => (h.aligned.hasDerivAt t).continuousAt
  have ht : ContDiff ℝ 0 (fun y : V 4 => R.s (y 0)) :=
    contDiff_zero.mpr (hs.comp (continuous_apply 0))
  simp only [Ref.view, View.slot]
  exact continuous_iff_continuousAt.mpr fun y =>
    (Frame.Slot.cd_inv ht.contDiffAt contDiffAt_id.sp (h.aligned.good _).ok).continuousAt

theorem coord_opens (h : R.OK) : IsOpenMap R.view.coord := by
  refine .of_nhds_le fun y => ?_
  let g (x : V 3) := tx (y 0) ((R.s (y 0)).X x)
  have hg : Continuous g :=
    continuous_const.tx (Frame.Slot.contDiff_X (k := 0) _).continuous
  have ok := (h.aligned.good (y 0)).ok
  have e : R.view.coord ∘ g = id := by
    funext x
    simp only [g, Ref.view, View.slot, Function.comp_apply, tx_zero, sp_tx, ok.inv_X, id]
  have e' : g (R.view.coord y) = y := by
    simp only [g, Ref.view, View.slot, ok.X_inv, tx_sp]
  have hy : map g (𝓝 (R.view.coord y)) ≤ 𝓝 y := by
    simpa only [Tendsto, e'] using hg.tendsto (R.view.coord y)
  exact le_trans (by rw [map_map, e, map_id]) (map_mono hy)

/-- Quality of the frame. -/
structure Poised (R : Ref a) (c : View) : Prop where
  fixed : c.r = R.r
  weights : c.r.Weights
  periodic : Function.Periodic c.coord (tx R.P 0)
  continuous : Continuous c.coord
  opens : IsOpenMap c.coord

theorem poised_ref (h : R.OK) : Poised R R.view :=
  ⟨rfl, h.aligned.valid.weights, coord_periodic h, coord_continuous h, coord_opens h⟩

theorem poised_of_comp (h : R.OK) {c : View} {Z : V 4 → V 4}
    (ho : IsOpenMap Z) (hc : Continuous Z)
    (hp : ∀ y, Z (y + tx R.P 0) = Z y + tx R.P 0)
    (he : c = ⟨R.r, R.view.coord ∘ Z⟩) : Poised R c := by
  subst c
  have p : Function.Periodic (R.view.coord ∘ Z) (tx R.P 0) := by
    intro y
    simp only [Function.comp_apply, hp, coord_periodic h _]
  exact ⟨rfl, h.aligned.valid.weights, p,
    (coord_continuous h).comp hc, (coord_opens h).comp ho⟩

theorem δ_pos (b : M.Built R) : 0 < M.δ := by
  rw [b.δ]
  exact mul_pos (by norm_num) (Frame.common_pos _)

theorem Poised.sluice {c : View} (h : Poised R c) (b : M.Built R) (y : V 4) :
    Sluice M (fun _ => c) id y :=
  ⟨h.weights, Eventually.of_forall fun _ => rfl, δ_pos b,
    b.smooth.continuous.continuousAt, h.continuous.continuousAt, h.opens.nhds_le y⟩

theorem sluice_joint {X : Type} [TopologicalSpace X] {c : X → View} {z : X × V 4}
    (b : M.Built R) (h : ∀ᶠ p in 𝓝 z.1, Poised R (c p))
    (hc : ContinuousAt (fun q : X × V 4 => (c q.1).coord q.2) z) :
    Sluice M (fun q => c q.1) Prod.snd z := by
  have hp := h.self_of_nhds
  refine ⟨hp.weights, ?_, δ_pos b, (b.smooth.continuous.comp continuous_snd).continuousAt, hc, ?_⟩
  · filter_upwards [(continuous_fst.tendsto z).eventually h] with q hq
    exact hq.fixed.trans hp.fixed.symm
  · have hz : map (Prod.mk z.1) (𝓝 z.2) ≤ 𝓝 z :=
      (continuous_const.prodMk continuous_id).tendsto z.2
    refine le_trans ?_ (map_mono hz)
    rw [map_map]
    exact hp.opens.nhds_le z.2

theorem Poised.upper_periodic {c : View} (h : Poised R c) :
    Function.Periodic (Upper M c) (tx R.P 0) := by
  intro y
  simp only [Upper, View.v, View.ρ, h.periodic _]

theorem Poised.wedge_periodic {c : View} (h : Poised R c) (b : M.Built R) (u w : ℝ) :
    ∀ y, y + tx R.P 0 ∈ M.D c u w ↔ y ∈ M.D c u w := by
  intro y
  rw [mem_D, mem_D]; simp only [sill, View.v, View.ρ, h.periodic _, b.periodic _]

/-! ## Wedges and edges -/

theorem wedge_mono {c : View} (hc : c.r.Weights) {u u' w w' : ℝ} (hu : u ≤ u') (hw : w ≤ w') :
    M.D c u w ⊆ M.D c u' w' := by
  intro x hx
  obtain ⟨hf, hb⟩ := mem_D.mp hx
  exact mem_D.mpr ⟨hf.trans_le hu, fun h => (hb h).trans_le (sill_mono hc hw)⟩

/-- Favored wedge, leaving a buffer both at rim and red barrier when compared
with level `(-2,-2)`. We'll use this for u=2 and u=−1. -/
abbrev wd (N : Mold) (c : View) (u : ℝ) := N.D c u 0

/-- Exterior for the static splice. -/
abbrev apron (N : Mold) (c : View) :=
  {x | rad (sp x) < 0.133} \ closure (N.D c (-2) (-2))

/-- Small molds. -/
structure Sheltered (R : Ref a) (M : Mold) : Prop where
  built : M.Built R
  small (x) : M.f x ≤ 2 → rad (sp x) < 0.122

/-- Fitted to a frame, in the sense of the mold geometry. -/
structure Fits (R : Ref a) (M : Mold) (c : View) : Prop extends Sheltered R M where
  poised : Poised R c
  mold : ∃ ε, M.Fit R c ε

theorem Sheltered.at_ref [MoldAPI] (h : Sheltered R M) : Fits R M R.view :=
  ⟨h, poised_ref h.built.ok, by obtain ⟨_, _, t⟩ := h.built.fit; exact ⟨_, t⟩⟩

namespace Fits

variable {c : View} {u w : ℝ} {x : V 4}

theorem isOpen (h : Fits R M c) : IsOpen (M.D c u w) :=
  isOpen_iff_mem_nhds.mpr fun x hx => (h.poised.sluice h.built x).wedge hx

theorem closed (h : Fits R M c) (hu : |u| ≤ 2) (hw : |w| ≤ 2) :
    x ∈ closure (M.D c u w) ↔
    M.f x ≤ u ∧ (‖c.coord x‖ ≤ M.rad → c.v x ≤ sill M c w x) := by
  obtain ⟨_, hm⟩ := h.mold
  exact hm.closed_D hu hw x

theorem regular (h : Fits R M c) (hu : |u| ≤ 2) (hw : |w| ≤ 2) :
    interior (closure (M.D c u w)) = M.D c u w := by
  obtain ⟨_, hm⟩ := h.mold
  exact (hm.dip hu hw (by simp) ⟨le_rfl, by rarith [h.built.pos]⟩).interior_closure

theorem apron_upper (h : Fits R N c) (hr : rad (sp x) < 0.133) (hc : ‖c.coord x‖ ≤ N.rad)
    (hx : Upper N c x) : x ∈ apron N c :=
  ⟨hr, fun hcl =>
    hx.not_ge (((h.closed (by norm_num) (by norm_num)).mp hcl).2 hc |>.trans
      (sill_mono h.poised.weights (by norm_num)))⟩

theorem upper_not_low (h : Fits R N c) (hc : ‖c.coord x‖ ≤ N.rad)
    (hx : Upper N c x) : x ∉ N.D c (-2) (-2) :=
  fun he => hx.not_ge (((mem_D.mp he).2 hc).le.trans (sill_mono h.poised.weights (by norm_num)))

theorem closure_apron (h : Fits R N c) (hr : rad (sp x) ≤ 0.133)
    (hx : x ∉ N.D c (-2) (-2)) : x ∈ closure (apron N c) := by
  rcases hr.lt_or_eq with hlt|he
  · have ho : IsOpen {x : V 4 | rad (sp x) < 0.133} :=
      isOpen_lt (continuous_rad.comp continuous_sp) continuous_const
    change x ∈ closure (_ ∩ _ᶜ)
    refine ho.inter_closure ⟨hlt, ?_⟩
    rw [closure_compl, h.regular (by norm_num) (by norm_num)]
    exact hx
  · have lim : Tendsto (fun t : ℝ => t • x) (𝓝[<] 1) (𝓝 x) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa only [one_smul] using!
        ((tendsto_id (x := 𝓝 (1 : ℝ))).smul (tendsto_const_nhds (x := x)))
    apply mem_closure_of_tendsto lim
    filter_upwards [Ioo_mem_nhdsLT (show (0.99 : ℝ) < 1 by norm_num)] with t ht
    have e : rad (sp (t • x)) = t * 0.133 := by
      change rad (t • sp x) = _
      rw [rad_smul, abs_of_pos (by linarith only [ht.1]), he]
    refine ⟨show rad (sp _) < _ by linarith only [e,ht.2], fun hin => ?_⟩
    have hf := ((h.closed (by norm_num) (by norm_num)).mp hin).1
    linarith only [e, ht.1, h.small _ (hf.trans (by norm_num))]

end Fits

/-! ## The patch -/

structure Mask where
  χ : V 4 → ℝ
  β : V 4 → ℝ
  /-- Region where we can read all high estimates on the red patch. -/
  work : Set (V 4)
  /-- χ plateau. -/
  middle : Set (V 4)
  /-- β plateau. -/
  core : Set (V 4)

structure Screen (P : ℝ) (u : V 4 → ℝ) (work on_ : Set (V 4)) : Prop where
  smooth : ContDiff ℝ ∞ u
  periodic : Function.Periodic u (tx P 0)
  off {y} : y ∉ work → u =ᶠ[𝓝 y] 0
  one : EqOn u 1 on_

structure Patch (R : Ref a) (M N : Mold) (W : Mask) (δ ε : ℝ) : Prop where
  broad : Sheltered R M
  rim : Sheltered R N
  refines : N.Refines M
  tight : N.Tight R ε
  pos : 0 < ε
  χ : Screen R.P W.χ W.work W.middle
  β : Screen R.P W.β W.middle W.core
  work : IsOpen W.work
  middle : IsOpen W.middle
  core : IsOpen W.core
  core_sub : W.core ⊆ W.middle
  middle_sub : W.middle ⊆ W.work
  cap {y} : y ∈ W.work → M.f y < 0
  width {y} : y ∈ W.work → ‖R.view.coord y‖ + ε < min δ M.rad
  narrow {y} : M.f y < -2 → ‖R.view.coord y‖ ≤ 2 * ε → y ∈ W.core

variable {δ ε : ℝ} {W : Mask}

theorem screen {g : V 4 → ℝ} (hg : Continuous g)
    {P : ℝ} (hp : Function.Periodic g (tx P 0)) (hP : 0 < P)
    {l r : ℝ} (hl : l < r) :
    ∃ u, Screen P u {y | g y < r} {y | g y < l} := by
  obtain ⟨b, hb, hb'⟩ := exists_between hl
  have d : Disjoint {y | b ≤ g y} {y | g y ≤ l} :=
    disjoint_left.mpr fun _ ha hc => hb.not_ge (le_trans ha hc)
  obtain ⟨u, sm, per, zero, one⟩ :=
    shutter hP (isClosed_le continuous_const hg) (isClosed_le hg continuous_const)
      (by intro; simp only [mem_ofPred, hp _]) (by intro; simp only [mem_ofPred, hp _]) d
  refine ⟨u, sm, per, ?_, fun y hy => one (show g y ≤ l from le_of_lt hy)⟩
  intro y hy
  have lt := hb'.trans_le (not_lt.mp hy)
  filter_upwards [continuousAt_const.eventually_lt hg.continuousAt lt] with _ h
  exact zero h.le

theorem prepare [Mold.ConstructionAPI] (b : Sheltered R M) (hd : 0 < δ) :
    ∃ N W ε, Patch R M N W δ ε := by
  -- choose ε cushion; use unnormalized scale
  let ε := min δ M.rad / 10
  have e : 0 < ε := div_pos (lt_min hd b.built.rad_pos) (by norm_num)
  obtain ⟨N, hb, refines, _, tight⟩ := Mold.exists_refinement b.built ε e
  have rim : Sheltered R N :=
    ⟨hb, fun y hy => b.small y ((refines.thin hy).le.trans (by norm_num))⟩
  let g (y : V 4) := max ((M.f y + 2)*3*ε) ‖R.view.coord y‖
  have c := poised_ref b.built.ok
  have hg : Continuous g :=
    ((((b.built.smooth.continuous.add continuous_const).mul
      continuous_const).mul continuous_const).max c.continuous.norm)
  have hp : Function.Periodic g (tx R.P 0) := by
    intro y; simp only [g, b.built.periodic y, c.periodic y]
  have p := b.built.ok.aligned.pos
  have o (r : ℝ) : IsOpen {y | g y < r} := isOpen_lt hg continuous_const
  have sub {r s : ℝ} (h : r < s) : {y | g y < r} ⊆ {y | g y < s} :=
    fun _ h' => lt_trans h' h
  have h₁ : 3*ε < 4*ε := by rarith [e]
  have h₂ : 4*ε < 6*ε := by rarith [e]
  obtain ⟨χ, hc⟩ := screen hg hp p h₂
  obtain ⟨β, hb⟩ := screen hg hp p h₁
  refine ⟨N, ⟨χ, β, _, _, _⟩, ε, b, rim, refines, tight, e, hc, hb,
    o _, o _, o _, sub h₁, sub h₂, ?_, ?_, ?_⟩
  · intro y hy
    change g y < 6*ε at hy
    have := lt_of_mul_lt_mul_right (max_lt_iff.mp hy).1 e.le
    rarith [this]
  · intro y hy
    change g y < 6*ε at hy
    rarith [(max_lt_iff.mp hy).2, e, show ε = min δ M.rad / 10 from rfl]
  · intro y hy hw
    change g y < 3*ε
    exact max_lt ((mul_lt_mul_of_pos_right (by rarith [hy]) e)) (by rarith [hw,e])

namespace Patch

variable (b : Patch R M N W δ ε) {y : V 4}

theorem small (b : Patch R M N W δ ε) (hy : y ∈ W.work) :
    rad (sp y) < 0.122 :=
  b.broad.small y ((b.cap hy).le.trans (by norm_num))

theorem space (b : Patch R M N W δ ε) (hy : y ∈ W.work) :
    ‖sp y‖ < 1 / 3 :=
  (norm_le_rad _).trans_lt ((b.small hy).trans (by norm_num))

end Patch

/-- The patch at a current frame. -/
structure Deck (R : Ref a) (M N : Mold) (W : Mask) (δ ε : ℝ) (c : View) : Prop
    extends Patch R M N W δ ε where
  fit : Fits R N c
  close {y} : M.f y ≤ 2 → dist (c.coord y) (R.view.coord y) < ε
  narrow_now {y} : N.f y ≤ 2 → ε ≤ ‖c.coord y‖ → ‖c.coord y‖ ≤ N.rad →
    c.v y < sill N c (-2) y

theorem Patch.deck [MoldAPI] (b : Patch R M N W δ ε)
    {c : Hy View} (h : Close R c) (hp : Ev (Poised R c)) :
    Ev (Deck R M N W δ ε c) := by
  obtain ⟨_, _, hfit⟩ := b.rim.built.fits
  have clo : Ev (∀ y, M.f y ≤ 2 → dist (c.coord y) (R.view.coord y) < ε) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    simp only [dist_eq_norm]
    have m := h.value y (hy.mono fun hy => ⟨rad_nonneg _, (b.broad.built.inside _ hy).le⟩)
    simpa only [abs_norm, abs_one, mul_one] using m.lt_mul b.pos
  filter_upwards [hp, clo, hfit c h, b.rim.built.tight b.tight h] with i hp hc hf ht
  refine ⟨b, ⟨b.rim, hp, _, hf⟩, fun {_} => hc _, ?_⟩
  intro y hy hlo hhi
  simpa only [sub_eq_add_neg, sill] using ht y hy hlo hhi

/-- Upper splice locus. -/
def lace (M : Mold) (W : Mask) (c : View) : Set (V 4) :=
  W.core ∩ {y | Upper M c y}

theorem sill_eq (h : N.Refines M) (c : View) :
    sill N c = sill M c := by
  funext w y
  simp only [sill, h.hi, h.δ]

namespace Deck

variable {c : View} {y : V 4} {u : ℝ}
variable (d : Deck R M N W δ ε c)
include d

theorem patch_width (hy : y ∈ W.work) : ‖c.coord y‖ < min δ M.rad := by
  have hd := d.close ((d.cap hy).le.trans (by norm_num))
  have ht : ‖c.coord y‖ - ‖R.view.coord y‖ ≤ dist (c.coord y) (R.view.coord y) :=
    norm_sub_norm_le ..
  rarith [hd,ht,d.width hy]

theorem helmet (hy : y ∈ W.work) : ‖c.coord y‖ < δ :=
  (lt_min_iff.mp (d.patch_width hy)).1

theorem upper_n {y : V 4} (h : Upper M c y) : Upper N c y := by
  change sill N c _ _ < _
  rw [sill_eq d.refines]
  exact h

theorem rim_width (hy : y ∈ W.work) : ‖c.coord y‖ ≤ N.rad := by
  rw [d.refines.rad]
  exact (lt_min_iff.mp (d.patch_width hy)).2.le

theorem not_low (hy : y ∈ W.work) (h : Upper M c y) : y ∉ N.D c (-2) (-2) :=
  d.fit.upper_not_low (d.rim_width hy) (d.upper_n h)

theorem sluice (y : V 4) : Sluice M (fun _ => c) id y :=
  d.fit.poised.sluice d.broad.built y

theorem lace_open : IsOpen (lace M W c) :=
  d.core.inter (isOpen_iff_mem_nhds.mpr fun y hy => (d.sluice y).upper hy)

theorem tight_core (hy : N.f y ≤ 2) (hc : ‖c.coord y‖ ≤ N.rad)
    (hs : sill N c 0 y ≤ c.v y) : y ∈ W.core := by
  have ht : ‖c.coord y‖ < ε := by
    by_contra! e
    exact (d.narrow_now hy e hc).not_ge
      ((sill_mono d.fit.poised.weights (by norm_num)).trans hs)
  have th := d.refines.thin hy
  apply d.narrow th
  have hd := d.close (th.le.trans (by norm_num))
  rw [dist_comm] at hd
  have t : ‖R.view.coord y‖ - ‖c.coord y‖ ≤ dist (R.view.coord y) (c.coord y) :=
    norm_sub_norm_le ..
  rarith [t,hd,ht]

theorem buffer_gate (yf : N.f y ≤ 2) (hc : ‖c.coord y‖ ≤ N.rad)
    (he : sill N c 0 y = c.v y) :
    y ∈ closure (lace M W c ∩ Buffer M c) := by
  have cor := d.tight_core yf hc he.le
  rw [sill_eq d.refines] at he
  apply mem_closure_iff_frequently.mpr
  have fq := (d.sluice y).freq (by constructor <;> norm_num) he
    ((d.refines.thin yf).trans (by norm_num))
  exact (fq.and_eventually (d.core.mem_nhds cor)).mono fun _ hz => ⟨⟨hz.2, hz.1.1⟩, hz.1⟩

/-- Added points are all in the exact splice patch, including the red
point, which can be approached from inside the splice patch. -/
theorem added (hu : u ≤ 2) (hy : y ∈ N.cap u \ wd N c u) :
    y ∈ closure (lace M W c) := by
  have yf : N.f y ≤ 2 := (le_of_lt hy.1).trans hu
  obtain ⟨hc, hv⟩ : ‖c.coord y‖ ≤ N.rad ∧ sill N c 0 y ≤ c.v y := by
    by_contra! h; exact hy.2 (mem_D.mpr ⟨hy.1, h⟩)
  have cor := d.tight_core yf hc hv
  rcases hv.lt_or_eq with h|h
  · rw [sill_eq d.refines] at h
    exact subset_closure ⟨cor, (sill_mono d.fit.poised.weights (by norm_num)).trans_lt h⟩
  · exact closure_mono inter_subset_left (d.buffer_gate yf hc h)

/-- Boundary points: the rim proper, or also approachable through the
upper buffer. -/
theorem edge (hu : |u| ≤ 2) (hy : y ∈ frontier (wd N c u)) :
    N.f y = u ∨ y ∈ closure (lace M W c ∩ Buffer M c) := by
  obtain ⟨yf, hh⟩ := (d.fit.closed hu (by norm_num)).mp hy.1
  rcases yf.eq_or_lt with e | e
  · exact .inl e
  right
  have yn : y ∉ wd N c u := fun h =>
    hy.2 ((d.fit.isOpen.interior_eq).symm ▸ h)
  obtain ⟨hc, hv⟩ : ‖c.coord y‖ ≤ N.rad ∧ sill N c 0 y ≤ c.v y := by
    by_contra! h; exact yn (mem_D.mpr ⟨e, h⟩)
  exact d.buffer_gate (yf.trans (abs_le.mp hu).2) hc (hv.antisymm (hh hc))

/-- Wedge inclusions. -/
theorem wd_sub (hu : u ≤ 2) : wd N c u ⊆ M.D c 0 0.2 := by
  rw [wd, d.refines.D_eq c hu (show -2 ≤ 0 by norm_num)]
  exact inter_subset_left.trans (wedge_mono d.fit.poised.weights le_rfl (by norm_num))

theorem low_sub (hu : -2 ≤ u) : N.D c (-2) (-2) ⊆ wd N c u :=
  wedge_mono d.fit.poised.weights hu (by norm_num)

end Deck

/-! ## Compactness and rim separation -/

section

variable {c : Hy View} {y : Hy (V 4)}

theorem echo_rad {P r : ℝ} (hP : 0 < P) (h : Ev (rad (sp y) ≤ r)) :
    ∃ x, Echo P y x :=
  echo hP ((Bound.of_le (.of_forall (norm_nonneg _))
    (h.mono fun h => (norm_le_rad _).trans h)).trans (.const r))

theorem tiny_iff {E : Type} [SeminormedAddCommGroup E] {v : Hy E} :
    ‖v‖ ≺ 1 ↔ Near (𝓝 0) v := by rw [near_nhds_iff]; simp only [dist_zero_right]

theorem Echo.coord {x : V 4} (h : Echo R.P y x) (b : R.OK) (hc : Close R c)
    (hy : Ev (y ∈ R.chamber)) : Near (𝓝 (R.view.coord x)) (c.coord y) := by
  have p := poised_ref b
  have t := h.map p.periodic p.continuous.continuousAt
  simpa only [zero_add, sub_add_cancel] using (tiny_iff.mp (hc.value y hy)).add t

theorem box_zero (b : N.Built R) : 0 ∈ N.box R.view := by
  have r : 0 < N.R := b.core_valid.R.1
  have z : 0 < N.Z := by unfold Mold.Z; rarith [b.hi,b.lo]
  constructor
  · simpa using (mul_pos r z).le
  · simpa using r.le

theorem far (b : N.Built R) (hc : Close R c)
    (hy : Ev (|N.f y| ≤ 2)) : ¬ ‖c.coord y‖ ≺ 1 := by
  intro tiny
  have hr := hy.mono fun h => (b.inside _ (abs_le.mp h).2).le
  obtain ⟨x,h⟩ := echo_rad b.ok.aligned.pos hr
  have hzero := (h.coord b.ok hc (hr.mono fun hr =>
    ⟨rad_nonneg _, hr⟩)).unique (tiny_iff.mp tiny)
  have lt := (b.box_fits x (hzero.symm ▸ box_zero b)).2
  have e := (h.map b.periodic b.smooth.continuous.continuousAt).mem (gt_mem_nhds lt)
  exact ev_not.mp (e.mono fun h => fun h' => (abs_le.mp h').1.not_gt h) hy

theorem Echo.persists [MoldAPI] {u w : ℝ} {x : V 4} (h : Echo R.P y x)
    (b : N.Built R) (hc : Close R c) (hu : |u| ≤ 2) (hw : |w| ≤ 2) :
    (x ∈ N.D R.view u w → Ev (y ∈ N.D c u w)) ∧
    (Ev (y ∈ closure (N.D c u w)) → x ∈ closure (N.D R.view u w)) := by
  obtain ⟨i,h⟩ := h
  refine b.persists hu hw hc (k := -i) ?_
  have e (n : ℤ) : tx (↑(-n) * R.P) (0 : V 3) = -(n • tx R.P 0) := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp
  simp only [e, ← sub_eq_add_neg, sub_sub_eq_add_sub]
  exact near_nhds_iff.mp h

/-- A locus (such as the senders and sensors) staying away from both
boundaries. -/
theorem locus_persists [MoldAPI] (b : N.Built R) (hc : Close R c)
    {L : Set (V 4)} (hp : Function.Periodic (fun x => x ∈ L) (tx R.P 0))
    (hl : IsClosed L) (h : L ⊆ N.D R.view (-2) (-2)) :
    Ev (L ⊆ N.D c (-2) (-2)) := by
  change Ev (∀ y, y ∈ L → y ∈ N.D c (-2) (-2))
  refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
  have hr := hy.mono fun hy =>
    (b.inside _ ((mem_D.mp (h hy)).1.le.trans (by norm_num))).le
  obtain ⟨x,hx⟩ := echo_rad b.ok.aligned.pos hr
  exact (hx.persists b hc (by norm_num) (by norm_num)).1 (h (hx.closed hp hl hy))

end

/-! ## Application to a helmet -/

/-- Patch certificates in a moving frame, including the transport. -/
structure MapDeck (R : Ref a) (M N : Mold) (W : Mask) (δ ε : ℝ)
    (c : View) (Z : V 4 → V 4) : Prop extends Deck R M N W δ ε c where
  frame : c = ⟨R.r, R.view.coord ∘ Z⟩
  maps {y} : y ∈ W.work → rad (sp (Z y)) < 0.133
  ref_fit : Fits R N R.view

theorem MapDeck.apron {c : View} {Z : V 4 → V 4} {y : V 4}
    (d : MapDeck R M N W δ ε c Z)
    (hy : y ∈ W.work) (h : Upper M c y) : Z y ∈ apron N R.view := by
  have hu := d.upper_n h
  have hw := d.rim_width hy
  rw [d.frame] at hu hw
  exact d.ref_fit.apron_upper (d.maps hy) hw hu

theorem σtiny : pulse.σ ≺ 1 := by ugrow [pulse.σ_sub, pulse.a_sub]

namespace Helmet

variable [Keys] {e : Cal.Env} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {c : Hy (Cue e → View)} {p : Hy (Cue e)}
variable {u force guide : Arc e (V 4 → E)} {k : ℕ} {d : Data e E}

/-- Joint continuity of transport. -/
theorem Here.joint (h : Here R M u force guide c k d p) :
    Ev (∀ y, ContinuousAt (Function.uncurry d.Z) (p,y)) := by
  apply ev_forall.mpr
  intro y
  apply (h.shift y).cd.mono
  intro i hi
  refine (hi.continuousAt.add continuousAt_snd).congr ?_
  exact Eventually.of_forall fun _ => sub_add_cancel ..

theorem Here.poised (h : Here R M u force guide c k d p) (b : R.OK) :
    Ev (Poised R (c p)) := by
  filter_upwards [h.opens, h.joint, h.timeZ, h.frame] with i ho hc ht hf
  refine poised_of_comp b ho (continuous_iff_continuousAt.mpr fun y => ?_) ht hf
  exact (hc y).comp (continuousAt_const.prodMk continuousAt_id)

theorem Here.mapDeck [MoldAPI] (h : Here R M u force guide c k d p)
    (b : Patch R M N W d.δ ε) :
    Ev (MapDeck R M N W d.δ ε (c p) (d.Z p)) := by
  have m : Ev (∀ y, y ∈ W.work → rad (sp (d.Z p y)) < 0.133) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    have small := hy.mono fun hy => (b.small hy).le
    obtain ⟨x, hx⟩ := echo_rad b.broad.built.ok.aligned.pos small
    have hd : Near (𝓝 0) (d.Z p y - y) :=
      tiny_iff.mp ((Budget.bound_base.mp (h.shift y).val).trans_strict σtiny)
    have hz : Echo R.P (d.Z p y) x := by simpa using hx.add hd
    have hr : rad (sp x) ≤ 0.122 :=
      (hx.space.map_nhds continuous_rad.continuousAt).closed isClosed_Iic small
    exact (hz.space.map_nhds continuous_rad.continuousAt).mem
      (gt_mem_nhds (hr.trans_lt (by norm_num)))
  filter_upwards [b.deck h.close (h.poised b.broad.built.ok), h.frame, m] with i d fr m
  exact ⟨d, fr, fun {_} => m _, b.rim.at_ref⟩

variable {r : ℝ}

theorem Fit.sluice (h : Fit R M u force guide c k d r) (b : N.Built R)
    (hp : Ev (‖p‖ < r)) :
    Ev (∀ y : V 4, Sluice N (fun z : Cue e × V 4 => c z.1) Prod.snd (p,y)) := by
  have u : Ev (∀ q : Cue e, ‖q‖ < r → Poised R (c q) ∧
      c q = ⟨R.r, R.view.coord ∘ d.Z q⟩) := by
    refine ev_forall.mpr fun q => ev_imp.mpr fun hq => ?_
    have here := h.here q hq
    exact (here.poised b.ok).and here.frame
  filter_upwards [u, hp, (h.here p hp).joint] with i u hp hc
  intro y
  have near : ∀ᶠ q in 𝓝 p, ‖q‖ < r :=
    continuousAt_id.norm.eventually_lt continuousAt_const hp
  apply sluice_joint b (near.mono fun q hq => (u q hq).1)
  refine ((coord_continuous b.ok).continuousAt.comp (hc y)).congr ?_
  filter_upwards [continuousAt_fst.eventually near] with q hq
  rw [(u q.1 hq).2]; rfl

end Helmet

/-! ## Glazing: placing a term into a spatially repeated patch

The simplest operation has no gate; only estimates in the patch matter.
For the gated version, we'll use the shoreline above.
-/

variable {X E : Type}

section

variable [AddCommGroup E] [Module ℝ E]

/-- Glaze with an arbitrary shutter (possibly already gated). -/
def glaze (χ : V 4 → ℝ) : (V 4 → E) →ₗ[ℝ] (V 4 → E) :=
  LinearMap.pi fun y => χ (tile y) • LinearMap.proj (tile y)

/-- Gated shutter. -/
def gate (M : Mold) (W : Mask) (c : View) : V 4 → ℝ :=
  {x | Upper M c x}.indicator W.β

/-- Glaze through the gated shutter. -/
abbrev latch (M : Mold) (W : Mask) (c : View) : (V 4 → E) →ₗ[ℝ] (V 4 → E) :=
  glaze (gate M W c)

variable {χ : V 4 → ℝ} {c : View} {y : V 4} {f g : V 4 → E} {P : ℝ}

lemma glaze_apply (χ) (f : V 4 → E) (y) : glaze χ f y = χ (tile y) • f (tile y) := rfl

lemma glaze_tiled : Tiled (glaze χ f) := by
  intro i y
  simp only [glaze_apply, tiled_tile i y]

lemma glaze_shift (h : Function.Periodic χ (tx P 0))
    (e : ∀ y, f (y + tx P 0) = g y) (y) :
    glaze χ f (y + tx P 0) = glaze χ g y := by
  simp only [glaze_apply, tile_time, h _, e]

lemma glaze_periodic (h : Function.Periodic χ (tx P 0))
    (e : Function.Periodic f (tx P 0)) : Function.Periodic (glaze χ f) (tx P 0) :=
  glaze_shift h e

lemma Deck.gate_periodic (d : Deck R M N W δ ε c) :
    Function.Periodic (gate M W c) (tx R.P 0) := by
  intro y
  classical
  simp only [gate, indicator_apply, mem_ofPred, d.fit.poised.upper_periodic y, d.β.periodic y]

lemma Patch.glaze_eq (b : Patch R M N W δ ε) (hy : y ∈ W.middle) :
    glaze W.χ f y = f y := by
  rw [glaze_apply, tile_eq ((b.space (b.middle_sub hy)).trans (by norm_num)), b.χ.one hy]
  exact one_smul _ _

lemma Patch.latch_eq (b : Patch R M N W δ ε) (hy : y ∈ lace M W c) :
    latch M W c f y = f y := by
  have small := b.space (b.middle_sub (b.core_sub hy.1))
  rw [latch, glaze_apply, tile_eq (small.trans (by norm_num)), gate,
    indicator_of_mem hy.2, b.β.one hy.1]
  exact one_smul _ _

lemma Patch.glaze_zero (b : Patch R M N W δ ε) (h : EqOn f 0 W.work) :
    glaze W.χ f = 0 := by
  funext y
  by_cases hy : tile y ∈ W.work
  · rw [glaze_apply, h hy]; exact smul_zero _
  rw [glaze_apply, (b.χ.off hy).self_of_nhds]; exact zero_smul _ _

lemma Patch.latch_zero_at (b : Patch R M N W δ ε)
    (h : tile y ∈ W.middle → Upper M c (tile y) → f (tile y) = 0) :
    latch M W c f y = 0 := by
  rw [latch, glaze_apply, gate]
  by_cases hy : tile y ∈ {x | Upper M c x}
  · rw [indicator_of_mem hy]
    by_cases hm : tile y ∈ W.middle
    · rw [h hm hy]; exact smul_zero _
    rw [(b.β.off hm).self_of_nhds]; exact zero_smul _ _
  rw [indicator_of_notMem hy, zero_smul]

lemma Patch.latch_zero (b : Patch R M N W δ ε)
    (h : ∀ y ∈ W.middle, Upper M c y → f y = 0) :
    latch M W c f = 0 :=
  funext fun _ => b.latch_zero_at (h _)

lemma Patch.latch_congr (b : Patch R M N W δ ε)
    (h : ∀ y ∈ W.middle, Upper M c y → f y = g y) :
    latch M W c f = latch M W c g := by
  rw [← sub_eq_zero, ← map_sub]
  exact b.latch_zero fun y hy hu => sub_eq_zero.mpr (h y hy hu)

/-- Gated terms that vanish on the buffer will vanish on the whole
refined wedge, leaving the old construction intact there. -/
lemma Deck.latch_wd (d : Deck R M N W δ ε c)
    (h : ∀ y ∈ W.middle, y ∈ Buffer M c → f y = 0) :
    EqOn (latch M W c f) 0 (wd N c 2) := by
  intro y hy
  have hr := d.rim.small _ (mem_D.mp hy).1.le
  apply d.toPatch.latch_zero_at
  rw [tile_eq ((norm_le_rad _).trans_lt (hr.trans (by norm_num)))]
  exact fun hm hu => h y hm ⟨hu, d.wd_sub le_rfl hy⟩

end

section
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {p : Hy X} {y : Hy (V 4)} {B : Budget} {k : ℕ} {A : Hy ℝ}

variable {P : ℝ} {χ : V 4 → ℝ} {U T : Set (V 4)}

theorem Screen.jet (s : Screen P χ U T) (hp : 0 < P)
    (small : ∀ x ∈ U, ‖sp x‖ < 1 / 3)
    {f : Hy (X → V 4 → E)}
    (hf : ∀ y : Hy (V 4), Ev (y ∈ U) → JetAt B k A (Function.uncurry f) (p,y)) :
    JetAt B k A (fun z : X × V 4 => glaze χ (f z.1) z.2) (p,y) := by
  have t (x : Hy (V 4)) :
      JetAt B k A (fun z : X × V 4 => χ z.2 • f z.1 z.2) (p,x) := by
    by_cases hu : Ev (x ∈ U)
    · obtain ⟨z,hz⟩ := echo hp ((Bound.of_le (.of_forall (norm_nonneg _))
        (hu.mono fun h => (small _ h).le)).trans (.const _))
      have j : JetAt B k 1 χ x :=
        hz.jet s.periodic (s.smooth.of_le (show ↑k ≤ (∞ : ℕ∞ω) from WithTop.coe_le_coe.mpr le_top)).contDiffAt
      simpa only [one_mul] using!
        (Osc.id.snd.into (x := (p,x)) j).smul (hf x hu) (.const _)
    · refine JetAt.zero.congr ((ev_not.mpr hu).mono fun h => ?_)
      filter_upwards [continuousAt_snd.eventually (s.off h)] with _ z using
        (congrArg (· • _) z).trans (zero_smul _ _)
  apply tiled_joint p y (.of_forall (Eventually.of_forall fun q => glaze_tiled (χ := χ) (f := f q)))
  refine (t _).congr (.of_forall ?_)
  intro i
  have lt := (norm_sp_tile y).trans_lt (show (1 : ℝ)/2 < 2/3 by norm_num)
  filter_upwards [continuousAt_snd.eventually
    (continuous_sp.norm.continuousAt.eventually_lt continuousAt_const lt)] with z hz
  refine comp_tile_eq (f := fun x => χ x • f z.1 x) ?_ hz
  intro x hx
  rw [(s.off (fun e => hx.not_gt (small _ e))).self_of_nhds]
  exact zero_smul _ _

theorem Screen.jet_at (s : Screen P χ U T) (hp : 0 < P)
    (small : ∀ x ∈ U, ‖sp x‖ < 1 / 3)
    {f : Hy (V 4 → E)}
    (hf : ∀ y : Hy (V 4), Ev (y ∈ U) → JetAt B k A f y) :
    JetAt B k A (glaze χ f) y :=
  (Osc.const.pair Osc.id).into
    (s.jet (X := ℝ) (p := fun [_] => 0) hp small (f := fun _ => f)
      (fun _ h => Osc.id.snd.into (hf _ h)))

lemma latch_as_glaze (c : View) (f : V 4 → E) :
    latch M W c f = glaze W.β ({y | Upper M c y}.indicator f) := by
  funext y
  rw [latch, glaze_apply, glaze_apply, gate]
  by_cases h : tile y ∈ {y | Upper M c y}
  · rw [indicator_of_mem h, indicator_of_mem h]
  · rw [indicator_of_notMem h, indicator_of_notMem h, zero_smul, smul_zero]

namespace Patch

variable (b : Patch R M N W δ ε)
include b

theorem latch_jet {c : Hy (X → View)} {f : Hy (X → V 4 → E)}
    (hs : Ev (∀ᶠ q in 𝓝 p, ∀ y, Sluice M (fun z : X × V 4 => c z.1) Prod.snd (q,y)))
    (hz : Ev (∀ᶠ q in 𝓝 p, ∀ y ∈ W.middle, y ∈ Buffer M (c q) → f q y = 0))
    (hf : ∀ y : Hy (V 4), Ev (y ∈ W.middle) → Ev (ContDiffAt ℝ k (Function.uncurry f) (p,y)))
    (hj : ∀ y : Hy (V 4), Ev (y ∈ W.middle) → Ev (Upper M (c p) y) →
      JetAt B k A (Function.uncurry f) (p,y)) :
    JetAt B k A (fun z : X × V 4 => latch M W (c z.1) (f z.1) z.2) (p,y) := by
  simp only [latch_as_glaze]
  apply b.β.jet (f := fun q => {y | Upper M (c q) y}.indicator (f q))
    b.broad.built.ok.aligned.pos (fun _ h => b.space (b.middle_sub h))
  intro x hx
  have jet : JetAt B k A
      ({z : X × V 4 | Upper M (c z.1) z.2}.indicator (Function.uncurry f)) (p,x) := by
    refine cutJet ?_ (hf x hx) (hj x hx)
    filter_upwards [hs, hz, hx] with i hs hz hx
    apply shoreline (X := X × V 4) (x := (p,x)) (y := Prod.snd) _ (b.cap (b.middle_sub hx))
    · filter_upwards [continuousAt_fst.eventually hz,
        continuousAt_snd.eventually_mem (b.middle.mem_nhds hx)] with q hq h
      exact hq _ h
    · filter_upwards [continuousAt_fst.eventually hs] with q hq
      exact hq q.2
  exact jet

theorem latch_jet_at {c : Hy View} {f : Hy (V 4 → E)}
    (hd : Ev (Deck R M N W δ ε c))
    (hz : Ev (∀ y ∈ W.middle, y ∈ Buffer M c → f y = 0))
    (hf : ∀ y : Hy (V 4), Ev (y ∈ W.middle) → Ev (ContDiffAt ℝ k f y))
    (hj : ∀ y : Hy (V 4), Ev (y ∈ W.middle) → Ev (Upper M c y) → JetAt B k A f y) :
    JetAt B k A (latch M W c f) y := by
  simp only [latch_as_glaze]
  apply b.β.jet_at b.broad.built.ok.aligned.pos (fun _ h => b.space (b.middle_sub h))
  intro x hx
  apply cutJet _ (hf x hx) (hj x hx)
  filter_upwards [hd,hz,hx] with i d hz hx
  exact shoreline (Eventually.of_forall d.sluice) (b.cap (b.middle_sub hx))
    ((b.middle.eventually_mem hx).mono fun _ hy => hz _ hy)

end Patch

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill
