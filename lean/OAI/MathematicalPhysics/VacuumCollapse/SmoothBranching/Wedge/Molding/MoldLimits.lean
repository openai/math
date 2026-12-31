module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.Mold
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPlayWedgeSector
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ReadingAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Limits in wedge geometry

The strict inequalities of a reference geometry will be efficiently
used by compactness modulo echo. Here we develop basic limits
(points and their echoes, slots, coordinates, normals, sheet gap).
Includes the close-view lemma.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.Molding

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open Cone.Extensions SmoothBranching.Extensions Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith
open _root_.Filter _root_.Set Ultra SmoothBranching.Frame Ultra.Frame Geometry Bichar
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-! ## First-order limits -/

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f₀ : E → F} {f : Hy (E → F)} {x₀ : E} {x : Hy E}

structure First (f₀ : E → F) (x₀ : E) (f : Hy (E → F)) (x : Hy E) : Prop where
  diff₀ : DifferentiableAt ℝ f₀ x₀
  diff : Ev (DifferentiableAt ℝ f x)
  val : Near (𝓝 (f₀ x₀)) (f x)
  d : Near (𝓝 (fderiv ℝ f₀ x₀)) (fderiv ℝ f x)

lemma first_of_cd (hc : ContDiffAt ℝ 1 f₀ x₀) (hx : Near (𝓝 x₀) x) :
    First f₀ x₀ f₀ x where
  diff₀ := hc.differentiableAt one_ne_zero
  diff := (hx.ev (hc.eventually (by simp))).mono fun h => h.differentiableAt one_ne_zero
  val := hx.map_nhds hc.continuousAt
  d := hx.map_nhds (hc.continuousAt_fderiv one_ne_zero)

namespace First
variable (hf : First f₀ x₀ f x)
include hf

lemma comp {g₀ : F → G} {g : Hy (F → G)} (hg : First g₀ (f₀ x₀) g (f x)) :
    First (g₀ ∘ f₀) x₀ (g ∘ f) x where
  diff₀ := hg.diff₀.comp _ hf.diff₀
  diff := by filter_upwards [hg.diff,hf.diff] with _ h h' using h.comp _ h'
  val := hg.val
  d := by
    rw [fderiv_comp _ hg.diff₀ hf.diff₀]
    refine ((hg.d.prodMk hf.d).map_nhds (f := fun z => z.1 ∘L z.2) (by fun_prop)).congr ?_
    filter_upwards [hg.diff,hf.diff] with _ h h' using (fderiv_comp _ h h').symm

lemma prod {g₀ : E → G} {g : Hy (E → G)} (hg : First g₀ x₀ g x) :
    First (fun y => (f₀ y, g₀ y)) x₀ (fun y => (f y, g y)) x where
  diff₀ := hf.diff₀.prodMk hg.diff₀
  diff := by filter_upwards [hf.diff,hg.diff] with _ h h' using h.prodMk h'
  val := hf.val.prodMk hg.val
  d := by
    rw [(hf.diff₀.hasFDerivAt.prodMk hg.diff₀.hasFDerivAt).fderiv]
    refine ((hf.d.prodMk hg.d).map_nhds (ContinuousLinearMap.prodL ℝ).continuous.continuousAt).congr ?_
    filter_upwards [hf.diff,hg.diff] with _ h h' using
      (h.hasFDerivAt.prodMk h'.hasFDerivAt).fderiv.symm

lemma post {g : F → G} (hg : ContDiffAt ℝ 1 g (f₀ x₀)) :
    First (g ∘ f₀) x₀ (g ∘ f) x := hf.comp (first_of_cd hg hf.val)

end First

lemma first_lin (L : E →L[ℝ] F) (h : Near (𝓝 (L x₀)) (L x)) :
    First L x₀ (fun y => L y) x :=
  ⟨L.differentiableAt, .of_forall L.differentiableAt, h, by simpa using Near.const L⟩

lemma First.pre_lin {L : G →L[ℝ] E} {z₀ : G} {z : Hy G} (hf : First f₀ (L z₀) f (L z)) :
    First (f₀ ∘ L) z₀ (fun y => f (L y)) z where
  diff₀ := hf.diff₀.comp _ L.differentiableAt
  diff := hf.diff.mono fun h => h.comp _ L.differentiableAt
  val := hf.val
  d := by
    rw [(hf.diff₀.hasFDerivAt.comp _ L.hasFDerivAt).fderiv]
    refine (hf.d.map_nhds (f := fun y => y ∘L L) (by fun_prop)).congr ?_
    exact hf.diff.mono fun h => (h.hasFDerivAt.comp _ L.hasFDerivAt).fderiv.symm

end

lemma First.near_grad {n : ℕ} {x₀ : V n} {x : Hy (V n)}
    {f₀ : V n → ℝ} {f : Hy (V n → ℝ)} (hf : First f₀ x₀ f x) :
    Near (𝓝 (grad f₀ x₀)) (grad f x) :=
  near_pi.mpr fun _ => hf.d.clm_apply (.const _)

section
variable {E : Type} [SeminormedAddCommGroup E] {x y : Hy E} {a : E}

lemma tiny_self (x : Hy E) : ‖x - x‖ ≺ 1 := by simp [← near_zero_iff, Near.const]

lemma nearMore (h : Near (𝓝 a) x) (h' : ‖y - x‖ ≺ 1) : Near (𝓝 a) y :=
  h.trans_dist ((near_zero_iff.mpr h').congr (.of_forall (by intro; rw [dist_comm, dist_eq_norm])))

lemma nearBoth (h : Near (𝓝 a) x) (h' : Near (𝓝 a) y) : ‖x - y‖ ≺ 1 :=
  near_zero_iff.mp (by simpa using (h.sub h').norm)

end

/-! ## Echoes -/

variable {a : ℕ} {R : Ref a} {M : Mold}

structure Tick (R : Ref a) (t₀ : ℝ) (t : Hy ℝ) : Prop where
  ok : R.OK
  near : ∃ k : Hy ℤ, Near (𝓝 t₀) (t - k * R.P)

structure Echo (R : Ref a) (x₀ : V 4) (x : Hy (V 4)) : Prop where
  ok : R.OK
  near : ∃ k : Hy ℤ, Near (𝓝 x₀) (x - tx (k * R.P) 0)

variable {x₀ : V 4} {x : Hy (V 4)} {t₀ : ℝ} {t : Hy ℝ}

lemma tick (hr : R.OK) (t : Hy ℝ) : ∃ t₀, Tick R t₀ t := by
  have H : Ev (∃ k : ℤ, t - k * R.P ∈ Icc 0 R.P) := .of_forall (by
    intro
    obtain ⟨k,h⟩ := (existsUnique_sub_zsmul_mem_Ico hr.aligned.pos t 0).exists
    exact ⟨k,Ico_subset_Icc_self (by simpa using h)⟩)
  obtain ⟨k,hk⟩ := ev_exists.mp H
  obtain ⟨t₀,-,he⟩ := isCompact_Icc.exists_near hk
  exact ⟨t₀,hr,k,he⟩

lemma Echo.tick (he : Echo R x₀ x) : Tick R (x₀ 0) (x 0) := by
  obtain ⟨k,h⟩ := he.near
  exact ⟨he.ok,k,h.apply 0⟩

lemma Echo.space (he : Echo R x₀ x) : Near (𝓝 (sp x₀)) (sp x) := by
  obtain ⟨k,h⟩ := he.near
  simpa only [sp_sub, sp_tx, sub_zero] using h.map_nhds continuous_sp.continuousAt

lemma Echo.of_tick {y₀ : V 3} (ht : Tick R t₀ (x 0)) (hy : Near (𝓝 y₀) (sp x)) :
    Echo R (tx t₀ y₀) x := by
  obtain ⟨k,h⟩ := ht.near
  refine ⟨ht.ok,k,?_⟩
  apply near_pi.mpr
  exact Fin.cases h (fun i => by simpa using! hy.apply i)

lemma Echo.radial (he : Echo R x₀ x) : Near (𝓝 (rad (sp x₀))) (rad (sp x)) :=
  he.space.map_nhds continuous_rad.continuousAt

lemma mem_ch : x₀ ∈ R.chamber ↔ rad (sp x₀) ≤ R.R :=
  ⟨And.right,fun h => ⟨rad_nonneg _,h⟩⟩

lemma Echo.mem (he : Echo R x₀ x) (hx : Ev (x ∈ R.chamber)) : x₀ ∈ R.chamber :=
  mem_ch.mpr (he.radial.le (.const _) (hx.mono fun h => mem_ch.mp h))

lemma Echo.inside (he : Echo R x₀ x) (hx : rad (sp x₀) < R.R) : Ev (x ∈ R.chamber) :=
  (he.radial.ev_lt (.const _) hx).mono fun h => mem_ch.mpr h.le

lemma echo (hr : R.OK) (hx : Ev (x ∈ R.chamber)) : ∃ x₀, Echo R x₀ x := by
  have hb : Ev (‖sp x‖ ≤ R.R) := hx.mono fun h => (norm_le_rad _).trans (mem_ch.mp h)
  obtain ⟨y₀,hy⟩ := exists_near_of_norm_le hb
  obtain ⟨t₀,ht⟩ := tick hr (x 0)
  exact ⟨_, Echo.of_tick ht hy⟩

lemma Echo.more {y : Hy (V 4)} (he : Echo R x₀ x) (h : ‖y - x‖ ≺ 1) : Echo R x₀ y := by
  obtain ⟨k,hk⟩ := he.near
  exact ⟨he.ok, k, nearMore hk (by simpa)⟩

section
variable {E : Type} [TopologicalSpace E]

omit [TopologicalSpace E] in
lemma zper {f : V 4 → E} (hp : Function.Periodic f (tx R.P 0)) (k : ℤ) :
    Function.Periodic f (tx (k * R.P) 0) := by
  have e : tx (n := 3) (k * R.P) 0 = k • tx R.P 0 := by
    simpa only [smul_zero, Int.cast_smul_eq_zsmul] using tx_smul R.P (0 : V 3) k
  rw [e]
  exact hp.zsmul k

lemma Tick.lim {f : ℝ → E} (ht : Tick R t₀ t)
    (hp : Function.Periodic f R.P) (hc : ContinuousAt f t₀) :
    Near (𝓝 (f t₀)) (f t) := by
  obtain ⟨k,h⟩ := ht.near
  exact (h.map_nhds hc).congr (.of_forall (by intro; simpa using (hp.zsmul k).sub_eq t))

lemma Echo.lim {f : V 4 → E} (he : Echo R x₀ x)
    (hp : Function.Periodic f (tx R.P 0)) (hc : ContinuousAt f x₀) :
    Near (𝓝 (f x₀)) (f x) := by
  obtain ⟨k,h⟩ := he.near
  exact (h.map_nhds hc).congr (.of_forall ((zper hp k).sub_eq x))

end

lemma per_d {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {p : E} (hp : Function.Periodic f p) :
    Function.Periodic (fderiv ℝ f) p :=
  fun _ => by rw [← fderiv_comp_add_right, show (fun x => f (x+p)) = f from funext hp]

lemma Echo.first {f : V 4 → ℝ} (he : Echo R x₀ x)
    (hp : Function.Periodic f (tx R.P 0)) (hc : ContDiff ℝ 1 f) :
    First f x₀ f x where
  diff₀ := hc.differentiable one_ne_zero _
  diff := .of_forall (hc.differentiable one_ne_zero _)
  val := he.lim hp hc.continuous.continuousAt
  d := he.lim (per_d hp) (hc.continuous_fderiv one_ne_zero).continuousAt

lemma Echo.cap (he : Echo R x₀ x) (b : M.Built R) : First M.f x₀ M.f x :=
  he.first b.periodic (b.smooth.of_le (by simp))

/-! ## Metric limits -/

variable {g : Hy Met}

lemma Echo.metric (he : Echo R x₀ x) (hx : x₀ ∈ R.chamber) :
    Near (𝓝 (R.g x₀)) (R.g x) :=
  he.lim he.ok.aligned.periodic_g (he.ok.setting.cd _ hx).continuousAt

lemma Echo.approx (he : Echo R x₀ x) (hx : x₀ ∈ R.chamber) (hg : Approx R g x) :
    Near (𝓝 (R.g x₀)) (g x) := nearMore (he.metric hx) hg.close

lemma regular (hr : R.OK) (hx : x₀ ∈ R.chamber) : Regular R.g x₀ :=
  hr.setting.setup.reg _ (tube_univ.symm ▸ hx)

lemma approx_self (hr : R.OK) (hx : Ev (x ∈ R.chamber)) :
    Approx R R.g x := ⟨tiny_self _, hx.mono fun h => (regular hr h).sliced.isSymm⟩

lemma Echo.cone (he : Echo R x₀ x) (hx : x₀ ∈ R.chamber) (hg : Approx R g x) :
    Near (𝓝 (Cone.ofSlice (R.g x₀))) (Cone.ofSlice (g x)) :=
  (he.approx hx hg).tendsto.cone_ofSlice (regular he.ok hx).sliced hg.symm

lemma sliced (hr : R.OK) (hx : Ev (x ∈ R.chamber)) (hg : Approx R g x) :
    Ev (Sliced (g x)) := by
  obtain ⟨x₀,he⟩ := echo hr hx
  have hx₀ := he.mem hx
  exact (he.approx hx₀ hg).tendsto.eventually_sliced (regular hr hx₀).sliced hg.symm

lemma chamber (b : M.Built R) (h : Ev (M.f x ≤ 2)) :
    Ev (x ∈ R.chamber) :=
  h.mono fun h => mem_ch.mpr (b.inside _ h).le

lemma temporal_approx (b : M.Built R) (hg : Approx R g x) (hx : Ev (|M.f x| ≤ 2)) :
    Ev ((Cone.ofSlice (g x)).temporal (grad M.f x)) := by
  have hm := chamber b (hx.mono fun h => (abs_le.mp h).2)
  obtain ⟨x₀,he⟩ := echo b.ok hm
  exact (he.cone (he.mem hm) hg).tendsto.eventually_temporal (he.cap b).near_grad.tendsto
    (b.cap_temporal _ ((he.cap b).val.norm.le (.const _) hx))

/-! ## Slots -/

lemma slot_ok (hr : R.OK) (t₀ : ℝ) : (R.s t₀).OK := (hr.aligned.good t₀).ok

lemma slot_diff (hr : R.OK) : Differentiable ℝ R.s :=
  fun t => (hr.aligned.hasDerivAt t).differentiableAt

lemma close_slots (hr : R.OK) : CloseSlots R R.r R.s :=
  ⟨tiny_self _, .of_forall (slot_diff hr), fun _ => tiny_self _, fun _ => tiny_self _⟩

variable {r : Hy Rates} {s : Hy (ℝ → Slot a)} {c : Hy View}

lemma Tick.slot (ht : Tick R t₀ t) (hs : CloseSlots R r s) :
    Near (𝓝 (R.s t₀)) (s t) :=
  nearMore (ht.lim ht.ok.aligned.periodic (slot_diff ht.ok _).continuousAt) (hs.value _)

lemma slot_ok_ev (hr : R.OK) (hs : CloseSlots R r s) (t : Hy ℝ) :
    Ev (s t).OK := by
  obtain ⟨t₀,ht⟩ := tick hr t
  exact (ht.slot hs).ev (slot_ok hr t₀).eventually

lemma Tick.deriv_slot [ReadingAPI] (ht : Tick R t₀ t) (hs : CloseSlots R r s) :
    Near (𝓝 (deriv R.s t₀)) (deriv s t) :=
  nearMore (ht.lim (f := deriv R.s)
    (fun _ => congrArg (fun L => L 1) (per_d ht.ok.aligned.periodic _))
    (ht.ok.aligned.facts.cd.continuous_deriv (by decide)).continuousAt) (hs.derivative _)

lemma Tick.first_slot [ReadingAPI] (ht : Tick R t₀ t) (hs : CloseSlots R r s) :
    First R.s t₀ s t where
  diff₀ := slot_diff ht.ok _
  diff := hs.diff.mono fun h => h _
  val := ht.slot hs
  d := by
    rw [(hasDerivAt_iff_hasFDerivAt.mp (slot_diff ht.ok t₀).hasDerivAt).fderiv]
    refine ((ht.deriv_slot hs).map_nhds
      (ContinuousLinearMap.toSpanSingletonLIE ℝ _).continuous.continuousAt).congr ?_
    exact hs.diff.mono fun h => (hasDerivAt_iff_hasFDerivAt.mp (h _).hasDerivAt).fderiv.symm

lemma Tick.X (ht : Tick R t₀ t) (hs : CloseSlots R r s)
    {y₀ : V 3} {y : Hy (V 3)} (hy : Near (𝓝 y₀) y) :
    Near (𝓝 ((R.s t₀).X y₀)) ((s t).X y) :=
  ((ht.slot hs).prodMk hy).map_nhds
    (Slot.cd_X (k := 1) contDiffAt_fst contDiffAt_snd).continuousAt

/-! ## Coordinate limits -/

structure Sight (R : Ref a) (c : Hy View) (x₀ : V 4) (x : Hy (V 4)) : Prop
    extends Echo R x₀ x where
  rates : Near (𝓝 R.r) c.r
  coord : First R.view.coord x₀ c.coord x

section
variable [ReadingAPI]

lemma Echo.sight_slot (he : Echo R x₀ x) (hs : CloseSlots R r s) :
    Sight R (View.slot r s) x₀ x := by
  refine ⟨he,nearMore (.const R.r) hs.rates,?_⟩
  let L : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 4)
  have h := First.pre_lin (L := L) (z₀ := x₀) (z := x) (he.tick.first_slot hs)
  exact (h.prod (first_lin (spCLM 3) he.space)).post
    (Slot.cd_inv contDiffAt_fst contDiffAt_snd (slot_ok he.ok _))

lemma Echo.base (he : Echo R x₀ x) : Sight R R.view x₀ x :=
  he.sight_slot (close_slots he.ok)

lemma Echo.sight (he : Echo R x₀ x) (hx : Ev (x ∈ R.chamber)) (hc : Close R c) :
    Sight R c x₀ x :=
  ⟨he,nearMore (.const _) hc.rates, he.base.coord.diff₀, hc.diff _ hx,
    nearMore he.base.coord.val (hc.value _ hx), nearMore he.base.coord.d (hc.derivative _ hx)⟩

lemma close_slot (hr : R.OK) (hs : CloseSlots R r s) :
    Close R (View.slot r s) where
  rates := hs.rates
  diff _ hx := by obtain ⟨_,he⟩ := echo hr hx; exact (he.sight_slot hs).coord.diff
  value _ hx := by
    obtain ⟨_,he⟩ := echo hr hx
    exact nearBoth (he.sight_slot hs).coord.val he.base.coord.val
  derivative _ hx := by
    obtain ⟨_,he⟩ := echo hr hx
    exact nearBoth (he.sight_slot hs).coord.d he.base.coord.d

end

lemma coord_X (s : ℝ → Slot a) (r : Rates) (ok : (s t₀).OK) (y₀ : V 3) :
    (View.slot r s).coord (tx t₀ ((s t₀).X y₀)) = y₀ := by
  simp [View.slot, ok.inv_X]

lemma X_coord (s : ℝ → Slot a) (r : Rates) (ok : (s (x₀ 0)).OK) :
    (s (x₀ 0)).X ((View.slot r s).coord x₀) = sp x₀ :=
  ok.X_inv _

lemma X_coord₀ (hr : R.OK) : (R.s (x₀ 0)).X (R.view.coord x₀) = sp x₀ :=
  X_coord _ _ (slot_ok hr _)

lemma echo_coord_slot (hr : R.OK) (hs : CloseSlots R r s)
    {C : ℝ} (hc : Ev (‖(View.slot r s).coord x‖ ≤ C)) : ∃ x₀, Echo R x₀ x := by
  obtain ⟨y₀,hy⟩ := exists_near_of_norm_le hc
  obtain ⟨t₀,ht⟩ := tick hr (x 0)
  exact ⟨_, Echo.of_tick ht ((ht.X hs hy).congr <|
    (slot_ok_ev hr hs _).mono fun h => X_coord _ _ h)⟩

lemma echo_coord (hr : R.OK) {C : ℝ} (hc : Ev (‖R.view.coord x‖ ≤ C)) :
    ∃ x₀, Echo R x₀ x := echo_coord_slot hr (close_slots hr) hc

/-! ## Normal limits -/

lemma weights (hr : R.OK) : R.r.Weights := hr.aligned.valid.weights

lemma rates_close (hc : Close R c) : Near (𝓝 R.r) c.r := nearMore (.const _) hc.rates

lemma valid_close (hr : R.OK) (hc : Close R c) : Ev (c.r.Valid a) :=
  (rates_close hc).ev hr.aligned.valid.eventually

lemma near_pow {z₀ d : ℝ} {z : Hy ℝ} (hz : Near (𝓝 z₀) z) (hd : 0 < d) :
    Near (𝓝 (z₀ ^ d)) (z ^ d) :=
  hz.tendsto.rpow tendsto_const_nhds (.inr hd)

namespace Sight

variable (h : Sight R c x₀ x)
include h

lemma v : First R.view.v x₀ c.v x := h.coord.post (contDiffAt_apply _ _ (0 : Fin 3) _)

lemma ρ : First R.view.ρ x₀ c.ρ x := by
  have hw := weights h.ok
  have hwe := h.rates.ev hw.eventually
  have h' := h.coord.post contDiff_sp.contDiffAt
  exact h'.comp (g₀ := R.r.rho) (g := c.r.rho)
    ⟨hw.differentiable_rho _, hwe.mono fun h => h.differentiable_rho _,
      (h.rates.prodMk h'.val).map_nhds (hw.continuousAt_rho _),
      (h.rates.prodMk h'.val).map_nhds (hw.continuousAt_fderiv_rho _)⟩

lemma normal (hδ : 0 < M.δ) {b₀ τ₀ : ℝ} {b τ : Hy ℝ}
    (hb : Near (𝓝 b₀) b) (ht : Near (𝓝 τ₀) τ) :
    Near (𝓝 (M.normal R.view b₀ τ₀ x₀)) (M.normal c b τ x) := by
  have hd := h.ρ.val
  have k : Near (𝓝 R.r.κ) c.r.κ := h.rates.fst
  exact (h.v.near_grad.sub (((hb.sub ((Near.const (1 + M.δ)).mul
    (near_pow hd hδ))).sub ht).smul h.ρ.near_grad)).sub
      (((ht.mul k).mul hd).map_nhds (continuousAt_id.tx continuousAt_const))

lemma bar (hδ : 0 < M.δ) {b₀ : ℝ} {b : Hy ℝ} (hb : Near (𝓝 b₀) b) :
    Near (𝓝 (R.view.ρ x₀ * (b₀ - R.view.ρ x₀ ^ M.δ))) (c.ρ x * (b - c.ρ x ^ M.δ)) :=
  h.ρ.val.mul (hb.sub (near_pow h.ρ.val hδ))

end Sight

/-! ## The gap -/

lemma gap_eq (R : Ref a) (x : V 4) :
    R.h.gap x = rad (sp x) - R.h.r (x 0) (angle (sp x)) := rfl

lemma inside_of_gap (hr : R.OK) (hx : R.h.gap x₀ ≤ 0) :
    rad (sp x₀) < R.R := (sub_nonpos.mp hx).trans_lt (hr.setting.inside _ _).2

lemma per_r (hr : R.OK) (u : V 3) :
    Function.Periodic (fun t => R.h.r t u) R.P :=
  fun t => congrArg (fun h : Sheet => h.r t u) hr.setting.periodic.sheet

lemma Tick.radius (ht : Tick R t₀ t)
    {u₀ : V 3} {u : Hy (V 3)} (hu : Near (𝓝 u₀) u) (hu₀ : rad u₀ = 1) :
    Near (𝓝 (R.h.r t₀ u₀)) (R.h.r t u) := by
  obtain ⟨k,hk⟩ := ht.near
  have hc := (ht.ok.setting.valid.reg t₀ hu₀).fst.continuousAt
  refine ((hk.prodMk hu).map_nhds hc).congr (.of_forall ?_)
  intro
  change R.h.r _ _ = R.h.r _ _
  simpa using ((per_r ht.ok u).zsmul k).sub_eq t

lemma Echo.gap (he : Echo R x₀ x) (hx : sp x₀ ≠ 0) :
    Near (𝓝 (R.h.gap x₀)) (R.h.gap x) :=
  he.radial.sub (he.tick.radius (he.space.map_nhds
    (contDiffAt_angle (k := 0) hx).continuousAt) (rad_angle _))

lemma Echo.gap_le (he : Echo R x₀ x) {y : Hy ℝ} {y₀ : ℝ} (hy : Near (𝓝 y₀) y)
    (hy₀ : 0 ≤ y₀) (hx : Ev (R.h.gap x ≤ y)) : R.h.gap x₀ ≤ y₀ := by
  by_cases hs : sp x₀ = 0
  · rw [gap_eq, hs, rad_zero]
    exact (sub_nonpos.mpr (he.ok.setting.valid.pos _ _).le).trans hy₀
  exact (he.gap hs).le hy hx

lemma Echo.le_gap (he : Echo R x₀ x) {δ : ℝ} (hd : 0 < δ) (hx : Ev (δ ≤ R.h.gap x)) :
    δ ≤ R.h.gap x₀ := by
  have : δ ≤ rad (sp x₀) := (Near.const _).le he.radial (hx.mono fun h =>
    h.trans (sub_le_self _ (he.ok.setting.valid.pos _ _).le))
  exact (Near.const _).le (he.gap (rad_pos_iff.mp (hd.trans_le this))) hx

lemma per_gap (hr : R.OK) : Function.Periodic R.h.gap (tx R.P 0) := by
  intro x
  simp only [gap_eq, sp_add, sp_tx, add_zero, Pi.add_apply, tx_zero]
  exact congrArg _ (per_r hr _ (x 0))

/-! ## Transforming the normals -/

variable {d : View}

lemma diff_v (hc : DifferentiableAt ℝ d.coord x₀) : DifferentiableAt ℝ d.v x₀ :=
  differentiableAt_pi.mp hc _

lemma diff_ρ (hc : DifferentiableAt ℝ d.coord x₀) (hw : d.r.Weights) :
    DifferentiableAt ℝ d.ρ x₀ :=
  (hw.differentiable_rho _).comp _ ((differentiable_sp _).comp _ hc)

lemma normal_dot (M : Mold) (d : View) (b τ : ℝ) (x w : V 4) :
    M.normal d b τ x ⬝ᵥ w = fderiv ℝ d.v x w -
      (b - (1 + M.δ) * d.ρ x ^ M.δ - τ) * fderiv ℝ d.ρ x w - w 0 * (τ * d.r.κ * d.ρ x) := by
  rw [Mold.normal, sub_dotProduct, sub_dotProduct, smul_dotProduct, grad_dot, grad_dot,
    dotProduct_comm (tx _ _), dot_tx, dotProduct_zero, add_zero, smul_eq_mul]

lemma coord_chart {f : ℝ → Slot a}
    (hc : DifferentiableAt ℝ d.coord x₀)
    (ho : ∀ t, (f t).OK) {u : Slot a} (hs : HasDerivAt f u (x₀ 0))
    (he : d.coord =ᶠ[𝓝 x₀] (View.slot d.r f).coord) (w : V 4) :
    fderiv ℝ d.coord x₀ ((f (x₀ 0)).Xjet u (d.coord x₀) *ᵥ w) = sp w := by
  let z := tx (x₀ 0) (d.coord x₀)
  have e : chart f z = x₀ := by
    rw [show z = _ from rfl, chart_tx, he.self_of_nhds, X_coord _ _ (ho _), tx_sp]
  have hd : DifferentiableAt ℝ (chart f) z := diff_chart hs.differentiableAt
  have h : d.coord ∘ chart f =ᶠ[𝓝 z] sp := by
    filter_upwards [hd.continuousAt.eventually (e.symm ▸ he)] with y hy
    exact hy.trans (coord_X f d.r (ho _) _)
  have h' := h.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (by rwa [e]) hd,e] at h'
  have hj : (f (x₀ 0)).Xjet u (d.coord x₀) = jacmat (chart f) z := by
    simpa [z] using (jac_chart (z := z) hs).symm
  rw [hj, jacmat_mulVec, ← ContinuousLinearMap.comp_apply, h']
  exact congrArg (fun L => L w) (spCLM 3).fderiv

lemma normal_chart {f : ℝ → Slot a}
    (hc : DifferentiableAt ℝ d.coord x₀) (hw : d.r.Weights)
    (ho : ∀ t, (f t).OK) {u : Slot a} (hs : HasDerivAt f u (x₀ 0))
    (he : d.coord =ᶠ[𝓝 x₀] (View.slot d.r f).coord) (M : Mold) (b τ : ℝ) (w : V 4) :
    M.normal d b τ x₀ ⬝ᵥ ( (f (x₀ 0)).Xjet u (d.coord x₀) *ᵥ w )
      = sp w 0 - (b - (1 + M.δ) * d.ρ x₀ ^ M.δ - τ) *
        fderiv ℝ d.r.rho (sp (d.coord x₀)) (sp (sp w)) - w 0 * (τ * d.r.κ * d.ρ x₀) := by
  have hv := fderiv_apply hc 0
  change fderiv ℝ d.v x₀ = _ at hv
  have hr := ((hw.differentiable_rho _).hasFDerivAt.comp _
    ((spCLM 2).hasFDerivAt.comp _ hc.hasFDerivAt)).fderiv
  change fderiv ℝ d.ρ x₀ = _ at hr
  rw [normal_dot, hv, hr]
  simp only [ContinuousLinearMap.comp_apply, coord_chart hc ho hs he]
  rw [Slot.Xjet_mulVec]
  rfl

/-! ## Strictness on the red ray -/

lemma defect_red (hr : R.OK) (hc : R.view.coord x₀ = 0) :
    (rad (sp x₀), (rad ((R.s (x₀ 0)).normal 0))⁻¹ • (R.s (x₀ 0)).normal 0) =
      R.h.state (x₀ 0, angle (sp x₀)) := by
  have e := X_coord₀ (x₀ := x₀) hr
  rw [hc] at e
  rw [← e]
  exact sub_eq_zero.mp (hr.match_ray _)

lemma gap_red (hr : R.OK) (hc : R.view.coord x₀ = 0) : R.h.gap x₀ = 0 :=
  sub_eq_zero.mpr (congrArg Prod.fst (defect_red hr hc))

lemma space_red (hr : R.OK) (hc : R.view.coord x₀ = 0) : 0 < rad (sp x₀) :=
  (sub_eq_zero.mp (gap_red hr hc)).symm ▸ hr.setting.valid.pos _ _

lemma normal_red (hr : R.OK) (hc : R.view.coord x₀ = 0) :
    0 < (R.s (x₀ 0)).normal 0 ⬝ᵥ sp x₀ := by
  have h := hr.setting.facing (x₀ 0) (angle (sp x₀))
  rw [Sheet.facing, Sheet.p, ← defect_red hr hc, angle_angle, smul_dotProduct, smul_eq_mul] at h
  have h' := pos_of_mul_pos_right h (inv_nonneg.mpr (rad_nonneg _))
  simpa only [← smul_eq_mul, ← dotProduct_smul, rad_smul_angle]
    using mul_pos (space_red hr hc) h'

lemma Echo.self (hr : R.OK) (x₀ : V 4) : Echo R x₀ x₀ :=
  ⟨hr, 0, by simpa using Near.const x₀⟩

lemma radial_red [ReadingAPI] (hr : R.OK) (hc : R.view.coord x₀ = 0)
    (M : Mold) (b τ : ℝ) :
    0 < sp (M.normal R.view b τ x₀) ⬝ᵥ sp x₀ := by
  have ho := slot_ok hr
  obtain ⟨v,hv⟩ : ∃ v, (R.s (x₀ 0)).DX 0 *ᵥ v = sp x₀ :=
    ⟨((R.s (x₀ 0)).DX 0)⁻¹ *ᵥ sp x₀,
      by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((ho _).unit_DX _), Matrix.one_mulVec]⟩
  have hw : R.view.r.Weights := weights hr
  have h := normal_chart (Echo.self hr x₀).base.coord.diff₀ hw ho
    (hr.aligned.hasDerivAt _) .rfl M b τ (tx 0 v)
  rw [hc, sp_zero, hw.hasFDerivAt_rho_zero.fderiv, Slot.Xjet_mulVec, tx_zero,
    sp_tx, zero_smul, zero_add, dot_tx_zero, hv, zero_apply,
    mul_zero, sub_zero, zero_mul, sub_zero] at h
  have e := (ho (x₀ 0)).normal_dot 0 v
  rw [hv, sp_zero] at e
  rw [h, ← e]
  exact normal_red hr hc

/-! ## Dimensions

The scale box is shrunk last in the construction. Here are
the numerical sizes we will retain.
-/

structure Sizes (M : Mold) (a : ℕ) : Prop where
  hi : 5 < M.hi
  lo : M.lo < -5
  δ : M.δ = 0.1 * common a

structure Boxed (M : Mold) (a : ℕ) (r : Rates) : Prop extends Sizes M a where
  valid : r.Valid a
  small : M.R ∈ Ioo 0 1
  floor : M.R * M.Z < 0.25
  side (i) : M.R ^ r.α i < 0.25

lemma boxed (b : M.Built R) : Boxed M a R.r where
  hi := b.hi
  lo := b.lo
  δ := b.δ
  valid := b.ok.aligned.valid
  small := b.core_valid.R
  floor := neg_lt_neg_iff.mp b.core_valid.bot_small
  side := b.core_valid.side_small

lemma Sizes.z_pos (h : Sizes M a) : 0 < M.Z := by
  unfold Mold.Z
  rarith [h.hi, h.lo]

lemma Sizes.δ_pos (h : Sizes M a) : 0 < M.δ := by
  rw [h.δ]
  linarith only [common_pos a]

lemma Sizes.δ_small (h : Sizes M a) (ha : 100 ≤ a) : M.δ ∈ Ioo 0 1 := by
  refine ⟨h.δ_pos,?_⟩
  rw [h.δ]
  linarith only [common_small ha]

lemma Sizes.z_hi (h : Sizes M a) : M.hi + 2 < M.Z := by
  unfold Mold.Z
  rarith [h.lo]

lemma Sizes.z_lo (h : Sizes M a) : -M.Z < M.lo - 3 := by
  unfold Mold.Z
  rarith [h.hi]

lemma Sizes.bar_upper (h : Sizes M a) {w z : ℝ} (hw : |w| ≤ 2) (hz : 0 ≤ z) :
    z * (M.hi + w - z ^ M.δ) ≤ z * M.Z :=
  mul_le_mul_of_nonneg_left
    ((sub_le_self _ (Real.rpow_nonneg hz _)).trans <|
      (add_le_add le_rfl (abs_le.mp hw).2).trans h.z_hi.le) hz

namespace Boxed
variable {q : Rates}

lemma core (h : Boxed M a d.r) {w} (hw : |w| ≤ 2) : (M.core d w).Valid := by
  rcases abs_le.mp hw with ⟨h₁,h₂⟩
  refine ⟨h.valid.κ_pos,fun i => ⟨h.valid.α_pos i,(h.valid.α_small i).trans (by norm_num)⟩,
    h.small,h.lo.trans (by norm_num),?_,h.δ_small h.valid.large,?_,neg_lt_neg h.floor,?_,
    h.side,isOpen_univ⟩
  · change 1 < M.hi + w
    rarith [h₁, h.hi]
  · change -(M.R * M.Z) < M.R * M.lo
    rarith [h.small.1, h.small.1 * h.z_lo]
  · change M.R * (M.hi + w) < 0.25
    rarith [h.floor, h.small.1 * h.z_hi, h.small.1 * h₂]

lemma box_of_sector (h : Boxed M a d.r) {w} (hw : |w| ≤ 2) :
    (M.core d w).space ⊆ M.box d := by
  rintro y ⟨h₁,h₂,h₃⟩
  refine ⟨abs_le.mpr ⟨h₂.le,h₃.le.trans ?_⟩, h₁.le⟩
  exact (h.bar_upper hw (h.valid.weights.rho_nonneg _)).trans
    (mul_le_mul_of_nonneg_right h₁.le h.z_pos.le)

lemma box_small (h : Boxed M a d.r) {y} (hy : y ∈ M.box d) : ‖y‖ ≤ 0.25 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.25)).mpr
  exact Fin.cases (hy.1.trans h.floor.le) (fun i => (h.valid.weights.abs_le (sp y) i).trans
    ((Real.rpow_le_rpow (h.valid.weights.rho_nonneg _) hy.2 (h.valid.α_pos _).le).trans
      (h.side _).le))

lemma shrink (h : Boxed M a q) {r : ℝ} (hr : r ∈ Ioc 0 M.R) :
    Boxed {M with R := r} a q :=
  ⟨⟨h.hi,h.lo,h.δ⟩,h.valid, ⟨hr.1,hr.2.trans_lt h.small.2⟩,
    (mul_le_mul_of_nonneg_right hr.2 h.z_pos.le).trans_lt h.floor, fun i =>
    (Real.rpow_le_rpow hr.1.le hr.2 (h.valid.α_pos i).le).trans_lt (h.side i)⟩

end Boxed

lemma Sizes.boxed (h : Sizes M a) (hr : R.OK) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, Boxed {M with R := r} a R.r := by
  have h₁ : ∀ᶠ r in 𝓝 (0 : ℝ), r * M.Z < 0.25 :=
    (continuousAt_id.mul continuousAt_const).eventually (gt_mem_nhds (by norm_num))
  have h₂ : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ i, r ^ R.r.α i < 0.25 := by
    apply eventually_all.mpr
    intro i
    have hp := hr.aligned.valid.α_pos i
    exact (continuousAt_id.rpow continuousAt_const (.inr hp)).eventually
      (gt_mem_nhds (by norm_num [hp.ne']))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
    mem_nhdsWithin_of_mem_nhds h₁, mem_nhdsWithin_of_mem_nhds h₂] with r h₀ h₁ h₂ h₃
  exact ⟨⟨h.hi,h.lo,h.δ⟩,hr.aligned.valid,⟨h₀,h₁⟩,h₂,h₃⟩

lemma Boxed.eventually {q : Rates} (h : Boxed M a q) :
    ∀ᶠ q' in 𝓝 q, Boxed M a q' := by
  have ht (i) : ∀ᶠ q' in 𝓝 q, M.R ^ q'.α i < 0.25 :=
    (continuousAt_const.rpow (continuousAt_pi.mp
      (Rates.contDiffAt_α (k := 0) h.valid.κ_pos.ne').continuousAt i)
      (.inl h.small.1.ne')).eventually (gt_mem_nhds (h.side i))
  filter_upwards [h.valid.eventually,eventually_all.mpr ht] with _ v e
    using ⟨h.toSizes,v,h.small,h.floor,e⟩

lemma boxed_close (b : M.Built R) (hc : Close R c) : Ev (Boxed M a c.r) :=
  (rates_close hc).ev (boxed b).eventually

lemma wValid (b : M.Built R) (hc : Close R c) {w : Hy ℝ} (hw : Ev (|w| ≤ 2)) :
    WValid (M.core c w) := by
  obtain ⟨w₀,h₀,he⟩ := isCompact_Icc.exists_near (hw.mono fun h => abs_le.mp h)
  refine ⟨?_, M.core R.view w₀, (boxed b).core (abs_le.mpr h₀), hc.rates,
    ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [boxed_close b hc,hw] with _ h h' using h.core h'
  all_goals simp only [Mold.core, add_sub_add_left_eq_sub, sub_self, ← near_zero_iff]
  all_goals first | exact .const _ | simpa using he.sub (.const w₀)

lemma shrink (b : M.Built R) (s : ℝ) (hs : s ∈ Ioc 0 M.R) :
    ({M with R := s} : Mold).Built R where
  core_valid := ((boxed b).shrink hs).core (by norm_num)
  box_fits x hx := b.box_fits x ⟨hx.1.trans
    (mul_le_mul_of_nonneg_right hs.2 (boxed b).z_pos.le), hx.2.trans hs.2⟩
  covers := b.covers
  __ := b

/-! ## Boxes and edges persist by strictness -/

namespace Sight
variable (h : Sight R c x₀ x)
include h

lemma patch₀ (b : M.Built R) (hc : Ev (‖c.coord x‖ ≤ M.rad)) :
    ‖R.view.coord x₀‖ ≤ M.rad ∧ rad (sp x₀) < R.R ∧ R.view.ρ x₀ < 1 :=
  have h₀ := h.coord.val.norm.le (.const _) hc; ⟨h₀,b.patch_small h₀⟩

lemma patch (b : M.Built R) (hc : Ev (‖c.coord x‖ ≤ M.rad)) :
    Ev (rad (sp x) < R.R ∧ c.ρ x < 1) :=
  have h₀ := h.patch₀ b hc
  ev_and.mpr ⟨h.radial.ev_lt (.const _) h₀.2.1, h.ρ.val.ev_lt (.const _) h₀.2.2⟩

lemma box₀ (hc : Ev (c.coord x ∈ M.box c)) : R.view.coord x₀ ∈ M.box R.view :=
  ⟨h.v.val.norm.le (.const _) (hc.mono fun h => h.1), h.ρ.val.le (.const _) (hc.mono fun h => h.2)⟩

lemma box (b : M.Built R) (hc : Ev (c.coord x ∈ M.box c)) :
    Ev (‖c.coord x‖ < M.rad ∧ M.f x < -2) :=
  have h₀ := b.box_fits _ (h.box₀ hc)
  ev_and.mpr ⟨h.coord.val.norm.ev_lt (.const _) h₀.1, (h.cap b).val.ev_lt (.const _) h₀.2⟩

lemma edge (b : M.Built R) (hc : ‖R.view.coord x₀‖ = M.rad) (hx : M.f x₀ ≤ 2) :
    Ev (c.v x < c.ρ x * (M.hi - 2 - c.ρ x ^ M.δ)) :=
  h.v.val.ev_lt (h.bar (boxed b).δ_pos (.const _)) (b.edge _ hc hx)

lemma radial_normal (b : M.Built R) (hx : ‖R.view.coord x₀‖ ≤ M.rad)
    {B τ : Hy ℝ} (hb : Ev (B ∈ Icc (M.lo - 2) (M.hi + 2))) (ht : Ev (|τ| ≤ M.maxShear)) :
    Ev (0 < sp (M.normal c B τ x) ⬝ᵥ sp x) := by
  obtain ⟨B₀,hb₀,hbn⟩ := isCompact_Icc.exists_near hb
  obtain ⟨τ₀,ht₀,htn⟩ := isCompact_Icc.exists_near (ht.mono fun h => abs_le.mp h)
  have hn := h.normal (boxed b).δ_pos hbn htn
  exact ((hn.prodMk h.space).map_nhds (f := fun z => sp z.1 ⬝ᵥ z.2) (by
    exact ((continuous_sp.comp continuous_fst).dotProduct continuous_snd).continuousAt)).ev_pos
    (b.radial hx hb₀ (abs_le.mpr ht₀))
end Sight

variable [ReadingAPI]

lemma tight (b : M.Built R) {ε : ℝ} (ht : M.Tight R ε) (hc : Close R c) :
    Ev (∀ x, M.f x ≤ 2 → ε ≤ ‖c.coord x‖ → ‖c.coord x‖ ≤ M.rad →
      c.v x < c.ρ x * (M.hi - 2 - c.ρ x ^ M.δ)) := by
  simp only [ev_forall, ev_imp]
  intro x hx h₁ h₂
  obtain ⟨x₀,he⟩ := echo b.ok (chamber b hx)
  have h := he.sight (chamber b hx) hc
  have hn := h.coord.val.norm
  exact h.v.val.ev_lt (h.bar (boxed b).δ_pos (.const _))
    (ht.narrow ((he.cap b).val.le (.const _) hx)
      ((Near.const _).le hn h₁) (hn.le (.const _) h₂))

lemma echo_box_slot (b : M.Built R) (hs : CloseSlots R r s)
    (hc : Ev ((View.slot r s).coord x ∈ M.box (View.slot r s))) :
    ∃ x₀, Sight R (View.slot r s) x₀ x := by
  have hm : Ev (‖(View.slot r s).coord x‖ ≤ 0.25) := by
    filter_upwards [boxed_close b (close_slot b.ok hs), hc] with _ h h' using h.box_small h'
  obtain ⟨_, he⟩ := echo_coord_slot b.ok hs hm
  exact ⟨_,he.sight_slot hs⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.Molding
