module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.Booth.Crystal.Glass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Face.Frame.ScreenCollar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.ShootTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.MerGlobal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine.ReducedBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg.Calc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg.Fatou
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.PacketBasic

/-!
# Higher derivatives in the stationary inverse

This completes the hard estimate in transferring the inverse across
the price field boundary.

After cutting off, we have raw data with a crude estimate everywhere.
Using arbitrarily small Hölder exponents, the global a priori estimate
gives values at the sharp price and decay. We then use boundary and
interior Schauder estimates for all higher derivatives, trading price
at precisely the slope required for price-field analyticity.

We also prove a local version of the interior argument to *widen* the
analyticity of solutions of the leading or perturbed equations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.Booth.Crystal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open ZoomCalc AxK Ext Ext.Ell
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Filter Ext.Ell.Engine Ultra
open scoped Topology

open SmoothBranching.Reg Ext.Ell.Reg
local notation "ρ" => Ax.srad

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {j m : ℕ} {w q d α : ℝ} {C r : Hy ℝ}
  {x y : Hy (V 4)} {f : Hy (V 4 → E)}

/-! ## Scaling through-order estimates -/

theorem iter_zoom {t : ℝ} (ht : 0 < t) (u : V 4 → E) (a b j) :
    ‖iteratedFDeriv ℝ j (u ∘ zoom a t) b‖ =
      t ^ j * ‖iteratedFDeriv ℝ j u (zoom a t b)‖ := by
  have h := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := u ∘ zoom a t) j b 0
  rw [add_zero] at h
  rw [← h]
  simp only [Function.comp_apply, zoom, smul_add, ← add_assoc]
  rw [Stat.iter_rescale _ _ _ ht.ne', norm_smul_of_nonneg (pow_nonneg ht.le _)]

theorem jet_of_iter {n : ℕ} {g : Hy (V n → E)} {x : Hy (V n)}
    (cd : Ev (ContDiffAt ℝ m g x))
    (h : ∀ j ≤ m, ‖iteratedFDeriv ℝ j g x‖ ≲ C) :
    JetAt Budget.base m C g x := by
  refine JetAt.of_iter cd fun i hi => ?_
  obtain ⟨j, hj⟩ := std_zero_iff.mp ((Std.const m).of_le hi)
  have a : Ev (‖iteratedFDeriv ℝ i g x‖ = ‖iteratedFDeriv ℝ j g x‖) :=
    hj.mono fun t => by rw [t]
  obtain ⟨_, e, s⟩ := (hj.and hi).exists
  eprice [a, h j (e ▸ s)]

theorem jet_zoom (hr : Ev (0 < r)) :
    JetAt Budget.base m C (f ∘ zoom x r) y ↔
      ∀ j ≤ m, Ev (ContDiffAt ℝ j f (zoom x r y)) ∧
        r^j * ‖iteratedFDeriv ℝ j f (zoom x r y)‖ ≲ C := by
  have cd (j : ℕ) : Ev (ContDiffAt ℝ j (f ∘ zoom x r) y) ↔ Ev (ContDiffAt ℝ j f (zoom x r y)) :=
    eventually_congr (hr.mono fun hr => contDiffAt_zoom_iff x hr.ne' y)
  have it (j) : Ev (‖iteratedFDeriv ℝ j (f ∘ zoom x r) y‖ =
      r^j * ‖iteratedFDeriv ℝ j f (zoom x r y)‖) := hr.mono fun hr => iter_zoom hr ..
  constructor
  · intro h j hj
    refine ⟨(cd _).mp (h.of_le (.of_forall hj)).1, ?_⟩
    eprice [it j, h.iter (.of_forall hj)]
  intro h
  refine jet_of_iter ((cd _).mpr (h _ le_rfl).1) fun j hj => ?_
  eprice [it j, (h j hj).2]

theorem jet_scale (hr : Ev (0 < ρ x)) :
    JetAt Budget.base m (C / ρ x ^ d) (f ∘ zoom x (ρ x)) 0 ↔
      ∀ j ≤ m, Ev (ContDiffAt ℝ j f x) ∧ weight j d f x ≲ C := by
  rw [jet_zoom hr]
  simp only [zoom_zero]
  apply forall₂_congr
  intro j _
  apply and_congr_right
  intro _
  unfold weight
  constructor <;> intro h <;> eprice [hr, h]

/-! ## Distant cut-off: through-order bounds at all radii -/

theorem finite (i : ℕ) : (i : ℕ∞ω) ≤ ∞ := by
  exact_mod_cast (le_top : (i : ℕ∞) ≤ ⊤)

theorem jet_taper (hs : Ev (0 ≤ r)) (h : Ev (r * ρ x < 1)) :
    JetAt Budget.base m 1 (taper r ∘ zoom x (ρ x)) 0 := by
  let a : Hy (V 4) := r • tx 0 (sp x)
  let t : Hy (V 4 → V 4) := fun y => a + (r*ρ x) • y
  have ha : Ev (‖a‖ ≤ 1) := by
    filter_upwards [hs, h] with _ hs h
    simpa [a, norm_smul_of_nonneg hs, norm_tx] using
      (mul_le_mul_of_nonneg_left (norm_le_rad (sp x)) hs).trans h.le
  have hr : (r * ρ x) ≲[Budget.base] 1 := by
    have : Ev (0 ≤ ρ x) := .of_forall (rad_nonneg _)
    eprice [hs, h, this]
  have ht : JetAt Budget.base m 1 t 0 :=
    (JetAt.const (by eprice [ha])).add <| by simpa using (JetAt.id (by simp; eprice [])).const_smul hr
  have hu : JetAt Budget.base m 1 (taper 1) (t 0) :=
    .of_near ((taper_cd _).contDiffAt.of_le (finite _)) (near_st (Budget.bound_base.mp ht.val))
  refine (ht.comp_left hu (.const _)).congr ?_
  refine hs.mono fun hs => .of_forall fun y => ?_
  have e : sp (t y) = r • sp (zoom x (ρ x) y) := by
    ext i
    simp [t, a, sp, zoom]
    ring
  simp only [Function.comp_apply, taper, Ax.srad, e, rad_smul, abs_of_nonneg hs, one_mul]

def shade (d C : ℝ) (f : V 4 → E) := shear (knob d C f) f

theorem jet_shade (hx : Ev (3 ≤ ρ x)) (hd : Ev (ContDiffAt ℝ ∞ f x)) :
    JetAt Budget.base 3 (C / ρ x ^ d) (shade d C f ∘ zoom x (ρ x)) 0 := by
  let s : Hy ℝ := knob d C f
  by_cases h : Ev (s * ρ x < 1)
  · have hr := hx.mono fun hx => lt_of_lt_of_le (by norm_num : (0:ℝ) < 3) hx
    have hu : JetAt Budget.base 3 (C / ρ x ^ d) (f ∘ zoom x (ρ x)) 0 := by
      refine (jet_scale hr).mpr fun j hj => ⟨hd.mono (fun t => t.of_le (finite _)), ?_⟩
      apply Bound.of_le
      · refine hr.mono fun hr => ?_
        unfold weight
        positivity
      filter_upwards [hx, h] with _ hx h
      exact knob_ticket hx h j (by omega)
    simpa [Function.comp_def, shade, shear] using (jet_taper (.of_forall knob_nonneg) h).smul hu (.const _)
  refine JetAt.zero.congr ?_
  refine (ev_not.mpr h).mono fun h => ?_
  have ht : 1/2 < s * ρ (zoom x (ρ x) 0) := by rw [zoom_zero]; linarith
  filter_upwards [(continuous_const.mul (Ax.continuous_srad.comp
    (contDiff_zoom (m := 1) x _).continuous)).continuousAt.eventually (lt_mem_nhds ht)] with y hy
  rw [Function.comp_apply, shade, shear, taper_zero _ _ hy.le, zero_smul]

variable {k : Rank} {u : Hy (V 4 → k.R)}

theorem jet_state (h : JetAt Budget.base (m+2) C f x) :
    JetAt Budget.base m C (Reg.state f) x :=
  (h.of_le (.of_forall (by omega))).prodMk
    ((JetAt.pi (ι := Fin 4) fun i => (h.pd i).of_le (.of_forall (by omega))).prodMk
      (JetAt.pi (ι := Fin 4) fun i => JetAt.pi (ι := Fin 4) fun j => (h.pd j).pd i))

theorem jet_L {g : Hy (V 4 → Mat 4 4)} {G : Mat 4 4}
    (hd : Static G) (hx : Halo G (g x))
    (hg : JetAt Budget.base (m+2) 1 g x)
    (hu : JetAt Budget.base (m+2) C u x) :
    JetAt Budget.base m C (Engine.L k g u) x := by
  obtain ⟨T, hT⟩ : ∃ T : Reg.State 4 (Mat 4 4), Near (𝓝 T) (Reg.state g x) :=
    ⟨_, near_st (Budget.bound_base.mp (jet_state hg).val)⟩
  have e : T.1 = G := tendsto_nhds_unique
    (hT.map continuous_fst.continuousAt).tendsto ((halo_std ..).mp hx).tendsto
  have b := analytic_LC k (g := T) (e ▸ hd.1)
  have a := (jet_state hg).comp_left (.of_near (b.of_le le_top) hT) (.const _)
  exact (a.clm_apply (jet_state hu) (.const _)).mono (by eprice [])

theorem jet_schwarz [InteriorTheory] (hx : Ev (3 ≤ ρ x))
    (hu : JetAt Budget.base (m+2) (C / ρ x ^ d) (u ∘ zoom x (ρ x)) 0) :
    JetAt Budget.base m (C / ρ x ^ (d+2)) (schwarzOp k u ∘ zoom x (ρ x)) 0 := by
  have ha : (1/2:ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  obtain ⟨hb, G, hd, hg⟩ := InteriorTheory.far_bg (m+2) ha hx
  have hg' : Halo G ((Kerr.bl 0 ∘ zoom x (ρ x)) 0) := by simpa [zoom]
  have a := jet_L hd hg' (hb.jet (Halo.refl _)) hu
  have s := a.const_smul (Budget.Bound.refl ((ρ x^2)⁻¹))
  refine (s.mono (by eprice [hx])).congr ?_
  refine hx.mono fun hx => .of_forall fun y => ?_
  simp only [Function.comp_def, zoom]
  rw [L_zoom, inv_smul_smul₀ (pow_ne_zero _ (by linarith))]
  rfl

variable [Zoom]

theorem away_of_jet
    (h : ∀ x : Hy (V 4), Ev (3 ≤ ρ x) →
      JetAt Budget.base 1 (stepR q / ρ x ^ (2.8:ℝ)) (f ∘ zoom x (ρ x)) 0) :
    Away f := by
  refine ⟨q, fun x hm ht j hj => ?_⟩
  unfold Moderate at hm
  have hx : Ev (3 ≤ ρ x) := by eprice [hm, ht]
  obtain ⟨hd, hb⟩ := (jet_scale (show Ev (0 < ρ x) by eprice [hx])).mp (h x hx) j hj
  exact ⟨hd, thin.of_bound hb⟩

theorem away_shade (hf : Ev (ContDiff ℝ ∞ f)) :
    Away (shade 2.8 (stepR q) f) :=
  away_of_jet fun _ hx =>
    (jet_shade hx (hf.mono fun t => t.contDiffAt)).of_le (.of_forall (by intro; decide))

theorem away_schwarz [InteriorTheory] (hu : Ev (ContDiff ℝ ∞ u)) :
    Away (schwarzOp k (shade 0.8 (stepR q) u)) := by
  apply away_of_jet (q := q)
  intro x hx
  rw [show (2.8:ℝ) = 0.8+2 by norm_num]
  exact jet_schwarz hx (jet_shade hx (hu.mono fun t => t.contDiffAt))

/-! ## The price-to-Hölder trade, in local coordinates -/

section
variable {n : ℕ} {U : Hy (V n) → Prop} {g : Hy (V n → E)} {p : ℝ}

/-- Estimates through one more derivative in a slightly thickened region. -/
structure Loft (w q : ℝ) (m : ℕ) (C : Hy ℝ) (U : Hy (V n) → Prop)
    (g : Hy (V n → E)) : Prop where
  width : 0 ≤ w
  pos : Ev (0 < C)
  low : ∀ j ≤ m, ∀ a : Hy (V n), U a →
    Ev (ContDiffAt ℝ j g a) ∧ C * ‖iteratedFDeriv ℝ j g a‖ ≲[thin] stepR q
  next : ∀ j ≤ m+1, ∀ a : Hy (V n), U a → ∀ b : Hy (V n), Ev (dist b a ≤ stepR (w+1)) →
    Ev (ContDiffAt ℝ j g b) ∧ C * ‖iteratedFDeriv ℝ j g b‖ ≲[thin] stepR (q-w)

theorem Loft.val (h : Loft w q m C U g) (ha : Goodα α)
    (hp : p < q - α*(w+1)) (hj : j ≤ m) {a : Hy (V n)} (ua : U a) :
    Ev (‖iteratedFDeriv ℝ j g a‖ ≤ stepR p / C) := by
  have lt : p < q := by nlinarith [h.width, ha.1]
  eprice [h.pos, lt, (h.low j hj a ua).2]

theorem Loft.diff (h : Loft w q m C U g) (ha : Goodα α)
    (hp : p < q - α*(w+1)) (hj : j ≤ m) {a b : Hy (V n)} (ua : U a) (ub : U b) :
    Ev (‖iteratedFDeriv ℝ j g a - iteratedFDeriv ℝ j g b‖ ≤ stepR p / C * dist a b ^ α) := by
  have hx := holder (w := w) ha (.of_forall zero_lt_one) h.pos
    (h.low _ hj _ ub).2 (h.low _ hj _ ua).2 fun z hz => by
      simp only [mul_one] at hz ⊢
      obtain ⟨e, t⟩ := h.next (j+1) (by omega) b ub z hz
      exact ⟨e.mono (fun e => e.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self j)),
        by simpa only [norm_fderiv_iteratedFDeriv]⟩
  simp only [div_one] at hx
  have hd : Ev (0 ≤ dist a b ^ α) := .of_forall (by intro; positivity)
  eprice [hd, hx, hp, h.pos]

theorem Loft.hc (h : Loft w q m C U g) (ha : Goodα α)
    (hp : p < q - α*(w+1)) :
    HC α m U g (stepR p / C) where
  cd a ua := (h.low m le_rfl a ua).1
  bound l hl a ua := Bound.of_le (.of_forall (norm_nonneg _)) <| by
    filter_upwards [(h.low _ hl a ua).1, h.val ha hp hl ua] with _ e t
    exact (norm_pds_le e).trans t
  holder l hl a ua b ub := Bound.of_le (.of_forall (norm_nonneg _)) <| by
    filter_upwards [(h.low _ hl a ua).1, (h.low _ hl b ub).1, h.diff ha hp hl ua ub] with _ e e' t
    rw [pds_eq_iteratedFDeriv e, pds_eq_iteratedFDeriv e',
      ← sub_apply]
    exact (norm_cmm_single_one_le _ _).trans t

end

/-! ## Raw solutions -/

open Ext.Ell.Face (Aux Door bc)
open Ext.Ell.Face.Frame (patch Casing)

section
omit [Zoom]

structure Answer (g : V 4 → k.R) (d : Door k) (v : V 4 → k.R) (a : Aux) : Prop where
  clean : Clean v
  seam : patch v = v
  fade : Fades 0.8 v
  eq : SEq k 0 v g
  door : bc k v a = d

open Ext.Ell.Face.Frame
variable {g v : V 4 → k.R} {p : ℝ}

theorem dome {x} (h : 3 ≤ ρ x) : x ∈ screenDom 0 := ⟨h, .inl rfl⟩

theorem patch_congr (h : Set.EqOn g v (screenDom 0)) : patch g = patch v := by
  funext x
  by_cases hx : sp x = 0
  · have hs : ρ x < 2 := by simp [Ax.srad, hx]
    rw [patch_zero hs, patch_zero hs]
  exact Seeley.extend_congr fun _ ht => h (stitch_mem hx (Seeley.nonneg_of_mem ht))

theorem Answer.make [Seeley.Theory] [Kerr.BLTheory] {d : Door k} {a}
    (hv : SOK k 0 v) (hf : Fades 0.8 v) (he : SEq k 0 v g) (hd : bc k v a = d) :
    Answer g d (patch v) a := by
  have h : Clean (patch v) :=
    ⟨patch_cd le_rfl (fun x hx => (hv.cd _ hx).contDiffWithinAt), patch_time v,
      patch_symm (fun _ hx => (hv.symm _ hx).self_of_nhds), patch_parity hv.parity⟩
  have eq := patch_eq hv.time
  have r : GoodR 0 := .inl rfl
  refine ⟨h, patch_congr eq, ?_, seq_congr he (jets_eq r hv.weak h.ok.weak eq.symm),
    (bc_eq r h.ok.weak hv.weak eq).trans hd⟩
  obtain ⟨D, hD⟩ := hf
  refine ⟨D, fun x hx => ?_⟩
  rw [eq (dome (show 3 ≤ ρ x by linarith))]
  exact hD _ hx

theorem xval {C : ℝ} (h : SBdX α p 0 C v) {x} (hx : 3 ≤ ρ x) :
    weight 0 p v x ≤ C := by
  have a : ‖(screenZ p 0).w x • v x‖ ≤ C :=
    (norm_fst_le ((screenZ p 0).xQty v x x)).trans (h.1 x (dome hx))
  have hr : 0 < ρ x := by linarith
  simpa [weight_zero, Zone.w, screenZ, norm_smul_of_nonneg (Real.rpow_nonneg hr.le _)] using a

theorem fade_mono (h : Fades 0.8 v) (hp : p ≤ 0.8) : Fades p v := by
  obtain ⟨C, h⟩ := h
  refine ⟨max C 0, fun x hx => (h _ hx).trans (mul_le_mul (le_max_left ..)
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    (Real.rpow_nonneg (by linarith) _) (le_max_right ..))⟩

def returnPair (g : V 4 → k.R) (d : Door k) : (V 4 → k.R) × Aux :=
  Classical.epsilon (fun z => Answer g d z.1 z.2)

theorem answer [Seeley.Theory] [Kerr.BLTheory] [ShootTheory]
    {d : Door k} {C : ℝ} (ha : Goodα α)
    (hg : SOK k 0 g) (hb : SBdY α 0.8 0 C g) (hd : Face.OK k d) :
    Answer g d (returnPair g d).1 (returnPair g d).2 := by
  obtain ⟨u, a, hv, he, eq, C, hb⟩ :=
    ShootTheory.screen ha (p := 0.8) (by constructor <;> norm_num) hg ⟨_, hb⟩ hd
  exact Classical.epsilon_spec (p := fun z => Answer g d z.1 z.2)
    ⟨(_, a), Answer.make hv ((SBdX.faded hb).fades) he eq⟩
end

/-! ## Raw data sizes -/

structure Stuff (w q : ℝ) (g : Hy (V 4 → k.R)) : Prop where
  width : 0 ≤ w
  rough : ∃ b, Rates w 0.8 b g
  rates : ∀ p < 0.8, Rates w p q g
  high : ∀ x : Hy (V 4), Deck w x → Moderate (ρ x) → ∀ j, Rate j 2.8 (q-j*w) g x

structure Pack (w q : ℝ) (d : Hy (Door k)) : Prop where
  door : ∀ α, Goodα α → ∀ b < q-α*(w+1), Ev (Face.Bound k α (stepR b) d)
  casing : ∀ α, Goodα α → ∀ m : ℕ, ∀ b < q-m*w-α*(w+1), Casing α m d (stepR b)

variable {g : Hy (V 4 → k.R)} {D : Hy (Door k)} {a : Hy Aux} {b p : ℝ}

theorem Veil.stuff [AxK.Theory] [TransferTheory] [AFTheory]
    {f : Bundle k} (v : Veil w f g) (hw : 0 ≤ w) (hf : RegAF w f)
    (hb : BoundAF w 0 2.8 q f) (hs : Still g) (ha : Away g) : Stuff w q g := by
  obtain ⟨hr, hg⟩ := v.rates hw hf hb hs ha
  exact ⟨hw, hr, hg, fun x hx m j => v.rate hw (by simpa using hb.more hf hw j) hs hx m⟩

theorem Stuff.answer [Seeley.Theory] [Kerr.BLTheory] [ShootTheory]
    (h : Stuff w q g) (hg : Ev (SOK k 0 g)) (hd : Ev (Face.OK k D)) :
    Ev (Answer g D (returnPair g D).1 (returnPair g D).2) := by
  have ha : Goodα 0.01 := by constructor <;> norm_num
  obtain ⟨_, hr⟩ := h.rough
  filter_upwards [hg, hd, hr.SBdY ha h.width (sub_one_lt _)] with _ hg hd hb
  exact Booth.Crystal.answer ha hg hb hd

structure Kit (w q : ℝ) (g : Hy (V 4 → k.R)) (d : Hy (Door k))
    (u : Hy (V 4 → k.R)) (a : Hy Aux) : Prop where
  stuff : Stuff w q g
  pack : Pack w q d
  answer : Ev (Answer g d u a)

/-! ## Values -/

namespace Kit
variable [GlobalTheory] (h : Kit w q g D u a)
include h

omit h [Zoom] [GlobalTheory] in
theorem choose_α (hb : b < q) (w : ℝ) : ∃ α, Goodα α ∧ b < q-α*(w+1) := by
  apply Eventually.exists (f := 𝓝[>] (0:ℝ))
  have hc : Continuous (fun α => q-α*(w+1)) := by fun_prop
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 0.01 by norm_num),
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds (show b < q-0*(w+1) by simpa))] with _ h h'
  exact ⟨h, h'⟩

theorem global_estimate (hb : b < q) (hp : p ∈ Set.Ico 0.7 0.8) :
    ∃ M : ℝ, Ev (‖a‖ ≤ M * stepR b ∧ ∀ x, 3 ≤ ρ x → weight 0 p u x ≤ M * stepR b) := by
  obtain ⟨α, ha, hb⟩ := choose_α hb w
  obtain ⟨M, _, _, _, hh⟩ := GlobalTheory.screen k ha (p := p) ⟨hp.1, hp.2.le⟩
  use M
  filter_upwards [(h.stuff.rates p hp.2).SBdY ha h.stuff.width hb, h.pack.door α ha b hb, h.answer]
    with _ hy hd ans
  obtain ⟨hx, ha⟩ := hh (Or.inl rfl) (stepR_pos b).le ans.clean.ok (fun ne => (ne rfl).elim)
    (fun _ => fade_mono ans.fade hp.2.le) ans.eq hy (ans.door.symm ▸ hd)
  rw [zero_div] at hx
  exact ⟨ha, fun _ => xval hx⟩

theorem aux : ‖a‖ ≲[thin] stepR q := by
  refine thin_close fun b hb => ?_
  obtain ⟨M, hm⟩ := h.global_estimate hb (p := 0.7) (by constructor <;> norm_num)
  eprice [(ev_and.mp hm).1]

omit h [Zoom] [GlobalTheory] in
theorem choose_p (hb : b < q) (s : ℝ) : ∃ p ∈ Set.Ico (0.7:ℝ) 0.8, b < q+(0.8-p)*s := by
  apply Eventually.exists (f := 𝓝[<] (0.8:ℝ))
  have hc : Continuous (fun p => q+(0.8-p)*s) := by fun_prop
  filter_upwards [Ico_mem_nhdsLT (show (0.7:ℝ) < 0.8 by norm_num),
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds (show b < q+(0.8-0.8)*s by simpa))] with _ h h'
  exact ⟨h, h'⟩

theorem val (hx : Ev (3 ≤ ρ x)) (hm : Moderate (ρ x)) :
    ρ x ^ (0.8:ℝ) * ‖u x‖ ≲[thin] stepR q := by
  obtain ⟨s, hs⟩ := moderate_iff.mp hm
  refine thin_close fun b hb => ?_
  obtain ⟨c, hc, hq⟩ := exists_between hb
  obtain ⟨p, hp, he⟩ := choose_p hc s
  obtain ⟨M, h⟩ := h.global_estimate hq hp
  have hv : Ev (ρ x ^ p * ‖u x‖ ≤ M * stepR c) :=
    (h.and hx).mono fun h => by rw [← weight_zero]; exact h.1.2 x h.2
  have hd (d : ℝ) (hd : 0 ≤ d) : ρ x ^ d ≲[thin] stepR (s*d) := by
    refine .trans ?_ (step_pow ⟨.refl _, .refl _⟩ (.of_forall (stepR_pos s)) d).1
    exact .of_le (hx.mono fun hx => Real.rpow_nonneg (by linarith) _)
      ((hx.and hs).mono fun t => Real.rpow_le_rpow (by linarith [t.1]) ((le_abs_self _).trans t.2) hd)
  have hb : ρ x ^ p * ‖u x‖ ≲[thin] stepR c := by eprice [hx, hv]
  have hh : Ev (ρ x ^ (0.8:ℝ) * ‖u x‖ = ρ x ^ (0.8-p) * (ρ x ^ p * ‖u x‖)) :=
    hx.mono fun hx => by rw [← mul_assoc, ← Real.rpow_add (by linarith), sub_add_cancel]
  refine Budget.Bound.trans ?_ ((step_join (hd (0.8-p) (sub_nonneg.mpr hp.2.le)) hb).trans
    (stepR_thin_iff.mpr (by linarith)))
  refine .of_le (hx.mono (fun hx => ?_)) (hh.mono Eq.le)
  have : 0 < ρ x := by linarith
  positivity
end Kit

/-! ## Higher estimate near the screen -/

open Ext.Ell.Face (collar)
open Ext.Ell.Face.Frame (gain local_cost gain_rep patch_bound)

theorem lofty {n : ℕ} {f : Hy (V n → E)} {U : Hy (V n) → Prop}
    (hw : 0 ≤ w) (hc : Ev (0 < C))
    (h : ∀ x : Hy (V n), U x → ∀ y : Hy (V n), Ev (dist y x ≤ stepR (w+1)) →
      ∀ j : ℕ, Ev (ContDiffAt ℝ j f y) ∧ C * ‖iteratedFDeriv ℝ j f y‖ ≲[thin] stepR (q-j*w)) :
    Loft w (q-m*w) m C U f where
  width := hw
  pos := hc
  low j hj x hx := by
    obtain ⟨d, s⟩ := h x hx x (.of_forall (by intro; simpa using (stepR_pos (w+1)).le)) j
    exact ⟨d, s.trans (stepR_thin_iff.mpr (by gcongr))⟩
  next j hj x hx y hy := by
    obtain ⟨d, s⟩ := h x hx y hy j
    have : (j:ℝ) ≤ m+1 := by exact_mod_cast hj
    exact ⟨d, s.trans (stepR_thin_iff.mpr (by nlinarith))⟩

theorem collar_size {z : V 4} (h : collar 0 z x) :
    Ev (3 ≤ ρ x) ∧ Moderate (ρ x) := by
  refine ⟨h.2.mono (fun h => h.1), ?_⟩
  have h' := ((halo_std ..).mp h.1).map Ax.continuous_srad.continuousAt
  have a : Ev (ρ x < ρ z + 1) := h'.tendsto.eventually (gt_mem_nhds (lt_add_one (ρ z)))
  have t : Ev (0 ≤ ρ x) := .of_forall (rad_nonneg _)
  unfold Moderate
  eprice [t, a]

theorem Stuff.collar_loft (h : Stuff w q g) (m : ℕ) (z : V 4) :
    Loft w (q-m*w) m 1 (collar 0 z) g := by
  refine lofty h.width (.of_forall zero_lt_one) fun x hx y hy j => ?_
  obtain ⟨t, r⟩ := collar_size hx
  have d := deck_near h.width t (y := y) ((hy.and t).mono fun a => a.1.trans
    (le_mul_of_one_le_right (stepR_pos _).le (le_trans (by norm_num) a.2)))
  obtain ⟨cd, c⟩ := h.high y d.2 ((wide.of_bound d.1.2).trans r) j
  refine ⟨cd, ?_⟩
  unfold weight at c
  have jj : 0 ≤ (2.8:ℝ)+j := by positivity
  eprice [c, jj, d.2.two h.width]

omit [Zoom] in
theorem casing_congr {d : Hy (Door k)} (e : Ev (D = d)) (h : Casing α m D C) : Casing α m d C :=
  ⟨fun t => (h.1 t).congr_f (e.mono fun e => by simp only [e]),
   fun t => (h.2 t).congr_f (e.mono fun e => by simp only [e])⟩

namespace Kit
variable [GlobalTheory] [Kerr.BLTheory] [RegTheory] [ReductionTheory] [InteriorTheory]
  (h : Kit w q g D u a)
include h

theorem collar_hc (hb : b < q-m*w) {z : V 4} (hz : 3 ≤ ρ z) :
    ∃ α, HC α (m+2) (collar 0 z) u (stepR b) := by
  obtain ⟨α, ha, hp⟩ := choose_α hb w
  use α
  have lt : b < q := by nlinarith [h.stuff.width]
  have ok := h.answer.mono fun t => t.clean.ok
  apply gain_rep (.of_forall (.inl rfl)) ok
  refine gain ha (ok.mono fun t => t.weak) (h.answer.mono fun t => t.eq) (dome hz)
    (by simpa using (h.stuff.collar_loft m z).hc ha hp)
    (casing_congr (h.answer.mono fun t => t.door.symm) (h.pack.casing α ha m b hp))
    (by eprice [h.aux, lt]) (local_cost ha ok _ _) ?_
  intro y hy
  obtain ⟨t, r⟩ := collar_size hy
  eprice [t, h.val t r, lt]

theorem slice_jet (hb : b < q-m*w)
    (hx : Ev (x 0 = 0)) (hr : Ev (ρ x ∈ Set.Icc 3 4)) :
    JetAt Budget.base (m+2) (stepR b) u x := by
  have he : Ev (‖x‖ ≤ 4) := by
    filter_upwards [hx, hr] with _ hx hr
    rw [← tx_sp x]
    simpa [norm_tx, hx] using (norm_le_rad _).trans hr.2
  have n := near_st (x := x) (by eprice [he])
  have ht := hr.mono fun t => t.1
  obtain ⟨_, hc⟩ := h.collar_hc hb
    (ge_of_tendsto (n.map Ax.continuous_srad.continuousAt).tendsto ht)
  exact hc.jet ⟨(halo_std ..).mpr n, ht.mono dome⟩

theorem compact_jet [Seeley.Theory] (hb : b < q-m*w)
    (hx : Ev (x 0 = 0)) (hr : Ev (ρ x ∈ Set.Icc 2 4)) :
    JetAt Budget.base (m+2) (stepR b) u x := by
  by_cases ht : Ev (3 ≤ ρ x)
  · exact h.slice_jet hb hx ((ht.and hr).mono fun p => ⟨p.1, p.2.2⟩)
  obtain ⟨c, l, r⟩ := exists_between hb
  have hy : Ev (∀ y, y 0 = 0 → ρ y ∈ Set.Icc 3 4 →
      ContDiffAt ℝ (m+2 : ℕ) u y ∧ jnorm (m+2) u y ≤ stepR b) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun t => ev_imp.mpr fun g => ?_
    obtain ⟨e, s⟩ := h.slice_jet r t g
    exact e.and (by eprice [s, l])
  obtain ⟨M, hM⟩ := patch_bound (m+2)
  have hh : Ev (jnorm (m+2) u x ≤ M * stepR b) := by
    filter_upwards [h.answer, hr, ev_not.mpr ht, hy] with _ ans hr ht hy
    simpa only [ans.seam] using hM u x _ ⟨hr.1, lt_of_not_ge ht⟩ (stepR_pos b).le hy
  have hn : Ev (0 ≤ jnorm (m+2) u x) := .of_forall (jnorm_nonneg ..)
  exact ⟨h.answer.mono (fun t => t.clean.cd.contDiffAt.of_le (finite _)), by eprice [hh, hn]⟩
end Kit

/-! ## Rescaled interior boost -/

omit [Zoom] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem time_zoom {f : V 4 → E} (h : ∀ z, Ax.StationaryAt f z) (x r y) :
    Ax.StationaryAt (f ∘ zoom x r) y := by
  intro t
  simp only [Ax.shiftT_eq_add_smul, Function.comp_apply, zoom, smul_add, ← add_assoc, smul_smul]
  rw [← Ax.shiftT_eq_add_smul, h]

omit [Zoom] in
theorem zoom_boost [InteriorTheory] (ha : Goodα α)
    {v : Hy (V 4 → Mat 4 4)} {G : Mat 4 4}
    (hs : Static G) (hg : Halo G (v x))
    (hc : HAt α (m+2) 0 (v ∘ zoom x r))
    (hf : HC α m (Halo 0) (fun y => r^2 • g (zoom x r y)) C)
    (ht : Still u)
    (hd : ∀ y : Hy (V 4), Halo 0 y → Ev (ContDiffAt ℝ (3 : ℕ) u (zoom x r y)))
    (hb : ∀ y : Hy (V 4), Halo 0 y → ‖u (zoom x r y)‖ ≲ C)
    (he : ∀ y : Hy (V 4), Halo 0 y → Ev (Engine.L k v u (zoom x r y) = g (zoom x r y))) :
    JetAt Budget.base (m+2) C (u ∘ zoom x r) 0 := by
  refine (InteriorTheory.boost ⟨ha.1, lt_of_le_of_lt ha.2 (by norm_num)⟩ hs (by simpa [zoom])
    hc hf ?_ hb (fun y _ => ht.mono fun t => time_zoom t _ _ _) ?_).jet (.refl _)
  · exact exists_hc (Face.Frame.exponent ha) fun y hy =>
      (hd y hy).mono fun t => t.comp _ (contDiff_zoom _ _).contDiffAt
  intro y hy
  refine (he y hy).mono fun t => (L_zoom ..).trans (congrArg _ t)

theorem far_room (hx : Ev (4 ≤ ρ x)) (hm : Moderate (ρ x)) (hy : Halo 0 y) :
    ρ x ≐ ρ (zoom x (ρ x) y) ∧
    Ev (3 ≤ ρ (zoom x (ρ x) y)) ∧ Moderate (ρ (zoom x (ρ x) y)) := by
  have d : Ev (dist (zoom x (ρ x) y) x ≤ ρ x/64) := by
    filter_upwards [hx, hy.ball (show (0:ℝ) < 1/64 by norm_num)] with _ hx hy
    rw [show dist (zoom x (ρ x) y) x = ρ x * dist y 0 by
      simpa [abs_of_pos (show 0 < ρ x by linarith), zoom_zero] using dist_zoom x (ρ x) y 0]
    have : dist y 0 < 1/64 := hy
    nlinarith
  have s := side d
  refine ⟨s, ?_, (wide.of_bound s.2).trans hm⟩
  filter_upwards [hx, d] with _ hx d
  linarith [(abs_le.mp (lipschitz x (zoom x (ρ x) y))).1]

theorem Stuff.far_loft (h : Stuff w q g) (hx : Ev (4 ≤ ρ x)) (hm : Moderate (ρ x)) (m : ℕ) :
    Loft w (q-m*w) m (ρ x ^ (2.8:ℝ)) (Halo 0) (g ∘ zoom x (ρ x)) := by
  have hr : Ev (0 < ρ x) := by eprice [hx]
  refine lofty h.width (hr.mono fun t => by positivity) fun y hy z hz j => ?_
  have s : Halo y z := by
    unfold Halo
    have : Ev (0 ≤ dist z y) := .of_forall dist_nonneg
    eprice [hz, h.width, this]
  obtain ⟨e, t, M⟩ := far_room hx hm (hy.trans s)
  obtain ⟨cd, c⟩ := h.high _ (.inl t) M j
  refine ⟨cd.mono (fun cd => cd.comp _ (contDiff_zoom ..).contDiffAt), ?_⟩
  have it : Ev (‖iteratedFDeriv ℝ j (g ∘ zoom x (ρ x)) z‖ =
      ρ x ^ j * ‖iteratedFDeriv ℝ j g (zoom x (ρ x) z)‖) :=
    hr.mono fun hr => iter_zoom hr ..
  unfold weight at c
  eprice [c, t, it, e, hr]

namespace Kit
variable [GlobalTheory] [InteriorTheory] (h : Kit w q g D u a)
include h

theorem far_jet (hb : b < q-m*w)
    (hx : Ev (4 ≤ ρ x)) (hm : Moderate (ρ x)) :
    JetAt Budget.base (m+2) (stepR b / ρ x ^ (0.8:ℝ)) (u ∘ zoom x (ρ x)) 0 := by
  obtain ⟨α, ha, hp⟩ := choose_α hb w
  obtain ⟨bg, G, hs, hg⟩ := InteriorTheory.far_bg (m+2) (α := α)
    ⟨ha.1, lt_of_le_of_lt ha.2 (by norm_num)⟩ (hx.mono fun t => by linarith)
  have hc := ((h.stuff.far_loft hx hm m).hc ha hp).const_smul (Bound.refl (ρ x ^ 2))
  refine zoom_boost ha hs hg bg (hc.mono (by eprice [hx]))
    (h.answer.mono fun t => t.clean.sta)
    (fun _ _ => h.answer.mono fun t => t.clean.cd.contDiffAt.of_le (finite _)) ?_ ?_
  · intro y hy
    obtain ⟨e, t, M⟩ := far_room hx hm hy
    have l : b < q := by nlinarith [h.stuff.width]
    eprice [hx, e, t, l, h.val t M]
  intro y hy
  exact (h.answer.and (far_room hx hm hy).2.1).mono fun p => p.1.eq (dome p.2)

/-! ## Through-order estimates on the entire deck -/
variable [Seeley.Theory] [Kerr.BLTheory] [RegTheory] [ReductionTheory]

theorem rate_at (ht : Ev (x 0 = 0)) (hx : Deck w x) (hm : Moderate (ρ x)) (hj : j ≤ m+2) :
    Rate j 0.8 (q-m*w) u x := by
  refine ⟨h.answer.mono (fun t => t.clean.cd.contDiffAt.of_le (finite _)),
    thin_close fun b hb => thin.of_bound ?_⟩
  by_cases far : Ev (4 ≤ ρ x)
  · exact ((jet_scale (hx.pos h.stuff.width)).mp (h.far_jet hb far hm) j hj).2
  have hi : Ev (ρ x ≤ 4) := (ev_not.mpr far).mono fun t => le_of_not_ge t
  have lo := hx.two h.stuff.width
  have jet := h.compact_jet hb ht ((lo.and hi).mono fun t => ⟨t.1.le, t.2⟩)
  unfold weight
  eprice [lo, hi, jet.iter (.of_forall hj)]

theorem rate (hx : Deck w x) (hm : Moderate (ρ x)) (hj : j ≤ m+2) :
    Rate j 0.8 (q-m*w) u x :=
  Rate.unshift (-(x 0)) (h.rate_at (.of_forall (by intro; simp [Ax.shiftT])) hx hm hj)
    (h.answer.mono fun t => t.clean.sta)

theorem measured : Measured w 0.8 q u :=
  ⟨fun x hx hm j hj => by simpa using h.rate hx hm (m:=0) hj, q,
    fun _ hx hm _ => h.rate hx hm (by omega)⟩

end Kit

/-! ## Interior widening

On a price disc where the operator output is wide, Cauchy inequalities
supply scaled through-order bounds for that output. Apply interior
boost after rescaling to any price scale inside the disc.
-/

namespace Window

variable [TransferTheory] [ArcTheory]

variable {X Y : KV 4}

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A E] [RepsCart A E]
  {F : KV 4 → A}

structure Cap (p b : ℝ) (X : KV 4) (F : KV 4 → A) (f : Hy (V 4 → E)) : Prop where
  hol : Hol F (disc b X)
  price : ∀ Y ∈ disc b X, Price p (F Y)
  draw : ∀ Y ∈ disc b X, DrawsAt F f Y

theorem Cap.iter (h : Cap p b X F f) : RateZ f (disc b X) p b := by
  intro Y hy y hr j
  obtain ⟨_, hn, ha, hb⟩ := h.draw Y hy
  refine ⟨(hb hn.mem hr j).1, (ha.price_iter_iff hb hn hr).mpr ?_⟩
  intro v hv
  convert h.hol.price_iterZ_disc' h.price hy j hv using 1
  ring

omit [TransferTheory] [ArcTheory] in
theorem reads_zoom (h : Y ∈ disc b X) (r : Reads Y y) (lt : b < q) (hx : Halo 0 x) :
    ∃ Z ∈ disc b X, Reads Z (zoom y (stepR q) x) := by
  have s : ‖x‖ ≲[thin] stepR 0 := by
    simp only [stepR_zero]
    exact thin.of_bound (hx.bnd (by simp; eprice []))
  obtain ⟨z, hz⟩ := (exists_reading_iff (A := KV 4)).mpr (.of_thin s)
  refine ⟨Y + mon q • z, ?_, r.add ((Reads.mon q).smul hz)⟩
  change High b (_-X)
  rw [add_sub_right_comm]
  exact High.add h (by simpa using ((Price.mon q).high lt).smul_price (hz.price_norm_iff.mpr s))

theorem Cap.boost (h : Cap p b X F f) (ha : Goodα α)
    (hc : stepR p ≲[thin] C)
    (hv : ∀ Z ∈ disc b X, ∀ z : Hy (V 4), Reads Z z → ‖f z‖ ≲ C)
    (hy : Y ∈ disc b X) (r : Reads Y y) (lt : b < q) :
    HC α m (Halo 0) (f ∘ zoom y (stepR q)) C := by
  refine HC.of_jet (Face.Frame.exponent ha) (.halo _) fun x hx =>
    (jet_zoom (.of_forall (stepR_pos q))).mpr fun j _ => ?_
  obtain ⟨Z, hZ, hz⟩ := reads_zoom hy r lt hx
  obtain ⟨cd, s⟩ := h.iter hZ hz j
  refine ⟨cd, ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simpa using hv _ hZ _ hz
  have hj : 0 < (j:ℝ) := by exact_mod_cast hj
  eprice [s, hj, lt, hc]

theorem Cap.gain (h : Cap p b X F f) (ha : Goodα α)
    (hy : Y ∈ disc b X) (r : Reads Y y) (lt : b < q) :
    HC α m (Halo 0) (f ∘ zoom y (stepR q)) (stepR (p-1)) :=
  h.boost ha (by eprice []) (fun Z hZ _ hz => by
    eprice [((h.draw Z hZ).reads hz).price_norm_iff.mp (h.price Z hZ)]) hy r lt

end

theorem sharpen [InteriorTheory] {t : ℝ}
    {V : Ten} {F U : Bundle k} {v : Hy (SmoothBranching.V 4 → Mat 4 4)}
    (bg : Cap 0 b X V v)
    (sta : ∀ Y ∈ disc b X, ∀ y : Hy (SmoothBranching.V 4), Reads Y y → ∃ G, Static G ∧ Halo G (v y))
    (cap : Cap p b X F (Engine.L k v u))
    (hu : ∀ Y ∈ disc b X, DrawsAt U u Y)
    (hb : ∀ Y ∈ disc b X, Price t (U Y))
    (cu : Ev (Clean u)) :
    Hol U (disc b X) := by
  let l := min (t-1) (p-1+2*b)
  have hi : l < t := lt_of_le_of_lt (min_le_left ..) (sub_one_lt _)
  have s : RateZ u (disc b X) l b := by
    intro Y hy y r j
    refine ⟨cu.mono (fun h => h.cd.contDiffAt.of_le (finite _)), thin_close fun c hc => ?_⟩
    obtain ⟨q, lt, hq⟩ : ∃ q, b < q ∧ c < l-j*q :=
      let cont : Continuous (fun q => l-j*q) := by fun_prop
      (Eventually.and (show ∀ᶠ q in 𝓝[>] b, b < q from self_mem_nhdsWithin) ((cont.continuousAt.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi b))).eventually (lt_mem_nhds hc))).exists
    obtain ⟨G, hG, hg⟩ := sta Y hy y r
    have ha : Goodα 0.01 := by constructor <;> norm_num
    have g := bg.boost (m := j+2) ha (C := 1) (by eprice []) (fun Z hz z hr => by
      obtain ⟨_, _, e⟩ := sta Z hz z hr
      exact e.bnd (.const _)) hy r lt
    have jf := (cap.gain (m := j) ha hy r lt).const_smul (Bound.refl (stepR q^2))
    have n : l ≤ p-1+2*b := min_le_right ..
    have jz := zoom_boost ha hG hg g (jf.mono (D := stepR l) (by eprice [lt, n]))
      (cu.mono fun h => h.sta)
      (fun _ _ => cu.mono fun h => h.cd.contDiffAt.of_le (finite _)) (fun z hz => by
        obtain ⟨Z, hZ, e⟩ := reads_zoom hy r lt hz
        eprice [((hu Z hZ).reads e).price_norm_iff.mp (hb Z hZ), hi]) (fun _ _ => .of_forall rfl)
    have h := (jet_zoom (.of_forall (stepR_pos q))).mp jz j (by omega)
    simp only [zoom_zero] at h
    eprice [h.2, hq]
  have m : ModelsOn U u (disc b X) := fun Y hy _ hz => (hu Y hy).reads hz
  exact s.hol_shadowZ.congr m.shadowZ_eq

end Window

/-! ## Bulk estimates -/

variable [ToolsTheory] {P : Pilot} {U : Bundle k}

theorem op_bound (h : Okay P w) (r : RegAF w U) (s : BoundAF w 2 d q U) :
    BoundAF w 0 (d+2) q (op P k U) := by
  cases k
  · exact h.facts.rough_bound r s
  · exact h.facts.App_bound r s

theorem op_reg (h : Okay P w) (r : RegAF w U) :
    RegAF w (op P k U) := by
  cases k
  · exact h.facts.rough_reg r
  · exact h.facts.App_reg r

theorem flip_bound [AFTheory] (h : Okay P w) (r : RegAF w U) (s : BoundAF w 0 d q U) :
    BoundAF w 0 d q (flip P k U) := by
  cases k
  · exact s
  · have n : Price 0 (-2:K) := by rw [show (-2:K) = -(1+1) by ring]; exact (Price.one.add Price.one).neg
    simpa [flip] using (h.facts.reverse_bound r s (by decide)).const_smul n (h.facts.reverse_reg r)

theorem flip_hol [ArcTheory] {S : Set (KV 4)} (h : Okay P w) (sub : S ⊆ extAF w)
    (hg : Hol P.g S) (hu : Hol U S) : Hol (flip P k U) S := by
  cases k
  · exact hu
  · have i := hg.matrix_invZ fun _ hx => (h.facts.det (sub hx)).2
    refine (Hol.const _).smul (hu.sub (((Hol.const _).mul ?_).smul hg))
    exact .sum fun j _ => .sum fun t _ => ((i.apply j).apply t).mul ((hu.apply j).apply t)

variable [AFTheory]

theorem pilot_ten (h : Okay P w) : TenOK w P.g :=
  ⟨h.facts.reg, fun x hx => (h.good.toric x (extAF_mono h.width hx)).time,
    fun x hx => h.good.symm x (extAF_mono h.width hx),
    fun x hx => h.good.even x (extAF_mono h.width hx)⟩

variable [InteriorTheory] [KerrK.Theory] [AxK.Theory]

theorem pilot_static {v : Hy (V 4 → Mat 4 4)} {X}
    (h : Okay P w) (hx : 3 < srad X) (r : Reads X x) (hv : DrawsAt P.g v X) :
    ∃ G, Static G ∧ Halo G (v x) := by
  have e : X ∈ extAF w := .inl hx.le
  have ex : Ev (3 ≤ ρ x) :=
    ((Reads.ofNat 3).ev_lt (model_srad (Set.mem_univ _) r) hx).mono fun t => t.le
  obtain ⟨_, G, s, g⟩ := InteriorTheory.far_bg 0
    (α := 0.5) (by constructor <;> norm_num) ex
  obtain ⟨t, ht, hr⟩ := exists_cost h.facts.width e
  obtain ⟨l, hl, c⟩ := h.good.close
  have a := ((hv.reads r).sub ((veil_schwarz h.facts.width X e).reads r)).price_norm_iff.mp
    (c.val (extAF_mono h.width e) hr)
  refine ⟨G, s, g.trans ?_⟩
  simp only [Halo, dist_eq_norm_sub]
  eprice [a, hl, ht]

theorem local_wide [ArcTheory] [FilterTheory] [TransferTheory] [GaugeTheory] [Cal.ZoomTheory] {X}
    (h : Okay P w) (r : Good w k U) (f : BoundAF w 0 0.8 q U)
    (hx : 7 ≤ srad X) (hb : 0 ≤ b) {F : Bundle k}
    (eqn : Set.EqOn (op P k U) F (extAF w)) (hg : Hol F (discAF b X)) :
    Hol U (discAF b X) := by
  obtain ⟨u, cu, du⟩ := exists_clean h.facts.width r
  obtain ⟨v, _, dv⟩ := exists_clean (k:=Rank.m) h.facts.width (pilot_ten h)
  obtain ⟨t, _, ht⟩ := exists_cost hb (x:=X) (.inl (by linarith))
  have eg := (h.good.far X (by linarith)).mono (discAF_mono hb X)
  rw [discAF_eq ht] at eg hg ⊢
  have far {Y} (hy : Y ∈ disc (b-t) X) : 3 < srad Y := by
    obtain ⟨s, hs, g⟩ := hy
    have hi := (price_srad_sub g).high (show -t < s by linarith)
    have n := (hi.add hi).abs_lt ht.low
    rw [abs_of_pos (show 0 < srad X by linarith), abs_lt] at n
    linarith
  have e : disc (b-t) X ⊆ extAF w := fun _ hy => .inl (far hy).le
  have ex {Y} (hy : Y ∈ disc (b-t) X) : ExactPrice (-t) (srad Y) :=
    cost_discAF ht hb (by rwa [discAF_eq ht])
  have bg : Window.Cap 0 (b-t) X P.g v :=
    ⟨eg, fun _ hy => by simpa using h.facts.g.val (e hy) (ex hy), fun _ hy => dv _ (e hy)⟩
  have hi := flip_bound h (op_reg h r.reg) (op_bound h r.reg (f.more r.reg h.facts.width 2))
  have ho := hg.congr (eqn.symm.mono e)
  exact Window.sharpen bg (fun _ hy _ z => pilot_static h (far hy) z (dv _ (e hy)))
    ⟨flip_hol h e eg ho, fun _ hy => hi.val (e hy) (ex hy),
      fun _ hy => draws_bulk h r (e hy) (dv _ (e hy)) (du _ (e hy))⟩
    (fun _ hy => du _ (e hy)) (fun _ hy => f.val (e hy) (ex hy)) cu

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.Booth.Crystal
