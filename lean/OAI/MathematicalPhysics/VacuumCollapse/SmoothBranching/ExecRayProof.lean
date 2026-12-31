module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ExecRay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecFD
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecResidual
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecODE

/-!
# Short ray flights and their implementation

First, estimates and comparison results at level YY. In particular
ordinary local regularity and stability theorems give estimates at
this level on comparison to a standard reference, via `InHalo`.

Then the computation proofs. Compute the field from metric access
(arithmetic and finite differences); run ODE; for devices,
use root finding since the residual is computable near the reference
shot and comparable to distance to solution, then compute the device
axis also by finite differences.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

section
open SmoothBranching.Extensions
open scoped FilterAll Ultra.Grow
open _root_.Filter Topology _root_.Set Param Ultra
open scoped _root_.Matrix Matrix.Norms.Elementwise

/-! ## Comparing short flights -/

namespace Bichar

namespace MetLimit
variable {ι : Type*} {n : ℕ} {g₀ : Met} {U : Set (V 4)} {l : Filter ι} {gi : ι → Met}
  (h : MetLimit n g₀ U l gi) (hn : 2 ≤ n)
include h hn

lemma two : TendsCOn 2 l gi g₀ U := by simpa using (h.of_le hn).metric

lemma plus : Plus l gi (fun _ => Corr.unit) g₀ U :=
  plus_of_tends (baseLimit_of_sliced h.op (h.two hn) h.sliced h.eventually_sliced) (h.two hn)

lemma rays {s t : ℝ} {e : Phase} (ht : Through g₀ U s e t) :
    TendsCAt (↑(n-1 : ℕ)) l (fun i => inputs (ray (gi i))) (inputs (ray g₀)) (s, e, t) := by
  have hm : TendsCOn (↑(n-1 : ℕ) + 1) l gi g₀ U := by
    rw [← Nat.cast_succ, show (n-1).succ = n by omega]
    exact h.metric
  exact (ht.lives.tends (by exact_mod_cast (show 1 ≤ n-1 by omega)) (by simp)
    (fun u hu => hm _ (ht.mem _ hu))
    (fun u hu => (h.plus hn).eventually_regular _ (ht.mem _ hu))).1

end MetLimit

namespace Scenery
variable {n : Hy ℕ} {g₀ g : Hy Met} {U : Hy (Set (V 4))}
  {s₀ s t₀ t : Hy ℝ} {e₀ e : Hy Phase}
  (h : Scenery n g₀ U g)
  (h₀ : Ev (Through g₀ U s₀ e₀ t₀))
  (hs : NearStd YY s₀ s) (he : NearStd YY e₀ e) (ht : NearStd YY t₀ t)
include h h₀ hs he ht

lemma endpoint : NearStdJet YY (n - 1) (inputs (ray g₀)) (s₀, e₀, t₀)
    (inputs (ray g)) (s, e, t) := by
  obtain ⟨l, hg, hl⟩ := h.limit
  let R := fun m => inputs (ray m)
  exact hg.nearJet (h.std_n.map (· - 1)) (.const R) (h.ref.map R)
    (hs.prod (he.prod ht)) (filter_all _ => (¡hl).rays ¡h.two ¡h₀)

lemma through : Ev (Through g U s e t) := by
  obtain ⟨l, hg, hl⟩ := h.limit
  exact (hg.prod (hs.prod (he.prod ht)).halo).ev
    (h.region.map (fun W (y : Met × ℝ × Phase × ℝ) => y.2 ∈ throughSet y.1 W))
    (filter_all _ => ((¡hl).plus ¡h.two).eventually_through ¡h₀)

lemma order (u : Hy ℝ) (hu : Ev (u ∈ uIcc s t)) :
    rad (ray g s e u).2 ≐[Budget.level YY] 1 := by
  obtain ⟨v, hv, hn⟩ := hs.of_between ht hu
  have ha : Ev (Through g₀ U s₀ e₀ v) := filter_all _ => (¡h₀).sub ¡hv
  exact rad_order_iff.mpr ⟨_, ha.mono (fun h => h.lives.finish.2),
    (h.endpoint ha hs he hn).value.snd⟩

lemma tube {z : Hy (V 4)} (hz : RayTube g s e t z) :
    SafeMet g z ∧ Ev (z ∈ U) ∧ ‖z‖ ≲[Budget.level YY] 1 := by
  obtain ⟨u, hu, hd⟩ := hz
  obtain ⟨v, hv, hn⟩ := hs.of_between ht hu
  have ha : Ev (Through g₀ U s₀ e₀ v) := filter_all _ => (¡h₀).sub ¡hv
  have hy := (h.endpoint ha hs he hn).value.fst
  have hb := ((hn.prod hy).map_const (continuous_fst.tx continuous_snd)).of_close hd
  have hm := ha.mono Through.finish
  exact ⟨h.safe hm hb, h.mem hm hb, hb.bound_norm⟩

lemma fly : FlightClose n g₀ U s₀ e₀ t₀ g s e t where
  through := h.through h₀ hs he ht
  endpoint := h.endpoint h₀ hs he ht
  tube _ hz := (h.tube h₀ hs he ht hz).2
  tight := ⟨(h.through h₀ hs he ht).mono Through.lives,
    by ugrow [hs.bound, ht.bound], h.order h₀ hs he ht,
    fun _ hz => (h.tube h₀ hs he ht hz).1⟩

end Scenery

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {b : Budget} {x : Hy E} {L : Hy (E →L[ℝ] F)} {k : ℕ}

lemma linearJet (hL : ‖L‖ ≲[b] 1) :
    JetAt b k 1 (fun y => L y - L x) x := by
  have ha : JetAt b k 1 (fun y => L y) (-x + x) := JetAt.of_clm hL (by simp; ugrow [])
  simpa only [map_sub, neg_add_eq_sub] using JetAt.comp_add_left (-x) ha

lemma preJet (L : E →L[ℝ] F) {g : Hy (F → G)} (h : JetAt b k 1 g (L x)) :
    JetAt b k 1 (fun y => g (L y)) x :=
  h.comp_centered (linearJet (by ugrow [])) (.const k)

end

namespace SafeMet
open ContinuousLinearMap

variable {g : Hy Met} {z : Hy (V 4)} {p : Hy (V 3)}
  (h : SafeMet g z) (hp : rad p ≐[Budget.level YY] 1)
include h hp

lemma joint {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Mat 4 4 → V 3 → F)
    (hf : ∀ G q, Sliced G → q ≠ 0 → ContDiffAt ℝ 2 (fun y => f y.1 y.2) (G, q)) :
    JetAt (Budget.level YY) 2 1 (fun y => f (g y.1) y.2) (z, p) := by
  obtain ⟨G, hs, hG⟩ := h.slice.shadow
  obtain ⟨q, hne, hq⟩ := rad_order_iff.mp hp
  have hz := preJet (x := (z, p)) (k := 2) (fst ℝ _ _) h.jet
  have hy : JetAt (Budget.level YY) 2 1 (fun y => (snd ℝ _ _ y)) (z, p) :=
    JetAt.of_clm (by ugrow []) hq.bound_norm
  have hj := (hG.prod hq).nearJet (.const 2) (.const (fun y => f y.1 y.2))
    (by simpa using! (filter_all _ => hf _ _ ¡hs ¡hne))
  exact (hz.prodMk hy).comp_left hj.jet (.const _)

lemma hamJet :
    JetAt (Budget.level YY) 2 1 (fun y => ham (g y.1) y.2) (z, p) :=
  h.joint hp ham (fun _ _ => cd_ham)

omit h hp in
lemma force_eq {g : Met} {y : V 4 × V 3}
    (hd : DifferentiableAt ℝ (fun y => ham (g y.1) y.2) y) (i : Fin 3) :
    force g y.1 y.2 i =
      -fderiv ℝ (fun y => ham (g y.1) y.2) y (Pi.single i.succ 1, 0) := by
  rcases y with ⟨z, p⟩
  change -fderiv ℝ ((fun y => ham (g y.1) y.2) ∘ (fun x => (x, p))) z (Pi.single i.succ 1) = _
  rw [(hd.hasFDerivAt.comp z ((hasFDerivAt_id z).prodMk (hasFDerivAt_const ..))).fderiv]
  rfl

lemma forceJet :
    JetAt (Budget.level YY) 1 1 (fun y => force g y.1 y.2) (z, p) := by
  apply JetAt.pi
  intro i
  have hj := h.hamJet hp
  have ha := (hj.fderiv (k := 1)).clm_apply_const (c := (Pi.single i.succ 1, 0)) (B := 1)
    (by ugrow [])
  simp only [mul_one] at ha
  apply ha.neg.congr
  refine hj.cd.mono fun hd => (hd.eventually (by simp)).mono fun y hy => ?_
  exact force_eq (hy.differentiableAt (by simp)) i

end SafeMet

open ContinuousLinearMap

def split : (ℝ × Phase) →L[ℝ] (V 4 × V 3) :=
  ((txCLE 3).toContinuousLinearMap.comp
    ((fst ℝ _ _).prod ((fst ℝ _ _).comp (snd ℝ _ _)))).prod
    ((snd ℝ _ _).comp (snd ℝ _ _))

public theorem makeShortRayAPI : ShortRayAPI where
  flight := Scenery.fly
  initial_order h := by simpa only [ray_self] using h.order _ (.of_forall left_mem_uIcc)
  restrict {g s e t} h u hu := by
    have hd : Ev (|u-s| ≤ |t-s|) := by
      refine hu.mono fun hu => ?_
      rcases mem_uIcc.mp hu with ⟨h₁, h₂⟩ | ⟨h₂, h₁⟩
      · simpa [abs_of_nonneg (sub_nonneg.mpr h₁),
          abs_of_nonneg (sub_nonneg.mpr (h₁.trans h₂))]
      · rw [abs_of_nonpos (sub_nonpos.mpr h₁), abs_of_nonpos (sub_nonpos.mpr (h₂.trans h₁))]
        exact neg_le_neg (sub_le_sub_right h₂ _)
    exact ⟨(filter_all _ => (¡h.lives).sub ¡hu), by ugrow [hd, h.short],
      fun v hv => h.order v (filter_all _ => uIcc_subset_uIcc_left ¡hu ¡hv),
      fun z hz => h.safe z (hz.mono hu)⟩
  field_jet {g t x p} h hp := by
    have hv := h.joint hp vel (fun _ _ => cd_vel)
    exact preJet (k := 1) (x := (t, x, p)) split
      ((hv.of_le (.of_forall (by intro; decide))).prodMk (h.forceJet hp))

end Bichar

/-! ## Calibration, perturbing an armed device -/

open Bichar
namespace Pin.Device
open Asymptotics

variable [DeviceAPI]

lemma shot_tends {ι : Type} {l : Filter ι} {D : Device}
    {g : Met} {U : Set (V 4)} {P : ℝ} {gi : ι → Met} {Pi : ι → ℝ}
    (h : D.Armed g P 1 U) (hg : MetLimit 3 g (interior U) l gi)
    (hp : Tendsto Pi l (𝓝 P)) :
    TendsCAt (↑(2:ℕ)) l (fun i => D.shot (gi i) (Pi i)) (D.shot g P) 1 := by
  apply h.tends_shot (x := (1:ℝ)) (g := fun _ => g) (P := fun _ => P) (k := id)
    (gi := fun i _ => gi i) (Pi := fun i _ => Pi i) (ki := fun _ => id)
    (by decide) _ _ _ (tendsCAt_const hp) tendsCAt_id
  · intro y hy
    exact (continuousAt_snd.eventually (isOpen_interior.mem_nhds hy)).mono fun _ => hg.sliced _
  · intro y hy
    have hz : Tendsto (fun z => (z.1, z.2.2)) (l ×ˢ 𝓝 ((1:ℝ), y)) (l ×ˢ 𝓝 y) :=
      tendsto_fst.prodMk tendsto_snd.snd_nhds
    exact hz.eventually (hg.eventually_sliced y hy)
  · intro y hy
    exact tendsCAt_id.snd.andThen (by simpa using! hg.metric y hy)

lemma residual_theta {ι : Type} {l : Filter ι} {D : Device}
    {g : Met} {U : Set (V 4)} {P : ℝ} {gi : ι → Met} {Pi k : ι → ℝ}
    (h : D.Armed g P 1 U) (hg : Plus l gi (fun _ => Corr.unit) g (interior U))
    (hp : Tendsto Pi l (𝓝 P)) (hk : Tendsto k l (𝓝 1))
    {w : ι → Phase × ℝ} (hw : Tendsto w l (𝓝 (D.shot g P 1))) :
    (fun i => D.residual (gi i) (Pi i) (k i) (w i))
      =Θ[l] (fun i => w i - D.shot (gi i) (Pi i) (k i)) := by
  have hi : TendsCAt 1 l (fun _ z => z) id (D.shot g P 1) := tendsCAt_id
  have hr : TendsCAt 1 l (fun i => D.residual (gi i) (Pi i) (k i)) (D.residual g P 1)
      (D.shot g P 1) := by
    have hy := ((tendsCAt_const tendsto_const_nhds).prodMk
      (hi.fst.prodMk (tendsCAt_const hp))).andThen (hg.full _ h.path)
    have ha := hi.fst.fst.add (hi.snd.smul (tendsCAt_const (tendsto_const_nhds (x := D.dir))))
    have hb := (tendsCAt_const hk).smul hi.fst.snd
    have hc := hi.fst.snd.post (contDiffAt_rad h.path.lives.start.2)
    exact (hy.sub (ha.prodMk hb)).prodMk
      (hc.sub (tendsCAt_const (tendsto_const_nhds (x := 1))))
  constructor
  · obtain ⟨ha, ht⟩ := h.persists hg hp hk
    have hl := (hr.isLittleO ht hw).isBigO.add
      ((fderiv ℝ (D.residual g P 1) (D.shot g P 1)).isBigO_comp _ _)
    refine hl.congr' ?_ (.refl _ _)
    filter_upwards [ha] with i hi
    rw [hi.solves, sub_zero, sub_add_cancel]
  · obtain ⟨C, _, hb⟩ := h.persists_le hg hp hk
    refine isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [hb, hw.eventually (mem_interior_iff_mem_nhds.mp h.inside)] with i hi hi'
    simpa only [dist_eq_norm_sub] using hi _ hi'

omit [DeviceAPI] in
lemma liftO {α E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : Hy (α → E)} {g : Hy (α → F)} {l : Hy (Filter α)} {a : Hy α}
    (ha : InHalo YY l a) (hf : Std YY f) (hg : Std YY g)
    (h : Ev (f =O[l] g)) : ‖f a‖ ≲[Budget.level YY] ‖g a‖ := by
  let p : Hy (ℝ → Prop) := fun C => ∀ᶠ x in l, ‖f x‖ ≤ C * ‖g x‖
  have hfg := hf.map₂ hg Prod.mk
  have hp : Std YY p := ha.std.map₂ hfg
    (fun l pair C => ∀ᶠ x in l, ‖pair.1 x‖ ≤ C * ‖pair.2 x‖)
  obtain ⟨C, hC, hb⟩ := hp.ev_exists.mp (h.mono isBigO_iff.mp)
  have hc : Ev (‖f a‖ ≤ C * ‖g a‖) :=
    ha.ev (hfg.map₂ hC (fun pair C x => ‖pair.1 x‖ ≤ C * ‖pair.2 x‖)) hb
  ugrow [hc, (NearStd.refl hC).bound]

structure View (D : Hy Device) (g₀ : Hy Met) (P₀ : Hy ℝ) (U : Hy (Set (V 4)))
    (g : Hy Met) (P : Hy ℝ) : Prop where
  device : Std YY D
  armed : Ev (D.Armed g₀ P₀ 1 U)
  scenery : Scenery 3 g₀ (interior U) g
  close : NearStd YY P₀ P

namespace View
variable {D : Hy Device} {g₀ g : Hy Met} {P₀ P : Hy ℝ} {U : Hy (Set (V 4))}
  (h : View D g₀ P₀ U g P) {k : Hy ℝ}
include h

omit [DeviceAPI] in
lemma stdItem {α : Type} (f : Device → Met → ℝ → α) : Std YY (f D g₀ P₀) :=
  (h.device.map₂ h.scenery.ref Prod.mk).map₂ h.close.std (fun a => f a.1 a.2)

omit h [DeviceAPI] in
lemma reindex {α : Type} {a : α → Met} {l : Filter Met} {l' : Filter α}
    {g : Met} {W : Set (V 4)} (hl : MetLimit 3 g W l id) (ha : Tendsto a l' l) :
    MetLimit 3 g W l' a where
  op := hl.op
  sliced := hl.sliced
  eventually_sliced z hz :=
    ((ha.comp tendsto_fst).prodMk tendsto_snd).eventually (hl.eventually_sliced z hz)
  metric z hz := (hl.metric z hz).reindex ha

lemma jet (hk : NearStd YY 1 k) :
    NearStdJet YY 2 (D.shot g₀ P₀) 1 (D.shot g P) k := by
  obtain ⟨l, hg, hl⟩ := h.scenery.limit
  exact (hg.prod h.close.halo).nearJet (.const 2)
    (h.device.map (fun D (a : Met × ℝ) => D.shot a.1 a.2)) (h.stdItem shot) hk
    (filter_all _ => shot_tends ¡h.armed (reindex ¡hl tendsto_fst) tendsto_snd)

lemma shapeNear : NearStd YY (D.shape g₀ P₀) (D.shape g P) := by
  obtain ⟨l, hg, hl⟩ := h.scenery.limit
  exact (hg.prod h.close.halo).lim
    (h.device.map (fun D (a : Met × ℝ) => D.shape a.1 a.2)) (h.stdItem shape)
    (filter_all _ =>
      ((¡h.armed).persists_shape (((¡hl).plus (by decide)).reindex tendsto_fst)
        tendsto_snd).2)

lemma residual (hk : NearStd YY 1 k) {w : Hy (Phase × ℝ)}
    (hw : NearStd YY (D.shot g₀ P₀ 1) w) :
    ‖D.residual g P k w‖ ≐[Budget.level YY] dist w (D.shot g P k) := by
  obtain ⟨l, hg, hl⟩ := h.scenery.limit
  let A := Met × ℝ × ℝ × Phase × ℝ
  let f (d : Device) (a : A) := d.residual a.1 a.2.1 a.2.2.1 a.2.2.2
  let v (d : Device) (a : A) := a.2.2.2 - d.shot a.1 a.2.1 a.2.2.1
  have ht : Ev (f D =Θ[l ×ˢ 𝓝 (P₀, (1:ℝ), D.shot g₀ P₀ 1)] v D) :=
    filter_all _ => residual_theta ¡h.armed
      (((¡hl).plus (by decide)).reindex tendsto_fst)
      tendsto_snd.fst_nhds tendsto_snd.snd_nhds.fst_nhds tendsto_snd.snd_nhds.snd_nhds
  have ha := hg.prod (h.close.prod (hk.prod hw)).halo
  simp only [dist_eq_norm_sub]
  exact ⟨liftO ha (h.device.map f) (h.device.map v) (ht.mono fun h => h.1),
    liftO ha (h.device.map v) (h.device.map f) (ht.mono fun h => h.2)⟩

lemma stateNear : NearStd YY (D.state g₀ P₀) (D.state g P) :=
  (h.jet (.const _)).value.fst

lemma den : ((D.state g P).2 ⬝ᵥ D.dir) ≐[Budget.level YY] 1 := by
  have hy := h.stateNear.snd.prod (.refl (h.device.map dir))
  exact (hy.map_const (continuous_fst.dotProduct continuous_snd)).order_one
    (h.armed.mono fun h => h.sign_state.ne)

end View
end Pin.Device

/-! ## Executing a short flight -/

open CPU Feas

variable [Session] {p : Precision} {W : Work}

namespace Bichar

lemma compRad {n : ℕ} {x : Var (V n)} (hx : Comp (plan p) W x) : Comp (plan p) W (rad x) :=
  (hx.dot hx).sqrt

lemma yyLe [Point] : Budget.level YY ≤ (plan p).poly :=
  (Budget.level_mono YY_le_TicketLvl).trans (plan p).stage_le_poly

lemma compTX {s : Var ℝ} {x : Var (V 3)} (hs : Comp (plan p) W s) (hx : Comp (plan p) W x) :
    Comp (plan p) W (tx s x) := by
  apply Comp.pi_fixed
  intro i
  cases i using Fin.cases with
  | zero => exact hs
  | succ i => simpa [tx] using! hx.app i

lemma compUnit {n : ℕ} (i : Fin n) : Comp (plan p) W (Pi.single (M := fun _ => ℝ) i 1) := by
  apply Comp.pi_fixed
  intro j
  by_cases e : j = i
  · simp only [e, Pi.single_eq_same]
    exact Comp.one
  · simp only [Pi.single_eq_of_ne e]
    exact Comp.zero

lemma compInverse {G : Var (Mat 4 4)} (hG : Comp (plan p) W G)
    (hs : ∀ [Point], Active W → SafeSlice G) :
    Comp (plan p) W G⁻¹ := by
  refine hG.mat_inv fun a => ?_
  obtain ⟨g, h, hg⟩ := (hs a).shadow
  have hn := hg.map_const (continuous_id.matrix_det.norm)
  exact (hn.order_one (h.mono fun h => norm_ne_zero_iff.mpr h.det_ne)).2.mono yyLe

lemma denInverse [Point] {G : Hy (Mat 4 4)} (h : SafeSlice G) :
    1 ≲[(plan p).poly] bil G⁻¹ (Pi.single 0 1) (Pi.single 0 1) := by
  obtain ⟨g, h, hg⟩ := h.shadow
  have hn := hg.map (.const (fun g => (g⁻¹) 0 0)) (h.mono fun h => by
    have hi := continuousAt_matrix_inv g (by
      simp only [show (Ring.inverse : ℝ → ℝ) = Inv.inv by ext; rw [Ring.inverse_eq_inv]]
      exact continuousAt_inv₀ h.det_ne)
    have hv : Continuous (fun m : Mat 4 4 => m 0 0) := by fun_prop
    exact hv.continuousAt.comp hi)
  simpa [bil] using (hn.order_one (h.mono fun h => h.inv_neg.ne)).2.mono yyLe

lemma compHam {G : Var (Mat 4 4)} {q : Var (V 3)}
    (hG : Comp (plan p) W G) (hq : Comp (plan p) W q)
    (hs : ∀ [Point], Active W → SafeSlice G) :
    Comp (plan p) W (ham G q) := by
  have hF := compInverse hG hs
  have hu := compUnit (p := p) (W := W) (0 : Fin 4)
  have hv := compTX .zero hq
  have ht := hu.dot (hF.mulVec hu)
  have hm := hv.dot (hF.mulVec hu)
  exact (hm.add (((hm.pow 2).sub (ht.mul (hv.dot (hF.mulVec hv)))).sqrt)).div ht
    (fun a => denInverse (hs a))

lemma denPhase [Point] (fn : Mat 4 4 → V 3 → ℝ) {G : Hy (Mat 4 4)} {q : Hy (V 3)} (h : SafeSlice G)
    (cd : ∀ G q, Sliced G → q ≠ 0 →
      ContinuousAt (fun z => fn z.1 z.2) (G, q) ∧ fn G q ≠ 0)
    (ho : rad q ≐[Budget.level YY] 1) : 1 ≲[(plan p).poly] fn G q := by
  obtain ⟨g, hg, hG⟩ := h.shadow
  obtain ⟨u, hu, hq⟩ := rad_order_iff.mp ho
  have hn : NearStd YY (fn g u) (fn G q) := (hG.prod hq).map (.const (fun y => fn y.1 y.2))
    ((hg.and hu).mono fun h => (cd _ _ h.1 h.2).1)
  exact (hn.order_one ((hg.and hu).mono fun h => (cd _ _ h.1 h.2).2)).2.mono (yyLe (p := p))

omit [Session] in
lemma vel_formula (G : Mat 4 4) (q : V 3) :
    vel G q = sp ((aff G q)⁻¹ • (G⁻¹ *ᵥ wav G q)) := by
  simp only [vel, aff, wav_eq, minCov, minVel, single_dotProduct, one_mul]

lemma compSlice {G : Var (Mat 4 4)} {q : Var (V 3)}
    (hG : Comp (plan p) W G) (hq : Comp (plan p) W q)
    (hs : ∀ [Point], Active W → SafeSlice G)
    (ho : ∀ [Point], Active W → rad q ≐[Budget.level YY] 1) :
    CompSlice p W G q := by
  have hh := compHam hG hq hs
  have hw : Comp (plan p) W (wav G q) := compTX hh.neg hq
  have hv := (compInverse hG hs).mulVec hw
  have ha : Comp (plan p) W (aff G q) := hv.app 0
  have hi := ha.inv (fun a => denPhase aff (hs a)
    (fun _ _ h n => ⟨(cd_aff (n := 0) h n).continuousAt, (aff_neg h n).ne⟩) (ho a))
  refine ⟨hh, hw, ?_, ha⟩
  simp only [vel_formula]
  exact Comp.pi_fixed fun i => (hi.smul hv).app i.succ

variable {g : Var Met} {s t : Var ℝ} {e : Var Phase}

lemma flight_region {U : Var (Set (V 4))} (ho : MetricOracle p W g U)
    (hs : Comp (plan p) W s) (he : Comp (plan p) W e) (ht : Comp (plan p) W t)
    (hf : ∀ [Point], Active W → RayTight g s e t ∧
      ∀ z : Hy (V 4), RayTube g s e t z → Ev (z ∈ U) ∧ ‖z‖ ≲[Budget.level YY] 1) :
    ExecFlight p W g s e t where
  tight a := (hf a).1
  duration := ht.sub hs
  input := he
  metric _ r z hz hm := ho r z
    (by simpa only [sub_add_cancel] using hz.add (compTX (hs.mono r) .zero))
    (fun a => (hf (a.up r)).2 _ (hm a))

lemma finish (h : ExecFlight p W g s e t) (hr : Comp (plan p) W (ray g s e t)) :
    ComputedFlight p W g s e t := by
  have hs : ∀ [Point], Active W → 1 ≲[(plan p).poly] rad (ray g s e t).2 :=
    fun a => (h.tight a).final_order.2.mono yyLe
  have hd := compRad hr.snd
  exact ⟨hr, hr.fst.pair ((hd.inv hs).smul hr.snd), (compRad h.input.snd).div hd hs⟩

omit [Session] in
lemma tx_sub_tx (a b : ℝ) (x y : V 3) : tx a x - tx b y = tx (a-b) (x-y) :=
  ((txCLE 3).map_sub (a, x) (b, y)).symm

omit [Session] in
lemma halo {g : Hy Met} {s t a : Hy ℝ} {e x : Hy Phase}
    (h : RayTight g s e t) (ha : Ev (a ∈ uIcc s t))
    (hx : ‖x - ray g s e a‖ ≺[Budget.level YY] 1) :
    RayTube g s e t (tx a x.1) ∧ rad x.2 ≐[Budget.level YY] 1 := by
  have hh : NearStd YY 0 (x - ray g s e a) :=
    (NearStd.iff_dist (.const 0)).mpr (by simpa using hx)
  constructor
  · refine ⟨a, ha, ?_⟩
    have hb := (hh.fst.map_const (continuous_const (y := (0:ℝ)) |>.tx continuous_id)).close
    simpa [dist_eq_norm_sub, tx_sub_tx] using hb
  · obtain ⟨u, hu, hn⟩ := rad_order_iff.mp (h.order _ ha)
    refine rad_order_iff.mpr ⟨_, hu, hn.of_close ?_⟩
    simpa [dist_eq_norm_sub] using hh.snd.close

omit [Session] in
lemma tubeShift {g : Hy Met} {s t : Hy ℝ} {e : Hy Phase} {z y : Hy (V 4)}
    (h : RayTube g s e t z) (hy : ‖y‖ ≺[Budget.level TicketLvl] 1) :
    RayTube g s e t (z+y) := by
  refine h.of_close ?_
  simp only [dist_eq_norm_sub, add_sub_cancel_left]
  exact fun hb => hy (hb.mono (Budget.level_mono YY_le_TicketLvl))

lemma tubeDeriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [Coords F] [CoordSpace F]
    {z v : Var (V 4)}
    (hz : Comp (plan p) W (z - tx s 0)) (ht : ∀ [Point], Active W → RayTube g s e t z)
    (hv : Comp (plan p) W v) (f : Var (V 4 → F))
    (hj : ∀ [Point], Active W → ∀ y : Hy (V 4), RayTube g s e t y →
      JetAt (Budget.level YY) 2 1 f y)
    (hc : ∀ y : Var (V 4), Comp (plan p) W (y - tx s 0) →
      (∀ [Point], Active W → RayTube g s e t y) → Comp (plan p) W (f y)) :
    Comp (plan p) W (fderiv ℝ f z v) := by
  apply Comp.fderiv f hv
  · exact fun a y hy => (hj a _ (tubeShift (ht a) hy)).mono_budget yyLe
  · exact fun y hy hn => hc _
      (by simpa only [add_sub_right_comm] using hz.add hy)
      (fun a => tubeShift (ht a) (hn a))

lemma compField (h : ExecFlight p W g s e t)
    {u : Var ℝ} {x q : Var (V 3)}
    (hu : Comp (plan p) W (u - s))
    (hx : Comp (plan p) W x)
    (hq : Comp (plan p) W q)
    (ht : ∀ [Point], Active W → RayTube g s e t (tx u x))
    (ho : ∀ [Point], Active W → rad q ≐[Budget.level YY] 1) :
    Comp (plan p) W (field g (u, x, q)) := by
  have hz : Comp (plan p) W (tx u x - tx s 0) := by
    simpa only [tx_sub_tx, sub_zero] using compTX hu hx
  refine Comp.pair (compSlice (h.metric .rfl _ hz ht) hq
    (fun a => ((h.tight a).safe _ (ht a)).slice) ho).vel ?_
  refine Comp.pi_fixed fun i =>
    (tubeDeriv hz ht (compUnit i.succ) (fun y => ham (g y) q) ?_ ?_).neg
  · intro inst a y hy
    have hj := ((h.tight a).safe _ hy).hamJet (ho a)
    apply JetAt.comp_centered (x := y) (f := fun z => (z, q))
      (g := fun w => ham (g w.1) w.2) hj _ (.const _)
    simpa only [Prod.mk_sub_mk, sub_self, ContinuousLinearMap.inl_apply] using
      linearJet (x := y) (b := Budget.level YY) (k := 2)
        (L := ContinuousLinearMap.inl ℝ (V 4) (V 3)) (by ugrow [])
  · exact fun y hy hn => compHam (h.metric .rfl _ hy hn) hq
      (fun a => ((h.tight a).safe _ (hn a)).slice)

lemma exec [ShortRayAPI] (h : ExecFlight p W g s e t) :
    ComputedFlight p W g s e t := by
  apply finish h
  apply Comp.ode_jet _ YY_le_TicketLvl (ray g s e) (field g)
    (s := s) _ h.duration (fun a => (h.tight a).short)
  · exact Here.of fun a => (h.tight a).lives.mono fun hh u hu =>
      (hh.sub hu).deriv.hasDerivWithinAt
  · intro _ a u x hu hx
    obtain ⟨ht, ho⟩ := halo (h.tight a) hu hx
    exact ((h.tight a).safe _ ht).field_jet ho
  · intro U r u x hu hx hi hn
    exact compField (h.mono r) hu hx.fst hx.snd
      (fun a => (halo (h.tight (a.up r)) (hi.ev a) (hn a)).1)
      (fun a => (halo (h.tight (a.up r)) (hi.ev a) (hn a)).2)
  · simpa only [ray_self] using h.input

omit [Session] in
public theorem makeExecRayAPI [ShortRayAPI] : ExecRayAPI where
  comp_rad := compRad
  comp_inv := compInverse
  comp_slice := compSlice
  of_region := flight_region
  comp_gradient h _ _ hz ht hv := tubeDeriv hz ht hv _
    (fun a _ hy => ((h.tight a).safe _ hy).jet) (h.metric .rfl)
  comp_field := compField
  compute := exec

end Bichar

/-! ## Device execution -/

namespace Pin.Device
variable [DeviceAPI]
  {D : Hy Device} {g₀ : Hy Met} {P₀ : Hy ℝ} {U : Hy (Set (V 4))}
  {g : Var Met} {P : Var ℝ} (h : Ready p W D g₀ P₀ U g P)
include h

omit [DeviceAPI] in
lemma Ready.view [Point] (a : Active W) : View D g₀ P₀ U g P :=
  ⟨h.device, h.armed, h.scenery a, h.close a⟩

lemma Ready.finish (hs : Comp (plan p) W (D.shot g P 1))
    (ha : Comp (plan p) W (D.axis g P)) : Results p W D g₀ P₀ g P := by
  have ht : Comp (plan p) W (D.state g P) := hs.fst
  have hh : Comp (plan p) W (D.shape g P) :=
    (ht.snd.dot ha.fst).div (ht.snd.dot h.direction) fun a => (h.view a).den.2.mono yyLe
  refine ⟨ht, hs.snd, ha, hh, fun hne => ?_⟩
  have hb : Comp (plan p) W (2: Var ℝ) := by
    rw [show (2:ℝ) = 1+1 by norm_num]
    exact Comp.one.add Comp.one
  exact hs.snd.div (hb.mul hh) fun a => by
    have ho := (h.view a).shapeNear.order_one hne
    exact Budget.Bound.mono (by ugrow [ho]) yyLe

omit [DeviceAPI] in
lemma Ready.compResidual [ShortRayAPI] [ExecRayAPI]
    {k : Var ℝ} {w : Var (Phase × ℝ)} (hk : Comp (plan p) W k)
    (hw : Comp (plan p) W w)
    (hn : ∀ [Point], Active W → NearStd YY (D.shot g₀ P₀ 1) w) :
    Comp (plan p) W (D.residual g P k w) := by
  have hf := ExecFlight.of_close (n := 3) (g₀ := g₀) (s₀ := 0) (e₀ := (D.shot g₀ P₀ 1).1)
    (t₀ := P₀) h.metric .zero hw.fst h.period fun a =>
    (h.scenery a).flight (h.armed.mono fun h => h.path) (.const _) (hn a).fst (h.close a)
  have hx := hw.fst.fst.add (hw.snd.smul h.direction)
  have hy := hk.smul hw.fst.snd
  exact (hf.comp_ray.sub (hx.pair hy)).pair ((compRad hw.fst.snd).sub .one)

variable [ShortRayAPI] [ExecRayAPI]

lemma Ready.compShot {k : Var ℝ} (hk : Comp (plan p) W k)
    (hn : ∀ [Point], Active W → NearStd YY 1 k) :
    Comp (plan p) W (D.shot g P k) := by
  have hc : Std YY (D.shot g₀ P₀ 1) :=
    (h.device.map₂ h.ref Prod.mk).map₂ h.period₀ (fun a b => a.1.shot a.2 b 1)
  have near (w : Hy (Phase × ℝ)) : NearStd YY (D.shot g₀ P₀ 1) w ↔
      ‖w - D.shot g₀ P₀ 1‖ ≺[Budget.level YY] 1 := by
    simp only [NearStd.iff_dist hc, dist_eq_norm_sub]
  refine Comp.of_local_residual _ (by change YY < TicketLvl; decide)
    (D.residual g P k) hc ?_ ?_ ?_
  · exact fun a => (near _).mp ((h.view a).jet (hn a)).value
  · intro _ r w hw ha
    exact (h.mono r).compResidual (hk.mono r) hw (fun a => (near _).mpr (ha a))
  · intro _ a w hw
    have hi := (h.view a).residual (hn a) ((near _).mpr hw)
    simp only [dist_eq_norm_sub] at hi
    exact ⟨fun ht hb => ht (hb.trans (hi.1.mono yyLe)),
      fun ht hb => ht (hb.trans (hi.2.mono yyLe))⟩

lemma Ready.exec : Results p W D g₀ P₀ g P := by
  have hn (y : Hy ℝ) (hy : y ≺[Budget.level TicketLvl] 1) :
      NearStd YY 1 (1 + y) := by
    refine (NearStd.iff_dist (.const _)).mpr ?_
    have ha : y ≺[Budget.level YY] 1 :=
      fun b => hy (b.mono (Budget.level_mono YY_le_TicketLvl))
    simp only [dist_eq_norm_sub, add_sub_cancel_left]
    ugrow [ha]
  exact h.finish (h.compShot .one (fun _ => .const _))
    (Comp.deriv (D.shot g P)
      (fun a y hy => ((h.view a).jet (hn y hy)).jet.mono_budget yyLe)
      (fun _ hy ha => h.compShot (Comp.one.add hy) (fun a => hn _ (ha a)))).fst

end Pin.Device

omit [Session] in
public theorem Pin.makeExecDeviceAPI [Pin.DeviceAPI] [ShortRayAPI] [ExecRayAPI] :
    Pin.ExecDeviceAPI where
  compute h := h.exec

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Bichar.makeShortRayAPI SmoothBranching.Bichar.makeExecRayAPI
  SmoothBranching.Pin.makeExecDeviceAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
