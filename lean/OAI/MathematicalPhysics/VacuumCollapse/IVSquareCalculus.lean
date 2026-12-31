module

public import OAI.MathematicalPhysics.VacuumCollapse.IVSquareAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVSquareSafety
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.IVSquareThermalProof
public import OAI.MathematicalPhysics.VacuumCollapse.IVTaylorAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Rings
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Reactor.Voltage
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Rules for the force on slabs and tubes

On a closed slab use `Class 2` fields (`Iso` alone concerns only the
restriction). The forces always have canonical boundary values.
Here we assemble rules for support and Hessian manipulation, wave
conversion, and estimates from `Taylor`.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace SmoothBranching.Ha
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching Stabilization.Branching.Ha

open Set SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.Ha.Reactor Stabilization.Branching.Ha.Reactor SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.EAlg Stabilization.Branching.EAlg Stabilization
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)

open scoped Topology

namespace Shop
open Stabilization.Branching.Ha.Shop

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {c : Shop} {T : Set ℝ} {u v : Ground E} {j : ℕ}

structure Live (c : Shop) (T : Set ℝ) (j : ℕ) (u : Ground E) : Prop where
  cd : u.Class j T
  per : u.Per T
  safe : ∀ t ∈ T, c.Safe t (u t)

namespace Live

theorem sub (hu : c.Live T j u) (hv : c.Live T j v) :
    c.Live T j (u-v) :=
  ⟨hu.cd.sub hv.cd, fun t ht x n => congrArg₂ (· - ·) (hu.per t ht x n) (hv.per t ht x n),
   fun _ ht => (hu.safe _ ht).sub (hv.safe _ ht)⟩

theorem smul (a : ℝ) (hu : c.Live T j u) :
    c.Live T j (a • u) :=
  ⟨hu.cd.smul a, fun t ht x n => congrArg (a • ·) (hu.per t ht x n),
   fun _ ht => (hu.safe _ ht).smul a⟩

theorem j2_zero (hu : c.Live T 2 u) (h : c.Torus) (hc : c.Good) (hT : Span T)
    {t} (ht : t ∈ T) {x} (hx : x ∈ c.inner t) :
    u.j2 t x = 0 := by
  have open' := (hc.inner t).choose_spec.torOpen.isOpen
  have g : (0 : Ground E).j2 = 0 := by simpa using j2_smul 0 (0 : Ground E)
  change _ = (0 : Ground _) t x
  rw [← g, ← uncurry_tx u.j2, ← uncurry_tx (0 : Ground E).j2, uncurry_j2, uncurry_j2]
  exact same_j2 (uniqueDiffOn_tx hT.uniqueDiffOn open'.uniqueDiffOn)
    (fun _ hz => hu.cd.at hz.1) (fun _ _ => contDiffAt_const)
    (fun z hz => hu.safe _ hz.1 _ ((h.inner t).trans (h.inner (z 0)).symm ▸ hz.2))
    (by simpa using And.intro ht hx)

variable [FiniteDimensional ℝ E] [RegAPI] {s : ℝ} {k : ℕ}

private theorem send_force (lo : 0 < k) (hi : s ≤ k) :
    ∃ C : ℝ, ∀ {u : Ground E}, c.Live T j u → ∀ ⦃b⦄, Iso k T u b → c.force s T u (C*b) := by
  obtain _|k := k
  · omega
  obtain ⟨C, _, hc⟩ := Iso_tri (E := E) k
  push_cast at hi
  exact ⟨C, fun hu _ hi' =>
    ⟨hu.safe, continuousOn_pi.mpr (fun x _ ht => (hu.cd.time ht x).continuousAt.continuousWithinAt),
     WS_of_le (Tri_ws_zero (hc hi' hu.per)) (sub_le_iff_le_add.mpr hi) le_rfl⟩⟩

theorem force_mem (hu : c.Live T j u) (hi : (Iso k T).mem u) (lo : 0 < k) (hi' : s ≤ k) :
    (c.force s T).mem u :=
  let ⟨_, hf⟩ := send_force (E := E) (c := c) (T := T) (j := j) lo hi'
  ⟨_, hf hu hi.choose_spec⟩

theorem force_bound {A : Hy ℝ} {u : Hy (Ground E)}
    (hu : Ev (c.Live T j u)) (hi : u ≲g[Iso k T] A) (lo : 0 < k) (hi' : s ≤ k) :
    u ≲g[c.force s T] A :=
  let ⟨C, hf⟩ := send_force (E := E) (c := c) (T := T) (j := j) lo hi'
  hi.map_constant C (hu.mono fun hu => hf hu)

theorem force_box {A : Hy ℝ} {u : HC (Ground E)} {B : Hy Box}
    (hu : Ev (B.At (c.Live T j u))) (hi : u ≲g[(Iso k T).box B] A) (lo : 0 < k) (hi' : s ≤ k) :
    u ≲g[(c.force s T).box B] A :=
  let ⟨C, hf⟩ := send_force (E := E) (c := c) (T := T) (j := j) lo hi'
  hi.map_constant C (hu.mono fun hu _ h _ he =>
    hf (he.coeff_mem (c.Live T j) sub (fun hx a => hx.smul a) hu) (h _ he))

end Live

theorem Tube.live [CompleteSpace E] {P k} (hu : c.Tube P k u) (lo : j < k) :
    c.Live univ j u :=
  ⟨hu.cd lo, hu.per, fun _ _ => hu.safe _⟩

end Shop

theorem Machine.Sol.live {I : Type} [Fintype I] {l : Machine I} {c s T f u}
    (h : l.Sol c s T f u) : c.Live T 2 u :=
  ⟨h.smooth, WS_per (Wave_iff.mp h.wave.choose_spec).2.1,
    fun _ ht => (h.fits _ ht).1.2⟩

namespace Reactor.Firm

variable {γ k : ℕ} {P : ℝ} {h : Cell} {s : ℝ} {T : Set ℝ} {u v f : U}
  (hF : Firm γ P h k)
include hF

theorem time : Wiring.Time h.scene.setup.span (Icc 0 P) :=
  ⟨.Icc (zero_lt_one.trans_le hF.hub.one), hF.hub.period.scene.listens⟩

theorem based_on (ht : Wiring.Time h.scene.setup.span T) :
    Taylor.Based univ T h.scene h.u :=
  .clip hF.shape1 ht (hF.based.cd.mono (subset_univ _))

section

variable [LabelAPI] [RunAPI] [ClipAPI]

theorem deval_of_sol (hu : (machine γ h).Sol h.shop s univ f u) :
    (clip γ).deval h.scene h.u u = f := by
  rw [hF.deval_eq_op hu.smooth]
  exact funext fun t => funext fun _ => hu.eqn _ (mem_univ t) (by rw [hF.torus.out]; trivial)

variable [RegAPI] [Micro.ParaPhysAPI]

theorem sol (ht : Span T) (hw : (machine γ h).Window T) (hu : h.shop.Live T 2 u)
    {j : ℕ} (hi : (Iso j T).mem u) (lo : 20 ≤ s) (hi' : s+1 ≤ j)
    (he : EqOn ((clip γ).deval h.scene h.u u) f T) :
    (machine γ h).Sol h.shop s T f u :=
  have lj : 2 ≤ j := by exact_mod_cast (show (2:ℝ) ≤ j by linarith only [lo, hi'])
  have hW := Iso_wave_mem hi ht hu.per (hu.cd.of_le (by decide)) lj hi'
  ⟨hW, hF.torus.fits ht ⟨_, Wave_of_le hW.choose_spec lo⟩ hu.safe, hu.cd,
   fun _ hm _ _ => congrFun ((hF.deval_eq_on hw hu.cd hm).symm.trans (he hm)) _⟩

theorem sol_tube {j : ℕ} {Q : ℝ} (hu : h.shop.Tube Q j u)
    (lo : 20 ≤ s) (hi : s+1 ≤ j)
    (he : (clip γ).deval h.scene h.u u = f) :
    (machine γ h).Sol h.shop s univ f u :=
  hF.sol .univ hF.stationary.basic.window_univ
    (hu.live (by exact_mod_cast (show (2:ℝ) < j by linarith only [lo, hi]))) hu.iso lo hi
    (fun _ _ => congrFun he _)

end

theorem hot : Machine.Hot (k-14) := by
  have hl := hF.level
  unfold HubLevel at hl
  unfold Machine.Hot
  omega

section

variable [LabelAPI] [Machine.ThermalAPI]

theorem iso_sol (ht : Span T) (hw : (machine γ h).Window T)
    (hu : (machine γ h).Sol h.shop s T f u)
    {j : ℕ} (hj : j+34 ≤ k) (hs : j+20 ≤ s)
    (hp : f.Per T) (hf : (Iso (j+20) T).mem f) :
    (Iso j T).mem u :=
  (hF.hub.shiny hF.level).iso hF.hot (hF.hub.fit hF.level) ht hw (by omega)
    (hu.of_le hs) hp hf

theorem tube [RunAPI] (hu : (machine γ h).Sol h.shop s univ f u)
    (he : Function.Periodic u P)
    {j : ℕ} (hj : j+34 ≤ k) (hs : j+20 ≤ s)
    (hf : h.shop.Tube P (j+20) f) :
    h.shop.Tube P j u :=
  ⟨hu.live.per, fun _ => hu.live.safe _ trivial, he,
    hF.iso_sol .univ hF.stationary.basic.window_univ hu hj hs hf.per hf.iso⟩

end

theorem stage (ht : Wiring.Time h.scene.setup.span T) {j} (hi : j+1 ≤ k) :
    Taylor.Stage j T h.scene :=
  Taylor.Stage.fixed (.of_forall ht) (hF.hub.shape.of_le (by exact_mod_cast hi))
    hF.hub.period.scene

theorem input {j} (hi : j+2 ≤ k) :
    Taylor.Input j T h.u 1 :=
  ⟨.of_forall (hF.based.cd.mono (subset_univ _)), Iso_valid.bound_const
    ⟨_, Iso_of_le (Iso_mono hF.hub.iso.choose_spec (subset_univ _)) hi⟩⟩

variable [Taylor.API] (ht : Wiring.Time h.scene.setup.span T)
include ht

theorem deval_live (hu : h.shop.Live T 2 u) :
    h.shop.Live T 0 ((clip γ).deval h.scene h.u u) :=
  have b := hF.based_on ht
  have w := Taylor.API.wave γ
  ⟨w.class1 b (by simpa using b.shape) b.cd hu.cd,
   w.per1 b (fun _ _ => hF.hub.per _ trivial) hu.cd hu.per,
   fun _ hm _ hx => w.off1 (hF.off hx) _
     (hu.j2_zero hF.torus hF.hub.equipped.good ht.len hm hx)⟩

theorem force_live (hu : h.shop.Live T 2 u) (hv : h.shop.Live T 2 v) :
    h.shop.Live T 0 (h.force2 γ u v) :=
  have b := hF.based_on ht
  have w := Taylor.API.wave γ
  Shop.Live.smul _
    ⟨w.class2 b (by simpa using b.shape) b.cd hu.cd hv.cd,
     w.per2 b (fun _ _ => hF.hub.per _ trivial) hu.cd hv.cd hu.per hv.per,
     fun _ hm _ hx => w.off2 (hF.off hx) _
       (.inl (hu.j2_zero hF.torus hF.hub.equipped.good ht.len hm hx))⟩

theorem force_congr {u' v'} (hu : Taylor.Same T u u') (hv : Taylor.Same T v v') :
    EqOn (h.force2 γ u v) (h.force2 γ u' v') T :=
  fun _ hm => congrArg ((-1/2 : ℝ) • ·)
    ((Taylor.API.wave γ).congr2 hF.shape1 ht (.refl (hF.based_on ht).cd) hu hv hm)

theorem force_symm (hu : u.Class 2 T) (hv : v.Class 2 T) :
    EqOn (h.force2 γ u v) (h.force2 γ v u) T :=
  fun _ hm => congrArg ((-1/2 : ℝ) • ·)
    (((Taylor.API.wave γ).atBase (hF.based_on ht)).d2_swap hu hv hm)

theorem force_sub (hu : u.Class 2 T) (hv : v.Class 2 T) {w : U} (hw : w.Class 2 T) :
    EqOn (h.force2 γ u (v-w)) (h.force2 γ u v - h.force2 γ u w) T :=
  fun _ hm =>
    (congrArg ((-1/2 : ℝ) • ·)
      (((Taylor.API.wave γ).atBase (hF.based_on ht)).d2_sub_right hu hv hw hm)).trans
      (smul_sub ..)

theorem force_smul (hu : u.Class 2 T) (hv : v.Class 2 T) (a : ℝ) :
    EqOn (h.force2 γ u (a • v)) (a • h.force2 γ u v) T :=
  fun _ hm =>
    (congrArg ((-1/2 : ℝ) • ·)
      (((Taylor.API.wave γ).atBase (hF.based_on ht)).d2_smul_right hu hv a hm)).trans
      (congrFun (smul_comm (-1/2:ℝ) a ((clip γ).d2eval h.scene h.u u v)) _)

theorem force_bound {j} (hi : j+2 ≤ k) {u v : Hy U} {a b : Hy ℝ}
    (hu : Taylor.Input j T u a) (hv : Taylor.Input j T v b) :
    h.force2 γ u v ≲g[Iso j T] a * b := by
  have hm := ((Taylor.API.wave_est γ).point (hF.stage ht (by omega))).second (hF.input hi) hu hv
  simpa only [one_mul] using! Iso_evValid.smul (Budget.bound_base.mpr (.const (-1/2:ℝ))) hm

theorem force_iso {j} (hi : j+2 ≤ k)
    (hu : u.Class 2 T) (iu : (Iso (j+2) T).mem u)
    (hv : v.Class 2 T) (iv : (Iso (j+2) T).mem v) :
    (Iso j T).mem (h.force2 γ u v) :=
  (hF.force_bound ht hi ⟨.of_forall hu, Iso_valid.bound_const iu⟩
    ⟨.of_forall hv, Iso_valid.bound_const iv⟩).mem.exists.choose_spec

omit ht in
theorem force_tube {j} (lo : 0 < j) (hi : j+2 ≤ k)
    (hu : h.shop.Tube P (j+2) u) (hv : h.shop.Tube P (j+2) v) :
    h.shop.Tube P j (h.force2 γ u v) :=
  have f := hF.force_live .univ (hu.live (by omega)) (hv.live (by omega))
  ⟨f.per, fun _ => f.safe _ trivial,
   ((Taylor.API.wave γ).periodic2 hF.hub.period.scene hF.hub.period.u hu.periodic hv.periodic).smul _,
   hF.force_iso .univ hi (hu.cd (by omega)) hu.iso (hv.cd (by omega)) hv.iso⟩

end Reactor.Firm

theorem Reactor.HubBox.force [Taylor.API]
    {γ k : ℕ} {P : ℝ} {h : Cell} {B : Hy Box} {x : HC Cell}
    (hx : HubBox γ P h k B x)
    {T} (ht : Wiring.Time h.scene.setup.span T)
    (hb : Ev (B.At (Firm γ P x k)))
    {j} (hi : j+2 ≤ k) {u v : HC U}
    (hu : Taylor.BoxInput j T B u 1) (hv : Taylor.BoxInput j T B v 1) :
    x.force2 γ u v ≲g[(Iso j T).box B] 1 := by
  have hm : Taylor.BoxInput j T B x.u 1 :=
    ⟨hb.mono (fun h _ ha => (h ha).based.cd.mono (subset_univ _)),
     hx.iso.map (.of_forall fun _ h _ he =>
       Iso_of_le (Iso_mono (h _ he) (subset_univ _)) hi)⟩
  have hs := ((Taylor.API.wave_est γ).box (hx.mix.of_le (by omega)) (.of_forall ht)).second hm hu hv
  simpa only [one_mul] using! (Iso_evValid.box B).smul (Budget.bound_base.mpr (.const (-1/2:ℝ))) hs

end SmoothBranching.Ha

/-! ## Finite-dimensional algebra tools for the square -/

namespace Stabilization.Square
open SmoothBranching
open Stabilization.Branching
open SmoothBranching.Ultra Stabilization.Branching.Ultra
open SmoothBranching.Ha Stabilization.Branching.Ha Stabilization.Branching.Ha.Reactor SmoothBranching.Ha.Reactor

theorem smooth_edit
    {γ k : ℕ} {P : ℝ} {h : Cell} (lo : HubLevel (k-1)) (hs : Strong γ P h k)
    {E : Type} [AddCommGroup E] [Module ℝ E] {q : Gauge E} (hq : q.Valid)
    (f : Cell → E)
    (hf : ∀ {B : Hy Box} {v : HC Cell},
      HubBox γ P h (k-1) B v → Ev (B.dim ≤ 10) → f v ≲g[q.box B] 1) :
    (dialGauge P k).SmoothNear q 9 (fun u => f (h.edit u)) h.dial := by
  apply Gauge.SmoothNear.of_ultra dial_valid hq hs.hub.dial_mem
  intro B hd y hy
  refine hf (hs.edit_box lo hd (fun a ha => hy.vertex ha) ?_) (hd.mono fun h => h.trans (by decide))
  exact ((dial_valid.evValid.box B).add hy.bound ((dial_valid.bound_const hs.hub.dial_mem).const_box
    dial_valid.evValid B)).box_congr (.of_forall fun _ => sub_add_cancel ..)

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem bilinear (f : E → E → F)
    (symm : ∀ x y, f x y = f y x)
    (sub : ∀ x y z, f x (y-z) = f x y - f x z)
    (smul : ∀ x y (a : ℝ), f x (a • y) = a • f x y) :
    ∃ g : E →L[ℝ] E →L[ℝ] F, ∀ x y, g x y = f x y := by
  have add (x y z) : f x (y+z) = f x y + f x z := by
    rw [← sub_eq_iff_eq_add, ← sub, add_sub_cancel_right]
  let l := LinearMap.mk₂ ℝ f
    (fun x y z => by rw [symm, add, symm z x, symm z y])
    (fun a x y => by rw [symm, smul, symm y x])
    add (fun _ _ _ => smul ..)
  exact ⟨(LinearMap.toContinuousLinearMap.toLinearMap.comp l).toContinuousLinearMap, fun _ _ => rfl⟩

end Stabilization.Square

end
end

end OAI.MathematicalPhysics.VacuumCollapse
