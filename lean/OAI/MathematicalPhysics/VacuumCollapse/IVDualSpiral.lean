module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabWorkshopShop
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringAct
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Return.API
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ground
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Twisted solutions, on any representative

## Canonical representative of a classical profile

Similar to SB PB Barrier, but locally in time: no bound on growth
of the field.
-/

set_option autoImplicit false
noncomputable section
open SmoothBranching

@[expose] public section
namespace SmoothBranching.Ha
open Stabilization.Branching Stabilization.Branching.Ha

open Set Filter SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Micro Stabilization.Branching.Micro
open scoped Topology SmoothBranching.FastInstances

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def Shop.rewrite (c : Shop) : Ground E →ₗ[ℝ] Ground E :=
  LinearMap.pi fun t => c.cut ∘ₗ LinearMap.proj t

variable [RegAPI] {c : Shop} {k : ℕ} {u : Ground E}

namespace Profile
open Stabilization.Branching.Ha.Profile

omit [RegAPI] [FiniteDimensional ℝ E] in
lemma slab_iso (h : Profile k u) {a b : ℝ} (hab : a < b) : (Iso k (Icc a b)).mem u :=
  h.class.mem_iso_compact (fun t _ => h.per t) (.Icc hab) isCompact_Icc

lemma slab_tri (h : Profile (k+1 : ℕ) u) {a b : ℝ} (hab : a < b) :
    (Tri k k (Icc a b)).mem u :=
  let ⟨_, _, hC⟩ := Iso_tri (E := E) k
  let ⟨_, hB⟩ := h.slab_iso hab
  ⟨_, hC hB (fun t _ => h.per t)⟩

lemma slab_force (h : Profile (k+1 : ℕ) u) (hs : ∀ t, c.Safe t (u t))
    {s : ℝ} (hi : s ≤ k+1) {a b : ℝ} (hab : a < b) :
    (c.force s (Icc a b)).mem u := by
  obtain ⟨_, ht⟩ := h.slab_tri hab
  refine ⟨_, fun t _ => hs t, ?_, Tri_ws ht (by simpa using sub_le_iff_le_add.mpr hi) (Nat.zero_le _)⟩
  refine (continuous_pi fun x => ?_).continuousOn
  exact continuous_iff_continuousAt.mpr fun t => (h.class.time (mem_univ t) x).continuousAt

lemma slab_wave (h : Profile (k+1 : ℕ) u) (hk : 0 < k) {a b} (hab : a < b) :
    (Wave k (Icc a b)).mem u := by
  cases k with
  | zero => contradiction
  | succ k =>
    obtain ⟨_, ht⟩ := h.slab_tri hab
    have hc : u.Class 1 (Icc a b) := h.class.of_le (by omega)
    exact ⟨_, Wave_iff.mpr ⟨hc, Tri_ws_zero ht, Tri_ws_zero (Tri_dt ht hc (.Icc hab))⟩⟩

lemma pair_mem (h : Profile (k+1 : ℕ) u) (hk : 0 < k) (t : ℝ) :
    (Phase.gauge k).mem (u.pair t) :=
  Wave_pair_mem (h.slab_wave hk (lt_add_one t)) (left_mem_Icc.mpr (lt_add_one t).le)

lemma sob5 (h : Profile k u) (hk : 6 ≤ k) (t) : (torGauge (sob 5)).mem (u t) := by
  obtain ⟨C, hC⟩ := (h.of_le (show ↑(5+1 : ℕ) ≤ (k : ENat) by exact_mod_cast hk)).pair_mem
    (by decide) t
  norm_num at hC
  exact ⟨C, hC.1⟩

theorem via_slab_iso (hi : ∀ a b : ℝ, a < b → (Iso (k+1) (Icc a b)).mem u)
    (hp : ∀ t, TPer (u t)) : Profile k u := by
  refine ⟨?_, hp⟩
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨a, b, ha, hb⟩ := show ∃ a b, a < x 0 ∧ x 0 < b from
    ⟨_, _, sub_one_lt _, lt_add_one _⟩
  obtain ⟨_, hC⟩ := hi a b (ha.trans hb)
  obtain ⟨v, e, hv⟩ := Iso_class_rep hC (.Icc (ha.trans hb))
  refine (hv.at (show x 0 ∈ Icc a b from ⟨ha.le, hb.le⟩)).congr_of_eventuallyEq ?_
  exact ((continuous_apply 0).continuousAt.eventually (Icc_mem_nhds ha hb)).mono
    fun y hy => congrFun (e hy).symm _

variable [ParaPhysAPI]

lemma rewritten (h : Profile (k+7 : ℕ) u) (hc : c.Good) :
    Profile k (c.rewrite u) := by
  have ho := hc.out.torOpen.isOpen
  refine via_slab_iso (fun a b hab => ?_) fun t => ?_
  · obtain ⟨_, _, hC⟩ := Iso_extendPhys (E := E) c.st (k+1)
    obtain ⟨_, hi⟩ := h.slab_iso hab
    exact ⟨_, hC ho hi (fun t _ => h.per t)⟩
  · obtain ⟨_, _, hC⟩ := c.st.bd_extendPhys (E := E) (s := 5) (by norm_num)
    obtain ⟨_, ht⟩ := h.sob5 (by omega) t
    exact (hC ho ht).per

lemma rewrite_eq (h : Profile k u) (hk : 6 ≤ k) (hc : c.Good) (t) :
    EqOn (c.rewrite u t) (u t) c.out :=
  hc.out.eqOn_extendPhys (by norm_num) (h.sob5 hk t)

omit [ParaPhysAPI] in
lemma fits_static (h : Profile k u) (hk : 7 ≤ k)
    (hc : c.Good) (hstatic : ∀ t, c.inner t = c.inner 0)
    (hfit : ∀ t, c.Fits t (u t)) :
    c.FitsOn univ u := by
  intro t ht
  refine ⟨hfit t, ?_, ?_⟩
  · obtain ⟨_, hp⟩ := (h.of_le (show ↑(6+1 : ℕ) ≤ (k : ENat) by exact_mod_cast hk)).pair_mem
      (by decide) t
    have hd := hp.2
    norm_num at hd
    exact dt_extendPhys hc.out .univ (h.class.of_le (by omega)) (fun _ _ => h.sob5 (by omega) _)
      (fun _ _ => (hfit _).1) ht ⟨_, hd⟩ (fun _ _ => rfl)
  · intro x hx
    have e : (fun s => u s x) = fun _ => 0 := funext fun s =>
      (hfit s).2 x (by rwa [hstatic s, ← hstatic t])
    rw [dt, e, deriv_const]

lemma rewrite_fits (h : Profile k u) (hk : 14 ≤ k)
    (hc : c.Good) (hstatic : ∀ t, c.inner t = c.inner 0)
    (hs : ∀ t, c.Safe t (u t)) :
    c.FitsOn univ (c.rewrite u) := by
  have hp := (h.of_le (show ↑(7+7 : ℕ) ≤ (k : ENat) by exact_mod_cast hk)).rewritten hc
  exact hp.fits_static le_rfl hc hstatic fun t =>
    ⟨hc.out.extendPhys_extendPhys (by norm_num) (h.sob5 (by omega) t),
      fun x hx => (h.rewrite_eq (by omega) hc t (hc.sub t hx)).trans (hs t x hx)⟩

end Profile
end SmoothBranching.Ha

end

/-!
## Equations on any representative

Classical mode transfer need not track choices of extension outside a
chamber. Use a literal equation on the open shop (`Raw`), then rewrite
to return theory.
-/

@[expose] public section
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set Filter SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.Micro Stabilization.Branching.Micro
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I]

local notation "U" => Ground (I → ℝ)

namespace SmoothBranching.Ha

def Delay.Listens (d : Delay I) (O : Set (V 3)) : Prop :=
  ∀ i, i < d.count → ∀ t x, x ∉ O → d.sensor i t x = 0

variable {u v : Ground (I → ℝ)} {O : Set (V 3)}

lemma Delay.Listens.act_eq {d : Delay I} (h : d.Listens O)
    (he : ∀ t, EqOn (u.j1 t) (v.j1 t) O) :
    d.act u = d.act v := by
  have hh n i (hi : i < d.count) : d.readings u n i = d.readings v n i := by
    refine sample_congr fun t _ x _ => ?_
    by_cases hx : x ∈ O
    · rw [he _ hx]
    · simp [h i hi t x hx, Delay.dot]
  funext t x
  simp only [Delay.act, push]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hh _ _ (Finset.mem_range.mp hi)]

namespace Machine.Layout
open Stabilization.Branching.Ha.Machine Stabilization.Branching.Ha.Machine.Layout

variable {m : Machine I}

lemma raw_formula (h : m.Layout) (u : U) (t x) :
    m.raw u t x = (m.lc t x).resid (u.j2 t x) + m.delay.act u t x := by
  simp [raw, h.choice, h.damp, h.k, WaveChoice.op_actual]

lemma raw_local (h : m.Layout) (ho : IsOpen O) (hs : m.delay.Listens O)
    (he : ∀ t, EqOn (u t) (v t) O) (t) :
    EqOn (m.raw u t) (m.raw v t) O := by
  have hj t : EqOn (u.j2 t) (v.j2 t) O := by
    intro x hx
    have hc : Continuous (sp : V 4 → V 3) := continuous_pi fun _ => continuous_apply _
    rw [← uncurry_tx u.j2, ← uncurry_tx v.j2, uncurry_j2, uncurry_j2]
    refine WJ.j2_congr (((ho.preimage hc).eventually_mem ?_).mono fun _ hx => he _ hx)
    simpa
  intro x hx
  rw [h.raw_formula, h.raw_formula, hj t hx, hs.act_eq (fun t _ hx => congrArg Prod.fst (hj t hx))]

end Machine.Layout
end SmoothBranching.Ha

namespace Stabilization.Return

structure Raw (x : Return I) (k : ℕ) (f u : U) : Prop where
  profile : Profile k u
  safe (t : ℝ) : x.c.Safe t (u t)
  eqn (t : ℝ) : EqOn (x.m.raw u t) (f t) x.c.out

/-- Extra geometry used in equation transfer. -/
structure Fixed (x : Return I) : Prop where
  listens : x.m.delay.Listens x.c.out
  inner (t) : x.c.inner t = x.c.inner 0

variable {x : Return I} {r s : ℝ} {k j : ℕ} {u f : Ground (I → ℝ)}

lemma Raw.lower (h : x.Raw k f u) (le : j ≤ k) : x.Raw j f u :=
  {h with profile := h.profile.of_le (by exact_mod_cast le)}

lemma Global.rewritten (h : x.Global s f u) : x.c.rewrite u = u := by
  funext t
  exact ((h _ _ (lt_add_one t)).fits t (left_mem_Icc.mpr (lt_add_one t).le)).1.1

lemma Global.safe_value (h : x.Global s f u) (t) : x.c.Safe t (u t) :=
  ((h _ _ (lt_add_one t)).fits t (left_mem_Icc.mpr (lt_add_one t).le)).1.2

variable [RunAPI] [LabelAPI]

lemma Base.raw_eq (hx : x.Base r) (hu : u.Class 2 univ) : x.m.raw u = x.m.op u :=
  funext fun t => (hx.post.ready.op_eq hx.post.ready.window_univ hu (mem_univ t)).symm

lemma Global.as_raw (h : x.Global s f u) (hx : x.Base r)
    (hp : Profile k u) : x.Raw k f u where
  profile := hp
  safe := h.safe_value
  eqn t := by
    rw [hx.raw_eq (fun t _ =>
      (h _ _ (lt_add_one t)).smooth t (left_mem_Icc.mpr (lt_add_one t).le))]
    exact (h _ _ (lt_add_one t)).eqn t (left_mem_Icc.mpr (lt_add_one t).le)

variable [RegAPI] [ParaPhysAPI]

lemma Raw.as_global (h : x.Raw k f u) (hx : x.Base r) (hg : x.Fixed)
    (hk : 40 ≤ k) : x.Global 32 f (x.c.rewrite u) := by
  have hc := hx.fit.shop
  have hp := (h.lower (show 32+1+7 ≤ k from hk)).profile.rewritten hc
  have hs := hp.class (T := univ) |>.of_le (show 2 ≤ 32+1 by decide)
  have hf := h.profile.rewrite_fits (by omega) hc hg.inner h.safe
  have he := h.profile.rewrite_eq (by omega) hc
  intro a b hab
  refine ⟨?_, hf.mono (subset_univ _), hs.mono (subset_univ _), fun t _ => ?_⟩
  · exact_mod_cast hp.slab_wave (by decide) hab
  · rw [← hx.raw_eq hs]
    exact (hx.est.layout.raw_local hc.out.torOpen.isOpen hg.listens he t).trans (h.eqn t)

end Stabilization.Return

end

/-!
## Twisted fields

A `Spiral` has a linear parameter, which advances by an invertible
linear map when we advance by one period. Thus we can work purely over ℝ
and transfer entire spectral groups without requiring semisimplicity.
-/

@[expose] public section
namespace Stabilization
open Stabilization.Branching

open Set Filter SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.Ground Stabilization.Branching.Ground
open scoped SmoothBranching.FastInstances

section
variable {E Z Y : Type*}
variable [AddCommGroup E] [Module ℝ E]
variable [AddCommGroup Z] [Module ℝ Z] [AddCommGroup Y] [Module ℝ Y]

/-- Twisted periodicity and linearity. -/
structure Spiral (P : ℝ) (S : Z ≃ₗ[ℝ] Z) (f : Z → Ground E) : Prop where
  add (z z') : f (z+z') = f z + f z'
  smul (r : ℝ) (z) : f (r • z) = r • f z
  shift (z t) : f z (t+P) = f (S z) t

namespace Spiral

variable {P : ℝ} {S : Z ≃ₗ[ℝ] Z} {f g : Z → Ground E}

def bundle (h : Spiral P S f) : Z →ₗ[ℝ] Ground E :=
  ⟨⟨f, h.add⟩, h.smul⟩

lemma plus (h : Spiral P S f) (k : Spiral P S g) :
    Spiral P S (fun z => f z + g z) :=
  ⟨fun x y => by rw [h.add, k.add, add_add_add_comm],
   fun r z => by rw [h.smul, k.smul, smul_add],
   fun z t => congrArg₂ (· + ·) (h.shift z t) (k.shift z t)⟩

lemma comp (h : Spiral P S f) {T : Y ≃ₗ[ℝ] Y} (l : Y →ₗ[ℝ] Z)
    (hl : ∀ y, S (l y) = l (T y)) : Spiral P T (fun y => f (l y)) :=
  ⟨fun x y => by rw [map_add, h.add],
   fun r z => by rw [map_smul, h.smul],
   fun z t => by rw [h.shift, hl]⟩

end Spiral

/-- Multiply a twist by `exp a`: the shift of growth rates *per step*
is `a`. -/
def turnBy (a : ℝ) (S : Z ≃ₗ[ℝ] Z) : Z ≃ₗ[ℝ] Z := Units.mk0 _ (Real.exp_ne_zero a) • S

lemma turnBy_apply (a) (S : Z ≃ₗ[ℝ] Z) (z) :
    turnBy a S z = Real.exp a • S z := rfl

lemma turnBy_symm (a) (S : Z ≃ₗ[ℝ] Z) :
    (turnBy a S).symm = turnBy (-a) S.symm := by
  ext z
  apply (turnBy a S).injective
  rw [LinearEquiv.apply_symm_apply, turnBy_apply, turnBy_apply, map_smul,
    LinearEquiv.apply_symm_apply, Real.exp_neg, smul_smul, mul_inv_cancel₀ (Real.exp_ne_zero _), one_smul]

lemma turnBy_zpow (a) (S : Z ≃ₗ[ℝ] Z) (i : ℤ) (z) :
    (turnBy a S ^ i) z = Green.weight a i • (S ^ i) z := by
  induction i using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [add_comm _ (1 : ℤ), Green.w_add]
    simp only [zpow_add, zpow_one, LinearEquiv.mul_apply]
    rw [ih, map_smul, turnBy_apply, smul_smul, mul_comm]
    simp [Green.weight]
  | pred i ih =>
    rw [sub_eq_add_neg, add_comm _ (-1 : ℤ), Green.w_add, zpow_add, LinearEquiv.mul_apply,
      ih, map_smul, zpow_neg, zpow_one]
    change _ • (turnBy a S).symm _ = _
    rw [turnBy_symm, turnBy_apply, smul_smul, mul_comm, zpow_add, zpow_neg _ 1, zpow_one,
      LinearEquiv.mul_apply]
    simp [Green.weight]

end

namespace Return

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {S : Z ≃ₗ[ℝ] Z} {α β : ℝ}

lemma Grows.turned (h : Grows S α) (a) : Grows (turnBy a S) (α+a) := by
  obtain ⟨C, h⟩ := h
  refine ⟨C, fun i hi z => ?_⟩
  rw [turnBy_zpow, norm_smul, Real.norm_of_nonneg (Green.w_nn ..)]
  refine (mul_le_mul_of_nonneg_left (h i hi z) (Green.w_nn ..)).trans_eq ?_
  simp only [Green.weight, mul_add, Real.exp_add]
  ring

lemma Grows.slower (h : Grows S α) (le : β ≤ α) : Grows S β := by
  obtain ⟨C, h⟩ := h
  refine ⟨max 0 C, fun i hi z =>
    (h i hi z).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  exact mul_le_mul (le_max_right ..) (Green.w_past le hi) (Green.w_nn ..) (le_max_left ..)

lemma Grows.on_invariant [FiniteDimensional ℝ Z] (h : Grows S α)
    (V : Submodule ℝ Z) (hV : ∀ z ∈ V, S z ∈ V) :
    ∃ T : V ≃ₗ[ℝ] V, Grows T α ∧ ∀ z : V, S z = T z := by
  have he : V.map S.toLinearMap = V :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.mpr hV)
      (S.submoduleMap V).symm.finrank_eq
  let T : V ≃ₗ[ℝ] V := S.ofSubmodules V V he
  have hT (z : V) : S z = T z := rfl
  obtain ⟨C, h⟩ := h
  refine ⟨T, ⟨C, fun i hi z => ?_⟩, hT⟩
  change ‖((T ^ i) z : Z)‖ ≤ _
  suffices (S ^ i) z = (T ^ i) z from
    this ▸ h i hi z
  clear hi
  induction i using Int.induction_on generalizing z with
  | zero => simp
  | succ i ih => rw [zpow_add_one, LinearEquiv.mul_apply, hT, ih, zpow_add_one]; rfl
  | pred i ih =>
    have hT' : S⁻¹ z = T⁻¹ z := S.injective ((S.apply_symm_apply _).trans (by
      rw [hT]; exact congrArg _ (T.apply_symm_apply z).symm))
    rw [zpow_sub_one, LinearEquiv.mul_apply, hT', ih, zpow_sub_one]
    rfl

variable {I : Type} [Fintype I]
variable {x : Return I} {r : ℝ} {n : ℕ} {R : Phase (I → ℝ) →ₗ[ℝ] V n}

lemma FrameFacts.spiral_mode (h : x.FrameFacts r R) : Spiral x.P (x.auto R) (x.mode R) :=
  ⟨map_add _, map_smul _, fun z t => by rw [h.mode_twists, h.auto]⟩

lemma FrameFacts.mode_inj (h : x.FrameFacts r R) : Function.Injective (x.mode R) := by
  intro a b he
  rw [← h.read_emb a, ← h.read_emb b, ← h.mode_pair, ← h.mode_pair, he]

variable [FiniteDimensional ℝ Z]

/-- Homogeneous twisted fields are generated by modes. -/
lemma FrameFacts.in_modes (h : x.FrameFacts r R) (hs : Grows S x.rate)
    {f : Z → Ground (I → ℝ)} (hf : Spiral x.P S f)
    (hg : ∀ z, x.Global 32 0 (f z)) :
    ∃ L : Z →ₗ[ℝ] V n, (∀ z, x.auto R (L z) = L (S z)) ∧ ∀ z, x.mode R (L z) = f z := by
  let L := R ∘ₗ trace 0 ∘ₗ hf.bundle
  have he z : x.mode R (L z) = f z := by
    have ht := ((hg z 0 1 zero_lt_one).smooth.of_le (by decide : 1 ≤ 2)).trace_eq
      (left_mem_Icc.mpr zero_le_one)
    change x.mode R (R (trace 0 (f z))) = _
    rw [ht]
    exact (h.identify hs (u := hf.bundle) hf.shift hg z).symm
  refine ⟨L, fun z => h.mode_inj ?_, he⟩
  funext t
  rw [← h.spiral_mode.shift, he, he, hf.shift]

variable [RunAPI] [LabelAPI] [RegAPI] [Micro.ParaPhysAPI]
variable {k : ℕ} {f : Z → Ground (I → ℝ)}

/-- Identification on the shop; avoids maintaining a canonical
extension while manipulating the formulas. -/
lemma FrameFacts.raw_modes (h : x.FrameFacts r R) (hx : x.Base r) (hg : x.Fixed)
    (hs : Grows S x.rate) (hf : Spiral x.P S f)
    (hr : ∀ z, x.Raw k 0 (f z)) (hk : 40 ≤ k) :
    ∃ L : Z →ₗ[ℝ] V n, (∀ z, x.auto R (L z) = L (S z)) ∧
      ∀ z t, EqOn (x.mode R (L z) t) (f z t) x.c.out := by
  have hv : Spiral x.P S (fun z => x.c.rewrite (f z)) :=
    ⟨fun _ _ => by rw [hf.add, map_add],
      fun _ _ => by rw [hf.smul, map_smul],
      fun z t => congrArg x.c.cut (hf.shift z t)⟩
  obtain ⟨L, hL, he⟩ := h.in_modes hs hv (fun z => (hr z).as_global hx hg hk)
  exact ⟨L, hL, fun z t => he z ▸ (hr z).profile.rewrite_eq (by omega) hx.fit.shop t⟩

lemma Frozen.silent_raw [DecidableEq I] [API] (hx : x.Frozen r) (hg : x.Fixed)
    (hp : x.past = ⊥) (hs : Grows S x.rate) (hf : Spiral x.P S f)
    (hr : ∀ z, x.Raw k 0 (f z)) (hk : 40 ≤ k) (z t) :
    EqOn (f z t) 0 x.c.out := by
  have ha := hx.spectral.atGap (Green.gap_of_zero hp)
  obtain ⟨_, R, hR⟩ := ha.reads
  obtain ⟨L, _, he⟩ := (ha.frame hR).raw_modes hx.toBase hg hs hf hr hk
  obtain ⟨v, hv, hvz⟩ := hR.bij.surjOn (mem_univ (L z))
  rw [hp] at hv
  have e : v = 0 := hv
  have h := (he z t).symm
  rw [← hvz, e, map_zero, map_zero] at h
  exact h

lemma Frozen.silent_on [DecidableEq I] [API] (hx : x.Frozen r) (hg : x.Fixed)
    (hp : x.past = ⊥) (hs : Grows S x.rate) (hf : Spiral x.P S f)
    (V : Submodule ℝ Z) (hV : ∀ z ∈ V, S z ∈ V)
    (hr : ∀ z ∈ V, x.Raw k 0 (f z)) (hk : 40 ≤ k) {z} (hz : z ∈ V) (t) :
    EqOn (f z t) 0 x.c.out :=
  let ⟨_, ht, he⟩ := hs.on_invariant V hV
  hx.silent_raw hg hp ht (hf.comp V.subtype he) (fun z => hr z z.prop) hk ⟨z, hz⟩ t

end Return
end Stabilization

end

end

end OAI.MathematicalPhysics.VacuumCollapse
