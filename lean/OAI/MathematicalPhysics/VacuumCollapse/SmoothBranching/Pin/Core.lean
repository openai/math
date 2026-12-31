module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Roots
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import Mathlib.Algebra.Field.Periodic

/-!
# Periodic rays

The pin is studied via the projective ray flow, an actual flow on unit
phase space but used as a family of maps on the ambient phase space.
Here we give elementary tools, including compactness, and study in more
detail how the choice of period in a stationary geometry affects the
dynamical conditions. Also stability of detecting a split upper root,
including tools for tracking around a slow cycle by cyclic IFT.

Cf. Xa1.3, Xd2, Ac and Ae.

Includes the implementation of `RootsAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter Topology

open Ultra.Extensions

open Bichar Ultra
open scoped ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

variable {g : Met} {P : ℝ} {K K' : Set (V 3)} {e : Phase}

lemma cage_tx (t : ℝ) (x : V 3) : tx t x ∈ cage K ↔ x ∈ K := by
  simp only [cage, mem_preimage, sp_tx]

lemma cage_add_tx (t : ℝ) (z : V 4) : z ∈ cage K ↔ z + tx t 0 ∈ cage K := by
  simp only [cage, mem_preimage, sp_add, sp_tx, add_zero]

lemma cage_subset (h : K ⊆ K') : cage K ⊆ cage K' :=
  preimage_mono h

lemma Trapped.within (h : Trapped g K e) (hK : K ⊆ K') : Trapped g K' e :=
  ⟨h.unit, fun t => (h.stays t).mono (cage_subset hK)⟩

lemma Up.within (h : Up g P K e) (hK : K ⊆ K') : Up g P K' e :=
  ⟨⟨h.toTrapped.within hK, h.fixed⟩, h.le⟩

namespace Trapped

variable (h : Trapped g K e)
include h

lemma goes (t : ℝ) : Lives g 0 e t := (h.stays t).lives

lemma at_zero : pRay g 0 e 0 = e := by rw [pRay_self, normed_eq h.unit]

lemma pos_mem (t : ℝ) : (pRay g 0 e t).1 ∈ K :=
  (cage_tx ..).mp (h.stays t).finish

lemma here : e.1 ∈ K := by simpa only [h.at_zero] using h.pos_mem 0

lemma shifted_impl (t : ℝ) : Trapped (shift t g) K (pRay g 0 e t) where
  unit := (h.goes t).rad_pRay
  stays u := by
    rw [through_shift _ (cage_add_tx t), zero_add, (h.stays t).p_iff]
    exact h.stays _

end Trapped

private lemma root_shot (hP : 0 < P) (hp : shift P g = g)
    (h : Through g (cage K) 0 e P) (hf : pRay g 0 e P = e) :
    Root g P K e where
  fixed := hf
  unit := by rw [← hf]; exact h.lives.rad_pRay
  stays t := by
    have hp' : Function.Periodic (Through g (cage K) 0 e) P := by
      intro s
      rw [← h.p_iff, hf]
      conv => rhs; rw [← hp, through_shift _ (cage_add_tx P), zero_add]
    obtain ⟨s, hs, he⟩ := hp'.exists_mem_Ioc hP t 0
    rw [zero_add] at hs
    rw [he]
    exact h.sub (Icc_subset_uIcc ⟨hs.1.le, hs.2⟩)

namespace Root

variable (h : Root g P K e) (hp : shift P g = g)
include h hp

lemma periodic_impl : Function.Periodic (pRay g 0 e) P := by
  intro t
  rw [← (h.goes P).p_comp (h.goes _), h.fixed]
  simpa only [hp, zero_add] using (pRay_shift P g 0 e t).symm

lemma mult_add (t : ℝ) : mult g 0 e (t + P) = mult g 0 e P * mult g 0 e t := by
  rw [← (h.goes P).mult_p_comp (h.goes _), h.fixed]
  congr 1
  simpa only [hp, zero_add] using (mult_shift P g 0 e t).symm

lemma mult_nat_mul (n : ℕ) : mult g 0 e (n * P) = mult g 0 e P ^ n := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, pow_zero, mult, ray_self, h.unit, div_one]
  | succ n ih => rw [Nat.cast_succ, add_one_mul, h.mult_add hp, ih, pow_succ']

lemma shifted_root (t : ℝ) : Root (shift t g) P K (pRay g 0 e t) where
  toTrapped := h.shifted_impl _
  fixed := by
    rw [pRay_shift, zero_add, add_comm P t, (h.goes t).p_comp (h.goes _), h.periodic_impl hp]

lemma shifted_mult (t : ℝ) : mult (shift t g) 0 (pRay g 0 e t) P = mult g 0 e P := by
  rw [mult_shift, zero_add, add_comm P t]
  apply mul_left_cancel₀ (h.goes t).mult_pos.ne'
  rw [(h.goes t).mult_p_comp (h.goes _), h.mult_add hp, mul_comm]

end Root

/-! ## Compactness and limits -/

namespace Limits

variable {gi : Hy Met} {ei : Hy Phase} {U : Set (V 4)} {s t : ℝ} {si ti : Hy ℝ}

section

variable (hg : Lite uf @gi g U) (h : Through g U s e t)
  (hs : Near (𝓝 s) si) (he : Near (𝓝 e) ei) (ht : Near (𝓝 t) ti)

include hg h hs he ht

lemma near_ray : Near (𝓝 (ray g s e t)) (ray gi si ei ti) :=
  (hg.flow (s,e,t) h).near (hs.prodMk (he.prodMk ht))

lemma near_pRay : Near (𝓝 (pRay g s e t)) (pRay gi si ei ti) :=
  (near_ray hg h hs he ht).map_nhds
    (cd_normed (n := 0) h.lives.finish.2).continuousAt

lemma near_mult : Near (𝓝 (mult g s e t)) (mult gi si ei ti) :=
  (he.snd.map_nhds continuous_rad.continuousAt).div
    ((near_ray hg h hs he ht).snd.map_nhds continuous_rad.continuousAt)
    h.lives.rad_pos.ne'

end

/-- A ray which cannot escape from a compact cage is trapped there. -/
lemma trapped_of_stay (hK : IsCompact K) (hU : cage K ⊆ U)
    (ho : IsOpen U) (hr : ∀ z ∈ U, Regular g z)
    (hu : rad e.2 = 1) (he : e.1 ∈ K)
    (stay : ∀ t, Through g U 0 e t → (ray g 0 e t).1 ∈ K) : Trapped g K e := by
  refine ⟨hu, fun t => ?_⟩
  have hem := hU ((cage_tx 0 _).mpr he)
  have ht : Through g U 0 e t := by
    -- Compact continuation on [0,t] (in either direction)
    let S := (txCLE 3) '' (uIcc 0 t ×ˢ K)
    have hs : IsCompact S := (isCompact_uIcc.prod hK).image (txCLE 3).continuous
    have sub : S ⊆ U := by
      rintro _ ⟨⟨_, _⟩, ⟨-, hx⟩, rfl⟩
      exact hU ((cage_tx ..).mpr hx)
    refine trap_compact hs (fun z hz => hr _ (sub hz)) ho sub
      (isPreconnected_uIcc) left_mem_uIcc right_mem_uIcc
      ⟨hr _ hem, rad_pos_iff.mp (hu ▸ zero_lt_one)⟩ hem ?_
    intro v hv ht'
    exact ⟨(v, _), ⟨hv, stay v ht'⟩, rfl⟩
  exact ⟨ht.lives, fun v hv => (cage_tx ..).mpr (stay v (ht.sub hv))⟩

lemma trapped_limit_impl (hK : IsCompact K) (hU : cage K ⊆ U) (hg : Lite uf @gi g U)
    (h : Ev (Trapped gi K ei)) :
    ∃ e, Trapped g K e ∧ Near (𝓝 e) ei := by
  obtain ⟨e, ⟨he : e.1 ∈ K, hu : rad e.2 = 1⟩, hn⟩ :=
    (hK.prod (isCompact_rad_eq 1)).exists_near (x := ei)
      (h.mono fun h => ⟨h.here, h.unit⟩)
  refine ⟨e, trapped_of_stay hK hU hg.op hg.regular hu he (fun t ht => ?_), hn⟩
  exact (near_ray hg ht (.const 0) hn (.const t)).fst.closed hK.isClosed
    (h.mono fun h => h.pos_mem _)

lemma up_limit (hK : IsCompact K) (hU : cage K ⊆ U) (hg : Lite uf @gi g U)
    (h : Ev (Up gi P K ei)) :
    ∃ e, Up g P K e ∧ Near (𝓝 e) ei := by
  obtain ⟨e, he, hn⟩ := trapped_limit_impl hK hU hg (h.mono fun h => h.toTrapped)
  have ht := (he.stays P).mono hU
  refine ⟨e, ⟨⟨he, ?_⟩, ?_⟩, hn⟩
  · exact (near_pRay hg ht (.const _) hn (.const _)).eq_of_eq hn
      (h.mono fun h => h.fixed)
  · exact (near_mult hg ht (.const _) hn (.const _)).le (.const _)
      (h.mono fun h => h.le)

lemma clear (hK : IsCompact K) (hU : cage K ⊆ U) (hg : Lite uf @gi g U)
    (h : Clear g P K) : Ev (Clear gi P K) := by
  refine ev_not.mpr (fun h' => ?_)
  obtain ⟨_, he⟩ := ev_exists.mp h'
  obtain ⟨_, he, -⟩ := up_limit hK hU hg he
  exact h ⟨_, he⟩

end Limits

/-! ## Differentiating the cocycles -/

abbrev dProjective (g : Met) (e : Phase) (t : ℝ) := phaseD (pRay g) 0 e t

abbrev dContactFactor (g : Met) (e : Phase) (t : ℝ) :=
  fderiv ℝ (fun z => mult g 0 z t) e

lemma Root.taut_d (h : Root g P K e) (v : Phase) :
    taut e (dProjective g e P v) = mult g 0 e P * taut e v := by
  simpa only [h.fixed] using (h.goes P).taut_pRay_unit h.unit v

section PhaseD

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : ℝ → Phase → ℝ → E}

private lemma phase_hfd {t : ℝ} (h : ContDiffAt ℝ 1 (inputs F) (0, e, t)) :
    HasFDerivAt (fun z => F 0 z t) (fderiv ℝ (fun z => F 0 z t) e) e :=
  ((h.comp e (f := fun z => (0, z, t)) (by fun_prop)).differentiableAt one_ne_zero).hasFDerivAt

private lemma phase_cont (h : ∀ t, ContDiffAt ℝ 1 (inputs F) (0, e, t)) :
    Continuous (fun t => fderiv ℝ (fun z => F 0 z t) e) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hc : ContDiffAt ℝ 1 (Function.uncurry (fun t z => F 0 z t)) (t, e) :=
    (h t).comp (t, e) (f := fun z => (0, z.2, z.1)) (by fun_prop)
  exact (hc.fderiv (g := fun _ => e) (m := 0) contDiffAt_const (by simp)).continuousAt

end PhaseD

namespace Trapped

variable (h : Trapped g K e)
include h

lemma p_hfd (t : ℝ) : HasFDerivAt (fun z => pRay g 0 z t) (dProjective g e t) e :=
  phase_hfd (h.goes t).p_cd1

lemma m_hfd (t : ℝ) : HasFDerivAt (fun z => mult g 0 z t) (dContactFactor g e t) e :=
  phase_hfd (h.goes t).mult_cd1

lemma dp_cont : Continuous (dProjective g e) :=
  phase_cont fun t => (h.goes t).p_cd1

lemma dm_cont : Continuous (dContactFactor g e) :=
  phase_cont fun t => (h.goes t).mult_cd1

lemma m_cont : Continuous (mult g 0 e) :=
  continuous_iff_continuousAt.mpr fun t =>
    ((h.goes t).mult_cd1.comp t (f := fun t => (0, e, t)) (by fun_prop)).continuousAt

private lemma goes_near (t : ℝ) : ∀ᶠ z in 𝓝 e, Lives g 0 z t :=
  (tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)).eventually
    (h.goes t).eventually

end Trapped

namespace Root

variable (h : Root g P K e) (hp : shift P g = g)
include h hp

lemma dp_add (t : ℝ) (v : Phase) :
    dProjective g e (t + P) v = dProjective g e t (dProjective g e P v) := by
  have hd := (h.goes P).p_comp_phaseD (h.goes (t + P))
  have hs := phaseD_p_shift P g 0 e t
  rw [hp, zero_add] at hs
  rw [h.fixed, ← hs] at hd
  exact DFunLike.congr_fun hd.symm v

lemma dm_add (t : ℝ) (v : Phase) :
    dContactFactor g e (t + P) v =
      mult g 0 e P * dContactFactor g e t (dProjective g e P v) +
      mult g 0 e t * dContactFactor g e P v := by
  have hc : HasFDerivAt (fun z => mult g 0 z t) (dContactFactor g e t) (pRay g 0 e P) := by
    rw [h.fixed]; exact h.m_hfd t
  have he : (fun z => mult g 0 z (t + P)) =ᶠ[𝓝 e]
      fun z => mult g 0 z P * mult g 0 (pRay g 0 z P) t := by
    filter_upwards [h.goes_near P, h.goes_near (t + P)] with z h₁ h₂
    rw [← h₁.mult_p_comp h₂]
    congr 1
    simpa only [hp, zero_add] using (mult_shift P g 0 (pRay g 0 z P) t).symm
  have hd := (h.m_hfd P).mul (hc.comp e (h.p_hfd P))
  rw [(h.m_hfd (t + P)).unique (hd.congr_of_eventuallyEq he)]
  simp only [Function.comp_apply, h.fixed]
  rfl

end Root

lemma Root.bounded_variations (h : Root g P K e) (hp : shift P g = g) (hne : P ≠ 0)
    (u : ℤ → Phase) (hu : ∀ i, u (i + 1) = dProjective g e P (u i))
    (hb : ∃ C, ∀ i, ‖u i‖ ≤ C) :
    ∃ D, ∀ t i, ‖dProjective g e t (u i)‖ ≤ D := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := |P|)).exists_bound_of_continuousOn
    h.dp_cont.continuousOn
  let p (t : ℝ) := ∀ i, ‖dProjective g e t (u i)‖ ≤ M * C
  have h₁ : Function.Periodic p P := by
    intro t
    unfold p
    simp only [h.dp_add hp, ← hu]
    refine propext ⟨fun h' i => ?_, fun h' i => h' (i + 1)⟩
    simpa only [sub_add_cancel] using h' (i - 1)
  have h₂ : Function.Periodic p |P| := by
    rcases lt_or_gt_of_ne hne with hn|hn
    · rw [abs_of_neg hn]; exact h₁.neg
    · rw [abs_of_pos hn]; exact h₁
  refine ⟨M * C, fun t => ?_⟩
  obtain ⟨s, hs, he⟩ := h₂.exists_mem_Ioc (abs_pos.mpr hne) t 0
  rw [zero_add] at hs
  change p t
  rw [he]
  intro i
  refine (dProjective g e s).le_of_opNorm_le_of_le (hM s ⟨hs.1.le, hs.2⟩) (hC i)

lemma shift_int_multiple {E : Type*} {f : V 4 → E} (hp : shift P f = f) (j : ℤ) :
    shift (j * P) f = f := by
  have h : Function.Periodic (fun t => shift t f) P :=
    fun t => by dsimp only; rw [← shift_shift, hp]
  exact (h.int_mul_eq j).trans (shift_zero _)

lemma shift_nat_multiple {E : Type*} {f : V 4 → E} (hp : shift P f = f) (n : ℕ) :
    shift (n * P) f = f := by
  simpa only [Int.cast_natCast] using shift_int_multiple hp n

lemma Root.int_multiple (h : Root g P K e) (hp : shift P g = g) (j : ℤ) :
    Root g (j * P) K e :=
  ⟨h.toTrapped, ((h.periodic_impl hp).int_mul_eq j).trans h.at_zero⟩

variable {Q : ℝ}

/-- Hyperbolicity condition is independent of nonzero period: a bounded
two-sided sequence gives a bounded trajectory for the variational equation,
which can be sampled at the original period. -/
lemma HyperSide.change_period (h : HyperSide g P e) (hr : Root g P K e)
    (hp : shift P g = g) (hr' : Root g Q K e) (hp' : shift Q g = g) (hne : Q ≠ 0) :
    HyperSide g Q e := by
  intro u hu ht hb
  change ∀ i, u (i + 1) = dProjective g e Q (u i) at hu
  obtain ⟨D, hD⟩ := hr'.bounded_variations hp' hne u hu hb
  funext i
  have hw : (fun j : ℤ => dProjective g e (j * P) (u i)) = 0 := by
    refine h _ (fun j => ?_) (fun j => ?_) ⟨D, fun j => hD _ _⟩
    · rw [Int.cast_add, Int.cast_one, add_one_mul, add_comm,
        (hr.int_multiple hp j).dp_add (shift_int_multiple hp _)]
    · rw [(hr.int_multiple hp j).taut_d, ht, mul_zero]
  have h₀ : dProjective g e 0 (u i) = 0 := by
    simpa only [Int.cast_zero, zero_mul, Pi.zero_apply] using congrFun hw 0
  have hs : u i = dProjective g e Q (u (i - 1)) := by
    simpa only [sub_add_cancel] using hu (i - 1)
  rwa [hs, ← hr'.dp_add hp', zero_add, ← hs] at h₀

private lemma repeat_center {v : Phase} (h : Root g P K e)
    (hp : shift P g = g) (hc : Center g P e v) {n : ℕ} (hn : 0 < n) :
    Center g (n * P) e v := by
  induction n, hn using Nat.le_induction with
  | base => simpa only [Nat.cast_one, one_mul] using hc
  | succ n _ ih =>
    rw [Nat.cast_add, Nat.cast_one, add_one_mul]
    have he : dProjective g e P v = v := hc.fixed
    refine ⟨hc.pair, ?_, ?_⟩
    · change dProjective g e _ v = v
      rw [h.dp_add hp, he]
      exact ih.fixed
    · change dContactFactor g e _ v < 0
      rw [h.dm_add hp, he]
      exact add_neg (mul_neg_of_pos_of_neg (h.goes _).mult_pos ih.sign)
        (mul_neg_of_pos_of_neg (h.goes _).mult_pos hc.sign)

private lemma repeat_pin (h : Tangency g P K e) (hp : shift P g = g) {n : ℕ} (hn : 0 < n) :
    Tangency g (n * P) K e := by
  by_cases hP : P = 0
  · subst P; rwa [mul_zero]
  have hr : Root g (n * P) K e := by
    simpa only [Int.cast_natCast] using h.int_multiple hp n
  have hm : mult g 0 e (n * P) = 1 := by rw [h.mult_nat_mul hp, h.neutral, one_pow]
  obtain ⟨v, hc⟩ := h.center
  refine ⟨⟨hr, hm.le⟩, h.enclosed, hm, ?_, ⟨_, repeat_center h.toRoot hp hc hn⟩, h.uniq⟩
  exact h.side.change_period h.toRoot hp hr (shift_nat_multiple hp _)
    (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') hP)

theorem roots_api : RootsAPI where
  of_shot := root_shot
  periodic := Root.periodic_impl
  mult_repeated := Root.mult_nat_mul
  shifted := Trapped.shifted_impl
  up_shifted h hp t := ⟨h.shifted_root hp t, (h.shifted_mult hp t).trans_le h.le⟩
  tangency_repeated := repeat_pin
  trapped_limit hK _ hU := Limits.trapped_limit_impl hK hU

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Pin.roots_api

/-! ## Change of period (stationary case) -/

variable {v w : Phase}

lemma HyperSide.fixed_unique (h : HyperSide g P e)
    (hv : dProjective g e P v = v) (hw : dProjective g e P w = w)
    (hp : taut e v = taut e w) : v = w := by
  have hu : (fun _ : ℤ => v - w) = 0 := by
    refine h _ (fun _ => ?_) (fun _ => ?_) ⟨_, fun _ => le_rfl⟩
    · change v - w = dProjective _ _ _ _
      rw [map_sub, hv, hw]
    · rw [taut, Prod.fst_sub, dotProduct_sub, sub_eq_zero]
      exact hp
  exact sub_eq_zero.mp (congrFun hu 0)

/-- Equilibrium ray in a steady metric. -/
structure Equilibrium (g : Met) (K : Set (V 3)) (e : Phase) : Prop
    extends Trapped g K e where
  steady : ∀ t, shift t g = g
  stable_phase : ∀ t, pRay g 0 e t = e

private lemma proportional {f : ℝ → ℝ} (hc : Continuous f)
    (ha : ∀ s t, f (s + t) = f s + f t) (hP : 0 < P) (t : ℝ) :
    f t = t / P * f P := by
  have hx := map_real_smul (AddMonoidHom.mk' f ha) hc (t / P) P
  rwa [smul_eq_mul, div_mul_cancel₀ _ hP.ne'] at hx

namespace Equilibrium

variable (h : Equilibrium g K e)
include h

lemma root (t : ℝ) : Root g t K e := ⟨h.toTrapped, h.stable_phase t⟩

lemma log_mult (hP : 0 < P) (t : ℝ) :
    Real.log (mult g 0 e t) = t / P * Real.log (mult g 0 e P) := by
  have hn (s) := (h.goes s).mult_pos.ne'
  refine proportional (h.m_cont.log hn) ?_ hP t
  intro s t
  rw [(h.root t).mult_add (h.steady t), mul_comm, Real.log_mul (hn s) (hn t)]

lemma lt (hm : mult g 0 e P < 1) (hP : 0 < P) (hQ : 0 < Q) :
    mult g 0 e Q < 1 := by
  rw [← Real.log_neg_iff (h.goes Q).mult_pos, h.log_mult hP]
  exact mul_neg_of_pos_of_neg (div_pos hQ hP) (Real.log_neg (h.goes P).mult_pos hm)

lemma eq_one (hm : mult g 0 e P = 1) (hP : 0 < P) (t : ℝ) : mult g 0 e t = 1 := by
  rw [← Real.exp_log (h.goes t).mult_pos, h.log_mult hP, hm, Real.log_one, mul_zero, Real.exp_zero]

lemma up (hu : Up g P K e) (hP : 0 < P) (hQ : 0 < Q) : Up g Q K e := by
  refine ⟨h.root Q, ?_⟩
  rcases hu.le.lt_or_eq with hm|hm
  · exact (h.lt hm hP hQ).le
  · exact (h.eq_one hm hP Q).le

lemma side (hs : HyperSide g P e) (hQ : 0 < Q) : HyperSide g Q e :=
  hs.change_period (h.root P) (h.steady P) (h.root Q) (h.steady Q) hQ.ne'

lemma center (hc : Center g P e v) (hm : mult g 0 e P = 1) (hs : HyperSide g P e)
    (hP : 0 < P) (hQ : 0 < Q) : Center g Q e v := by
  have hm' := h.eq_one hm hP
  have hv (t) : dProjective g e t v = v := by
    have he : dProjective g e P v = v := hc.fixed
    refine hs.fixed_unique ?_ he ?_
    · rw [← (h.root t).dp_add (h.steady t), add_comm, (h.root P).dp_add (h.steady P), he]
    · rw [(h.root t).taut_d, hm', one_mul]
  have hd : dContactFactor g e Q v = Q / P * dContactFactor g e P v := by
    refine proportional (h.dm_cont.clm_apply continuous_const) ?_ hP Q
    intro s t
    rw [(h.root t).dm_add (h.steady t), hv, hm', hm', one_mul, one_mul]
  refine ⟨hc.pair, hv Q, ?_⟩
  change dContactFactor g e Q v < 0
  rw [hd]
  exact mul_neg_of_pos_of_neg (div_pos hQ hP) hc.sign

end Equilibrium

lemma Tangency.equilibrium (h : Tangency g P K e) (hs : ∀ t, shift t g = g) :
    Equilibrium g K e :=
  ⟨h.toTrapped, hs, fun t => h.uniq _ (by simpa only [hs t] using h.shifted_impl t)⟩

lemma Tangency.change_period (h : Tangency g P K e) (hs : ∀ t, shift t g = g)
    (hP : 0 < P) (hQ : 0 < Q) : Tangency g Q K e := by
  have he := h.equilibrium hs
  obtain ⟨v, hv⟩ := h.center
  exact ⟨he.up h.toUp hP hQ, h.enclosed, he.eq_one h.neutral hP Q, he.side h.side hQ,
    ⟨v, he.center hv h.neutral h.side hP hQ⟩, h.uniq⟩

/-! ## Hyperbolicity -/

private lemma taut_cont : Continuous (Function.uncurry taut) := by
  change Continuous (fun z : Phase × Phase => z.1.2 ⬝ᵥ z.2.1)
  fun_prop

/-- If the multiplier is strictly less than one, side hyperbolicity
precludes bounded orbits altogether (the contact quotient contracts). -/
lemma HyperSide.full (h : HyperSide g P e) (hr : Root g P K e)
    (hm : mult g 0 e P < 1)
    (u : ℤ → Phase) (hu : ∀ i, u (i + 1) = dProjective g e P (u i))
    (hb : ∃ C, ∀ i, ‖u i‖ ≤ C) : u = 0 := by
  refine h u hu (fun i => ?_) hb
  obtain ⟨C, hC⟩ := hb
  have hc : Continuous (taut e) :=
    taut_cont.comp (continuous_const.prodMk continuous_id)
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : Phase) C).exists_bound_of_continuousOn
    hc.continuousOn
  have hbd : BddAbove (range (fun j => |taut e (u j)|)) :=
    ⟨D, forall_mem_range.mpr fun j => hD _ (by simpa using hC j)⟩
  let S := ⨆ j, |taut e (u j)|
  by_contra hi
  have hp : 0 < S := lt_of_lt_of_le (abs_pos.mpr hi) (le_ciSup hbd i)
  refine not_lt_of_ge (a := S) ?_ (mul_lt_of_lt_one_left hp hm)
  refine ciSup_le fun j => ?_
  have hj : u j = dProjective g e P (u (j - 1)) := by
    simpa only [sub_add_cancel] using hu (j - 1)
  rw [hj, hr.taut_d, abs_mul, abs_of_pos (hr.goes P).mult_pos]
  exact mul_le_mul_of_nonneg_left (le_ciSup hbd _) (hr.goes P).mult_pos.le

private lemma bad_bounded (h : ¬ HyperSide g P e) :
    ∃ u : ℤ → Phase, (∀ i, u (i + 1) = dProjective g e P (u i)) ∧
      (∀ i, taut e (u i) = 0) ∧ (∀ i, ‖u i‖ ≤ 1) ∧ 1/2 ≤ ‖u 0‖ := by
  unfold HyperSide at h
  push Not at h
  obtain ⟨u, hu, ht, ⟨C, hC⟩, hn⟩ := h
  change ∀ i, u (i + 1) = dProjective g e P (u i) at hu
  let S := ⨆ i, ‖u i‖
  have hs (i) : ‖u i‖ ≤ S := le_ciSup ⟨C, forall_mem_range.mpr hC⟩ i
  have hp : 0 < S := by
    by_contra! hn'
    exact hn (funext fun i => norm_le_zero_iff.mp ((hs i).trans hn'))
  obtain ⟨j, hj⟩ := exists_lt_of_lt_ciSup (half_lt_self hp)
  refine ⟨fun i => S⁻¹ • u (j + i), fun i => ?_, fun i => ?_, fun i => ?_, ?_⟩
  all_goals dsimp only
  · rw [← add_assoc, hu, map_smul]
  · rw [taut, Prod.smul_fst, dotProduct_smul, ← taut, ht, smul_zero]
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg hp.le, inv_mul_le_iff₀ hp, mul_one]
    exact hs _
  · rw [add_zero, norm_smul, norm_inv, Real.norm_of_nonneg hp.le, le_inv_mul_iff₀ hp,
      ← mul_div_assoc, mul_one]
    exact hj.le

/-- Openness of side hyperbolicity expressed as a stability lemma. -/
lemma HyperSide.persists (h : HyperSide g P e) {gi : Hy Met} {ei : Hy Phase}
    (he : Near (𝓝 e) ei)
    (hd : Near (𝓝 (dProjective g e P)) (dProjective gi ei P)) :
    Ev (HyperSide gi P ei) := by
  by_contra hn
  obtain ⟨u, hu⟩ := ev_exists.mp ((ev_not.mpr hn).mono fun hn => bad_bounded hn)
  choose u₀ ht using fun i => exists_near_of_norm_le (hu.mono fun h => h.2.2.1 i)
  have heq : u₀ = 0 := by
    refine h u₀ ?_ ?_ ⟨1, ?_⟩
    · exact fun i => (ht _).eq_of_eq (hd.clm_apply (ht i)) (hu.mono fun h => h.1 i)
    · exact fun i => ((he.prodMk (ht i)).map_nhds taut_cont.continuousAt).eq_of_const
        (hu.mono fun h => h.2.1 i)
    · exact fun i => (ht i).norm.le (.const _) (hu.mono fun h => h.2.2.1 i)
  subst u₀
  have hz := (Near.const _).le (ht 0).norm (hu.mono fun h => h.2.2.2)
  norm_num at hz

/-! ## Stability of splitting -/

namespace Limits
open SmoothBranching.Extensions

lemma invertible_of_kernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : E →L[ℝ] E) (h : ∀ v, L v = 0 → v = 0) : L.IsInvertible := by
  have hi : Function.Injective L.toLinearMap := (injective_iff_map_eq_zero L).mpr h
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap
    ⟨hi, L.toLinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv, rfl⟩

private def defect (g : Met) (P : ℝ) (e : Phase) : Phase := pRay g 0 e P - e

private lemma invertible_defect (h : Trapped g K e) :
    (fderiv ℝ (defect g P) e).IsInvertible ↔
      ∀ v, phaseD (pRay g) 0 e P v = v → v = 0 := by
  rw [show fderiv ℝ (defect g P) e = _ from ((h.p_hfd P).sub (hasFDerivAt_id e)).fderiv]
  constructor
  · intro hd v hv
    apply hd.injective
    rw [map_zero]
    exact sub_eq_zero.mpr hv
  · exact fun hd => invertible_of_kernel _ fun v hv => hd v (sub_eq_zero.mp hv)

variable {gi : Hy Met} {ei : Hy Phase} {U : Set (V 4)}

lemma ev_through (hg : Lite uf @gi g U) (hU : cage K ⊆ U)
    (h : Through g (cage (interior K)) 0 e P) (he : Near (𝓝 e) ei) :
    Ev (Through gi (cage (interior K)) 0 ei P) := by
  have hs := (cage_subset interior_subset).trans hU
  have hl : Ev (Lives gi 0 ei P) :=
    ((Near.const 0).prodMk (he.prodMk (.const P))).index_pair.ev
      (hg.lives (0,e,P) (h.mono hs))
  have hm : Ev (∀ t ∈ uIcc 0 P, tx t (ray gi 0 ei t).1 ∈ cage (interior K)) := by
    refine ev_forall.mpr (fun ti => ev_imp.mpr (fun hti => ?_))
    obtain ⟨t, ht, hn⟩ := isCompact_uIcc.exists_near hti
    have hh := (near_ray hg ((h.sub ht).mono hs) (.const 0) he hn).fst.open isOpen_interior
      ((cage_tx ..).mp (h.mem t ht))
    exact hh.mono fun hh => (cage_tx ..).mpr hh
  exact (hl.and hm).mono fun ⟨hl, hm⟩ => ⟨hl, hm⟩

lemma projective (hg : Weak uf @gi (fun _ => Corr.unit) g U) (h : Through g U 0 e P) :
    TendsCAt 1 uf (fun _ z => pRay gi 0 z P) (fun z => pRay g 0 z P) e := by
  have hc : ContDiffAt ℝ 1 (fun z => ((0 : ℝ), z, P)) e := by fun_prop
  exact hc.tendsCAt.andThen (hg.proj (0,e,P) h)

lemma up_near (hK : IsCompact K) (hU : cage K ⊆ U)
    (hg : Lite uf @gi g U) (hx : Crossing g P K) (hu : Up g P K e)
    (h : Ev (Up gi P K ei)) : Near (𝓝 e) ei := by
  obtain ⟨_, hu', hn⟩ := up_limit hK hU hg h
  rwa [hx.unique_up hu hu']

lemma split (hK : IsCompact K) (hU : cage K ⊆ U)
    (hg : Weak uf @gi (fun _ => Corr.unit) g U)
    (h : Split g P K e) (hP : 0 < P) (hp : Ev (shift P gi = gi)) :
    Ev (∃ ei, Split gi P K ei) := by
  have ht := (h.stays P).mono hU
  have hc : TendsCAt 1 uf (fun _ => defect gi P) (defect g P) e :=
    (projective hg ht).sub tendsCAt_id
  have hd := (invertible_defect h.toTrapped).mpr h.simple
  have hz : defect g P e = 0 := sub_eq_zero.mpr h.fixed
  obtain ⟨fi, f, hf, hl, hl₀, hr, -⟩ := hc.exists_inverse le_rfl hd
  have hf₀ : f 0 = e := hz ▸ hl₀.self_of_nhds
  rw [hz] at hf hr
  let ei : Hy Phase := fi inferInstance 0
  have he : Near (𝓝 e) ei := hf₀ ▸ hf.near (.const 0)
  have hz' : Ev (defect gi P ei = 0) := (Near.const 0).index_pair.ev hr
  have hd' : Ev ((fderiv ℝ (defect gi P) ei).IsInvertible) :=
    he.index_pair.ev (hc.eventually_invertible le_rfl hd)
  have ht' := ev_through hg.toLite hU (h.enclosed.stays P) he
  have hm := (near_mult hg.toLite ht (.const 0) he (.const P)).ev_lt (.const 1) h.lt
  have hu : Ev (∀ y, Up gi P K y → y = ei) := by
    refine ev_forall.mpr (fun y => ev_imp.mpr (fun hy => ?_))
    have hn := up_near hK hU hg.toLite (.inr (.inl ⟨_, h⟩)) h.toUp hy
    have hl' : Ev (fi inferInstance (defect gi P y) = y) := hn.index_pair.ev hl
    refine (hl'.and hy).mono fun ⟨hl', hy⟩ => ?_
    have : defect gi P y = 0 := sub_eq_zero.mpr hy.fixed
    rw [this] at hl'
    exact hl'.symm
  filter_upwards [hp, hz', hd', ht', hm, hu] with _ hp hz' hd' ht' hm hu
  have hr' := root_shot hP hp ht' (sub_eq_zero.mp hz')
  have hu' := (Up.mk hr' hm.le).within interior_subset
  exact ⟨_, hu', hr'.toTrapped, hm, (invertible_defect hu'.toTrapped).mp hd', hu⟩

end Limits

/-! ## Cyclic tracking

Away from tangency we also have to continue split upper roots around
slow cycles, for instance to approach the pin along an access path. A
single-period persistence lemma like `Limits.split` is not enough for this:
the period can grow arbitrarily large, and we have only weak comparisons
on windows.

For this we need a cyclic implicit-function argument for a system of maps
(the intended application being one-step projective flows, in corrected
variables). We give it in the language of the weak comparison results:
each seam has a limiting system (`f` with fixed point `x`); the maps on
the cycle, near that seam, tend to `f` in C¹ at x, and a guide on the
cycle tends to `x`. The only required nondegeneracy is no bounded
two-sided orbit for the limiting linearization.

This is simpler than the tangent case, which has its own cyclic
arguments. Here we can work simultaneously at all the seams with
standard IFT estimates. The essential point is that there is a
uniform bound for the inverse of the linearized *cyclic* system:
if not, take vectors of max-norm 1 with tiny residual and pass to
a two-sided limit about a seam attaining the maximum.
-/

namespace Tracking

open Metric
open scoped NNReal

def Chain {E : Type*} (n : ℕ) (F : ℤ → E → E) (u : ℤ → E) : Prop :=
  Function.Periodic u (n : ℤ) ∧ ∀ i, u (i + 1) = F i (u i)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma quant_ift [FiniteDimensional ℝ E]
    {f : E → E} {L : E →L[ℝ] E} {r δ : ℝ} {c : ℝ≥0} {x : E}
    (hc : (c : ℝ) < δ) (hr : 0 ≤ r) (low : ∀ v, ‖v‖ = 1 → δ ≤ ‖L v‖)
    (ha : ApproximatesLinearOn f L (closedBall x r) c)
    (hx : ‖f x‖ ≤ (δ - c) * r) :
    ∃! y, y ∈ closedBall x r ∧ f y = 0 := by
  have hp : 0 < δ := lt_of_le_of_lt c.coe_nonneg hc
  have hb (v : E) : ‖v‖ ≤ δ⁻¹ * ‖L v‖ := by
    obtain rfl | hn := eq_or_ne v 0
    · simp
    have hv := norm_pos_iff.mpr hn
    have := low (‖v‖⁻¹ • v)
      (by rw [norm_smul, norm_inv, Real.norm_of_nonneg hv.le, inv_mul_cancel₀ hv.ne'])
    rw [map_smul, norm_smul, norm_inv, Real.norm_of_nonneg hv.le,
      le_inv_mul_iff₀ hv, mul_comm] at this
    exact (le_inv_mul_iff₀ hp).mpr this
  obtain ⟨A, rfl⟩ := Limits.invertible_of_kernel L (fun v hv =>
    norm_le_zero_iff.mp (by simpa [hv] using hb v))
  rcases A.subsingleton_or_nnnorm_symm_pos with h|h
  · exact ⟨x, ⟨mem_closedBall_self hr, Subsingleton.elim _ _⟩,
      fun _ _ => Subsingleton.elim _ _⟩
  have hb' : δ ≤ ‖A.symm.toContinuousLinearMap‖⁻¹ := by
    rw [← inv_inv δ]
    refine inv_anti₀ (NNReal.coe_pos.mpr h) ?_
    refine A.symm.toContinuousLinearMap.opNorm_le_bound (inv_nonneg.mpr hp.le) fun v => ?_
    simpa using hb (A.symm v)
  have hz : (0:E) ∈ closedBall (f x) ((‖A.symm.toContinuousLinearMap‖⁻¹ - c) * r) := by
    rw [mem_closedBall, dist_zero_left]
    exact hx.trans (mul_le_mul_of_nonneg_right (sub_le_sub hb' le_rfl) hr)
  obtain ⟨y, hy, he⟩ := ha.surjOn_closedBall_of_nonlinearRightInverse
    A.toNonlinearRightInverse hr Subset.rfl hz
  refine ⟨y, ⟨hy, he⟩, fun z hz => ha.injOn (.inr ?_) hz.1 hy (hz.2.trans he.symm)⟩
  rw [← NNReal.coe_lt_coe, NNReal.coe_inv]
  exact hc.trans_le hb'

private def lower {ι : Type*} (s : ι → ι) (A : ι → E →L[ℝ] E) (δ : ℝ) : Prop :=
  ∀ u : ι → E, (∀ i, ‖u i‖ ≤ 1) → (∀ i, ‖A i (u i) - u (s i)‖ ≤ δ) → ∀ i, ‖u i‖ < 1

private lemma finite_ift [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    {s : ι → ι} {F : ι → E → E} {x : ι → E} {A : ι → E →L[ℝ] E}
    {r δ : ℝ} {c : ℝ≥0} (hc : (c : ℝ) < δ) (hr : 0 ≤ r)
    (hl : lower s A δ)
    (ha : ∀ i, ApproximatesLinearOn (F i) (A i) (closedBall (x i) r) c)
    (hx : ∀ i, ‖F i (x i) - x (s i)‖ ≤ (δ - c) * r) :
    ∃! u : ι → E, (∀ i, u (s i) = F i (u i)) ∧ (∀ i, dist (u i) (x i) ≤ r) := by
  let p : ι → (ι → E) →L[ℝ] E := ContinuousLinearMap.proj
  let L : (ι → E) →L[ℝ] (ι → E) :=
    ContinuousLinearMap.pi (fun i => (A i).comp (p i) - p (s i))
  let f (u : ι → E) (i : ι) := F i (u i) - u (s i)
  have hl' (u) (hu : ‖u‖ = 1) : δ ≤ ‖L u‖ := by
    by_contra! hn
    have : ‖u‖ < 1 := (pi_norm_lt_iff one_pos).mpr
      (hl u ((pi_norm_le_iff_of_nonneg zero_le_one).mp hu.le)
        (fun i => (norm_le_pi_norm (L u) i).trans hn.le))
    exact this.ne hu
  have ha' : ApproximatesLinearOn f L (closedBall x r) c := by
    intro u hu v hv
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg c.coe_nonneg (norm_nonneg _))).mpr fun i => ?_
    change ‖(F i (u i) - u (s i)) - (F i (v i) - v (s i)) -
      (A i (u i - v i) - (u (s i) - v (s i)))‖ ≤ _
    rw [sub_sub_sub_comm (F i (u i)) (u (s i)), sub_sub_sub_cancel_right]
    refine (ha i _ ((dist_pi_le_iff hr).mp hu i) _ ((dist_pi_le_iff hr).mp hv i)).trans ?_
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (u-v) i) c.coe_nonneg
  obtain ⟨u, ⟨hu, hfu⟩, hz⟩ := quant_ift hc hr hl' ha'
    ((pi_norm_le_iff_of_nonneg (mul_nonneg (sub_nonneg.mpr hc.le) hr)).mpr hx)
  refine ⟨u, ⟨fun i => (sub_eq_zero.mp (congrFun hfu i)).symm, (dist_pi_le_iff hr).mp hu⟩, ?_⟩
  rintro v ⟨hv, hv'⟩
  exact hz v ⟨(dist_pi_le_iff hr).mpr hv', funext fun i => sub_eq_zero.mpr (hv i).symm⟩

variable {n : ℕ}

private lemma factor {α : Type*} {f : ℤ → α} (h : Function.Periodic f (n : ℤ)) :
    ∃ g : ZMod n → α, ∀ i : ℤ, g i = f i := by
  choose j hj using ZMod.intCast_surjective (n := n)
  refine ⟨fun a => f (j a), fun i => ?_⟩
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (hj (i : ZMod n)).symm
  have he : j i = i + k • (n : ℤ) := by rw [smul_eq_mul, mul_comm, ← hk, add_sub_cancel]
  show f (j i) = _
  rw [he, h.zsmul k]

private lemma cyclic_ift [FiniteDimensional ℝ E]
    {F : ℤ → E → E} {x : ℤ → E}
    (hn : 0 < n) (hF : Function.Periodic F (n : ℤ)) (hp : Function.Periodic x (n : ℤ))
    {r δ : ℝ} {c : ℝ≥0} (hc : (c : ℝ) < δ) (hr : 0 ≤ r)
    (hl : lower (· + 1) (fun i => fderiv ℝ (F i) (x i)) δ)
    (ha : ∀ i, ApproximatesLinearOn (F i) (fderiv ℝ (F i) (x i)) (closedBall (x i) r) c)
    (hx : ∀ i, ‖F i (x i) - x (i + 1)‖ ≤ (δ - c) * r) :
    ∃! u : ℤ → E, Chain n F u ∧ (∀ i, dist (u i) (x i) ≤ r) := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨G, hG⟩ := factor hF
  obtain ⟨y, hy⟩ := factor hp
  have hs (i : ℤ) : (i : ZMod n) + 1 = ((i + 1 : ℤ) : ZMod n) := by simp
  have hl' : lower (· + 1) (fun i => fderiv ℝ (G i) (y i)) δ := by
    intro u hu hru t
    obtain ⟨j, rfl⟩ := ZMod.intCast_surjective t
    refine hl (fun i => u i) (fun i => hu _) (fun i => ?_) j
    simpa only [hG, hy, hs] using hru i
  obtain ⟨w, ⟨hw, hwd⟩, hz⟩ := finite_ift (F := G) (x := y) hc hr hl'
    (ZMod.intCast_surjective.forall.mpr (fun i => by rw [hG, hy]; exact ha i))
    (ZMod.intCast_surjective.forall.mpr (fun i => by rw [hG, hy, hs, hy]; exact hx i))
  refine ⟨fun i => w i, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro i
    simp
  · intro i
    simpa only [hs, hG] using hw i
  · intro i
    simpa only [hy] using hwd i
  · rintro u ⟨⟨hup, hu⟩, hud⟩
    obtain ⟨v, hv⟩ := factor hup
    have he : v = w := hz _ ⟨
      ZMod.intCast_surjective.forall.mpr (fun i => by rw [hs, hv, hG, hv]; exact hu i),
      ZMod.intCast_surjective.forall.mpr (fun i => by rw [hv, hy]; exact hud i)⟩
    cases he
    exact funext fun i => (hv i).symm

lemma underspill (p : Hy (ℝ → Prop)) (h : ∀ r : Hy ℝ, Near (𝓝 0) r → Ev (p r)) :
    ∃ r : ℝ, 0 < r ∧ Ev (p r) := by
  obtain ⟨s, hs, hp⟩ := exists_set_of_near p h
  obtain ⟨r, hr, hr'⟩ := (show (Ioi 0 ∩ s).Nonempty from
    Filter.nonempty_of_mem (f := 𝓝[>] (0 : ℝ))
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hs)))
  exact ⟨r, hr, hp.mono fun hp => hp r hr'⟩

/-- Hyperfinite systems with hyperbolic frozen limits. -/
structure Cycle (n : Hy ℕ) (F : Hy (ℤ → E → E)) (x : Hy (ℤ → E)) : Prop where
  pos : Ev (0 < n)
  period : Ev (Function.Periodic F (n : ℤ))
  guide : Ev (Function.Periodic x (n : ℤ))
  frozen (i : Hy ℤ) : ∃ f : E → E, ∃ y : E,
    f y = y ∧
    (∀ u : ℤ → E, (∀ j, u (j+1) = fderiv ℝ f y (u j)) → (∃ B, ∀ j, ‖u j‖ ≤ B) → u = 0) ∧
    ∀ j : ℤ, Near (𝓝 y) (x (i+j)) ∧ TendsCAt 1 uf (fun _ => F (i+j)) f y

namespace Cycle

variable {n : Hy ℕ} {F : Hy (ℤ → E → E)} {x : Hy (ℤ → E)} (h : Cycle n F x)
include h

private lemma lin_bound [FiniteDimensional ℝ E] :
    ∃ δ : ℝ, 0 < δ ∧ Ev (lower (· + 1) (fun i => fderiv ℝ (F i) (x i)) δ) := by
  apply underspill (fun δ => lower (· + 1) (fun i => fderiv ℝ (F i) (x i)) δ)
  intro δ hδ
  refine ev_forall.mpr (fun v => ev_imp.mpr (fun hv => ev_imp.mpr
    (fun hr => ev_forall.mpr (fun i => ?_))))
  obtain ⟨f, y, -, hno, hs⟩ := h.frozen i
  choose u hu using fun j : ℤ => exists_near_of_norm_le (hv.all (i + j))
  have he : u = 0 := by
    refine hno _ ?_ ⟨1, fun j => (hu j).norm.le (.const _) (hv.all _)⟩
    intro j
    obtain ⟨hx, hf⟩ := hs j
    have hd := (hf.fderiv_right (m := 0) (by simp)).near hx
    refine (sub_eq_zero.mp (norm_le_zero_iff.mp
      (((hd.clm_apply (hu j)).sub (hu (j+1))).norm.le hδ ?_))).symm
    simpa only [add_assoc] using hr.all (i + j)
  subst u
  simpa only [add_zero] using (hu 0).norm.ev_lt (.const 1) (by simp)

private lemma approx {c : ℝ≥0} (hc : 0 < (c : ℝ)) :
    ∃ r : ℝ, 0 < r ∧ Ev (∀ i, ApproximatesLinearOn (F i)
      (fderiv ℝ (F i) (x i)) (closedBall (x i) r) c) := by
  apply underspill (fun r => ∀ i, ApproximatesLinearOn (F i)
    (fderiv ℝ (F i) (x i)) (closedBall (x i) r) c)
  intro r hr
  refine ev_forall.mpr (fun i => ?_)
  obtain ⟨f, y, -, -, hs⟩ := h.frozen i
  specialize hs 0
  simp only [add_zero] at hs
  have hb : Ev (∀ z ∈ closedBall (x i) r, DifferentiableAt ℝ (F i) z ∧
      ‖fderiv ℝ (F i) z - fderiv ℝ (F i) (x i)‖ ≤ c) := by
    refine ev_forall.mpr (fun z => ev_imp.mpr (fun hz => ?_))
    have hn : Near (𝓝 y) z := by
      apply hs.1.trans_dist
      refine squeeze_zero' ?_ ?_ hr.tendsto
      · exact .of_forall fun _ => dist_nonneg
      · filter_upwards [hz] with _ hz
        exact (dist_comm ..).trans_le hz
    have he := hs.2.fderiv_right (m := 0) (by simp)
    exact ((hs.2.ev_contDiffAt hn (by decide)).mono fun h => h.differentiableAt one_ne_zero).and
      ((((he.near hn).sub (he.near hs.1)).norm.ev_lt (.const (c : ℝ))
        (by simpa only [sub_self, norm_zero] using hc)).mono fun h => h.le)
  exact hb.mono fun hb _ hz _ hw =>
    Convex.norm_image_sub_le_of_norm_fderiv_le'
      (fun _ hu => (hb _ hu).1) (fun _ hu => (hb _ hu).2) (convex_closedBall ..) hw hz

variable [FiniteDimensional ℝ E]

private lemma all_small :
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → r ≤ R →
      Ev (∃! u, Chain n F u ∧ ∀ i, dist (u i) (x i) ≤ r) := by
  obtain ⟨δ, hδ, hl⟩ := h.lin_bound
  let c : ℝ≥0 := ⟨δ/2, (half_pos hδ).le⟩
  have hc : (c : ℝ) < δ := half_lt_self hδ
  obtain ⟨R, hR, ha⟩ := h.approx (c := c) (half_pos hδ)
  refine ⟨R, hR, fun r hr hr' => ?_⟩
  have hx : Ev (∀ i, ‖F i (x i) - x (i + 1)‖ ≤ (δ - c) * r) := by
    refine ev_forall.mpr (fun i => ?_)
    obtain ⟨f, y, hfy, -, hs⟩ := h.frozen i
    have ht := hs 0
    simp only [add_zero] at ht
    refine ((((ht.2.near ht.1).sub (hs 1).1).norm.ev_lt (.const ((δ - c) * r)) ?_)).mono
      fun h => h.le
    rw [hfy, sub_self, norm_zero]
    exact mul_pos (sub_pos.mpr hc) hr
  filter_upwards [h.pos, h.period, h.guide, hl, ha, hx] with _ hn hp hg hl ha hx
  exact cyclic_ift hn hp hg hc hr.le hl
    (fun i => (ha i).mono_set (closedBall_subset_closedBall hr')) hx

lemma shadow :
    ∃ u : Hy (ℤ → E), Ev (Chain n F u) ∧ ∀ i : Hy ℤ, Near (𝓝 0) (dist (u i) (x i)) := by
  obtain ⟨R, hR, hs⟩ := h.all_small
  obtain ⟨u, hu⟩ := ev_exists.mp ((hs R hR le_rfl).mono fun h => h.exists)
  refine ⟨u, hu.left, fun i => ?_⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hu, hs R hR le_rfl,
      hs (min (ε/2) R) (lt_min (half_pos hε) hR) (min_le_right ..)]
    with _ hu hb hsmaller
  obtain ⟨v, hv, hv'⟩ := hsmaller.exists
  have he := hb.unique hu (y₂ := v) ⟨hv, fun j => (hv' j).trans (min_le_right ..)⟩
  change dist (dist (u i) (x i)) 0 < _
  rw [he, Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg]
  exact ((hv' i).trans (min_le_left ..)).trans_lt (half_lt_self hε)

lemma unique {u v : Hy (ℤ → E)} (hu : Ev (Chain n F u)) (hv : Ev (Chain n F v))
    (hux : ∀ i : Hy ℤ, Near (𝓝 0) (dist (u i) (x i)))
    (hvx : ∀ i : Hy ℤ, Near (𝓝 0) (dist (v i) (x i))) : Ev (u = v) := by
  obtain ⟨R, hR, hs⟩ := h.all_small
  have hu' : Ev (∀ i, dist (u i) (x i) ≤ R) :=
    ev_forall.mpr fun i => ((hux i).ev_lt (.const R) hR).mono fun h => h.le
  have hv' : Ev (∀ i, dist (v i) (x i) ≤ R) :=
    ev_forall.mpr fun i => ((hvx i).ev_lt (.const R) hR).mono fun h => h.le
  filter_upwards [hs R hR le_rfl, hu.and hu', hv.and hv'] with _ hs hu hv
  exact hs.unique hu hv

end Cycle
end Tracking

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin
