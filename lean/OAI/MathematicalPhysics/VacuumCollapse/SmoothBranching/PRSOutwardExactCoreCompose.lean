module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CylLocUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Composition in integer H on the cylinder

For the PRS chamber argument, in dimension four. Orders are fixed
standard. `h4` is the uniformly local Sobolev gauge indexed by naturals
(the same as `Render.hLoc` with indices cast).

We provide convenient notation and calculus on top.
In particular
* `Ultra.GBound.h4_comp` estimates composition (Nemytskii operator)
  using jets **at values in the punctured range**.
* We combine this with mean value for gauges (via Hahn-Banach)
  to also estimate differences (`Steep.diff`) and give strict derivative
  control uniformly in a halo of the initial field (`Steep.strict`).

These statements work with any budget (e.g. polynomial losses).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped FilterAll

open Cyl Micro Ultra Set Function Filter Topology
open scoped FastInstances FastInstances.Normed
attribute [local instance 1002] Pi.addCommGroup Pi.addCommMonoid Pi.module

/-! ## Mean value -/

variable {B : Budget} {R : Hy ℝ → Hy ℝ → Prop} {a : Hy ℝ}

namespace PRS.Outward.Exact

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

theorem gauge_mvt {p : Gauge E} (hp : p.Valid) {r : ℝ} (hc : IsClosed {x | p x r})
    {f : ℝ → E} (f' : ℝ → E)
    (hd : ∀ t ∈ Icc 0 1, Tendsto (slope f t) (𝓝[≠] t) (𝓝 (f' t)))
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, p (f' t) r) :
    p (f 1 - f 0) r := by
  have hs : Convex ℝ {x | p x r} := by
    intro x hx y hy a b ha hb h
    simpa only [mem_ofPred, abs_of_nonneg ha, abs_of_nonneg hb, ← add_mul, h, one_mul]
      using hp.add (hp.smul a hx) (hp.smul b hy)
  by_contra hn
  obtain ⟨L, _, hs, ht⟩ := geometric_hahn_banach_closed_point hs hc hn
  have hf (t) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt (L ∘ f) (L (f' t)) t := by
    refine hasDerivAt_iff_tendsto_slope.mpr
      (((L.continuous.tendsto _).comp (hd t ht)).congr' (.of_forall fun u => ?_))
    simp only [comp_apply, slope_def_module, map_smul, map_sub]
  obtain ⟨t, hm, he⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (fun t h => (hf t h).continuousAt.continuousWithinAt)
    (fun t h => hf t (Ioo_subset_Icc_self h))
  apply (hs _ (hb t (Ioo_subset_Icc_self hm))).trans ht |>.ne
  simpa only [comp_apply, sub_zero, div_one, map_sub] using he

theorem gauge_mvt_gbound [GRel R B] {p : Hy (Gauge E)}
    (hp : EvValid p) (hc : Ev (∀ r, IsClosed {x | p x r}))
    {f : Hy (ℝ → E)} (f' : Hy (ℝ → E))
    (hd : Ev (∀ t ∈ Icc 0 1, Tendsto (slope f t) (𝓝[≠] t) (𝓝 (f' t))))
    (hb : ∀ t : Hy ℝ, Ev (t ∈ Icc 0 1) → GBound R p (f' t) a) :
    GBound R p (f 1 - f 0) a := by
  obtain ⟨r, hr, _, hb⟩ := hp.uniform_const (· ∈ Icc 0 1) f' a hb
  refine ⟨r, ?_, hr⟩
  exact filter_all _ => gauge_mvt ¡hp ((¡hc) _) f' ¡hd ¡hb

end

theorem slope_pi {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ι → E} {t : ℝ} {y : ι → E}
    (h : ∀ i, HasDerivAt (fun t => f t i) (y i) t) :
    Tendsto (slope f t) (𝓝[≠] t) (𝓝 y) :=
  tendsto_pi_nhds.mpr fun i => (h i).tendsto_slope

/-! ## Four-dimensional cylindrical H -/

abbrev h4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℕ) : Gauge (V 4 → E) :=
  loc (sob s)

/-- Nemytskii operator. -/
def brew {E F : Type*} [Zero F] (F₀ : E → F) (f : V 4 → E) :=
  puncture (fun x => F₀ (f x))

theorem h4_ev {s : Hy ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    EvValid (h4 (E := E) s) :=
  loc_evValid _

theorem frac4 {s : ℕ} (hs : 4 ≤ s) : ((4 : ℕ) : ℝ) / 2 < (s : ℝ) :=
  lt_of_lt_of_le (by norm_num) (Nat.cast_le.mpr hs)

theorem frac4_gap {s k : ℕ} (h : k + 3 ≤ s) :
    (k : ℝ) + ((4 : ℕ) : ℝ) / 2 < s :=
  lt_of_lt_of_le (by rw [Nat.cast_add]; exact add_lt_add_right (by norm_num) _) (Nat.cast_le.mpr h)

end PRS.Outward.Exact

open PRS.Outward.Exact

variable {s : ℕ} {E F G : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {f g : Hy (V 4 → E)}

namespace Ultra.GBound

attribute [local irreducible] GBound

theorem h4_lower (h : GBound R (h4 s) f a) {t : ℕ} (ht : t ≤ s) :
    GBound R (h4 t) f a :=
  h.loc_of_le (Nat.cast_le.mpr ht)

theorem h4_neg (h : GBound R (h4 s) f a) : GBound R (h4 s) (-f) a :=
  h4_ev.neg h

section

variable [hr : GRel R B]
include hr

theorem h4_zero : GBound R (h4 (E := E) s) 0 a :=
  h4_ev.zero

theorem h4_add (hf : GBound R (h4 s) f a) (hg : GBound R (h4 s) g a) :
    GBound R (h4 s) (f + g) a :=
  h4_ev.add hf hg

theorem h4_sub (hf : GBound R (h4 s) f a) (hg : GBound R (h4 s) g a) :
    GBound R (h4 s) (f - g) a :=
  h4_ev.sub hf hg

theorem h4_smul (hf : GBound R (h4 s) f a) {t : Hy ℝ} (ht : t ≲[B] 1) :
    GBound R (h4 s) (t • f) a := by
  simpa only [one_mul] using h4_ev.smul ht hf

end

section

variable [FiniteDimensional ℝ E]

theorem h4_isCd (h : GBound R (h4 s) f a) {k : ℕ} (hk : k + 3 ≤ s) :
    Ev (IsCd k f) :=
  h.loc_isCd (frac4_gap hk)

theorem h4_c1 (h : GBound R (h4 s) f a) (hs : 4 ≤ s) :
    Ev (IsCd 1 f) := by
  simpa only [Nat.cast_one] using h.h4_isCd (k := 1) hs

variable [hr : GRel R B]
include hr

theorem h4_cd (h : GBound R (h4 s) f a) {k : ℕ} (hk : k + 3 ≤ s) :
    GBound R (cdGauge k) f a :=
  h.loc_cd (frac4_gap hk)

theorem h4_eval (h : GBound R (h4 s) f a) (hs : 4 ≤ s) (x : Hy (V 4)) :
    R ‖f x‖ a :=
  h.loc_eval (frac4 hs) x

variable [DilationAPI]

theorem h4_rpd (h : GBound R (h4 (s + 1)) f a) (hs : 3 ≤ s) (i : Fin 4) :
    GBound R (h4 s) (rpd i f) a := by
  simpa only [h4, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    using h.loc_rpd (h.h4_c1 (Nat.succ_le_succ hs)) i

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] [TorBoxAPI]

theorem h4_bilin (hf : GBound R (h4 s) f a) {b : Hy ℝ} {g : Hy (V 4 → F)}
    (hg : g ≲g[B, h4 s] b) (hs : 4 ≤ s) (L : E →L[ℝ] F →L[ℝ] G) :
    GBound R (h4 s) (fun x => L (f x) (g x)) (a * b) :=
  hf.loc_bilin hg L (.self (frac4 hs))

theorem h4_apply (hf : GBound R (h4 s) f a) {L : Hy (V 4 → E →L[ℝ] F)}
    (hL : L ≲g[B, h4 s] 1) (hs : 4 ≤ s) :
    GBound R (h4 s) (fun x => L x (f x)) a := by
  simpa only [mul_one, ContinuousLinearMap.apply_apply] using hf.h4_bilin hL hs (.apply ℝ F)

theorem h4_apply_left {L : Hy (V 4 → E →L[ℝ] F)}
    (hL : GBound R (h4 s) L 1) (hf : f ≲g[B, h4 s] a) (hs : 4 ≤ s) :
    GBound R (h4 s) (fun x => L x (f x)) a := by
  simpa only [one_mul, ContinuousLinearMap.id_apply] using hL.h4_bilin hf hs (.id ℝ _)

end

/-! ## Composition -/

theorem brew_ev_c1 {T : Hy (E → F)}
    (h : ∀ x : Hy (V 4), Ev (x ≠ 0) → AllJetAt B a T (f x)) :
    Ev (∀ x, x ≠ 0 → ContDiffAt ℝ 1 T (f x)) :=
  ev_forall.mpr fun x => ev_imp.mpr fun hx =>
    by simpa only [Nat.cast_one] using (h x hx 1).cd

theorem brew_rpd {f : V 4 → E} {T : E → F} (hf : IsCd 1 f)
    (h : ∀ x, x ≠ 0 → ContDiffAt ℝ 1 T (f x)) (i : Fin 4) :
    rpd i (brew T f) = fun x => brew (fderiv ℝ T) f x (rpd i f x) := by
  funext x
  by_cases hx : x = 0
  · rw [hx, rpd_at_zero, rpd_at_zero, map_zero]
  rw [brew, brew, rpd_puncture, puncture_eq _ hx]
  change rpd i (T ∘ f) x = _
  rw [rpd, rpd, map_smul, pd_comp ((h x hx).differentiableAt one_ne_zero)
    (hf.differentiableAt hx one_ne_zero)]

private theorem h4_brew_zero {T : Hy (E → F)}
    (h : ∀ x : Hy (V 4), Ev (x ≠ 0) → AllJetAt B a T (f x))
    (hc : Ev (IsCd 1 (brew T f))) :
    brew T f ≲g[B, h4 0] a := by
  apply GBound.cd_loc
  obtain ⟨C, hC, hp, hb⟩ := GRel.uniform (R := B.Bound)
    (· ≠ 0) (fun x => ‖T (f x)‖) (fun _ => a) (fun x hx => (h x hx).val)
  unfold GBound
  refine ⟨_, ?_, GRel.scale hC a⟩
  filter_upwards [hp, hb, hc] with _ hp hb hc
  refine ⟨hc.of_le (by simp), mul_nonneg hp.le (abs_nonneg _), fun {x} hx => ?_⟩
  rw [cnorm_zero, brew, puncture_eq _ hx]
  exact (le_abs_self _).trans (hb x hx)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [DilationAPI] [TorBoxAPI]

private theorem h4_comp_aux (hf : f ≲g[B, h4 s] 1) (hs : 4 ≤ s)
    (k : ℕ) (hk : k ≤ s) {T : Hy (E → F)}
    (h : ∀ x : Hy (V 4), Ev (x ≠ 0) → AllJetAt B a T (f x)) :
    brew T f ≲g[B, h4 k] a := by
  have hf' := hf.h4_c1 hs
  induction k generalizing F
  all_goals
    have hd := brew_ev_c1 h
    have hc : Ev (IsCd 1 (brew T f)) := filter_all _ =>
      isCd_puncture fun x hx => ((¡hd) x hx).comp x ((¡hf').contDiffAt hx)
  case zero => exact h4_brew_zero h hc
  rename_i k ih _ _ _
  have ihT := ih (Nat.le_of_succ_le hk) h
  have ihD := ih (Nat.le_of_succ_le hk) (fun x hx => (h x hx).fderiv)
  have hs' : SobProd 4 k (s - 1) k := by
    have hk' : (k : ℝ) ≤ s - 1 := by rw [le_sub_iff_add_le]; exact_mod_cast hk
    have hk0 := Nat.cast_nonneg (α := ℝ) k
    refine .self_left ?_ ((neg_nonpos.mpr (hk0.trans hk')).trans hk0) hk'
    rw [lt_sub_iff_add_lt, add_comm]
    simpa only [Nat.cast_one] using frac4_gap (k := 1) hs
  rw [h4, Nat.cast_succ]
  refine ihT.loc_of_rpd hc fun i => ?_
  have hm := ihD.loc_bilin (hf.loc_rpd hf' i) (.id ℝ _) hs'
  simp only [mul_one, ContinuousLinearMap.id_apply] at hm
  exact hm.congr (filter_all _ => (brew_rpd ¡hf' ¡hd i).symm)

/-- Composition with controlled jets at the values off the puncture. -/
theorem h4_comp (hf : f ≲g[B, h4 s] 1) (hs : 4 ≤ s)
    {T : Hy (E → F)} (h : ∀ x : Hy (V 4), Ev (x ≠ 0) → AllJetAt B a T (f x)) :
    brew T f ≲g[B, h4 s] a :=
  h4_comp_aux hf hs s le_rfl h

end Ultra.GBound

/-! ## Halo and differences -/

namespace PRS.Outward.Exact

section

-- Keep independent of space instance to avoid module elaboration overhead.

variable {P Q : Type*} [NormedAddCommGroup P] [NormedAddCommGroup Q]

def Haze (B : Budget) (x y : Hy P) : Prop :=
  ‖x - y‖ ≺₀[B] 1

namespace Haze

variable {x y z : Hy P}

theorem refl (x : Hy P) : Haze B x x := by
  simp only [Haze, sub_self, norm_zero]
  exact GRel.zero

theorem symm (h : Haze B x y) : Haze B y x := by
  simpa only [Haze, norm_sub_rev] using h

theorem trans (h : Haze B x y) (h' : Haze B y z) : Haze B x z := by
  unfold Haze at *
  refine GRel.pre (.of_le (.of_forall (norm_nonneg _)) ?_) (GRel.add h h')
  exact .of_forall (norm_sub_le_norm_sub_add_norm_sub ..)

theorem bound (h : Haze B x y) (hy : ‖y‖ ≲[B] 1) : ‖x‖ ≲[B] 1 := by
  unfold Haze at h
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_) ((GRel.bound h).add hy)
  exact .of_forall (by intro; simpa only [sub_add_cancel] using norm_add_le (x - y) y)

theorem fst {x y : Hy (P × Q)} (h : Haze B x y) : Haze B (x.1) (y.1) := by
  unfold Haze at *
  exact GRel.pre (.of_le (.of_forall (norm_nonneg _)) (.of_forall (le_max_left ..))) h

theorem snd {x y : Hy (P × Q)} (h : Haze B x y) : Haze B (x.2) (y.2) := by
  unfold Haze at *
  exact GRel.pre (.of_le (.of_forall (norm_nonneg _)) (.of_forall (le_max_right ..))) h

end Haze

end

/-- A function with controlled jets along a field and its halo. -/
structure Steep (B : Budget) (s : ℕ) (T : Hy (E → F)) (f : Hy (V 4 → E)) : Prop where
  order : 4 ≤ s
  cost : f ≲g[B, h4 s] 1
  halo : ∀ x : Hy (V 4), Ev (x ≠ 0) → ∀ y : Hy E, Haze B y (f x) → AllJetAt B 1 T y

namespace Steep

attribute [local irreducible] GBound
variable {T : Hy (E → F)} {v : Hy (V 4 → E)}

theorem lower (h : Steep B s T f) {t : ℕ} (ht : 4 ≤ t) (hs : t ≤ s) : Steep B t T f :=
  ⟨ht, h.cost.h4_lower hs, h.halo⟩

theorem grad (h : Steep B s T f) : Steep B s (fderiv ℝ T) f :=
  ⟨h.order, h.cost, fun x hx y hy => (h.halo x hx y hy).fderiv⟩

theorem jets (h : Steep B s T f) (x : Hy (V 4)) (hx : Ev (x ≠ 0)) :
    AllJetAt B 1 T (f x) :=
  h.halo x hx _ (.refl _)

variable [FiniteDimensional ℝ E]

theorem shift (h : Steep B s T f) (hg : g - f ≺₀g[B, h4 s] 1) :
    Steep B s T g :=
  ⟨h.order, by simpa only [sub_add_cancel] using hg.bound.h4_add h.cost,
    fun x hx y hy => h.halo x hx y (hy.trans (hg.h4_eval h.order x))⟩

omit [FiniteDimensional ℝ E] in
private theorem line_slope {T : E → F} (f e : V 4 → E) (y : V 4 → F) (t : ℝ)
    (h : ∀ x, x ≠ 0 → ContDiffAt ℝ 1 T ((f + t • e) x)) :
    Tendsto (slope (fun r => brew T (f + r • e) - r • y) t) (𝓝[≠] t)
      (𝓝 ((fun x => brew (fderiv ℝ T) (f + t • e) x (e x)) - y)) := by
  apply slope_pi
  intro x
  simp only [Pi.sub_apply, Pi.smul_apply]
  have hd {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (p : P) :
      HasDerivAt (fun r => r • p) p t := by
    simpa only [one_smul] using (hasDerivAt_id' t).smul_const p
  refine HasDerivAt.sub ?_ (hd _)
  by_cases hx : x = 0
  · simpa only [hx, brew, puncture_at_zero, zero_apply] using
      hasDerivAt_const t (0 : F)
  · simp only [brew, puncture_eq _ hx]
    exact ((h x hx).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
      ((hd (e x)).const_add (f x))

private theorem secant [GRel R B] (h : Steep B s T f) (hg : g - f ≺₀g[B, h4 s] 1)
    (hv : v - f ≺₀g[B, h4 s] 1) (y : Hy (V 4 → F))
    (hd : ∀ w : Hy (V 4 → E), w - f ≺₀g[B, h4 s] 1 →
      GBound R (h4 s) ((fun x => brew (fderiv ℝ T) w x ((g - v) x)) - y) a) :
    GBound R (h4 s) (brew T g - brew T v - y) a := by
  have step (t : Hy ℝ) (ht : Ev (t ∈ Icc 0 1)) :
      v + t • (g - v) - f ≺₀g[B, h4 s] 1 := by
    have he : g - v ≺₀g[B, h4 s] 1 := by
      simpa only [sub_sub_sub_cancel_right] using hg.h4_sub hv
    exact (hv.h4_add (he.h4_smul (.of_le (ht.mono fun h => h.1) (ht.mono fun h => h.2)))).congr
      (.of_forall (add_sub_right_comm ..).symm)
  refine (gauge_mvt_gbound h4_ev
    (.of_forall (loc_isClosed (frac4 h.order)))
    (f := fun t => brew T (v + t • (g - v)) - t • y)
    (fun t => (fun x => brew (fderiv ℝ T) (v + t • (g - v)) x ((g - v) x)) - y)
    ?_ (fun t ht => hd _ (step t ht))).congr (.of_forall ?_)
  · exact ev_forall.mpr fun t => ev_imp.mpr fun ht =>
      (GBound.brew_ev_c1 (h.shift (step t ht)).jets).mono fun hc => line_slope _ _ _ _ hc
  · intro
    rw [zero_smul, zero_smul, one_smul, one_smul, sub_zero, add_zero, add_sub_cancel,
      sub_right_comm]

variable [FiniteDimensional ℝ F] [DilationAPI] [TorBoxAPI]

theorem bound (h : Steep B s T f) : brew T f ≲g[B, h4 s] 1 :=
  h.cost.h4_comp h.order h.jets

/-- Difference estimate. -/
theorem diff [GRel R B] (h : Steep B s T f) (hg : g - f ≺₀g[B, h4 s] 1)
    (hv : v - f ≺₀g[B, h4 s] 1) (hd : GBound R (h4 s) (g - v) a) :
    GBound R (h4 s) (brew T g - brew T v) a :=
  (h.secant hg hv 0 (fun _ hw => by
    simpa only [sub_zero] using hd.h4_apply (h.shift hw).grad.bound h.order)).congr
      (.of_forall (sub_zero _))

theorem near (h : Steep B s T f) (hg : g - f ≺₀g[B, h4 s] 1) :
    brew T g - brew T f ≺₀g[B, h4 s] 1 :=
  h.diff hg (by simp only [sub_self]; exact .h4_zero) hg

/-- Strict derivative estimate. -/
theorem strict (h : Steep B s T f) (hg : g - f ≺₀g[B, h4 s] 1)
    (hv : v - f ≺₀g[B, h4 s] 1) (hd : g - v ≲g[B, h4 s] a) :
    brew T g - brew T v - (fun x => brew (fderiv ℝ T) f x ((g - v) x)) ≺₀g[B, h4 s] a :=
  h.secant hg hv _ (fun _ hw => (h.grad.near hw).h4_apply_left hd h.order)

end Steep

end PRS.Outward.Exact

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
