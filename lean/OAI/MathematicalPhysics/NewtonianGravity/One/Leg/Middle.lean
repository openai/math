module

public import OAI.MathematicalPhysics.NewtonianGravity.Mismatch
public import OAI.MathematicalPhysics.NewtonianGravity.LegNC
import OAI.MathematicalPhysics.NewtonianGravity.NC.Implicit
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Add
import OAI.MathematicalPhysics.NewtonianGravity.NBodyBasic

/-!
# Solving for a middle match with sticking data given at either end

Paper I §B.4. The winding condition can be solved locally for duration as
long as twist holds. At a regular reference we give the local branch by
choosing the root closest to a supplied reference guess. Only germ results
are intended (we don't claim this rule defines a branch elsewhere).

`middle` and `solve` are convenient APIs for the middle mismatch problem
in either direction, using half the winding as observation section.
`MiddleRef` expresses that we are at a regular reference, exactly matched.

We keep the convention of forward velocities and forward winding units
even when solving backwards.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Leg

open NC Filter
open scoped FastNormed FastBox FastCoord Topology

/-! ### Choosing a local root -/

private lemma closest_eq {P : ℝ → Prop} {g c : ℝ} (h : P g)
    (hu : ∀ z, P z → dist z c ≤ dist g c → g = z) :
    Classical.epsilon (fun v => P v ∧ ∀ z, P z → dist v c ≤ dist z c) = g := by
  have hex : ∃ v, P v ∧ ∀ z, P z → dist v c ≤ dist z c := by
    refine ⟨g, h, fun z hz => ?_⟩
    rcases le_total (dist g c) (dist z c) with h'|h'
    · exact h'
    · rw [hu z hz h']
  have he := Classical.epsilon_spec hex
  exact (hu _ he.1 (he.2 _ h)).symm

private lemma local_root {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
    {x : E} {t : ℝ} (F : E × ℝ → ℝ) (w c : E → ℝ)
    (hn : NCAt (fun a => F a - w a.1) (x,t))
    (h : F (x,t) = w x)
    (hd : deriv (fun v => F (x,v)) t ≠ 0)
    (hc : Tendsto c (𝓝 x) (𝓝 t)) :
    let T := fun a => Classical.epsilon fun v =>
      F (a,v) = w a ∧ ∀ z, F (a,z) = w a → dist v (c a) ≤ dist z (c a)
    NCAt T x ∧ ∀ᶠ p in 𝓝 (x,t), F p = w p.1 ↔ T p.1 = p.2 := by
  intro T
  have hi : (fderiv ℝ (fun v => F (x,v) - w x) t).IsInvertible := by
    rw [← toSpanSingleton_deriv, deriv_sub_const]
    exact ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (.mk0 _ hd), rfl⟩
  obtain ⟨g, he, hg, hz, hu⟩ := hn.exists_implicit (sub_eq_zero.mpr h) hi
  simp only [sub_eq_zero] at hz hu
  have heq : T =ᶠ[𝓝 x] g := by
    obtain ⟨U, hU, V, hV, huv⟩ := mem_nhds_prod_iff.mp hu
    obtain ⟨ε, hε, hV⟩ := Metric.mem_nhds_iff.mp hV
    have hgt : Tendsto g (𝓝 x) (𝓝 t) := he ▸ hg.continuousAt
    have hevent := ((hgt.dist hc).add (hc.dist (tendsto_const_nhds (x := t))))
    rw [dist_self, add_zero] at hevent
    filter_upwards [hz, hU, hevent.eventually (gt_mem_nhds hε)] with a ha hU' ha'
    exact closest_eq ha fun z hz' hz'' => (@huv (a,z) ⟨hU', hV
      (((dist_triangle z (c a) t).trans (add_le_add_left hz'' _)).trans_lt ha')⟩).mp hz'
  refine ⟨hg.congr heq.symm, ?_⟩
  filter_upwards [hu, continuous_fst.continuousAt.eventually heq] with p hp hp'
  rw [hp', hp]

/-! ### The duration solve -/

variable {p d : ℕ}

local notation "St" => Y (Fin p) d

/-- Arguments ((m,k),guess,y,e,w) of the duration solve. -/
abbrev DurationArgs (p d : ℕ) :=
  (Mass (SplitIx p) × ℝ) × ℝ × Y (Fin p) d × ℝ × ℝ

def solveTime (l : Leg p) (a : DurationArgs p d) : ℝ :=
  l.duration a.1.1 a.1.2 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2

variable {l : Leg p}

lemma duration_eq {m : Mass (SplitIx p)} {k e t w : ℝ} {y : St}
    (hw : l.winding m k e t y = w) :
    l.duration m k t y e w = t := by
  refine closest_eq hw fun z _ hz => ?_
  rw [dist_self, dist_le_zero] at hz
  exact hz.symm

namespace Regular

variable {m₀ : Mass (SplitIx p)} {k₀ t₀ e₀ w₀ : ℝ} {y₀ : Y (Fin p) d}
  (r : l.Regular m₀ e₀ t₀ y₀) (hp : m₀.Pos) (hk₀ : 0 < k₀) (hw₀ : l.winding m₀ k₀ e₀ t₀ y₀ = w₀)

include r hp hk₀ hw₀

lemma duration_branch :
    NCAt l.solveTime ((m₀,k₀),t₀,y₀,e₀,w₀) ∧
      ∀ᶠ u in 𝓝 (((m₀,k₀),t₀,y₀,e₀,w₀), t₀),
        l.winding u.1.1.1 u.1.1.2 u.1.2.2.2.1 u.2 u.1.2.2.1 = u.1.2.2.2.2 ↔
        l.solveTime u.1 = u.2 := by
  refine local_root (x := ((m₀,k₀),t₀,y₀,e₀,w₀)) (t := t₀)
    (fun u => l.winding u.1.1.1 u.1.1.2 u.1.2.2.2.1 u.2 u.1.2.2.1)
    (fun a => a.2.2.2.2) (fun a => a.2.1)
    ?_ hw₀ (r.deriv_ne hp hk₀) continuous_snd.fst.continuousAt
  nc [r.time_pos, r.energy]

lemma solveTime_tendsto :
    Tendsto l.solveTime (𝓝 ((m₀,k₀),t₀,y₀,e₀,w₀)) (𝓝 t₀) := by
  have h := (r.duration_branch hp hk₀ hw₀).1.continuousAt.tendsto
  rwa [show l.solveTime ((m₀,k₀),t₀,y₀,e₀,w₀) = t₀ from duration_eq hw₀] at h

section
variable {A : Type*} {f : Filter A}
  {m : A → Mass (SplitIx p)} {k t e w : A → ℝ} {y : A → Y (Fin p) d}
  (hm : Tendsto m f (𝓝 m₀)) (hk : Tendsto k f (𝓝 k₀)) (ht : Tendsto t f (𝓝 t₀))
  (hy : Tendsto y f (𝓝 y₀)) (he : Tendsto e f (𝓝 e₀)) (hw : Tendsto w f (𝓝 w₀))
include hm hk ht hy he hw

lemma tendsto_duration :
    Tendsto (fun a => l.duration (m a) (k a) (t a) (y a) (e a) (w a)) f (𝓝 t₀) := by
  have h := (r.solveTime_tendsto hp hk₀ hw₀).comp ((hm.prodMk_nhds hk).prodMk_nhds
    (ht.prodMk_nhds (hy.prodMk_nhds (he.prodMk_nhds hw))))
  exact h

lemma eventually_winding_iff {s : A → ℝ} (hs : Tendsto s f (𝓝 t₀)) :
    ∀ᶠ a in f, l.winding (m a) (k a) (e a) (s a) (y a) = w a ↔
      l.duration (m a) (k a) (t a) (y a) (e a) (w a) = s a :=
  (((hm.prodMk_nhds hk).prodMk_nhds
    (ht.prodMk_nhds (hy.prodMk_nhds (he.prodMk_nhds hw)))).prodMk_nhds hs).eventually
    (r.duration_branch hp hk₀ hw₀).2

lemma eventually_winding_duration :
    ∀ᶠ a in f, l.winding (m a) (k a) (e a)
      (l.duration (m a) (k a) (t a) (y a) (e a) (w a)) (y a) = w a :=
  (r.eventually_winding_iff hp hk₀ hw₀ hm hk ht hy he hw
    (r.tendsto_duration hp hk₀ hw₀ hm hk ht hy he hw)).mono fun _ h => h.mpr rfl

end

/-! ### Velocity variation -/

lemma hasDerivAt_duration :
    HasDerivAt (l.duration m₀ k₀ t₀ y₀ e₀)
      (deriv (fun t => l.winding m₀ k₀ e₀ t y₀) t₀)⁻¹ w₀ := by
  refine HasDerivAt.of_local_left_inverse (f := fun t => l.winding m₀ k₀ e₀ t y₀)
    ?_ ?_ (r.deriv_ne hp hk₀)
    (r.eventually_winding_duration hp hk₀ hw₀
      tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
      tendsto_const_nhds tendsto_id)
  · rw [ContinuousAt, duration_eq hw₀]
    exact r.tendsto_duration hp hk₀ hw₀
      tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
      tendsto_const_nhds tendsto_id
  · rw [duration_eq hw₀]
    exact (l.hasDerivAt_winding hp hk₀ r.time_pos r.energy).differentiableAt.hasDerivAt

lemma exists_hasDerivAt_splitV :
    ∃ c : ℝ, c ≠ 0 ∧ HasDerivAt
      (fun w => l.splitV m₀ (l.duration m₀ k₀ t₀ y₀ e₀ w) y₀) (c • l.endV t₀ y₀) w₀ := by
  refine ⟨_, mul_ne_zero (inv_ne_zero (r.deriv_ne hp hk₀))
    (neg_ne_zero.mpr (div_ne_zero (l.recoil_pos hp).ne' r.time_pos.ne')), ?_⟩
  rw [mul_smul]
  exact (l.hasDerivAt_splitV m₀ r.time_pos y₀).scomp_of_eq w₀
    (r.hasDerivAt_duration hp hk₀ hw₀) (duration_eq hw₀).symm

end Regular

/-! ### Composition rules -/

@[nc] lemma nc_duration {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
    {x : E} {m : E → Mass (SplitIx p)} {k t e w : E → ℝ} {y : E → St}
    (hm : NCAt m x) (hk : NCAt k x) (ht : NCAt t x)
    (hy : NCAt y x) (he : NCAt e x) (hw : NCAt w x)
    (hp : (m x).Pos) (hk' : 0 < k x) (hr : l.Regular (m x) (e x) (t x) (y x))
    (hw' : l.winding (m x) (k x) (e x) (t x) (y x) = w x) :
    NCAt (fun a => l.duration (m a) (k a) (t a) (y a) (e a) (w a)) x := by
  have h := (hr.duration_branch hp hk' hw').1
  let g : E → DurationArgs p d := fun a => ((m a,k a), t a, y a, e a, w a)
  have hg : NCAt g x := (hm.pair hk).pair (ht.pair (hy.pair (he.pair hw)))
  have h' := NCAt.fun_comp (f := g) h hg
  exact h'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {m : E → Mass (SplitIx p)} {k t e w : E → ℝ} {y : E → Y (Fin p) d}
    {n : WithTop ℕ∞}

local notation:50 "C " f:51 => ContDiffAt ℝ n f x

lemma cd_duration (hm : C m) (hk : C k) (ht : C t) (hy : C y) (he : C e) (hw : C w)
    (hp : (m x).Pos) (hk' : 0 < k x) (hr : l.Regular (m x) (e x) (t x) (y x))
    (hw' : l.winding (m x) (k x) (e x) (t x) (y x) = w x) :
    C (fun a => l.duration (m a) (k a) (t a) (y a) (e a) (w a)) := by
  let g : E → DurationArgs p d := fun a => ((m a,k a), t a, y a, e a, w a)
  have hg : C g := (hm.prodMk hk).prodMk (ht.prodMk (hy.prodMk (he.prodMk hw)))
  have h := (hr.duration_branch hp hk' hw').1.analyticAt.contDiffAt.fun_comp (f := g) x hg
  exact h

end OAI.MathematicalPhysics.NewtonianGravity.One.Leg

/-! ## Middle solve -/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Leg

open Y NC Filter
open scoped FastNormed FastBox FastCoord Topology

variable {p d : ℕ}

/-- Unknowns: split velocity at given end, sticking data and split velocity
at opposite end. -/
abbrev Triple (p d : ℕ) :=
  V d × Y (Fin p) d × V d

local notation "St" => Y (Fin p) d
local notation "Sp" => Y (StationIx p) d

section
variable (l : Leg p) (m : Mass (SplitIx p))

/-- `s` is direction from given end to solved end. -/
def middle (s : Side) (k e w : ℝ) (y : St) (q : Triple p d) : Sp :=
  match s with
  | .future => l.mismatch m k e w (w/2) y q.1 q.2.1 q.2.2
  | .past => l.mismatch m k e w (w/2) q.2.1 q.2.2 y q.1

def MiddleRef (s : Side) (k e w t : ℝ) (y : St) (q : Triple p d) : Prop :=
  match s with
  | .future => l.Reference m k e w t y q.1 q.2.1 q.2.2
  | .past => l.Reference m k e w t q.2.1 q.2.2 y q.1

def orient (s : Side) : Leg p :=
  match s with
  | .future => l
  | .past => l.reverse

def reflect (s : Side) : St →L[ℝ] St :=
  match s with
  | .future => 1
  | .past => rev

def reflectV (s : Side) : V d →L[ℝ] V d :=
  match s with
  | .future => 1
  | .past => -1

def turn (s : Side) : Triple p d →L[ℝ] Triple p d :=
  (reflectV s).prodMap ((reflect s).prodMap (reflectV s))

/-- Solution triple at prescribed duration (forward). -/
def exactData (t : ℝ) (y : St) : Triple p d :=
  (l.splitV m t y, l.transfer m t y, l.endV t y)

/-- Duration as seen from given end. -/
def elapsed (s : Side) (k e w guess : ℝ) (y : St) : ℝ :=
  (l.orient s).duration m k guess (reflect s y) e w

/-- Explicit solution, locally near a regular reference. -/
def solve (s : Side) (k e w guess : ℝ) (y : St) : Triple p d :=
  turn s ((l.orient s).exactData m (l.elapsed m s k e w guess y) (reflect s y))

end

lemma reflect_twice (s : Side) (y : St) : reflect s (reflect s y) = y := by
  cases s with
  | future => rfl
  | past => exact rev_rev y

lemma reflectV_twice (s : Side) (v : V d) : reflectV s (reflectV s v) = v := by
  cases s with
  | future => rfl
  | past => exact neg_neg v

lemma turn_apply (s : Side) (q : Triple p d) :
    turn s q = (reflectV s q.1, reflect s q.2.1, reflectV s q.2.2) := rfl

lemma turn_twice (s : Side) (q : Triple p d) : turn s (turn s q) = q := by
  simp only [turn_apply, reflect_twice, reflectV_twice]

variable {l : Leg p} {m : Mass (SplitIx p)} {s : Side} {k e w t : ℝ}
  {y : Y (Fin p) d} {q : Triple p d}

lemma middleRef_iff :
    l.MiddleRef m s k e w t y q ↔
      (l.orient s).Reference m k e w t (reflect s y)
        (reflectV s q.1) (reflect s q.2.1) (reflectV s q.2.2) := by
  cases s with
  | future => rfl
  | past =>
    change l.Reference m k e w t q.2.1 q.2.2 y q.1 ↔
      l.reverse.Reference m k e w t (rev y) (-q.1) (rev q.2.1) (-q.2.2)
    exact ⟨Reference.reverse, fun r => by
      simpa only [reverse_reverse, rev_rev, neg_neg] using r.reverse⟩

namespace MiddleRef

variable (r : l.MiddleRef m s k e w t y q)
include r

lemma oriented :
    (l.orient s).Reference m k e w t (reflect s y)
      (reflectV s q.1) (reflect s q.2.1) (reflectV s q.2.2) :=
  middleRef_iff.mp r

lemma middle_zero : l.middle m s k e w y q = 0 := by
  cases s <;> exact Reference.mismatch_zero r _

lemma elapsed_eq : l.elapsed m s k e w t y = t :=
  duration_eq r.oriented.winding

lemma solve_eq : l.solve m s k e w t y = q := by
  rw [solve, r.elapsed_eq, exactData, r.oriented.src, r.oriented.transfer, r.oriented.dst,
    ← turn_apply, turn_twice]

end MiddleRef

/-! ### Middle mismatch derivative -/

private lemma change_frame
    {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A : X →L[ℝ] X) (B : Z →L[ℝ] Z) (f : X → Z) (x : X) {g : X → Z}
    (he : g = B ∘ f ∘ A)
    (hA : Function.Involutive A) (hB : Function.Involutive B)
    (hf : DifferentiableAt ℝ f (A x)) (hb : Function.Bijective (fderiv ℝ f (A x))) :
    Function.Bijective (fderiv ℝ g x) := by
  rw [he, fderiv_comp x B.differentiableAt (hf.comp x A.differentiableAt),
    fderiv_comp x hf A.differentiableAt, B.fderiv, A.fderiv]
  exact hB.bijective.comp (hb.comp hA.bijective)

lemma MiddleRef.middle_bijective (r : l.MiddleRef m s k e w t y q) :
    Function.Bijective (fderiv ℝ (l.middle m s k e w y) q) := by
  cases s with
  | future => exact Reference.mismatch_bijective r (w/2)
  | past =>
    let f := l.reverse.middle m .future k e w (rev y)
    have h : l.middle m .past k e w y = (-rev : Sp →L[ℝ] Sp) ∘ f ∘ (turn .past) := by
      funext z
      simp only [middle, f, Function.comp_apply, neg_apply,
        turn_apply, reflectV, reflect, one_apply_eq_self]
      have hm := l.mismatch_reverse r.oriented.mp k e w (w/2) z.2.1 z.2.2 y z.1
      rw [sub_half] at hm
      rw [hm, map_neg, rev_rev, neg_neg]
    refine change_frame (X := Triple p d) (Z := Sp) (turn .past) (-rev) f q h
      (turn_twice .past) ?_ ?_ ?_
    · intro x
      change -rev (-rev x) = x
      rw [map_neg, rev_rev, neg_neg]
    · exact r.oriented.mismatch_differentiableAt (w/2)
    · exact r.oriented.mismatch_bijective (w/2)

lemma MiddleRef.exists_hasDerivAt_solve (r : l.MiddleRef m s k e w t y q) :
    ∃ c : ℝ, c ≠ 0 ∧ HasDerivAt (fun a => (l.solve m s k e a t y).1) (c • q.2.2) w := by
  have h := r.oriented
  obtain ⟨c,hc,h'⟩ := h.regular.exists_hasDerivAt_splitV h.mp h.kp h.winding
  refine ⟨c,hc, ?_⟩
  have h'' := (reflectV s).hasFDerivAt.comp_hasDerivAt w h'
  rw [map_smul, h.dst, reflectV_twice] at h''
  exact h''

/-! ### The nearby solution -/

private lemma of_oriented
    (hr : (l.orient s).Regular m e t (reflect s y)) (hp : m.Pos) (hk : 0 < k)
    (hw : (l.orient s).winding m k e t (reflect s y) = w) :
    l.MiddleRef m s k e w t y (turn s ((l.orient s).exactData m t (reflect s y))) := by
  rw [middleRef_iff, turn_apply]
  simp only [reflectV_twice, reflect_twice]
  exact ⟨hp, hk, hr, hw, rfl, rfl, rfl⟩

lemma MiddleRef.eventually_solve (r : l.MiddleRef m s k e w t y q)
    {A : Type*} {f : Filter A} {M : A → Mass (SplitIx p)} {K E W T : A → ℝ} {Z : A → St}
    (hm : Tendsto M f (𝓝 m)) (hk : Tendsto K f (𝓝 k))
    (he : Tendsto E f (𝓝 e)) (hw : Tendsto W f (𝓝 w))
    (ht : Tendsto T f (𝓝 t)) (hz : Tendsto Z f (𝓝 y)) :
    ∀ᶠ a in f, l.MiddleRef (M a) s (K a) (E a) (W a)
      (l.elapsed (M a) s (K a) (E a) (W a) (T a) (Z a))
      (Z a) (l.solve (M a) s (K a) (E a) (W a) (T a) (Z a)) := by
  have h := r.oriented
  have hy : Tendsto (fun a => reflect s (Z a)) f (𝓝 (reflect s y)) :=
    (reflect s).continuous.continuousAt.tendsto.comp hz
  have hτ := h.regular.tendsto_duration h.mp h.kp h.winding hm hk ht hy he hw
  filter_upwards [h.regular.eventually h.mp hm he hτ hy,
    hm.eventually (Mass.isOpen_pos.eventually_mem h.mp),
    hk.eventually (lt_mem_nhds h.kp),
    h.regular.eventually_winding_duration h.mp h.kp h.winding hm hk ht hy he hw]
    with a hr hp hk' hw'
  exact of_oriented hr hp hk' hw'

/-! ### Analytic NC dependence -/

section
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Coord P] {x : P}

local notation:50 "C " f:51 => NCAt f x

variable (s)
private lemma nc_reflect {Z : P → St} (hz : C Z) :
    C (fun a => reflect s (Z a)) := by
  cases s
  · exact hz
  · exact nc_rev hz

private lemma nc_reflectV {U : P → V d} (hu : C U) :
    C (fun a => reflectV s (U a)) := by
  cases s
  · exact hu
  · exact hu.neg

private lemma nc_turn {Q : P → Triple p d} (hq : C Q) :
    C (fun a => turn s (Q a)) := by
  simp only [turn_apply]
  exact (nc_reflectV s hq.fst).pair
    ((nc_reflect s hq.snd.fst).pair (nc_reflectV s hq.snd.snd))

variable {s} {M : P → Mass (SplitIx p)} {K E W T : P → ℝ} {Z : P → Y (Fin p) d}
  (hm : NCAt M x) (hk : NCAt K x) (he : NCAt E x)
  (hw : NCAt W x) (hz : NCAt Z x)
include hm hk he hw hz

lemma MiddleRef.nc_elapsed (ht : C T)
    (r : l.MiddleRef (M x) s (K x) (E x) (W x) (T x) (Z x) q) :
    C (fun a => l.elapsed (M a) s (K a) (E a) (W a) (T a) (Z a)) := by
  have h := r.oriented
  unfold elapsed
  exact nc_duration hm hk ht (nc_reflect s hz) he hw h.mp h.kp h.regular h.winding

lemma MiddleRef.nc_solve (ht : C T)
    (r : l.MiddleRef (M x) s (K x) (E x) (W x) (T x) (Z x) q) :
    C (fun a => l.solve (M a) s (K a) (E a) (W a) (T a) (Z a)) := by
  have ht' := r.nc_elapsed hm hk he hw hz ht
  have hy := nc_reflect s hz
  have hp := r.oriented.mp
  have hs : 0 < l.elapsed (M x) s (K x) (E x) (W x) (T x) (Z x) := by
    rw [r.elapsed_eq]
    exact r.oriented.time_pos
  unfold solve exactData
  apply nc_turn
  nc

private lemma Reference.nc_mismatch {U U' : P → V d} {Z' : P → St}
    (hu : C U) (hz' : C Z') (hu' : C U')
    (r : l.Reference (M x) (K x) (E x) (W x) t (Z x) (U x) (Z' x) (U' x)) :
    C (fun a => l.mismatch (M a) (K a) (E a) (W a) (W a / 2) (Z a) (U a) (Z' a) (U' a)) := by
  unfold mismatch
  nc [r.mp, r.kp, r.energy_src, r.energy_dst]

lemma MiddleRef.nc_middle {Q : P → Triple p d}
    (hq : C Q) (r : l.MiddleRef (M x) s (K x) (E x) (W x) t (Z x) (Q x)) :
    C (fun a => l.middle (M a) s (K a) (E a) (W a) (Z a) (Q a)) := by
  cases s with
  | future =>
    simp only [middle]
    exact Reference.nc_mismatch hm hk he hw hz hq.fst hq.snd.fst hq.snd.snd r
  | past =>
    simp only [middle]
    exact Reference.nc_mismatch hm hk he hw hq.snd.fst hq.snd.snd hz hq.fst r

end

lemma MiddleRef.solve_joint (r : l.MiddleRef m s k e w t y q) :
    NCAt (fun a => l.solve a.1.1 s a.1.2 a.2.1.1 a.2.1.2 a.2.2.1 a.2.2.2)
      ((m,k),(e,w),t,y) := by
  refine MiddleRef.nc_solve (q := q) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> first | exact r | nc

lemma MiddleRef.middle_joint (r : l.MiddleRef m s k e w t y q) :
    NCAt (fun a => l.middle a.1.1 s a.1.2 a.2.1.1 a.2.1.2 a.2.2.1 a.2.2.2)
      ((m,k),(e,w),y,q) := by
  refine MiddleRef.nc_middle (t := t) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> first | exact r | nc

end OAI.MathematicalPhysics.NewtonianGravity.One.Leg
