module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Contract.Engine

import OAI.MathematicalPhysics.NewtonianGravity.CompDiff
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Contract
open Set Filter Metric Cplx
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.Two.Fast
open scoped Topology

variable {d : ℕ} {m : Machine d} {s : Scheme m}
local notation "E" => PC d
local notation "Ec" => Cplx E

/-! ### Sufficiently small tolerated error and tube width -/

structure Size where
  ε : ℝ
  t : ℝ
  tpos : 0 < t
  tle : t ≤ ε

theorem Size.εpos (u : Size) : 0 < u.ε := u.tpos.trans_le u.tle

/-- Tolerance `ε` tending to zero; tube width `t` anywhere up to `ε`. -/
def tiny : Filter Size := comap Size.ε (𝓝[>] (0 : ℝ))

theorem eventually_tiny {P : Size → Prop} (h : ∀ᶠ u in tiny, P u) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t : ℝ, ∀ ht : t ∈ Ioc (0 : ℝ) ε, P ⟨ε, t, ht.1, ht.2⟩ := by
  obtain ⟨_, hs, h⟩ := h
  exact eventually_of_mem hs fun _ hε _ _ => h hε

variable {a b C D : ℝ}

theorem tiny_small (ha : 0 < a) : ∀ᶠ u in tiny, u.ε ≤ a :=
  (tendsto_comap.eventually (eventually_Ioc ha)).mono fun _ hu => hu.2

theorem tiny_mul (ha : 0 < a) (hb : 0 < b) : ∀ᶠ u in tiny, a * u.ε ≤ b :=
  (tiny_small (div_pos hb ha)).mono fun _ h => (le_div_iff₀' ha).mp h

theorem tiny_width (ha : 0 < a) : Tendsto (fun u => a * u.t) tiny (𝓝[>] (0 : ℝ)) := by
  refine (nhdsGT_basis _).tendsto_right_iff.mpr ?_
  intro b hb
  exact (tiny_mul ha (half_pos hb)).mono fun u h =>
    ⟨mul_pos ha u.tpos,
      (mul_le_mul_of_nonneg_left u.tle ha.le).trans_lt (h.trans_lt (half_lt_self hb))⟩

/-! ### Entire extensions -/

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Real map with entire holomorphic extension. -/
def Entire (f : X → X) : Prop := ∀ z, AnalyticAt ℂ (extend f) z

namespace Entire
variable {f g : X → X} {F : Cplx X → Cplx X}

theorem of_map_eq (h : ∀ z, AnalyticAt ℂ F z) (he : ∀ x, F (ofReal x) = ofReal (f x)) :
    extend f = F :=
  extend_eq (fun z _ => h z) he

theorem of_map (h : ∀ z, AnalyticAt ℂ F z) (he : ∀ x, F (ofReal x) = ofReal (f x)) :
    Entire f := by
  rw [Entire, of_map_eq h he]; exact h

protected theorem id : Entire (id : X → X) :=
  of_map (fun _ => analyticAt_id) (fun _ => rfl)

theorem comp (hg : Entire g) (hf : Entire f) : Entire (g ∘ f) :=
  of_map (fun z => (hg _).comp (hf z)) (fun x =>
    (congrArg (extend g) (extend_ofReal f x)).trans (extend_ofReal ..))

theorem real (hf : Entire f) (x : X) : AnalyticAt ℝ f x :=
  analyticAt_of_extend (hf _)

theorem deriv (hf : Entire f) (x : X) :
    fderiv ℝ (extend f) (ofReal x) = (Cplx.map (fderiv ℝ f x)).restrictScalars ℝ := by
  have h := (hf (ofReal x)).differentiableAt
  rw [← fderiv_extend_ofReal h]
  exact (h.hasFDerivAt.restrictScalars ℝ).fderiv

/-- Real derivative controls its complex extension. -/
theorem norm_deriv (hf : Entire f) (x : X) :
    ‖fderiv ℝ (extend f) (ofReal x)‖ ≤ ‖fderiv ℝ f x‖ := by
  rw [hf.deriv, ContinuousLinearMap.norm_restrictScalars, LinearIsometry.norm_map]

end Entire

theorem around_bound {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : Set X} (hK : IsCompact K) {k : ℕ} {f : X → Y}
    (hf : ∀ x ∈ K, ContDiffAt ℝ k f x) :
    ∀ᶠ C in atTop, ∀ x ∈ K, CBound k f x C := by
  have : ∀ᶠ C in atTop, ∀ j : Fin (k + 1), ∀ x ∈ K, ‖iteratedFDeriv ℝ j f x‖ ≤ C := by
    refine eventually_all.mpr fun j => ?_
    have hc : ContinuousOn (iteratedFDeriv ℝ j f) K := fun x hx =>
      ((hf x hx).continuousAt_iteratedFDeriv
        (by exact_mod_cast Nat.le_of_lt_succ j.isLt)).continuousWithinAt
    obtain ⟨B, hb⟩ := hK.exists_bound_of_continuousOn hc
    exact (eventually_ge_atTop B).mono fun _ h _ hx => (hb _ hx).trans h
  exact this.mono fun _ h x hx => ⟨hf x hx, fun j hj => h ⟨j, Nat.lt_succ_of_le hj⟩ x hx⟩

end

variable {A : Fam m} {k l : ℕ} {f g : Obs m} {r : Pair m}
  {R : Table m → ℝ} {K K' : Set (PC d)}

theorem Entire.bound {F : E → E} (hf : Entire F) (hK : IsCompact K) (k : ℕ) (t : ℝ) :
    ∀ᶠ C in atTop, OnTube k t K (extend F) C :=
  (around_bound ((real_compact hK).cthickening (r := t))
      (k := k) (fun z _ => (hf z).restrictScalars.contDiffAt)).mono
    fun _ h _ hz => h _ (thickening_subset_cthickening _ _ hz)

/-- Model with fixed value in a flat family. -/
theorem Entire.fixed {F : E → E} (hf : Entire F) (he : ∀ p, ⇑(f (A.T p)) = F) {t : ℝ} :
    A.Model t K f (fun _ => extend F) :=
  ⟨fun z _ => (hf z.2).comp_of_eq analyticAt_snd rfl,
    fun p x _ _ => (extend_ofReal F x).trans (congrArg ofReal (congrFun (he p).symm x))⟩

theorem Entire.fixed_eq {F : E → E} (hf : Entire F) (he : ∀ p, ⇑(f (A.T p)) = F) (p : A.zone) :
    A.eval f p = extend F :=
  funext fun _ => (hf.fixed he (K := univ)).eq p.property
    (tube_mem.mpr ⟨0, trivial, lt_add_one _⟩)

theorem flat_eval (hf : Entire (f nominal)) (p : Trial m) (h : p.family.Flat) :
    p.eval f = extend (f nominal) :=
  hf.fixed_eq (fun x => congrArg (fun T => ⇑(f T)) (h x)) p.arg

/-! ### Stability -/

def Secures (k : ℕ) (a : ℝ) (K : Set E) (f : Obs m) (u : Size) (C : ℝ) : Prop :=
  ∀ ⦃r : Pair m⦄ ⦃l δ⦄, r.Usable k l u.t u.ε → r.Close l u.t δ → 0 < δ →
    OnTube l (a * u.t) K (r.diff f) (C * δ)

/-- At fixed radix, a stable observation as discussed at the top.
`a` is a width multiplier; `R` the form ratio as a function of the table. -/
structure Stable (k : ℕ) (a : ℝ) (K : Set E) (f : Obs m) (R : Table m → ℝ) : Prop where
  pos : 0 < a
  compact : IsCompact K
  entire : Entire (f nominal)
  hol : ∀ᶠ u in tiny, ∀ {A : Fam m}, A.Good k u.t u.ε → A.Evol (a * u.t) K f
  ratio : ∀ᶠ u in tiny, ∀ {A : Fam m}, A.Good k u.t u.ε →
    ∀ p ∈ ball A.center A.width, Conformal (f (A.T p)) K (R (A.T p))
  bound : ∃ C > 0, ∀ᶠ u in tiny, Secures k a K f u C

/-- Collect quantitative bounds. -/
structure Control (k : ℕ) (a : ℝ) (K : Set E) (f : Obs m) (u : Size) (C : ℝ) : Prop where
  entire : Entire (f nominal)
  nominal_bound : OnTube (k + 1) (a * u.t) K (extend (f nominal)) C
  diff : Secures k a K f u C
  size (p : Trial m) : p.family.Good k u.t u.ε → OnTube k (a * u.t) K (p.eval f) C

variable {u : Size}

theorem Secures.mono (h : Secures k a K f u C) (hC : C ≤ D) : Secures k a K f u D :=
  fun {_ _ _} hu hc hd => (h hu hc hd).mono (mul_le_mul_of_nonneg_right hC hd.le)

theorem Secures.small (h : Secures k a K f u C) (he : Entire (f nominal))
    (p : Trial m) (hp : p.family.Good k u.t u.ε) :
    OnTube k (a * u.t) K (p.eval f - extend (f nominal)) (C * u.ε) := by
  rw [← flat_eval he p.refPair.right Fam.flat_nom]
  exact h (p.usable_ref hp u.tpos.le u.εpos.le) (p.close_ref hp) u.εpos

theorem Stable.control (h : Stable k a K f R) :
    ∀ᶠ D in atTop, ∀ᶠ u in tiny, Control k a K f u D := by
  obtain ⟨C, hC, hc⟩ := h.bound
  obtain ⟨B, hB, hb⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (h.entire.bound h.compact (k + 1) 1)).exists
  filter_upwards [eventually_ge_atTop (C + B)] with D hD
  filter_upwards [hc, tiny_small one_pos,
    (tiny_width h.pos).eventually (eventually_Ioc one_pos)] with u hu hu1 ht
  have hb := hb.shrink ht.2 Subset.rfl
  refine ⟨h.entire, hb.mono ((le_add_of_nonneg_left hC.le).trans hD),
    hu.mono ((le_add_of_nonneg_right hB.le).trans hD), fun p hp z hz => ?_⟩
  have hs := ((hu.small h.entire p hp z hz).mono (mul_le_of_le_one_right hC.le hu1)).add
    ((hb z hz).of_le (Nat.le_succ k))
  exact (hs.mono hD).congr (Eventually.of_forall fun _ => (sub_add_cancel _ _).symm)

namespace Control

theorem extra (h : Control k a K f u C)
    (hk : 1 ≤ k) (hu : r.Usable k l u.t u.ε) :
    OnTube (l + 1) (a * u.t) K (r.right.eval f) C := by
  rcases hu.order with rfl | ⟨rfl, hf⟩
  · rw [Nat.sub_add_cancel hk]
    exact h.size _ hu.right
  · rw [flat_eval h.entire _ hf]
    exact h.nominal_bound

theorem small (h : Control k a K f u C)
    (p : Trial m) (hp : p.family.Good k u.t u.ε) :
    OnTube k (a * u.t) K (p.eval f - extend (f nominal)) (C * u.ε) :=
  h.diff.small h.entire p hp

theorem osc (h : Control k a K f u C)
    (p : Trial m) (hp : p.family.Good k u.t u.ε) :
    OnTube (k - 1) (a * u.t) K (p.eval f - p.family.base.eval f) (C * u.ε * u.t) := by
  rw [mul_assoc]
  exact h.diff (p.usable_osc hp) (p.close_osc hp) (mul_pos u.εpos u.tpos)

/-- Real derivative estimate. -/
theorem real (h : Control k a K f u C) (ha : 0 < a)
    (hg : A.Good k u.t u.ε) {p : A.P} (hp : p ∈ ball A.center A.width)
    {x : E} (hx : x ∈ K) :
    CBound k (⇑(f (A.T p)) - ⇑(f nominal)) x (C * u.ε) :=
  bound_real (h.small ⟨A, ⟨_, Fam.real_zone.mpr hp⟩⟩ hg _
    (tube_real (mul_pos ha u.tpos) hx))
    (fun y => (congrArg₂ (· - ·) (A.eval_real f p y) (extend_ofReal _ _)).trans
      (ofReal_sub ..).symm)

end Control

/-! ### Margins -/

theorem Stable.image (h : Stable k a K f R) : IsCompact (f nominal '' K) :=
  h.compact.image (continuous_iff_continuousAt.mpr fun x => (h.entire.real x).continuousAt)

theorem Stable.maps (h : Stable k a K f R) {U : Set E} (ho : IsOpen U)
    (hm : MapsTo (f nominal) K U) :
    ∀ᶠ u in tiny, ∀ {A : Fam m}, A.Good k u.t u.ε →
      ∀ p ∈ ball A.center A.width, MapsTo (f (A.T p)) K U := by
  obtain ⟨b, hb, hbU⟩ := h.image.exists_thickening_subset_open ho hm.image_subset
  obtain ⟨C, hC, hc⟩ := ((eventually_gt_atTop _).and h.control).exists
  filter_upwards [hc, tiny_mul hC (half_pos hb)] with u hu hsmall
  intro A hg p hp x hx
  refine hbU (mem_thickening_iff.mpr ⟨f nominal x, mem_image_of_mem _ hx, ?_⟩)
  rw [dist_eq_norm]
  exact ((hu.real h.pos hg hp hx).norm_le.trans hsmall).trans_lt (half_lt_self hb)

theorem Stable.disjoint {R' : Table m → ℝ}
    (h : Stable k a K f R) (h' : Stable k b K' g R')
    (hd : Disjoint (f nominal '' K) (g nominal '' K')) :
    ∀ᶠ u in tiny, ∀ {A : Fam m}, A.Good k u.t u.ε →
      ∀ p ∈ ball A.center A.width, Disjoint (f (A.T p) '' K) (g (A.T p) '' K') := by
  obtain ⟨_, _, ho, ho', hs, hs', hd⟩ := normal_separation h.image.isClosed h'.image.isClosed hd
  filter_upwards [h.maps ho (mapsTo_iff_image_subset.mpr hs),
    h'.maps ho' (mapsTo_iff_image_subset.mpr hs')] with u hu hu'
  intro A hg p hp
  exact hd.mono (hu hg p hp).image_subset (hu' hg p hp).image_subset

theorem deriv_perturb {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → X} {x : X} (h : CBound k (f - g) x C) (hk : 1 ≤ k)
    (hg : AnalyticAt ℝ g x) :
    ‖fderiv ℝ f x‖ ≤ C + ‖fderiv ℝ g x‖ := by
  have hd := h.contDiffAt.differentiableAt
    (by exact_mod_cast Nat.ne_of_gt (Nat.zero_lt_of_lt hk))
  have he := (hd.hasFDerivAt.add hg.differentiableAt.hasFDerivAt).fderiv
  rw [sub_add_cancel] at he
  rw [he]
  exact (norm_add_le ..).trans (add_le_add_left (h.norm_fderiv_le hk) _)

theorem Stable.contracts (h : Stable k a K f R) (hk : 1 ≤ k) {θ : ℝ} (hθ : 0 < θ)
    (hd : Contracts (f nominal) K (θ / 2)) :
    ∀ᶠ u in tiny, ∀ {A : Fam m}, A.Good k u.t u.ε →
      ∀ p ∈ ball A.center A.width, Contracts (f (A.T p)) K θ := by
  obtain ⟨C, hC, hc⟩ := ((eventually_gt_atTop _).and h.control).exists
  filter_upwards [hc, tiny_mul hC (half_pos hθ)] with u hu hsmall
  intro A hg p hp x hx
  exact (deriv_perturb (hu.real h.pos hg hp hx) hk (h.entire.real x)).trans_lt
    ((add_lt_add_of_le_of_lt hsmall (hd x hx)).trans_eq (add_halves _))

private theorem nearby_deriv {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {f : X → X} {x : X}
    (hf : AnalyticAt ℝ f x) (h : ‖fderiv ℝ f x‖ < C) :
    ∀ᶠ y in 𝓝 x, ‖fderiv ℝ f y‖ < C :=
  hf.fderiv.continuousAt.norm.eventually (gt_mem_nhds h)

theorem Stable.tube_contracts (h : Stable k a K f R) (hk : 1 ≤ k) {θ : ℝ} (hθ : 0 < θ)
    (hd : Contracts (f nominal) K (θ / 2)) :
    ∀ᶠ u in tiny, ∀ p : Trial m, p.family.Good k u.t u.ε →
      ∀ z ∈ tube (a * u.t) K, ‖fderiv ℝ (p.eval f) z‖ < θ := by
  have hx : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z ∈ tube r K,
      ‖fderiv ℝ (extend (f nominal)) z‖ < θ / 2 := by
    refine around_tube h.compact fun x hx => ?_
    refine nearby_deriv (h.entire _).restrictScalars ?_
    exact (h.entire.norm_deriv x).trans_lt (hd x hx)
  obtain ⟨C, hC, hc⟩ := ((eventually_gt_atTop _).and h.control).exists
  filter_upwards [hc, tiny_mul hC (half_pos hθ), (tiny_width h.pos).eventually hx]
    with u hu hsmall hx
  intro p hg z hz
  exact (deriv_perturb (hu.small p hg z hz) hk (h.entire z).restrictScalars).trans_lt
    ((add_lt_add_of_le_of_lt hsmall (hx z hz)).trans_eq (add_halves _))

/-- Condition for a map to enter a new tube, checked on the nominal map.
Here widths are a*t and b*t. -/
structure Enters (a : ℝ) (K : Set E) (b : ℝ) (K' : Set E) (φ : E ≃ E) : Prop where
  convex : Convex ℝ K'
  maps : MapsTo φ K (interior K')
  contracts : Contracts φ K (b / 2 / a / 2)

/-- Tube entry (pointwise in each sufficiently good family). -/
def Entered (a : ℝ) (K : Set E) (b : ℝ) (K' : Set E) (f : Obs m)
    (u : Size) (A : Fam m) : Prop :=
  ∀ p ∈ A.zone, MapsTo (A.eval f p) (tube (a * u.t) K) (tube (b * u.t) K')

private theorem spatial {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) {F : X → X} {x y : X}
    (hd : ∀ z ∈ ball x (a * t), DifferentiableAt ℝ F z)
    (hc : ∀ z ∈ ball x (a * t), ‖fderiv ℝ F z‖ < b / 2 / a)
    (hy : y ∈ ball x (a * t)) :
    dist (F y) (F x) < b / 2 * t := by
  rw [dist_eq_norm]
  have h := (convex_ball ..).norm_image_sub_le_of_norm_fderiv_le hd
    (fun z hz => (hc z hz).le) (mem_ball_self (mul_pos ha ht)) hy
  have hlt : ‖y - x‖ < a * t := dist_eq_norm y x ▸ mem_ball.mp hy
  refine h.trans_lt ((mul_lt_mul_of_pos_left hlt (div_pos (half_pos hb) ha)).trans_eq ?_)
  rw [← mul_assoc, div_mul_cancel₀ _ ha.ne']

/-- If nominal tube entry is verified with derivative slack, then we
enter the target tube even on complex arguments: the spatial part uses
the derivative bound; parameter oscillation is small compared to width. -/
theorem Stable.entered (h : Stable k a K f R) (hk : 1 ≤ k) (hb : 0 < b)
    (he : Enters a K b K' (f nominal)) :
    ∀ᶠ u in tiny, ∀ {A : Fam m}, A.Good k u.t u.ε → Entered a K b K' f u A := by
  obtain ⟨C, hC, hc⟩ := ((eventually_gt_atTop _).and h.control).exists
  filter_upwards [hc, tiny_mul hC (half_pos hb), h.maps isOpen_interior he.maps, h.hol,
    h.tube_contracts hk (div_pos (half_pos hb) h.pos) he.contracts]
    with u hu hsmall hm hh hd
  intro A hg p hp z hz
  obtain ⟨x, hx, hxz⟩ := tube_mem.mp hz
  have ht : ofReal x ∈ tube (a * u.t) K := tube_real (mul_pos h.pos u.tpos) hx
  let y := f (A.T A.center) x
  let P : Trial m := ⟨A, ⟨p, hp⟩⟩
  have hy : y ∈ K' := interior_subset (hm hg _ (mem_ball_self A.width_pos) hx)
  have ho : dist (P.eval f (ofReal x)) (ofReal y) ≤ b / 2 * u.t := by
    rw [dist_eq_norm, ← A.eval_real f A.center x]
    exact (hu.osc P hg _ ht).norm_le.trans (mul_le_mul_of_nonneg_right hsmall u.tpos.le)
  have hs : dist (P.eval f z) (P.eval f (ofReal x)) < b / 2 * u.t :=
    spatial h.pos hb u.tpos
      (fun _ hz => ((hh hg).at_arg hp (tube_ball hx hz)).restrictScalars.differentiableAt)
      (fun _ hz => hd P hg _ (tube_ball hx hz)) hxz
  refine tube_mem.mpr ⟨y, hy, (dist_triangle ..).trans_lt
    ((add_lt_add_of_lt_of_le hs ho).trans_eq ?_)⟩
  rw [← add_mul, add_halves]

theorem eventual_contracts {φ : E ≃ E} (hK : IsCompact K)
    (hf : Entire φ) :
    ∀ᶠ C in atTop, Contracts φ K C := by
  obtain ⟨C, hc⟩ := (around_bound hK (k := 1)
    (fun x _ => (hf.real x).contDiffAt)).exists
  exact (eventually_gt_atTop C).mono fun _ h _ hx =>
    ((hc _ hx).norm_fderiv_le le_rfl).trans_lt h

theorem eventual_enters {φ : E ≃ E} (hK : IsCompact K) (hb : 0 < b)
    (hc : Convex ℝ K') (hf : Entire φ) (hm : MapsTo φ K (interior K')) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), Enters a K b K' φ := by
  have ht : Tendsto (fun a => b / 2 / a / 2) (𝓝[>] (0 : ℝ)) atTop := by
    simp only [div_eq_mul_inv]
    exact (tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity)).atTop_mul_const
      (by positivity)
  exact (ht.eventually (eventual_contracts hK hf)).mono fun _ hd => ⟨hc, hm, hd⟩

theorem Stable.exists_enters (h : Stable k a K f R) :
    ∃ b > 0, ∃ K', IsCompact K' ∧ Enters a K b K' (f nominal) := by
  obtain ⟨r, hr⟩ := h.image.isBounded.subset_ball 0
  have ht : Tendsto (fun b => b / 2 / a / 2) atTop atTop :=
    ((tendsto_id.atTop_div_const zero_lt_two).atTop_div_const h.pos).atTop_div_const zero_lt_two
  obtain ⟨b, hb, hd⟩ := ((eventually_gt_atTop _).and
    (ht.eventually (eventual_contracts h.compact h.entire))).exists
  exact ⟨b, hb, _, isCompact_closedBall _ r, convex_closedBall ..,
    mapsTo_iff_image_subset.mpr (hr.trans ball_subset_interior_closedBall), hd⟩

/-! ### Changing the width, patch or ratio expression -/

theorem Stable.shrink (h : Stable k a K f R) (hb : 0 < b) (hle : b ≤ a)
    (hK : IsCompact K') (hK' : K' ⊆ K) : Stable k b K' f R where
  pos := hb
  compact := hK
  entire := h.entire
  hol := h.hol.mono fun u hu _ hg => (hu hg).mono
    (mul_le_mul_of_nonneg_right hle u.tpos.le) hK'
  ratio := h.ratio.mono fun _ hu _ hg p hp =>
    ⟨fun x hx => (hu hg p hp).analytic x (hK' hx),
     fun x hx => (hu hg p hp).preserves x (hK' hx)⟩
  bound := by
    obtain ⟨C, hC, hc⟩ := h.bound
    exact ⟨C, hC, hc.mono fun u hu _ _ _ hr hc hd =>
      (hu hr hc hd).shrink (mul_le_mul_of_nonneg_right hle u.tpos.le) hK'⟩

theorem Stable.change (h : Stable k a K f R) {R' : Table m → ℝ}
    (he : ∀ᶠ u in tiny, ∀ {A : Fam m}, A.Good k u.t u.ε →
      ∀ p ∈ ball A.center A.width, R (A.T p) = R' (A.T p)) :
    Stable k a K f R' :=
  { h with
    ratio := by
      filter_upwards [h.ratio, he] with u hu he
      intro A hg p hp
      rw [← he hg p hp]
      exact hu hg p hp }

/-! ### Composing stable observations -/

variable {S : Table m → ℝ}

section

private def price (l : ℕ) (C : ℝ) : ℝ :=
  l.factorial * C * (max 1 C) ^ l + lipCoeff l C * C * C

private theorem uniform_price (k : ℕ) (C : ℝ) :
    ∃ D > 0, ∀ l ≤ k, price l C ≤ D := by
  have h : ∀ᶠ D in atTop, ∀ l : Fin (k + 1), price l C ≤ D :=
    eventually_all.mpr (fun _ => eventually_ge_atTop _)
  obtain ⟨D, hD, h⟩ := ((eventually_gt_atTop _).and h).exists
  exact ⟨_, hD, fun l hl => h ⟨l, Nat.lt_succ_of_le hl⟩⟩

private theorem compose_bound {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {F F' G G' : X → X} {l : ℕ} {x : X} {δ : ℝ}
    (hF : CBound l F x C) (hF' : CBound l F' x C)
    (hG' : ∀ z ∈ segment ℝ (F x) (F' x), CBound (l + 1) G' z C)
    (hdF : CBound l (F - F') x (C * δ)) (hdG : CBound l (G - G') (F x) (C * δ)) :
    CBound l (G ∘ F - G' ∘ F') x (price l C * δ) := by
  have h1 := hdG.comp hF
  have h2 := CBound.comp_sub hG' hF.sub_center hF'.sub_center hdF
  have hh := h1.add h2
  rw [← mul_assoc, mul_right_comm _ δ, ← mul_assoc _ C δ, ← add_mul] at hh
  exact hh.congr (Eventually.of_forall fun _ => (sub_add_sub_cancel ..).symm)

end

def post (f g : Obs m) : Obs m := fun T => (f T).trans (g T)

theorem comp_model (hf : A.Evol (a * u.t) K f) (hg : A.Evol (b * u.t) K' g)
    (hm : Entered a K b K' f u A) :
    A.Model (a * u.t) K (post f g) (fun p => A.eval g p ∘ A.eval f p) :=
  hf.model.trans hg.model hm

private theorem conformal_trans {φ ψ : E ≃ E}
    (h : Conformal φ K a) (h' : Conformal ψ K' b) (hm : MapsTo φ K K') :
    Conformal (φ.trans ψ) K (b * a) := by
  refine ⟨fun _ hx => (h'.analytic _ (hm hx)).comp (h.analytic _ hx), fun x hx => ?_⟩
  have ht := (h.analytic x hx).continuousAt
  filter_upwards [h.preserves x hx, (h.analytic x hx).eventually_analyticAt,
    ht.eventually (h'.preserves _ (hm hx)), ht.eventually
      (h'.analytic _ (hm hx)).eventually_analyticAt] with y hy ha hy' ha'
  have he : fderiv ℝ (φ.trans ψ) y =
      (fderiv ℝ ψ (φ y)).comp (fderiv ℝ φ y) :=
    fderiv_comp y ha'.differentiableAt ha.differentiableAt
  rw [he]
  exact hy'.comp_scaled hy

private theorem compose_secure (hf : Control k a K f u C) (hg : Control k b K' g u C)
    (hk : 1 ≤ k) (hc : Convex ℝ K')
    (hm : ∀ {A : Fam m}, A.Good k u.t u.ε → Entered a K b K' f u A)
    (hf' : ∀ {A : Fam m}, A.Good k u.t u.ε → A.Evol (a * u.t) K f)
    (hg' : ∀ {A : Fam m}, A.Good k u.t u.ε → A.Evol (b * u.t) K' g)
    (hp : ∀ l ≤ k, price l C ≤ D) :
    Secures k a K (post f g) u D := by
  intro r l δ hu hd hδ x hx
  have eq (p : Trial m) (h : p.family.Good k u.t u.ε) :
      p.eval (post f g) =ᶠ[𝓝 x] p.eval g ∘ p.eval f :=
    eventually_of_mem (tube_nhds hx) fun _ hz =>
      (comp_model (hf' h) (hg' h) (hm h)).eq p.arg.property hz
  have h₁ := hm hu.left _ r.left.arg.property hx
  have h₂ := hm hu.right _ r.right.arg.property hx
  have h := compose_bound
    ((hf.size r.left hu.left x hx).of_le hu.le)
    ((hf.size r.right hu.right x hx).of_le hu.le)
    (fun z hz => hg.extra hk hu z ((tube_convex hc).segment_subset h₁ h₂ hz))
    (hf.diff hu hd hδ x hx) (hg.diff hu hd hδ _ h₁)
  exact (h.congr ((eq _ hu.left).sub (eq _ hu.right))).mono
    (mul_le_mul_of_nonneg_right (hp l hu.le) hδ.le)

/-- Stability of compositions. -/
theorem Stable.trans (hf : Stable k a K f R) (hg : Stable k b K' g S)
    (hk : 1 ≤ k) (he : Enters a K b K' (f nominal)) :
    Stable k a K (post f g) (fun T => S T * R T) := by
  have hm := hf.entered hk hg.pos he
  refine ⟨hf.pos, hf.compact, hg.entire.comp hf.entire, ?_, ?_, ?_⟩
  · filter_upwards [hm, hf.hol, hg.hol] with _ h hf' hg'
    intro A ha
    exact (comp_model (hf' ha) (hg' ha) (h ha)).evol
  · filter_upwards [hf.maps isOpen_interior he.maps, hf.ratio, hg.ratio] with _ h hf' hg'
    intro A ha p hp
    exact conformal_trans (hf' ha p hp) (hg' ha p hp)
      (fun _ hx => interior_subset (h ha p hp hx))
  · obtain ⟨C, h₁, h₂⟩ := (hf.control.and hg.control).exists
    obtain ⟨D, hD, hp⟩ := uniform_price k C
    refine ⟨D, hD, ?_⟩
    filter_upwards [hm, hf.hol, hg.hol, h₁, h₂] with _ h hf' hg' h₁ h₂
    exact compose_secure h₁ h₂ hk he.convex h hf' hg' hp

/-- Can postcompose by an everywhere stable observation without further
conditions. -/
theorem Stable.post_any (hf : Stable k a K f R) (hk : 1 ≤ k)
    (hg : ∀ b > 0, ∀ K', IsCompact K' → Stable k b K' g S) :
    Stable k a K (post f g) (fun T => S T * R T) := by
  obtain ⟨b, hb, K', hK, he⟩ := hf.exists_enters
  exact hf.trans (hg b hb K' hK) hk he

/-! ### First examples -/

theorem stable_fixed {φ : E ≃ E} {b : ℝ} (he : Entire φ)
    (hr : Conformal φ K b) (ha : 0 < a) (hK : IsCompact K) (k : ℕ) :
    Stable (m := m) k a K (fun _ => φ) (fun _ => b) where
  pos := ha
  compact := hK
  entire := he
  hol := Eventually.of_forall fun _ _ _ => (he.fixed (fun _ => rfl)).evol
  ratio := Eventually.of_forall fun _ _ _ _ _ => hr
  bound := by
    refine ⟨1, one_pos, Eventually.of_forall fun _ r _ _ _ _ hδ => ?_⟩
    have h (p : Trial m) : p.eval (fun _ => φ) = extend φ :=
      he.fixed_eq (fun _ => rfl) p.arg
    rw [Pair.diff, h, h, sub_self, one_mul]
    exact fun _ _ => CBound.zero.mono hδ.le

theorem stable_lookup (k : ℕ) (e : m.Edge) (b : Bool) (hc : IsCompact e.K) :
    Stable k 1 e.K (lookup e b) (fun _ => 1) where
  pos := one_pos
  compact := hc
  entire := by
    rw [lookup, orient_nominal]; exact Entire.id
  hol := Eventually.of_forall fun _ _ h => by rw [one_mul]; exact h.hol e b
  ratio := Eventually.of_forall fun _ _ h p hp => h.regular p hp e b
  bound := ⟨1, one_pos, Eventually.of_forall fun _ _ _ _ _ hc _ => by
    rw [one_mul, one_mul]; exact hc e b⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Contract
