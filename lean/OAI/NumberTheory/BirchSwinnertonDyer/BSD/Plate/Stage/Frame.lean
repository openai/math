module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Exterior

/-!
# Smooth dependence, frames and coefficients
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage

open Filter Set Function TopologicalSpace Module
open scoped Topology ContDiff ComplexConjugate

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {M : Stage X} {N : Stage Y} {P : Stage Z}
variable {x : X} {y : Y} {f : X → Y} {g : Y → X}
variable {i : ℤ} {u v : X → ℂ} {a b : M.Form} {da db : Blade (M.Tx x)}

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]


section Linear
variable {L : X → E →ₗ[ℝ] F}

/-- Apply a smooth family of linear maps, smoothness tested pointwise. -/
lemma SmoothAt.linear_family {v} (h : M.SmoothAt (Room E) v x)
    (hL : ∀ e, M.SmoothAt (Room F) (fun y => L y e) x) :
    M.SmoothAt (Room F) (fun y => L y (v y)) x :=
  (smoothAt_clm_iff (f := fun y => (L y).toContinuousLinearMap) |>.mpr hL).clm_apply h

private lemma inv_family {T : X → E →ₗ[ℝ] E}
    (h : ∀ e, M.SmoothAt (Room E) (fun y => T y e) x) (hx : T x = .id) :
    ∃ R : X → E →ₗ[ℝ] E,
      (∀ e, M.SmoothAt (Room E) (fun y => R y e) x) ∧
      ∀ᶠ y in 𝓝 x, LeftInverse (R y) (T y) ∧ RightInverse (R y) (T y) := by
  let K := Room (E →L[ℝ] E)
  let t y := (T y).toContinuousLinearMap
  have ht : M.SmoothAt K t x := smoothAt_clm_iff.mpr h
  have tx : t x = 1 := by unfold t; rw [hx]; rfl
  have U : ∀ᶠ z in 𝓝 (t x), IsUnit z := Units.isOpen.mem_nhds (tx ▸ isUnit_one)
  have s : K.SmoothAt K Ring.inverse (t x) :=
    smoothAt_room_iff.mpr (U.mono fun _ k => contDiffAt_ringInverse ℝ k.unit)
  refine ⟨fun y => (Ring.inverse (t y)).toLinearMap,
    smoothAt_clm_iff.mp (ht.trans s),?_⟩
  filter_upwards [ht.continuousAt.eventually U] with y k
  exact ⟨fun v => DFunLike.congr_fun (Ring.inverse_mul_cancel _ k) v,
    fun v => DFunLike.congr_fun (Ring.mul_inverse_cancel _ k) v⟩

variable (M L) (hL : ∀ e, M.SmoothAt (Room F) (fun y => L y e) x)
include hL

lemma left_inverse_family (hi : Injective (L x)) :
    ∃ R : X → F →ₗ[ℝ] E,
      (∀ v, M.SmoothAt (Room E) (fun y => R y v) x) ∧
      ∀ᶠ y in 𝓝 x, LeftInverse (R y) (L y) := by
  obtain ⟨g,hg⟩ := (L x).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨R,hR,e⟩ := inv_family (T := fun y => g.comp (L y))
    (fun v => (hL v).linear g) hg
  exact ⟨fun y => (R y).comp g, fun v => hR (g v), e.mono fun _ k => k.1⟩

lemma right_inverse_family (hs : Surjective (L x)) :
    ∃ R : X → F →ₗ[ℝ] E,
      (∀ v, M.SmoothAt (Room E) (fun y => R y v) x) ∧
      ∀ᶠ y in 𝓝 x, RightInverse (R y) (L y) := by
  obtain ⟨g,hg⟩ := (L x).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  obtain ⟨R,hR,e⟩ := inv_family (T := fun y => (L y).comp g) (fun v => hL (g v)) hg
  exact ⟨fun y => g.comp (R y), fun v => (hR v).linear g, e.mono fun _ k => k.2⟩

lemma eventually_injective_family (hi : Injective (L x)) :
    ∀ᶠ y in 𝓝 x, Injective (L y) := by
  obtain ⟨_,_,e⟩ := M.left_inverse_family L hL hi
  exact e.mono fun _ k => k.injective

lemma eventually_surjective_family (hs : Surjective (L x)) :
    ∀ᶠ y in 𝓝 x, Surjective (L y) := by
  obtain ⟨_,_,e⟩ := M.right_inverse_family L hL hs
  exact e.mono fun _ k => k.surjective

lemma eventually_bijective_family (hb : Bijective (L x)) :
    ∀ᶠ y in 𝓝 x, Bijective (L y) :=
  (M.eventually_injective_family L hL hb.1).and (M.eventually_surjective_family L hL hb.2)

lemma smoothAt_linear_family_iff (hi : Injective (L x)) {v : X → E} :
    M.SmoothAt (Room F) (fun y => L y (v y)) x ↔ M.SmoothAt (Room E) v x := by
  obtain ⟨R,hR,e⟩ := M.left_inverse_family L hL hi
  exact ⟨fun h => (h.linear_family hR).congr (e.mono fun _ k => k _),
    fun h => h.linear_family hL⟩

lemma smoothAt_lift_family (hs : Surjective (L x)) {w}
    (hw : M.SmoothAt (Room F) w x) :
    ∃ v, M.SmoothAt (Room E) v x ∧ ∀ᶠ y in 𝓝 x, L y (v y) = w y := by
  obtain ⟨R,hR,e⟩ := M.right_inverse_family L hL hs
  exact ⟨_,hw.linear_family hR,e.mono fun _ k => k _⟩

end Linear

/-! ## Seeing a form in a fixed coordinate system -/

section Screen

variable {c : X → E} {p : E → X}

variable (M) in
/-- Form in chart coordinates: transport a blade to fixed Euclidean space,
using a chart c with inverse p. Inverse is pull by `M.dv c y`. -/
def screen (c : X → E) (p : E → X) (y : X) :
    Blade (M.Tx y) →ₐ[ℂ] Blade E :=
  Blade.pull ((Room E).DTo M p (c y) y)

namespace LocalIso
variable (h : M.LocalIso (Room E) c p x)
include h

lemma screen_pull (z) :
    M.screen c p x (Blade.pull (M.dv c x) z) = z := by
  rw [screen,Blade.pull_pull,← DTo_eq_dv,h.DTo_right rfl,Blade.pull_id]

lemma pull_screen (z) :
    Blade.pull (M.dv c x) (M.screen c p x z) = z := by
  rw [screen,Blade.pull_pull,← DTo_eq_dv,h.DTo_left rfl,Blade.pull_id]

lemma screen_bijective : Bijective (M.screen c p x) :=
  ⟨LeftInverse.injective h.pull_screen,RightInverse.surjective h.screen_pull⟩

lemma screen_eq (a : M.Form) :
    M.screen c p x (a x) = (Room E).pull M p a (c x) :=
  ((Room E).pull_DTo M h.eq a).symm

lemma good_screen_iff :
    M.Good a x ↔ M.SmoothAt (Room (Blade E)) (fun y => M.screen c p y (a y)) x := by
  rw [← h.good_inv_iff,good_room_iff,h.smoothAt_iff]
  have he : (fun y => M.screen c p y (a y)) =ᶠ[𝓝 x]
      (fun y => (Room E).pull M p a (c y)) := h.eventually.mono fun _ k => k.screen_eq a
  exact ⟨(·.congr he.symm),(·.congr he)⟩

lemma good_pull_blade_iff {v : X → Blade E} :
    M.Good (fun y => Blade.pull (M.dv c y) (v y)) x ↔ M.SmoothAt (Room (Blade E)) v x := by
  rw [h.good_screen_iff]
  exact ⟨(·.congr (h.eventually.mono fun _ k => k.screen_pull _)),
    (·.congr (h.eventually.mono fun _ k => (k.screen_pull _).symm))⟩

end LocalIso
end Screen

lemma Good.eventually_ne_zero (ha : M.Good a x) (hx : a x ≠ 0) :
    ∀ᶠ y in 𝓝 x, a y ≠ 0 := by
  have h := M.chart x
  have hs := (h.good_screen_iff.mp ha).continuousAt
  filter_upwards [hs.eventually_ne (show M.screen _ _ x (a x) ≠ 0 from by
    rwa [← map_zero (M.screen _ _ x), ne_eq,h.screen_bijective.injective.eq_iff])]
    with y hy using fun eq => hy (by rw [eq,map_zero])

lemma Good.eventually_ne (ha : M.Good a x) (hb : M.Good b x) (hx : a x ≠ b x) :
    ∀ᶠ y in 𝓝 x, a y ≠ b y := by
  filter_upwards [(ha.sub hb).eventually_ne_zero (sub_ne_zero.mpr hx)] with y hy using sub_ne_zero.mp hy

lemma Good.eq_of_frequently (ha : M.Good a x) (hb : M.Good b x)
    (h : ∃ᶠ y in 𝓝 x, a y = b y) : a x = b x :=
  not_ne_iff.mp fun k => h (ha.eventually_ne hb k)

variable (M) in
lemma exists_good_value (x) (z : Blade (M.Tx x)) : ∃ a, M.Good a x ∧ a x = z :=
  let h := M.chart x
  ⟨_, h.good_pull_blade_iff.mpr (M.smoothAt_const _),h.pull_screen z⟩

/-! ## Linear combinations -/

section
variable (M) (L : ∀ y, E →ₗ[ℝ] Blade (M.Tx y))
  (hL : ∀ v, M.Good (fun y => L y v) x)

private def here (x : X) (y : X) : E →ₗ[ℝ] Blade (M.Model x) :=
  ((M.screen (M.coord x) (M.param x) y).toLinearMap.restrictScalars ℝ).comp (L y)

include hL
omit [FiniteDimensional ℝ E] in
private lemma here_smooth (v) :
    M.SmoothAt (Room (Blade (M.Model x))) (fun y => M.here L x y v) x :=
  (M.chart x).good_screen_iff.mp (hL v)

lemma good_applied {v} (hv : M.SmoothAt (Room E) v x) :
    M.Good (fun y => L y (v y)) x :=
  (M.chart x).good_screen_iff.mpr (hv.linear_family (M.here_smooth L hL))

lemma good_applied_iff (hi : Injective (L x)) {v} :
    M.Good (fun y => L y (v y)) x ↔ M.SmoothAt (Room E) v x :=
  (M.chart x).good_screen_iff.trans (M.smoothAt_linear_family_iff _
    (M.here_smooth L hL) ((M.chart x).screen_bijective.injective.comp hi))

lemma good_exists_applied (hs : Surjective (L x)) {a} (ha : M.Good a x) :
    ∃ v : X → E, M.SmoothAt (Room E) v x ∧ M.Agree x a (fun y => L y (v y)) := by
  obtain ⟨v,hv,k⟩ := M.smoothAt_lift_family _ (M.here_smooth L hL)
    ((M.chart x).screen_bijective.surjective.comp hs) ((M.chart x).good_screen_iff.mp ha)
  refine ⟨_,hv,?_⟩
  filter_upwards [k,(M.chart x).eventually] with y k h using h.screen_bijective.injective k.symm

lemma good_eventually_injective (hi : Injective (L x)) : ∀ᶠ y in 𝓝 x, Injective (L y) := by
  filter_upwards [M.eventually_injective_family _ (M.here_smooth L hL)
    ((M.chart x).screen_bijective.injective.comp hi)] with y hy
  exact fun u v e => hy (congrArg (M.screen _ _ _) e)

lemma good_eventually_surjective (hs : Surjective (L x)) : ∀ᶠ y in 𝓝 x, Surjective (L y) := by
  filter_upwards [M.eventually_surjective_family _ (M.here_smooth L hL)
    ((M.chart x).screen_bijective.surjective.comp hs), (M.chart x).eventually] with y hy h
  intro z
  obtain ⟨v,e⟩ := hy (M.screen (M.coord x) (M.param x) y z)
  exact ⟨v,h.screen_bijective.injective e⟩
end

section Frame
variable (M) {ι : Type} [Fintype ι] {z : ι → M.Form}
  (hz : ∀ i, M.Good (z i) x)
  (hi : LinearIndependent ℂ (fun i => z i x))
  (hs : Submodule.span ℂ (range fun i => z i x) = ⊤)

private def mat (z : ι → M.Form) (y) : (ι → ℂ) →ₗ[ℝ] Blade (M.Tx y) :=
  (Fintype.linearCombination ℂ (fun i => z i y)).restrictScalars ℝ

private lemma mat_inj :
    Injective (M.mat z x) ↔ LinearIndependent ℂ (fun i => z i x) :=
  linearIndependent_iff_injective_fintypeLinearCombination.symm

private lemma mat_surj :
    Surjective (M.mat z x) ↔ Submodule.span ℂ (range fun i => z i x) = ⊤ := by
  rw [← Fintype.range_linearCombination,LinearMap.range_eq_top]; rfl

private lemma sum_eq_mat (c : ι → X → ℂ) :
    (∑ i, c i • z i) = fun y => M.mat z y (fun i => c i y) := by
  funext y; simp [mat,Fintype.linearCombination_apply,Pi.smul_apply']

include hz
private lemma good_mat (v) : M.Good (fun y => M.mat z y v) x := by
  rw [← M.sum_eq_mat (fun i _ => v i)]
  exact M.good_sum fun i _ => (hz i).smul_fn (M.smoothAt_const _)

include hi in
lemma good_combo_iff {c : ι → X → ℂ} :
    M.Good (∑ i, c i • z i) x ↔ ∀ i, M.SmoothAt (Room ℂ) (c i) x := by
  rw [sum_eq_mat,M.good_applied_iff _ (M.good_mat hz) (M.mat_inj.mpr hi),smoothAt_pi_iff]

include hi in
lemma good_combo_apply_iff {c : ι → X → ℂ} :
    M.Good (fun y => ∑ i, c i y • z i y) x ↔ ∀ i, M.SmoothAt (Room ℂ) (c i) x := by
  rw [← M.good_combo_iff hz hi]
  simp [show (∑ i, c i • z i) = fun y => ∑ i, c i y • z i y from by
    funext y; rw [Finset.sum_apply]; rfl]

include hs in
lemma good_iff_combo {a} :
    M.Good a x ↔ ∃ c : ι → X → ℂ, (∀ i, M.SmoothAt (Room ℂ) (c i) x) ∧
      M.Agree x a (∑ i, c i • z i) := by
  constructor
  · intro ha
    obtain ⟨v,hv,e⟩ := M.good_exists_applied _ (M.good_mat hz) (M.mat_surj.mpr hs) ha
    exact ⟨fun i y => v y i,hv.apply, by rw [sum_eq_mat]; exact e⟩
  · rintro ⟨c,hc,e⟩
    apply e.good_iff.mpr
    exact M.good_sum fun i _ => (hz i).smul_fn (hc i)

include hi in
lemma eventually_linearIndependent :
    ∀ᶠ y in 𝓝 x, LinearIndependent ℂ (fun i => z i y) :=
  (M.good_eventually_injective _ (M.good_mat hz) (M.mat_inj.mpr hi)).mono fun _ => M.mat_inj.mp

include hs in
lemma eventually_span :
    ∀ᶠ y in 𝓝 x, Submodule.span ℂ (range fun i => z i y) = ⊤ :=
  (M.good_eventually_surjective _ (M.good_mat hz) (M.mat_surj.mpr hs)).mono fun _ => M.mat_surj.mp

end Frame

section Monomial
variable (M) {ι : Type} [LinearOrder ι]

lemma pword_apply (z : ι → M.Form) (s x) :
    pword z s x = pword (fun i => z i x) s :=
  map_pword (Pi.evalAlgHom ℂ _ x) z s

variable {z : ι → M.Form} {s : Finset ι}

lemma deg_pword (hd : ∀ i ∈ s, M.Deg 1 (z i)) :
    M.Deg s.card (pword z s) := by
  simpa using M.total.deg_pword (d := fun _ => 1) hd

lemma pword_mono {v} (he : ∀ i ∈ s, z i x = Blade.of (v i)) :
    pword z s x = Blade.mono v s := by
  rw [pword_apply]; exact pword_congr he

lemma d_pword_zero (hz : ∀ i ∈ s, M.Good (z i) x) (h0 : ∀ i ∈ s, M.d (z i) x = 0) :
    M.d (pword z s) x = 0 := by
  induction s using Finset.induction_on_min with
  | empty => rw [pword_empty,d_one]; rfl
  | insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at hz h0
    rw [pword_insert _ hi,hz.1.d_mul (M.good_pword hz.2),ih hz.2 h0.2,h0.1]
    simp

variable (b : Basis ι ℂ (Cov (M.Tx x))) (he : ∀ i, z i x = Blade.of (b i))
include he

lemma pword_basis : (fun s => pword z s x) = ⇑(Blade.basis b) := by
  funext s
  rw [Blade.basis_apply]
  exact M.pword_mono fun i _ => he i

variable [Fintype ι] (hz : ∀ i, M.Good (z i) x)
include hz

lemma good_iff_pword {a} :
    M.Good a x ↔ ∃ c : Finset ι → X → ℂ, (∀ s, M.SmoothAt (Room ℂ) (c s) x) ∧
      M.Agree x a (∑ s, c s • pword z s) :=
  M.good_iff_combo (fun _ => M.good_pword fun i _ => hz i)
    (by rw [M.pword_basis b he]; exact Basis.span_eq _)

lemma good_combo_pword {c : Finset ι → X → ℂ} :
    M.Good (∑ s, c s • pword z s) x ↔ ∀ s, M.SmoothAt (Room ℂ) (c s) x :=
  M.good_combo_iff (fun _ => M.good_pword fun i _ => hz i)
    (by rw [M.pword_basis b he]; exact Basis.linearIndependent _)

lemma eventually_basis_pword :
    ∀ᶠ y in 𝓝 x, ∃ e : Basis (Finset ι) ℂ (Blade (M.Tx y)), ∀ s, pword z s y = e s := by
  have h (s : Finset ι) : M.Good (pword z s) x := M.good_pword fun i _ => hz i
  filter_upwards [
    M.eventually_linearIndependent h (by rw [M.pword_basis b he]; exact Basis.linearIndependent _),
    M.eventually_span h (by rw [M.pword_basis b he]; exact Basis.span_eq _)]
    with y i k
  exact ⟨Basis.mk i k.ge, by simp⟩
end Monomial

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage
