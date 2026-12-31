module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Lens.View
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Lens.Fine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Genericity I: variations and Legendre patches

Includes the parametric transversality lemma we will need.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Lens

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set Topology Function
open scoped ContDiff

open SmoothBranching

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

section

/-!
## An equal-dimension (or avoidance) parametric transversality lemma

Using just C¹. The family lives on E × X with values in W, and we
want genericity in E. Near any zero at which we have transversality,
we parameterize the zero set by E (allowing redundancy): by inverse
function it has coordinates in dimension dim E + dim X − dim W ≤ dim E.
Composing the parametrization with first projection gives a map E → E,
so we can apply ordinary equal-dimension Sard. At regular values we have
the desired slice transversality. No need to exhibit measurable sets as
we want only an a.e. result.
-/

open MeasureTheory Module

variable {E X Z W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

private lemma exists_surjection (dim : finrank ℝ W ≤ finrank ℝ E) :
    ∃ p : E →L[ℝ] W, Surjective p := by
  let i : E ≃L[ℝ] W × (Fin (finrank ℝ E - finrank ℝ W) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [finrank_prod, finrank_fintype_fun_eq_card, Fintype.card_fin, Nat.add_sub_of_le dim])
  exact ⟨(ContinuousLinearMap.fst ..).comp i.toContinuousLinearMap, fun w =>
    ⟨i.symm (w, 0), congrArg Prod.fst (i.apply_symm_apply _)⟩⟩

omit [FiniteDimensional ℝ W] in
lemma local_inverse {n : ℕ∞ω} {f : Z → W} {x}
    (c : ContDiffAt ℝ n f x) (ne : n ≠ 0)
    (d : (fderiv ℝ f x).IsInvertible) :
    ∃ g : W → Z, ContDiffAt ℝ n g (f x) ∧
      (∀ᶠ z in 𝓝 x, g (f z) = z) ∧ ∀ᶠ w in 𝓝 (f x), f (g w) = w := by
  obtain ⟨e, de⟩ := d
  have h : HasFDerivAt f e.toContinuousLinearMap x :=
    de.symm ▸ (c.differentiableAt ne).hasFDerivAt
  let r := c.toOpenPartialHomeomorph f h ne
  exact ⟨_, c.to_localInverse h ne,
    r.eventually_left_inverse (c.mem_toOpenPartialHomeomorph_source h ne),
    r.eventually_right_inverse (c.image_mem_toOpenPartialHomeomorph_target h ne)⟩

private lemma resolve {f : Z → W} {x}
    (c : ContDiffAt ℝ 1 f x) (surj : Surjective (fderiv ℝ f x))
    (dim : finrank ℝ Z ≤ finrank ℝ E + finrank ℝ W) :
    ∃ g : E → Z, ∀ᶠ z in 𝓝 x, f z = 0 →
      ∃ e, g e = z ∧ DifferentiableAt ℝ g e ∧ ∀ᶠ e' in 𝓝 e, f (g e') = 0 := by
  let D := fderiv ℝ f x
  let K := LinearMap.ker D.toLinearMap
  have rank : finrank ℝ W + finrank ℝ K = finrank ℝ Z := by
    have h := D.toLinearMap.finrank_range_add_finrank_ker
    rwa [LinearMap.range_eq_top.mpr surj, finrank_top] at h
  obtain ⟨r, hr⟩ := K.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr K.injective_subtype)
  let π := r.toContinuousLinearMap
  have inj : Injective (D.prod π) := by
    refine (injective_iff_map_eq_zero _).mpr fun z e => ?_
    let k : K := ⟨z, congrArg Prod.fst e⟩
    have a : π z = k := DFunLike.congr_fun hr k
    have b : π z = 0 := congrArg Prod.snd e
    exact congrArg Subtype.val (a.symm.trans b)
  let F z := (f z, π z)
  have cF : ContDiffAt ℝ 1 F x := c.prodMk π.contDiff.contDiffAt
  have ne : (1 : ℕ∞ω) ≠ 0 := by decide
  have inv : (fderiv ℝ F x).IsInvertible := by
    have dF : fderiv ℝ F x = D.prod π :=
      ((c.differentiableAt ne).hasFDerivAt.prodMk π.hasFDerivAt).fderiv
    rw [dF]
    exact inv_of_inj inj (by rw [finrank_prod, rank])
  obtain ⟨L, cL, lft, rgt⟩ := local_inverse cF ne inv
  obtain ⟨p, sp⟩ := exists_surjection (show finrank ℝ K ≤ finrank ℝ E by omega)
  let P (e) := ((0 : W), p e)
  have cP : ContDiff ℝ 1 P := contDiff_const.prodMk p.contDiff
  refine ⟨L ∘ P, ?_⟩
  filter_upwards [lft, cF.continuousAt.tendsto.eventually
    ((cL.eventually (by decide)).and rgt.eventually_nhds)] with z l g hz
  obtain ⟨e, he⟩ := sp (π z)
  rw [show F z = P e from Prod.ext hz he.symm] at l g
  exact ⟨e, l, (g.1.comp e cP.contDiffAt).differentiableAt ne,
    ((cP.continuous.tendsto e).eventually g.2).mono fun _ m => congrArg Prod.fst m⟩

lemma ae_local {M I : Type*} [TopologicalSpace M] [SecondCountableTopology M]
    [MeasurableSpace I] {μ : Measure I} {S : Set M} {P : I → M → Prop}
    (loc : ∀ x ∈ S, ∃ U ∈ 𝓝 x, ∀ᵐ i ∂μ, ∀ y ∈ S, y ∈ U → P i y) :
    ∀ᵐ i ∂μ, ∀ x ∈ S, P i x := by
  choose! U hU hp using loc
  have lind : IsLindelof S := isLindelof_iff_lindelofSpace.mpr inferInstance
  obtain ⟨s, ct, sub, cov⟩ := lind.elim_nhds_subcover U hU
  have : ∀ᵐ i ∂μ, ∀ x ∈ s, ∀ y ∈ S, y ∈ U x → P i y :=
    (ae_ball_iff ct).mpr fun x m => hp x (sub x m)
  filter_upwards [this] with i hi y m
  obtain ⟨x, mx, yx⟩ := mem_iUnion₂.mp (cov m)
  exact hi x mx y m yx

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

private lemma sard (f : E → E) :
    ∀ᵐ e ∂μ, ∀ x, DifferentiableAt ℝ f x → f x = e → Surjective (fderiv ℝ f x) := by
  let S := {x | DifferentiableAt ℝ f x ∧ ¬ Surjective (fderiv ℝ f x)}
  have h : μ (f '' S) = 0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
      (fun x hx => hx.1.hasFDerivAt.hasFDerivWithinAt) fun x hx => ?_
    by_contra ne
    exact hx.2 (((fderiv ℝ f x).toLinearMap.equivOfDetNeZero ne).surjective)
  have : ∀ᵐ e ∂μ, e ∉ f '' S := by simpa only [ae_iff, not_not, ofPred_mem_eq] using h
  filter_upwards [this] with e he x d eq
  by_contra n
  exact he ⟨x, ⟨d, n⟩, eq⟩

/-- For a.e. parameter, at any zero of a jointly transverse family, the
map in that slice is transverse. Restricted here to target dimension at
least source dimension, so C¹ is enough. -/
lemma parametric_transverse (f : E × X → W) (dim : finrank ℝ X ≤ finrank ℝ W) :
    ∀ᵐ e ∂μ, ∀ x, ContDiffAt ℝ 1 f (e, x) →
      Surjective (fderiv ℝ f (e, x)) → f (e, x) = 0 →
      Surjective (fderiv ℝ (fun y => f (e, y)) x) := by
  let S := {z | ContDiffAt ℝ 1 f z ∧ Surjective (fderiv ℝ f z)}
  suffices h : ∀ᵐ e ∂μ, ∀ z ∈ S, z.1 = e → f z = 0 →
      Surjective (fderiv ℝ (fun y => f (z.1, y)) z.2) from
    h.mono fun e he x c s => he (e, x) ⟨c, s⟩ rfl
  apply ae_local
  intro z m
  obtain ⟨g, hg⟩ := resolve (E := E) m.1 m.2 (by rw [finrank_prod]; gcongr)
  refine ⟨_, hg, ?_⟩
  filter_upwards [sard μ (fun x => (g x).1)] with e h p mp ok eq zero
  obtain ⟨x, rfl, d, ev⟩ := ok zero
  let D := fderiv ℝ f (g x)
  let T := fderiv ℝ g x
  have df := (mp.1.differentiableAt (by decide)).hasFDerivAt
  have ker : D.comp T = 0 := by
    have e0 : f ∘ g =ᶠ[𝓝 x] (fun _ => 0) := ev
    exact (df.comp x d.hasFDerivAt).unique ((hasFDerivAt_const ..).congr_of_eventuallyEq e0)
  intro w
  obtain ⟨v, hv⟩ := mp.2 w
  have fst := h x d.fst eq
  rw [d.hasFDerivAt.fst.fderiv] at fst
  obtain ⟨t, ht : (T _).1 = _⟩ := fst v.1
  use v.2 - (T t).2
  have sub := (df.comp (f := fun y => ((g x).1, y)) (g x).2
    (hasFDerivAt_prodMk_right (g x).1 (g x).2)).fderiv
  refine (DFunLike.congr_fun sub _).trans ?_
  change D (0, v.2 - (T t).2) = w
  rw [show (0, v.2 - (T t).2) = v - T t from Prod.ext (sub_eq_zero.mpr ht.symm).symm rfl,
    map_sub, show D v = w from hv, show D (T t) = 0 from DFunLike.congr_fun ker t, sub_zero]

end

section

/-!
## Variation calculus

Keep track of parameter variations, and their jets in spatial coordinates.
-/

structure Agree (k : ℕ) (f g : Plane → ℝ) (x : Plane) : Prop where
  fst : ContDiffAt ℝ k f x
  snd : ContDiffAt ℝ k g x
  eq_zero : jnorm k (f - g) x = 0

variable {k : ℕ} {f g f' g' : Plane → ℝ} {x : Plane}

lemma JetsAgree.agree (h : JetsAgree k f g x)
    (df : ContDiffAt ℝ k f x) (dg : ContDiffAt ℝ k g x) : Agree k f g x := by
  refine ⟨df, dg, le_antisymm (jnorm_le_iff.mpr fun i hi => ?_) (jnorm_nonneg ..)⟩
  have hik : (i : ℕ∞ω) ≤ k := by exact_mod_cast hi
  rw [iteratedFDeriv_sub_apply (df.of_le hik) (dg.of_le hik), h i hi, sub_self, norm_zero]

namespace Agree

lemma value (h : Agree k f g x) : f x = g x :=
  sub_eq_zero.mp (norm_le_zero_iff.mp ((norm_le_jnorm k (f - g) x).trans h.eq_zero.le))

lemma congr (h : Agree k f g x) (ef : f' =ᶠ[𝓝 x] f) (eg : g' =ᶠ[𝓝 x] g) :
    Agree k f' g' x :=
  ⟨h.fst.congr_of_eventuallyEq ef, h.snd.congr_of_eventuallyEq eg,
    (jnorm_congr (ef.sub eg)).trans h.eq_zero⟩

lemma mul_left (h : Agree k f g x) (d : ContDiffAt ℝ k f' x) :
    Agree k (f' * f) (f' * g) x := by
  refine ⟨d.mul h.fst, d.mul h.snd, le_antisymm ?_ (jnorm_nonneg ..)⟩
  rw [← mul_sub]
  exact (jnorm_mul (g := f - g) d (h.fst.sub h.snd)).trans (by rw [h.eq_zero, mul_zero])

lemma precomp {r : Plane → Plane} (h : Agree k f g (r x)) (d : ContDiffAt ℝ k r x) :
    Agree k (f ∘ r) (g ∘ r) x :=
  ⟨h.fst.comp x d, h.snd.comp x d, le_antisymm
    ((jnorm_comp (g := f - g) (h.fst.sub h.snd) d).trans (by rw [h.eq_zero, mul_zero, zero_mul]))
      (jnorm_nonneg ..)⟩

lemma spatial (h : Agree (k + 1) f g x) (i) : Agree k (pd i f) (pd i g) x := by
  obtain ⟨df, dg, n⟩ := h
  rw [Nat.cast_succ] at df dg
  refine ⟨cd_pd k df i le_rfl, cd_pd k dg i le_rfl, le_antisymm ?_ (jnorm_nonneg ..)⟩
  have eq : pd i f - pd i g =ᶠ[𝓝 x] pd i (f - g) := by
    filter_upwards [df.eventually (by simp), dg.eventually (by simp)] with y a b
    unfold pd
    rw [fderiv_sub (a.differentiableAt (by simp)) (b.differentiableAt (by simp))]
    rfl
  rw [jnorm_congr eq]
  exact (jnorm_pd (df.sub dg) i).trans n.le

end Agree

/-! ### First-order shorthand -/

variable {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]

/-- C¹ and the derivative sends v to w. -/
structure Push (u : A → B) (a v : A) (w : B) : Prop where
  cd : ContDiffAt ℝ 1 u a
  eq : fderiv ℝ u a v = w

namespace Push

variable {u u' : A → B} {a v : A} {w w' : B} {n : ℕ∞ω}

lemma diff (h : Push u a v w) : DifferentiableAt ℝ u a :=
  h.cd.differentiableAt (by decide)

lemma unique (h : Push u a v w) (g : Push u a v w') : w = w' :=
  h.eq.symm.trans g.eq

lemma asEq (h : Push u a v w) (e : w = w') : Push u a v w' := e ▸ h

lemma congr (h : Push u a v w) (e : u' =ᶠ[𝓝 a] u) : Push u' a v w :=
  ⟨h.cd.congr_of_eventuallyEq e, by rw [e.fderiv_eq, h.eq]⟩

lemma of_cd (c : ContDiffAt ℝ n u a) (v) (le : 1 ≤ n := by decide) :
    Push u a v (fderiv ℝ u a v) := ⟨c.of_le le, rfl⟩

lemma comp {r : B → C} {j} (h : Push r (u a) w j) (g : Push u a v w) :
    Push (fun z => r (u z)) a v j :=
  ⟨h.cd.comp a g.cd, by rw [fderiv_fun_comp a h.diff g.diff,
    ContinuousLinearMap.comp_apply, g.eq, h.eq]⟩

lemma post {r : B → C} {j} (g : Push u a v w) (h : Push r (u a) w j) :
    Push (fun z => r (u z)) a v j :=
  h.comp g

lemma prod {r : A → C} {j} (h : Push u a v w) (g : Push r a v j) :
    Push (fun z => (u z, r z)) a v (w, j) := by
  refine ⟨h.cd.prodMk g.cd, ?_⟩
  rw [(h.diff.hasFDerivAt.prodMk g.diff.hasFDerivAt).fderiv, ← h.eq, ← g.eq]
  rfl

lemma const (w : B) : Push (fun _ => w) a v 0 :=
  ⟨contDiffAt_const, by rw [fderiv_fun_const]; rfl⟩

lemma id (a v : A) : Push (fun z => z) a v v :=
  ⟨contDiffAt_id, by rw [fderiv_fun_id]; rfl⟩

lemma linear (L : A →L[ℝ] B) : Push L a v (L v) :=
  ⟨L.contDiff.contDiffAt, by rw [L.hasFDerivAt.fderiv]⟩

lemma fst (p h : A × B) : Push Prod.fst p h h.1 :=
  linear (a := p) (v := h) (ContinuousLinearMap.fst ℝ A B)

lemma snd (p h : A × B) : Push Prod.snd p h h.2 :=
  linear (a := p) (v := h) (ContinuousLinearMap.snd ℝ A B)

lemma coord {r : A → Plane} {j} (h : Push r a v j) (i) :
    Push (fun z => r z i) a v (j i) :=
  (linear (row i)).comp h

lemma sub (h : Push u a v w) (g : Push u' a v w') :
    Push (fun z => u z - u' z) a v (w - w') :=
  ⟨h.cd.sub g.cd, by rw [fderiv_fun_sub h.diff g.diff, ← h.eq, ← g.eq]; rfl⟩

lemma add (h : Push u a v w) (g : Push u' a v w') :
    Push (fun z => u z + u' z) a v (w + w') :=
  ⟨h.cd.add g.cd, by rw [fderiv_fun_add h.diff g.diff, ← h.eq, ← g.eq]; rfl⟩

lemma mul {r s : A → ℝ} {i j} (h : Push r a v i) (g : Push s a v j) :
    Push (fun z => r z * s z) a v (r a * j + s a * i) :=
  ⟨h.cd.mul g.cd, by rw [fderiv_fun_mul h.diff g.diff, ← h.eq, ← g.eq]; rfl⟩

lemma plane {r : A → Plane} {j : Plane}
    (h : ∀ i, Push (fun z => r z i) a v (j i)) : Push r a v j := by
  have c : ContDiffAt ℝ 1 r a := contDiffAt_pi.mpr fun i => (h i).cd
  exact ⟨c, funext fun i => ((of_cd c v).coord i).unique (h i)⟩

end Push

def dd (v : A) (u : A → B) (a : A) := fderiv ℝ u a v

variable {u : A → B} {a : A} {n : ℕ∞ω}

lemma cd_dd (m) (c : ContDiffAt ℝ n u a) (v)
    (le : m + 1 ≤ n := by decide) : ContDiffAt ℝ m (dd v u) a :=
  (c.fderiv_right le).clm_apply contDiffAt_const

lemma dd_eq (c : ContDiffAt ℝ 2 u a) (v w) :
    dd v (dd w u) a = fderiv ℝ (fderiv ℝ u) a v w :=
  ((Push.linear (ContinuousLinearMap.apply ℝ B w)).comp
    (Push.of_cd (c.fderiv_right (m := 1) le_rfl) v)).eq

lemma dd_comm (c : ContDiffAt ℝ 2 u a) (v w) :
    dd v (dd w u) a = dd w (dd v u) a := by
  rw [dd_eq c, dd_eq c]
  exact (c.isSymmSndFDerivAt (minSmoothness_of_isRCLikeNormedField.le)).eq v w

/-! ### Realization and spatial differentiation -/

variable {F G : A → Plane → ℝ} {z v : A × Plane}

lemma push_slice {H : A × B → C} {a : A} {b v : B} {w}
    (h : Push H (a, b) (0, v) w) :
    Push (fun y => H (a, y)) b v w :=
  h.comp ((Push.const a).prod (Push.id b v))

lemma pd_eq (c : ContDiffAt ℝ 1 (uncurry F) z) (i) :
    pd i (F z.1) z.2 = dd (0, axis i) (uncurry F) z :=
  (push_slice (Push.of_cd c (0, axis i))).eq

lemma pd_eventually (c : ContDiffAt ℝ 1 (uncurry F) z) (i) :
    uncurry (fun p => pd i (F p)) =ᶠ[𝓝 z] dd (0, axis i) (uncurry F) :=
  (c.eventually (by decide)).mono fun _ c' => pd_eq c' i

lemma cd_joint_pd (m) (c : ContDiffAt ℝ n (uncurry F) z) (i)
    (le : m + 1 ≤ n := by decide) :
    ContDiffAt ℝ m (uncurry fun p => pd i (F p)) z :=
  (cd_dd m c _ le).congr_of_eventuallyEq
    (pd_eventually (c.of_le (le_add_self.trans le)) i)

lemma commute (c : ContDiffAt ℝ 2 (uncurry F) z) (i) (v : A × Plane) :
    dd v (uncurry fun p => pd i (F p)) z =
      pd i (fun q => dd v (uncurry F) (z.1, q)) z.2 := by
  conv => lhs; rw [dd, (pd_eventually (c.of_le (by decide)) i).fderiv_eq, ←dd]
  rw [dd_comm c]
  exact (push_slice (Push.of_cd (cd_dd 1 c v) (0, axis i))).eq.symm

/-- The total variation in direction v, viewed as a function on a spatial
slice, agrees to order k with f. -/
structure Realizes (k : ℕ) (z v : A × Plane) (F : A → Plane → ℝ)
    (f : Plane → ℝ) : Prop where
  cd : ContDiffAt ℝ (k + 1) (uncurry F) z
  jets : Agree k (fun q => dd v (uncurry F) (z.1, q)) f z.2

namespace Realizes

lemma push (h : Realizes k z v F f) : Push (uncurry F) z v (f z.2) :=
  ⟨h.cd.of_le le_add_self, h.jets.value⟩

lemma congr (h : Realizes k z v F f)
    (e : uncurry G =ᶠ[𝓝 z] uncurry F) : Realizes k z v G f := by
  refine ⟨h.cd.congr_of_eventuallyEq e, h.jets.congr ?_ (EventuallyEq.refl ..)⟩
  have t : Tendsto (fun q => (z.1, q)) (𝓝 z.2) (𝓝 z) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [t.eventually (e.fderiv (𝕜 := ℝ))] with q eq
  exact DFunLike.congr_fun eq v

lemma spatial (h : Realizes (k + 1) z v F f) (i) :
    Realizes k z v (fun p => pd i (F p)) (pd i f) := by
  have cd := h.cd; rw [Nat.cast_succ] at cd
  have c := cd.of_le (show (2 : ℕ∞ω) ≤ _ from by rw [add_assoc]; exact le_add_self)
  refine ⟨cd_joint_pd _ cd i le_rfl,
    (h.jets.spatial i).congr ?_ (EventuallyEq.refl ..)⟩
  have t : Tendsto (fun q => (z.1, q)) (𝓝 z.2) (𝓝 z) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [t.eventually (c.eventually (by decide))] with q cq
  exact commute cq i v

end Realizes

/-! ### A total derivative split -/

lemma push_split {H : A → B → C} {b}
    (c : ContDiffAt ℝ 1 (uncurry H) (a, b)) (r : A) (s : B) :
    Push (uncurry H) (a, b) (r, s)
      (dd r (fun p => H p b) a + dd s (H a) b) := by
  refine ⟨c, ?_⟩
  rw [show (r, s) = (r, 0) + (0, s) by simp, map_add]
  exact congrArg₂ (· + ·)
    (((Push.id a r).prod (Push.const b)).post (Push.of_cd c _)).eq.symm
    (push_slice (Push.of_cd c (0, s))).eq.symm

lemma cd_dot {U V : A → Plane} (c : ContDiffAt ℝ n U a)
    (d : ContDiffAt ℝ n V a) :
    ContDiffAt ℝ n (fun z => U z ⬝ᵥ V z) a := by
  simp only [dotProduct, Fin.sum_univ_two]
  have s (i) := (contDiffAt_pi.mp c i).mul (contDiffAt_pi.mp d i)
  exact (s 0).add (s 1)

lemma Push.dot {U V : A → Plane} {r i j} (c : Push U a r i) (d : Push V a r j) :
    Push (fun z => U z ⬝ᵥ V z) a r (U a ⬝ᵥ j + i ⬝ᵥ V a) := by
  simp only [dotProduct, Fin.sum_univ_two]
  have s (k) := (c.coord k).mul (d.coord k)
  exact ((s 0).add (s 1)).asEq (by ring)

lemma cd_right {f : A → B → C} {b}
    (h : ContDiffAt ℝ n (uncurry f) (a, b)) : ContDiffAt ℝ n (f a) b :=
  h.comp b (contDiffAt_const.prodMk contDiffAt_id)

end

/-!
## Legendre patches

For a subset J of angular coordinates, form mixed coordinates by keeping
the angles outside J and swapping in the slopes in J. On a patch where
these are coordinates, we generate the remaining angles (i.e., those in J)
as partial derivatives of a potential. Variations of that potential will
also be known explicitly.

We use p = (b, e) in ℝ × E for the family parameter and x in the plane
for the source in a fixed chart. Mixed coordinates q are in a second
copy of the plane.
-/

def Q (L : Lens) (s t : Bool) (J : Set (Fin 2)) (x : Plane) : Plane :=
  splice J (L.X s t x, L.P s t x)

def Usable (L : Lens) (s t : Bool) (J : Set (Fin 2)) (x : Plane) : Prop :=
  (fderiv ℝ (L.Q s t J) x).IsInvertible

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : ℝ × E → Lens} {region : Set (ℝ × E)}
  {p : ℝ × E} {s t : Bool} {J : Set (Fin 2)} {i : Fin 2} {x q : Plane}

structure Wave (F : ℝ × E → Lens) (s t : Bool) (p : ℝ × E) (x : Plane) : Prop where
  X : ContDiffAt ℝ 5 (uncurry fun r => (F r).X s t) (p, x)
  P : ContDiffAt ℝ 5 (uncurry fun r => (F r).P s t) (p, x)
  T : ContDiffAt ℝ 5 (uncurry fun r => (F r).T s) (p, x)
  legendre (v) : dd v ((F p).T s) x = (F p).P s t x ⬝ᵥ dd v ((F p).X s t) x
  target : (F p).hit ((chart s).symm x) ∈ (chart t).source

lemma Fine.regular_wave (h : Fine F region) (m : p ∈ region)
    (w : (F p).Winner s t x) :
    ∀ᶠ z in 𝓝 (p, x), Wave F s t z.1 z.2 := by
  obtain ⟨_, _, a⟩ := h.wave p m
  have d := a s t x w
  obtain ⟨y, my, win⟩ := w
  have lim := (h.near p m).hit _ _ win
  rw [(h.sound p m).hit _ _ win] at lim
  have tc : Tendsto (fun z => (z.1, (chart s).symm z.2)) (𝓝 (p, x))
      (𝓝 p ×ˢ 𝓝 ((chart s).symm x)) :=
    continuousAt_fst.tendsto.prodMk (((chart s).symm.continuousAt (mem_univ x)).tendsto.comp
      continuousAt_snd)
  have ne : (5 : ℕ∞ω) ≠ ∞ := by decide
  filter_upwards [d.angle.eventually ne, d.slope.eventually ne, d.time.eventually ne,
    d.legendre, (lim.comp tc).eventually ((chart t).open_source.eventually_mem my)]
    with z a b c d e
  exact ⟨a, b, c, d, e⟩

lemma Wave.Q (h : Wave F s t p x) (J) :
    ContDiffAt ℝ 5 (uncurry fun r => (F r).Q s t J) (p, x) :=
  (splice J).contDiff.comp_contDiffAt (p, x) (h.X.prodMk h.P)

/-- A Legendre patch. Only the choice of inverse; the actual condition
that it works is imposed locally by Good. -/
structure Frame (F : ℝ × E → Lens) (s t : Bool) (J : Set (Fin 2)) where
  back : ℝ × E → Plane → Plane

namespace Frame

variable (A : Frame F s t J)

structure Data (p : ℝ × E) (q : Plane) : Prop where
  wave : Wave F s t p (A.back p q)
  cd : ContDiffAt ℝ 5 (uncurry A.back) (p, q)
  center : (F p).Q s t J (A.back p q) = q
  left : ∀ᶠ z in 𝓝 (p, A.back p q), A.back z.1 ((F z.1).Q s t J z.2) = z.2

structure Good (p : ℝ × E) (q : Plane) : Prop extends A.Data p q where
  neighborhood : ∀ᶠ z in 𝓝 (p, q), A.Data z.1 z.2

/-- Regularity on the patch, plus winner. -/
structure Win (region : Set (ℝ × E)) (p : ℝ × E) (q : Plane) : Prop
    extends A.Good p q where
  mem : p ∈ region
  win : (F p).Winner s t (A.back p q)

variable {A}

lemma Good.eventually (h : A.Good p q) :
    ∀ᶠ z in 𝓝 (p, q), A.Good z.1 z.2 :=
  (h.neighborhood.and h.neighborhood.eventually_nhds).mono fun _ g => ⟨g.1, g.2⟩

lemma exists_frame [FiniteDimensional ℝ E] (h : Fine F region) (m : p ∈ region)
    (w : (F p).Winner s t x) (use : (F p).Usable s t J x) :
    ∃ A : Frame F s t J, ∀ᶠ z in 𝓝 (p, x),
      ∃ q, A.back z.1 q = z.2 ∧ A.Good z.1 q := by
  have near := h.regular_wave m w
  let f := uncurry fun r => (F r).Q s t J
  let g z := (z.1, f z)
  have cf : ContDiffAt ℝ 5 f (p, x) := near.self_of_nhds.Q J
  have cg : ContDiffAt ℝ 5 g (p, x) := contDiffAt_fst.prodMk cf
  have ne : (5 : ℕ∞ω) ≠ 0 := by decide
  have inv : (fderiv ℝ g (p, x)).IsInvertible := by
    have d := cf.differentiableAt ne
    unfold g
    rw [differentiableAt_fst.fderiv_prodMk d, fderiv_fst]
    apply invertible_triangular
    rw [← fderiv_slice2 d]
    exact use
  obtain ⟨b, cb, l, r⟩ := local_inverse cg ne inv
  let A : Frame F s t J := ⟨fun p q => (b (p, q)).2⟩
  have lim := cb.continuousAt.tendsto
  rw [l.self_of_nhds] at lim
  have data : ∀ᶠ z in 𝓝 (g (p, x)), A.Data z.1 z.2 := by
    filter_upwards [r, cb.eventually (by decide),
      lim.eventually near, lim.eventually l.eventually_nhds] with z rr cc wave left
    have ea : b z = (z.1, A.back z.1 z.2) :=
      Prod.ext (show (g (b z)).1 = z.1 from congrArg Prod.fst rr) rfl
    rw [ea] at wave left rr
    exact ⟨wave, cc.snd, congrArg Prod.snd rr, left.mono fun _ e => congrArg Prod.snd e⟩
  use A
  filter_upwards [l, cg.continuousAt.tendsto.eventually data.eventually_nhds] with z l d
  exact ⟨f z, congrArg Prod.snd l, d.self_of_nhds, d⟩

lemma Good.slice (h : A.Good p q) : ∀ᶠ r in 𝓝 q, A.Good p r :=
  (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h.eventually

variable (A)

def angle (p : ℝ × E) (q : Plane) := (F p).X s t (A.back p q)
def component (i : Fin 2) (p : ℝ × E) (q : Plane) := A.angle p q i

def mask (J : Set (Fin 2)) : Plane →L[ℝ] Plane :=
  (splice J).comp (ContinuousLinearMap.inr ..)

def potential (p : ℝ × E) (q : Plane) :=
  (mask J q) ⬝ᵥ A.angle p q - (F p).T s (A.back p q)

variable {A}

lemma Good.angle (h : A.Good p q) :
    ContDiffAt ℝ 5 (uncurry A.angle) (p, q) :=
  h.wave.X.comp (f := fun z => (z.1, uncurry A.back z)) (p, q)
      (contDiffAt_fst.prodMk h.cd)

lemma Good.potential (h : A.Good p q) :
    ContDiffAt ℝ 5 (uncurry A.potential) (p, q) :=
  (cd_dot ((mask J).contDiff.comp_contDiffAt _ contDiffAt_snd) h.angle).sub
    (h.wave.T.comp (f := fun z => (z.1, uncurry A.back z)) (p, q)
      (contDiffAt_fst.prodMk h.cd))

lemma mask_mem (mi : i ∈ J) (v) : mask J v i = v i :=
  splice_mem mi (0, v)

lemma Good.vert (h : A.Good p q) (mi : i ∈ J) :
    q i = (F p).P s t (A.back p q) i :=
  (congrFun h.center i).symm.trans (splice_mem mi _)

lemma Good.horiz (h : A.Good p q) (ni : i ∉ J) : A.angle p q i = q i :=
  ((congrFun h.center i).symm.trans (splice_not_mem ni _)).symm

lemma Good.cancel (h : A.Good p q) {r w dx}
    (hw : ∀ i, i ∉ J → w i = 0)
    (d : Push (uncurry A.angle) (p, q) (r, w) dx) :
    mask J q ⬝ᵥ dx = (F p).P s t (A.back p q) ⬝ᵥ dx := by
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases mi : i ∈ J
  · rw [mask_mem mi, h.vert mi]
  · have eq : dx i = w i := (d.coord i).unique
      (((Push.snd (p, q) (r, w)).coord i).congr (h.eventually.mono fun _ g => g.horiz mi))
    rw [eq, hw i mi, mul_zero, mul_zero]

def defect (F : ℝ × E → Lens) (s t : Bool) (p : ℝ × E) (x : Plane) (r : ℝ × E) :=
  dd r (fun z => (F z).T s x) p -
    (F p).P s t x ⬝ᵥ dd r (fun z => (F z).X s t x) p

/-- Fundamental identity for variations holding the horizontal angles
fixed. -/
lemma Good.identity (h : A.Good p q) (r : ℝ × E) (w : Plane)
    (hw : ∀ i, i ∉ J → w i = 0) :
    dd (r, w) (uncurry A.potential) (p, q) =
      mask J w ⬝ᵥ A.angle p q - defect F s t p (A.back p q) r := by
  let v := dd (r, w) (uncurry A.back) (p, q)
  have b := (Push.fst (p, q) (r, w)).prod (Push.of_cd h.cd _)
  have le : (1 : ℕ∞ω) ≤ 5 := by decide
  have x := b.post (push_split (h.wave.X.of_le le) r v)
  have t' := b.post (push_split (h.wave.T.of_le le) r v)
  have k := (Push.snd (p, q) (r, w)).post (Push.linear (mask J))
  have var := (k.dot x).sub t'
  refine var.eq.trans ?_
  change mask J q ⬝ᵥ _ + mask J w ⬝ᵥ A.angle p q - _ = _
  rw [h.cancel hw x, dotProduct_add, h.wave.legendre]
  unfold defect
  abel

lemma Good.pd_potential (h : A.Good p q) (mi : i ∈ J) :
    pd i (A.potential p) q = A.component i p q := by
  have yr (j) (n : j ∉ J) : axis i j = 0 :=
    axis_of_ne (fun e => n (e.symm ▸ mi))
  have keep : mask J (axis i) = axis i := by
    funext j
    by_cases m : j ∈ J
    · exact mask_mem m _
    · exact (splice_not_mem m (0, axis i)).trans (yr j m).symm
  refine (pd_eq (h.potential.of_le (by decide)) i).trans ?_
  rw [h.identity 0 (axis i) yr, keep]
  simp [axis, component, defect, dd]

def dir (v : E) : (ℝ × E) × Plane := ((0, v), 0)

lemma Good.param (h : A.Good p q) (v : E) :
    dd (dir v) (uncurry A.potential) (p, q) =
      -defect F s t p (A.back p q) (0, v) := by
  rw [dir, h.identity _ 0 (fun _ _ => rfl), map_zero, zero_dotProduct, zero_sub]

variable {R : Bool → E → Plane → ℝ}

/-- Transfer of the jet control. To realize a jet f as a potential
variation, we need a certain jet g of input variation. This is for
arbitrary v, to allow the simultaneous realization at a pair. -/
lemma Good.transfer (h : A.Good p q) (rich : Rich R)
    (wave : WaveAt F p (R s) s t (A.back p q))
    {k : ℕ} (le : k ≤ 4) {f} (cf : ContDiffAt ℝ k f q) :
    ∃ g, ContDiffAt ℝ k g (A.back p q) ∧
      ∀ v, JetsAgree k (R s v) g (A.back p q) →
        Realizes k (p, q) (dir v) A.potential f := by
  obtain ⟨m, cm, nz, eq⟩ := wave.variation
  let g x := f ((F p).Q s t J x) / -m x
  have k4 : (k : ℕ∞ω) ≤ 4 := by exact_mod_cast le
  have k5 : (k : ℕ∞ω) ≤ 5 := k4.trans (by decide)
  have cg : ContDiffAt ℝ k g (A.back p q) :=
    ((h.center.symm ▸ cf : ContDiffAt ℝ k f ((F p).Q s t J (A.back p q))).comp _
      ((cd_right (h.wave.Q J)).of_le k5)).div (cm.neg.of_le k4) (neg_ne_zero.mpr nz)
  refine ⟨g, cg, fun v jets => ⟨h.potential.of_le (add_le_add_left k4 1), ?_⟩⟩
  have a := jets.agree ((rich.reg s v _).of_le k4) cg
  have b := cd_right h.cd
  refine ((a.mul_left (cm.neg.of_le k4)).precomp (b.of_le k5)).congr ?_ ?_
  · filter_upwards [h.slice, b.continuousAt.tendsto.eventually (eq v)] with r hr e
    refine (hr.param v).trans ?_
    exact (congrArg Neg.neg e).trans (neg_mul _ _).symm
  · filter_upwards [h.slice, b.continuousAt.tendsto.eventually (cm.continuousAt.eventually_ne nz)]
      with r hr ne
    change f r = -m (A.back p r) * (f _ / _)
    rw [hr.center, mul_div_cancel₀ _ (neg_ne_zero.mpr ne)]

lemma Good.component_jet (h : A.Good p q) (mi : i ∈ J) {k v f}
    (r : Realizes (k + 1) (p, q) v A.potential f) :
    Realizes k (p, q) v (A.component i) (pd i f) :=
  (r.spatial i).congr (h.eventually.mono fun _ g => (g.pd_potential mi).symm)

lemma Win.one (h : A.Win region p q) (fine : Fine F region)
    {f} (cf : ContDiffAt ℝ 4 f q) :
    ∃ v, Realizes 4 (p, q) (dir v) A.potential f := by
  obtain ⟨_, rich, w⟩ := fine.wave p h.mem
  obtain ⟨g, cg, t⟩ := h.transfer rich (w _ _ _ h.win) le_rfl cf
  obtain ⟨v, jets⟩ := rich.one s _ g cg
  exact ⟨v, t v jets⟩

def edge (A : Frame F s t J) (p : ℝ × E) (q : Plane) :=
  (chart s).symm (A.back p q)

lemma Win.pair {s' t' J'} {B : Frame F s' t' J'} {q'}
    (h : A.Win region p q) (h' : B.Win region p q')
    (fine : Fine F region) (ne : A.edge p q ≠ B.edge p q')
    {f f'} (cf : ContDiffAt ℝ 3 f q) (cf' : ContDiffAt ℝ 3 f' q') :
    ∃ v, Realizes 3 (p, q) (dir v) A.potential f ∧
          Realizes 3 (p, q') (dir v) B.potential f' := by
  obtain ⟨_, rich, w⟩ := fine.wave p h.mem
  have le : 3 ≤ 4 := by decide
  obtain ⟨g, cg, t⟩ := h.transfer rich (w _ _ _ h.win) le cf
  obtain ⟨g', cg', t'⟩ := h'.transfer rich (w _ _ _ h'.win) le cf'
  obtain ⟨v, jets, jets'⟩ := rich.pair s s' _ _ ne g g' cg cg'
  exact ⟨v, t v jets, t' v jets'⟩

def view (A : Frame F s t {i}) (p : ℝ × E) : View (F p) s t i :=
  ⟨(F p).P s t, A.back p⟩

lemma Good.here {A : Frame F s t {i}} (h : A.Good p q) :
    (A.view p).Here q :=
  ⟨(cd_right h.wave.X).of_le (by decide), (cd_right h.wave.P).of_le (by decide),
    (cd_right h.cd).of_le (by decide), h.slice.mono fun _ g => g.center,
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h.left,
    h.wave.target⟩

lemma Good.heres {A : Frame F s t {i}} (h : A.Good p q) :
    ∀ᶠ r in 𝓝 q, (A.view p).Here r :=
  h.slice.mono fun _ g => g.here

end Frame

/-! ### Finding frames -/

lemma two_cases {i j : Fin 2} (ne : i ≠ j) (k : Fin 2) : k = i ∨ k = j := by omega

lemma plane_ext {i j : Fin 2} (ne : i ≠ j) {u v : Plane}
    (a : u i = v i) (b : u j = v j) : u = v := by
  funext k
  rcases two_cases ne k with rfl | rfl
  exact a
  exact b

private lemma dot_two {i j : Fin 2} (ne : i ≠ j) (u v : Plane) :
    u ⬝ᵥ v = u i * v i + u j * v j := by
  rw [dotProduct, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> first | contradiction | rfl | exact add_comm ..

private lemma triangle {D : Plane →L[ℝ] Plane} {i j : Fin 2} {v w : Plane}
    (ne : i ≠ j) (a : D v i ≠ 0) (b : D w i = 0) (c : D w j ≠ 0) :
    D.IsInvertible := by
  refine inv_of_surj fun z => ?_
  let r := z i / D v i
  let s := (z j - r * D v j) / D w j
  refine ⟨r • v + s • w, ?_⟩
  rw [map_add, map_smul, map_smul]
  refine plane_ext ne ?_ ?_
  · change r * D v i + s * D w i = _
    rw [b, mul_zero, add_zero]
    exact div_mul_cancel₀ _ a
  · change r * D v j + _ / _ * D w j = _
    rw [div_mul_cancel₀ _ c, add_sub_cancel]

private lemma isotropic {T : Plane → ℝ} {P X : Plane → Plane}
    (ct : ContDiffAt ℝ 2 T x) (cp : ContDiffAt ℝ 2 P x) (cx : ContDiffAt ℝ 2 X x)
    (leg : ∀ᶠ y in 𝓝 x, ∀ v, dd v T y = P y ⬝ᵥ dd v X y)
    (v w : Plane) :
    dd v P x ⬝ᵥ dd w X x = dd w P x ⬝ᵥ dd v X x := by
  have d (u v) : dd u (dd v T) x =
      P x ⬝ᵥ dd u (dd v X) x + dd u P x ⬝ᵥ dd v X x :=
    (((Push.of_cd cp u).dot (Push.of_cd (cd_dd 1 cx v) u)).congr
      (show dd v T =ᶠ[𝓝 x] _ from leg.mono fun _ h => h v)).eq
  have eq := dd_comm ct v w
  rw [d, d, dd_comm cx] at eq
  exact add_left_cancel eq

def Flat (L : Lens) (s t : Bool) (x : Plane) : Prop :=
  fderiv ℝ (L.X s t) x = 0

lemma Q_univ (L : Lens) (s t : Bool) : L.Q s t univ = L.P s t :=
  funext fun _ => funext fun i => splice_mem (mem_univ i) _

lemma Fine.full (h : Fine F region) (m : p ∈ region) (w : (F p).Winner s t x)
    (flat : (F p).Flat s t x) : (F p).Usable s t univ x := by
  obtain ⟨_, _, r⟩ := h.wave p m
  rw [Usable, Q_univ]
  exact inv_of_inj ((injective_iff_map_eq_zero _).mpr fun v =>
    (r _ _ _ w).immersion v (by rw [flat]; rfl))

/-- At a singular but non-flat winner, find a mixed frame. Choose a
horizontal coordinate with nonzero angle derivative; isotropy and immersion
then ensure the complementary slope coordinate detects the kernel. -/
lemma Fine.mixed (h : Fine F region) (m : p ∈ region) (win : (F p).Winner s t x)
    (low : ¬ Injective (fderiv ℝ ((F p).X s t) x))
    (nz : ¬ (F p).Flat s t x) : ∃ j, (F p).Usable s t {j} x := by
  obtain ⟨_, _, r⟩ := h.wave p m
  have reg := h.regular_wave m win
  have a := reg.self_of_nhds
  have le : (2 : ℕ∞ω) ≤ 5 := by decide
  have cx := (cd_right a.X).of_le le
  have cp := (cd_right a.P).of_le le
  let X := fderiv ℝ ((F p).X s t) x
  let P := fderiv ℝ ((F p).P s t) x
  obtain ⟨v, i, vi⟩ : ∃ v i, X v i ≠ 0 := by
    by_contra! all
    exact nz (ContinuousLinearMap.ext fun v => funext (all v))
  obtain ⟨j, ji⟩ := exists_ne i
  rw [injective_iff_map_eq_zero] at low
  push Not at low
  obtain ⟨w, xw : X _ = _, wn⟩ := low
  have ortho : P w ⬝ᵥ X v = P v ⬝ᵥ X w := by
    refine isotropic ((cd_right a.T).of_le le) cp cx ?_ w v
    filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually reg] with _ g
    exact g.legendre
  have wj : P w j ≠ 0 := by
    intro e
    rw [xw, dotProduct_zero, dot_two ji, e, zero_mul, zero_add] at ortho
    exact wn ((r _ _ _ win).immersion w xw
      (plane_ext ji e ((mul_eq_zero.mp ortho).resolve_right vi)))
  let D := fderiv ℝ ((F p).Q s t {j}) x
  have mix (u) : D u = splice {j} (X u, P u) :=
    (((Push.of_cd cx u).prod (Push.of_cd cp u)).post (Push.linear (splice {j}))).eq
  have row (u) : D u i = X u i := by rw [mix, splice_not_mem (show i ∉ ({j} : Set _) from ji.symm)]
  refine ⟨j, triangle (D := D) (v := v) (w := w) ji.symm ?_ ?_ ?_⟩
  · rwa [row]
  · rw [row, xw]; rfl
  · rw [mix, splice_mem (mem_singleton j)]; exact wj

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Lens
