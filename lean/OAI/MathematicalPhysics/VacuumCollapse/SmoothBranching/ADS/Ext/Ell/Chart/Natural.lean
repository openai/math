module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Chart.Whirl
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# A criterion for covariance and Wick rotation

A binary tensor operator (taking in a metric, and one other tensor field)
may be expressed as a function of the 2-jets. We give conditions
which make it well behaved on exterior/Wick pairs. In particular,
to check covariance it suffices to check on smooth complex fields.
It then holds at lower regularity and leads to preservation of
the `Linked` property by Wick rotation (see `Natural.pair_linked`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Chart

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Filter Ax

open SmoothBranching.Extensions

variable {k l : Rank}

/-- The through-order-two jet at a point, last group indexed i j for ∂ᵢ∂ⱼ. -/
abbrev JetTwo (E : Type*) := E × (Fin 4 → E) × (Fin 4 → Fin 4 → E)

def jetTwo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : V 4 → E) (p : V 4) : JetTwo E :=
  (u p, (fun i => pd i u p), fun i j => pd i (pd j u) p)

def JetTwo.map {E F : Type*} (f : E → F) (s : JetTwo E) : JetTwo F :=
  (f s.1, (fun i => f (s.2.1 i)), fun i j => f (s.2.2 i j))

variable {p : V 4}

section JetTwos
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {u v : V 4 → E}

lemma jetTwo_congr (h : u =ᶠ[𝓝 p] v) : jetTwo u p = jetTwo v p :=
  Prod.ext h.self_of_nhds
    (Prod.ext (funext fun i => (h.pd i).self_of_nhds)
      (funext fun i => funext fun j => ((h.pd j).pd i).self_of_nhds))

private lemma dpd (hu : ContDiffAt ℝ 2 u p) (i : Fin 4) :
    DifferentiableAt ℝ (pd i u) p :=
  (hu.pd (m := 1) i le_rfl).differentiableAt one_ne_zero

lemma jetTwo_clm (L : E →L[ℝ] F) (hu : ContDiffAt ℝ 2 u p) :
    jetTwo (fun q => L (u q)) p = (jetTwo u p).map L := by
  refine Prod.ext rfl (Prod.ext
    (funext fun _ => pd_clm_comp L (hu.differentiableAt two_ne_zero))
    (funext fun i => funext fun j => ?_))
  have h := (hu.eventually (by decide)).mono fun _ hx =>
    pd_clm_comp (i := j) L (hx.differentiableAt two_ne_zero)
  exact (Filter.EventuallyEq.pd_eq h).trans (pd_clm_comp L (dpd hu j))

def JetTwo.bind (s : JetTwo E) (f : E → F) : JetTwo F :=
  (f s.1, (fun i => fderiv ℝ f s.1 (s.2.1 i)),
    fun i j => fderiv ℝ (fderiv ℝ f) s.1 (s.2.1 i) (s.2.1 j) +
      fderiv ℝ f s.1 (s.2.2 i j))

lemma jetTwo_comp {f : E → F} (hf : ContDiffAt ℝ 2 f (u p))
    (hu : ContDiffAt ℝ 2 u p) :
    jetTwo (f ∘ u) p = (jetTwo u p).bind f := by
  have hd := hu.differentiableAt two_ne_zero
  refine Prod.ext rfl (Prod.ext
    (funext fun _ => pd_comp (hf.differentiableAt two_ne_zero) hd)
    (funext fun i => funext fun j => ?_))
  have h : pd j (f ∘ u) =ᶠ[𝓝 p] fun x => ((fderiv ℝ f) ∘ u) x (pd j u x) := by
    filter_upwards [hu.eventually (by decide), hd.continuousAt.eventually
      (hf.eventually (by decide))] with x h₁ h₂
    exact pd_comp (h₂.differentiableAt two_ne_zero) (h₁.differentiableAt two_ne_zero)
  refine h.pd_eq.trans ?_
  have d := (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [pd_clm_apply (d.comp p hd) (dpd hu j), pd_comp d hd]
  rfl

private lemma pair_eq {z w : V 4 → E × F}
    (hz : ContDiffAt ℝ 2 z p) (hw : ContDiffAt ℝ 2 w p)
    (a : jetTwo (fun q => (z q).1) p = jetTwo (fun q => (w q).1) p)
    (b : jetTwo (fun q => (z q).2) p = jetTwo (fun q => (w q).2) p) :
    jetTwo z p = jetTwo w p := by
  let L := ContinuousLinearMap.fst ℝ E F
  let R := ContinuousLinearMap.snd ℝ E F
  replace a := (jetTwo_clm L hz).symm.trans (a.trans (jetTwo_clm L hw))
  replace b := (jetTwo_clm R hz).symm.trans (b.trans (jetTwo_clm R hw))
  simp only [JetTwo.map, Prod.mk.injEq, funext_iff] at a b
  exact Prod.ext (Prod.ext a.1 b.1) (Prod.ext
    (funext fun i => Prod.ext (a.2.1 i) (b.2.1 i))
    (funext fun i => funext fun j => Prod.ext (a.2.2 i j) (b.2.2 i j)))

/-! Smooth replacement, agreeing also after pullback -/

private lemma taylor {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    ∃ g : E → F, ContDiff ℝ ω g ∧ g x = f x ∧
      fderiv ℝ g x = fderiv ℝ f x ∧
      fderiv ℝ (fderiv ℝ g) x = fderiv ℝ (fderiv ℝ f) x := by
  let L := fderiv ℝ f x
  let H := fderiv ℝ (fderiv ℝ f) x
  have sym : H.flip = H := ContinuousLinearMap.ext fun _ => ContinuousLinearMap.ext fun _ =>
    hf.isSymmSndFDerivAt (by simp) _ _
  let g (y : E) := f x + (L (y - x) + (2 : ℝ)⁻¹ • H (y - x) (y - x))
  have d (y : E) := (hasFDerivAt_id (𝕜 := ℝ) y).sub_const x
  have e : fderiv ℝ g = fun y => L + H (y - x) := by
    ext1 y
    have d₂ := ((H.hasFDerivAt.comp y (d y)).clm_apply (d y)).const_smul (2 : ℝ)⁻¹
    refine (((L.hasFDerivAt.comp y (d y)).add d₂).const_add (f x)).fderiv.trans ?_
    simp only [Function.comp_apply, id_eq, ContinuousLinearMap.comp_id, sym]
    rw [← two_smul ℝ, inv_smul_smul₀ two_ne_zero]
  refine ⟨g, ?_, by simp [g], by simp only [e, sub_self, map_zero, add_zero, L], ?_⟩
  · have dz : ContDiff ℝ ω (fun y => y - x) := contDiff_id.sub contDiff_const
    exact contDiff_const.add ((L.contDiff.comp dz).add
      (((H.contDiff.comp dz).clm_apply dz).const_smul _))
  · rw [e]; exact ((H.hasFDerivAt.comp x (d x)).const_add L).fderiv

private lemma replacement [FiniteDimensional ℝ E] (hu : ContDiffAt ℝ 2 u p)
    (S : Submodule ℝ E) (hs : ∀ᶠ q in 𝓝 p, u q ∈ S) :
    ∃ v : V 4 → E, ContDiff ℝ ω v ∧ (∀ q, v q ∈ S) ∧
      ∀ (q : V 4) (f : V 4 → V 4), f q = p → ContDiffAt ℝ 2 f q →
      jetTwo (v ∘ f) q = jetTwo (u ∘ f) q := by
  obtain ⟨w, hw, a, b, c⟩ := taylor hu
  obtain ⟨T, ht⟩ := S.exists_isCompl
  let P : E →L[ℝ] E := (S.subtype.comp (S.projectionOnto T ht)).toContinuousLinearMap
  refine ⟨P ∘ w, P.contDiff.comp hw, fun _ => Subtype.property _, ?_⟩
  rintro q f rfl hf
  have cd := (hw.contDiffAt (x := f q)).of_le (show (2 : ℕ∞ω) ≤ _ from le_top)
  have e : jetTwo (w ∘ f) q = jetTwo (u ∘ f) q := by
    rw [jetTwo_comp cd hf, jetTwo_comp hu hf]
    simp only [JetTwo.bind, jetTwo, a, b, c]
  refine (jetTwo_clm P (cd.comp q hf)).trans ?_
  rw [e, ← jetTwo_clm P (hu.comp q hf)]
  exact jetTwo_congr ((hf.continuousAt.eventually hs).mono fun x hx => congrArg Subtype.val
    (Submodule.projectionOnto_apply_left ht ⟨u (f x), hx⟩))

end JetTwos

/-! ## Regularity of tensor inputs -/

variable {𝕜 : Type} [RCLike 𝕜]

/-- Pullback by a coordinate map. -/
def back (k : Rank) (φ : V 4 → V 4) (u : V 4 → k.Ten 𝕜) (p : V 4) : k.Ten 𝕜 :=
  k.pull ((jacmat φ p).map (algebraMap ℝ 𝕜)) (u (φ p))

lemma back_real (k : Rank) (φ : V 4 → V 4) (u : V 4 → k.R) (p : V 4) :
    back k φ u p = k.pull (jacmat φ p) (u (φ p)) := rfl

lemma cast_back (k : Rank) (φ : V 4 → V 4) (u : V 4 → k.R) :
    k.cast ∘ back k φ u = back k φ (k.cast ∘ u) :=
  funext fun _ => k.cast_pull ..

/-- Optional metric condition on an input (`true` to require). -/
def Usable (k : Rank) (metric : Bool) : k.Ten 𝕜 → Prop :=
  if metric then Rank.rec (motive := fun r => r.Ten 𝕜 → Prop)
    (fun _ => True) (fun t => t.det ≠ 0) k
  else fun _ => True

variable {m : Bool}

lemma Usable.pull {t : k.Ten 𝕜} (h : Usable k m t) {J : Matrix (Fin 4) (Fin 4) 𝕜} (hJ : J.det ≠ 0) :
    Usable k m (k.pull J t) := by
  cases m
  · exact True.intro
  cases k
  · exact True.intro
  · change (Jᵀ * t * J).det ≠ 0
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hJ h) hJ

private lemma mapped_ne {J : M₄} (hJ : J.det ≠ 0) :
    (J.map (algebraMap ℝ 𝕜)).det ≠ 0 := by
  change ((algebraMap ℝ 𝕜).mapMatrix J).det ≠ 0
  rw [← RingHom.map_det, Ne, map_eq_zero]
  exact hJ

lemma Usable.cast {t : k.R} (h : Usable k m t) : Usable k m (k.cast t) := by
  cases m
  · exact True.intro
  cases k
  · exact True.intro
  · exact mapped_ne (𝕜 := ℂ) h

structure GoodTwo (k : Rank) (metric : Bool) (u : V 4 → k.Ten 𝕜) (p : V 4) : Prop where
  cd : ContDiffAt ℝ 2 u p
  sym : ∀ᶠ q in 𝓝 p, k.Symm (u q)
  usable : Usable k metric (u p)

variable {u : V 4 → k.Ten 𝕜}

lemma GoodTwo.congr (hu : GoodTwo k m u p) {v : V 4 → k.Ten 𝕜}
    (e : v =ᶠ[𝓝 p] u) : GoodTwo k m v p :=
  ⟨hu.cd.congr_of_eventuallyEq e,
    (e.and hu.sym).mono fun _ h => h.1 ▸ h.2, e.self_of_nhds ▸ hu.usable⟩

lemma GoodTwo.cast {u : V 4 → k.R} (hu : GoodTwo k m u p) :
    GoodTwo k m (k.cast ∘ u) p :=
  ⟨k.cast.contDiff.contDiffAt.comp p hu.cd, hu.sym.mono fun _ => k.cast_symm _, hu.usable.cast⟩

structure IsChange (φ : V 4 → V 4) (p : V 4) : Prop where
  cd : ContDiffAt ℝ ω φ p
  ne : (jacmat φ p).det ≠ 0

variable {φ : V 4 → V 4}

private lemma jac_cd (h : IsChange φ p) :
    ContDiffAt ℝ 2 (fun q => (jacmat φ q).map (algebraMap ℝ 𝕜)) p := by
  let L : M₄ →L[ℝ] Matrix (Fin 4) (Fin 4) 𝕜 := (Rank.m.mapL (Algebra.linearMap ℝ 𝕜)).toContinuousLinearMap
  exact L.contDiff.contDiffAt.comp p (h.cd.jacmat le_top)

lemma GoodTwo.back (hu : GoodTwo k m u (φ p)) (h : IsChange φ p) :
    GoodTwo k m (back k φ u) p where
  cd := k.contDiffAt_pull (jac_cd h) (hu.cd.comp p (h.cd.of_le le_top))
  sym := (h.cd.continuousAt.eventually hu.sym).mono fun _ hs => hs.pull _
  usable := hu.usable.pull (mapped_ne h.ne)

private lemma replace_smooth (hu : GoodTwo k m u (φ p)) (h : IsChange φ p) :
    ∃ v : V 4 → k.Ten 𝕜, ContDiff ℝ ω v ∧ GoodTwo k m v (φ p) ∧
      jetTwo v (φ p) = jetTwo u (φ p) ∧ jetTwo (back k φ v) p = jetTwo (back k φ u) p := by
  obtain ⟨v, hv, hs, e⟩ := replacement hu.cd ((k.symSub 𝕜).restrictScalars ℝ) hu.sym
  have eq : jetTwo v (φ p) = jetTwo u (φ p) := e _ id rfl contDiffAt_id
  have e₀ : v (φ p) = u (φ p) := congrArg Prod.fst eq
  have cv : ContDiffAt ℝ 2 v (φ p) := hv.contDiffAt.of_le le_top
  refine ⟨v, hv, ⟨cv, Eventually.of_forall hs, e₀.symm ▸ hu.usable⟩, eq, ?_⟩
  have c := (h.cd.of_le (show (2 : ℕ∞ω) ≤ _ from le_top))
  have cv' := (jac_cd (𝕜 := 𝕜) h).prodMk (cv.comp p c)
  have cu' := (jac_cd (𝕜 := 𝕜) h).prodMk (hu.cd.comp p c)
  have ch := (k.contDiff_pull (𝕜 := 𝕜) (n := 2)).restrict_scalars ℝ
  exact (jetTwo_comp ch.contDiffAt cv').trans
    ((congrArg (JetTwo.bind · _) (pair_eq cv' cu' rfl (e _ φ rfl c))).trans
      (jetTwo_comp ch.contDiffAt cu').symm)

/-! ## Natural operators -/

abbrev Binary (k l : Rank) (𝕜 : Type) :=
  (V 4 → Matrix (Fin 4) (Fin 4) 𝕜) → (V 4 → k.Ten 𝕜) → V 4 → l.Ten 𝕜

abbrev Formula (k l : Rank) :=
  JetTwo CM₄ × JetTwo k.C → l.C

/-- A covariance criterion. `k` indexes the second input; if that input
has a metric requirement, set `m` to `true`. -/
structure Natural (k l : Rank) (m : Bool)
    (R : Binary k l ℝ) (C : Binary k l ℂ) (form : Formula k l) : Prop where
  analytic : ∀ s, s.1.1.det ≠ 0 → Usable k m s.2.1 → AnalyticAt ℂ form s
  real : ∀ {g u p}, GoodTwo .m true g p → GoodTwo k m u p →
    l.cast (R g u p) = form ((jetTwo g p).map Rank.m.cast, (jetTwo u p).map k.cast)
  complex : ∀ {g u p}, GoodTwo .m true g p → GoodTwo k m u p →
    C g u p = form (jetTwo g p, jetTwo u p)
  sym_test : ∀ {g u p}, GoodTwo .m true g p → GoodTwo k m u p →
    ContDiff ℝ ω g → ContDiff ℝ ω u → l.Symm (C g u p)
  back_test : ∀ {φ p g u}, IsChange φ p → GoodTwo .m true g (φ p) → GoodTwo k m u (φ p) →
    ContDiff ℝ ω g → ContDiff ℝ ω u →
    C (back .m φ g) (back k φ u) p = back l φ (C g u) p

namespace Natural

variable {R : Binary k l ℝ} {C : Binary k l ℂ} {form : Formula k l}
variable (N : Natural k l m R C form)
include N

section
variable {g : V 4 → CM₄} {u : V 4 → k.C}

lemma complex_congr (hg : GoodTwo .m true g p) (hu : GoodTwo k m u p)
    {g' : V 4 → CM₄} {u' : V 4 → k.C}
    (a : g' =ᶠ[𝓝 p] g) (b : u' =ᶠ[𝓝 p] u) :
    C g' u' p = C g u p := by
  rw [N.complex (hg.congr a) (hu.congr b), N.complex hg hu, jetTwo_congr a, jetTwo_congr b]

lemma complex_symm (hg : GoodTwo .m true g p) (hu : GoodTwo k m u p) :
    l.Symm (C g u p) := by
  have h : IsChange id p := ⟨contDiffAt_id, by rw [jacmat_id, Matrix.det_one]; simp⟩
  obtain ⟨g', sg, hg', a, -⟩ := replace_smooth hg h
  obtain ⟨u', su, hu', b, -⟩ := replace_smooth hu h
  simp only [id_eq] at a b hg' hu'
  rw [N.complex hg hu, ← a, ← b, ← N.complex hg' hu']
  exact N.sym_test hg' hu' sg su

lemma complex_back (h : IsChange φ p)
    (hg : GoodTwo .m true g (φ p)) (hu : GoodTwo k m u (φ p)) :
    C (back .m φ g) (back k φ u) p = back l φ (C g u) p := by
  obtain ⟨g', sg, hg', a, a'⟩ := replace_smooth hg h
  obtain ⟨u', su, hu', b, b'⟩ := replace_smooth hu h
  rw [N.complex (hg.back h) (hu.back h), ← a', ← b',
    ← N.complex (hg'.back h) (hu'.back h), N.back_test h hg' hu' sg su]
  unfold back
  rw [N.complex hg hu, N.complex hg' hu', a, b]

end

variable {g : V 4 → M₄} {u : V 4 → k.R}

lemma real_congr (hg : GoodTwo .m true g p) (hu : GoodTwo k m u p)
    {g' : V 4 → M₄} {u' : V 4 → k.R}
    (a : g' =ᶠ[𝓝 p] g) (b : u' =ᶠ[𝓝 p] u) :
    R g' u' p = R g u p := by
  apply l.cast_injective
  rw [N.real (hg.congr a) (hu.congr b), N.real hg hu, jetTwo_congr a, jetTwo_congr b]

lemma cast (hg : GoodTwo .m true g p) (hu : GoodTwo k m u p) :
    l.cast (R g u p) = C (Rank.m.cast ∘ g) (k.cast ∘ u) p := by
  rw [N.real hg hu, N.complex hg.cast hu.cast,
    ← jetTwo_clm _ hg.cd, ← jetTwo_clm _ hu.cd]
  rfl

lemma real_symm (hg : GoodTwo .m true g p) (hu : GoodTwo k m u p) :
    l.Symm (R g u p) := by
  rw [← l.re_cast (R g u p), N.cast hg hu]
  exact l.map_symm Complex.re _ (N.complex_symm hg.cast hu.cast)

lemma real_back (h : IsChange φ p)
    (hg : GoodTwo .m true g (φ p)) (hu : GoodTwo k m u (φ p)) :
    R (back .m φ g) (back k φ u) p = back l φ (R g u) p := by
  apply l.cast_injective
  rw [N.cast (hg.back h) (hu.back h), cast_back, cast_back,
    N.complex_back h hg.cast hu.cast, back_real, l.cast_pull, N.cast hg hu]
  rfl

end Natural

/-! ## Imaginary time -/

private lemma along_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : ℂ → E} (hf : ∀ z, z ≠ 0 → AnalyticAt ℂ f z)
    (hg : ∀ z, z ≠ 0 → AnalyticAt ℂ g z)
    (h : ∀ r : ℝ, r ≠ 0 → f r = g r) {z : ℂ} (hne : z ≠ 0) :
    f z = g z := by
  suffices e : Set.EqOn (f ∘ Complex.exp) (g ∘ Complex.exp) Set.univ by
    simpa only [Function.comp_apply, Complex.exp_log hne] using e (Set.mem_univ (Complex.log z))
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (fun w _ => (hf _ (Complex.exp_ne_zero w)).comp analyticAt_id.cexp)
    (fun w _ => (hg _ (Complex.exp_ne_zero w)).comp analyticAt_id.cexp)
    isPreconnected_univ (Set.mem_univ (Complex.ofReal 0)) ?_
  have t : Tendsto Complex.ofReal (𝓝[≠] 0) (𝓝[≠] (Complex.ofReal 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Complex.continuous_ofReal.continuousAt.mono_left nhdsWithin_le_nhds)
      (Eventually.mono self_mem_nhdsWithin fun _ hx => Complex.ofReal_injective.ne hx)
  intro h'
  obtain ⟨r, hr⟩ := (t.eventually h').exists
  apply hr
  rw [Function.comp_apply, Function.comp_apply, ← Complex.ofReal_exp]
  exact h _ (Real.exp_pos _).ne'

/-- Diagonal time rescaling. -/
def scaleD (z : 𝕜) : Matrix (Fin 4) (Fin 4) 𝕜 :=
  Matrix.diagonal (vec4 z 1 1 1)

lemma scaleD_det (z : 𝕜) : (scaleD z).det = z := by
  rw [scaleD, Matrix.det_diagonal, Fin.prod_univ_four]; simp

lemma scaleD_cast (z : ℝ) : (scaleD z).map Complex.ofReal = scaleD (z : ℂ) := by
  refine Matrix.ext fun i j => ?_
  by_cases h : i = j
  · subst j; simp only [Matrix.map_apply, scaleD, Matrix.diagonal_apply_eq]
    fin_cases i <;> rfl
  · rw [scaleD, scaleD, Matrix.map_apply,
      Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ h]
    exact Complex.ofReal_zero

lemma analytic_scaleD (z : ℂ) : AnalyticAt ℂ scaleD z := by
  change AnalyticAt ℂ (fun w i j => scaleD w i j) z
  refine AnalyticAt.pi fun i => AnalyticAt.pi fun j => ?_
  by_cases h : i = j
  · subst j; simp only [scaleD, Matrix.diagonal_apply_eq]
    fin_cases i
    · exact analyticAt_id
    all_goals exact analyticAt_const
  · simp only [scaleD, Matrix.diagonal_apply_ne _ h]; exact analyticAt_const

def phase (k : Rank) (z : ℂ) (u : V 4 → k.R) (p : V 4) : k.C :=
  k.pull (scaleD z) (k.cast (u p))

lemma analytic_phase (k : Rank) (u : V 4 → k.R) (p : V 4) (z : ℂ) :
    AnalyticAt ℂ (fun w => phase k w u p) z := by
  have hg : AnalyticAt ℂ (Function.uncurry k.pull) (scaleD z, k.cast (u p)) :=
    k.contDiff_pull.contDiffAt.analyticAt
  exact hg.comp (f := fun w => (scaleD w, k.cast (u p)))
    ((analytic_scaleD z).prod analyticAt_const)

section
variable {u : V 4 → k.R}

lemma analytic_jetTwo_phase (hu : ContDiffAt ℝ 2 u p) (z : ℂ) :
    AnalyticAt ℂ (fun w => jetTwo (phase k w u) p) z := by
  have e (w : ℂ) : jetTwo (phase k w u) p =
      (jetTwo u p).map (fun t => k.pull (scaleD w) (k.cast t)) :=
    jetTwo_clm (((k.pullL (scaleD w)).toContinuousLinearMap.restrictScalars ℝ).comp k.cast) hu
  simp only [e, JetTwo.map]
  have a (t : k.R) := analytic_phase k (fun _ => t) p z
  exact (a _).prod (AnalyticAt.prod (AnalyticAt.pi fun _ => a _)
    (AnalyticAt.pi fun _ => AnalyticAt.pi fun _ => a _))

lemma GoodTwo.phase (hu : GoodTwo k m u p) {z : ℂ} (hz : z ≠ 0) :
    GoodTwo k m (phase k z u) p where
  cd := k.contDiffAt_pull contDiffAt_const hu.cast.cd
  sym := hu.cast.sym.mono fun _ h => h.pull _
  usable := hu.cast.usable.pull (by rwa [scaleD_det])

private def tick (r : ℝ) (p q : V 4) : V 4 :=
  p + scaleD r *ᵥ (q - p)

private lemma jac_tick (r : ℝ) (p q : V 4) :
    jacmat (tick r p) q = scaleD r := by
  let L := (scaleD r).mulVecLin.toContinuousLinearMap
  have d : HasFDerivAt (tick r p) L q :=
    (L.hasFDerivAt.comp q ((hasFDerivAt_id q).sub_const p)).const_add p
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [jacmat_mulVec, d.fderiv]; rfl

private lemma change_tick {r : ℝ} (hr : r ≠ 0) (p : V 4) :
    IsChange (tick r p) p where
  cd := contDiffAt_const.add ((scaleD r).mulVecLin.toContinuousLinearMap.contDiff.contDiffAt.comp p
    (contDiffAt_id.sub contDiffAt_const))
  ne := by rwa [jac_tick, scaleD_det]

private lemma tick_shift (r : ℝ) (p q : V 4) :
    tick r p q = shiftT ((tick r p q) 0 - q 0) q := by
  conv_lhs => rw [← tx_sp (tick r p q)]
  rw [shiftT, add_sub_cancel]
  congr 1
  ext i
  change p i.succ + (_ *ᵥ (q-p)) i.succ = q i.succ
  rw [scaleD, Matrix.mulVec_diagonal]
  have e : vec4 r 1 1 1 i.succ = 1 := by fin_cases i <;> rfl
  rw [e, one_mul, Pi.sub_apply, add_sub_cancel]

private lemma tick_self (r : ℝ) (p : V 4) : tick r p p = p := by
  rw [tick, sub_self, Matrix.mulVec_zero, add_zero]

private lemma tick_phase (hs : ∀ᶠ q in 𝓝 p, StationaryAt u q) (r : ℝ) :
    phase k r u =ᶠ[𝓝 p] back k (tick r p) (k.cast ∘ u) := by
  filter_upwards [hs] with q hq
  rw [phase, back, jac_tick, Function.comp_apply, tick_shift _ _ q, hq, ← scaleD_cast]
  rfl

end

namespace Natural

variable {R : Binary k l ℝ} {C : Binary k l ℂ} {form : Formula k l}
variable (N : Natural k l m R C form) {g : V 4 → M₄} {u : V 4 → k.R}
include N

/-- Applying the operator after a (possibly imaginary) constant time rescaling. -/
lemma rotate (hg : GoodTwo .m true g p) (hu : GoodTwo k m u p)
    (sg : ∀ᶠ q in 𝓝 p, StationaryAt g q) (su : ∀ᶠ q in 𝓝 p, StationaryAt u q)
    {z : ℂ} (hz : z ≠ 0) :
    C (phase .m z g) (phase k z u) p = phase l z (R g u) p := by
  let f (w : ℂ) := (jetTwo (phase .m w g) p, jetTwo (phase k w u) p)
  rw [N.complex (hg.phase hz) (hu.phase hz)]
  change (form ∘ f) z = (fun w => phase l w (R g u) p) z
  refine along_unit (fun w hw => ?_) (fun w _ => analytic_phase l (R g u) p w) ?_ hz
  · exact (N.analytic (f w) (hg.phase hw).usable (hu.phase hw).usable).comp
      ((analytic_jetTwo_phase hg.cd w).prod (analytic_jetTwo_phase hu.cd w))
  · intro r hr
    have h := change_tick hr p
    have hr' := Complex.ofReal_ne_zero.mpr hr
    have g' : GoodTwo .m true g (tick r p p) := by rw [tick_self]; exact hg
    have u' : GoodTwo k m u (tick r p p) := by rw [tick_self]; exact hu
    refine (N.complex (hg.phase hr') (hu.phase hr')).symm.trans ?_
    rw [N.complex_congr (g'.cast.back h) (u'.cast.back h) (tick_phase sg r) (tick_phase su r),
      N.complex_back h g'.cast u'.cast, phase, back, jac_tick, tick_self, N.cast hg hu, ← scaleD_cast]
    rfl

/-! ## Symmetry and link -/

lemma invariant (h : IsChange φ p)
    (hg : GoodTwo .m true g (φ p)) (hu : GoodTwo k m u (φ p))
    (ag : back .m φ g =ᶠ[𝓝 p] g)
    (au : back k φ u =ᶠ[𝓝 p] u) :
    back l φ (R g u) p = R g u p := by
  rw [← N.real_back h hg hu]
  exact (N.real_congr (hg.back h) (hu.back h) ag.symm au.symm).symm

lemma stationary (hg : ∀ t, GoodTwo .m true g (shiftT t p)) (hu : ∀ t, GoodTwo k m u (shiftT t p))
    (ag : ∀ᶠ q in 𝓝 p, StationaryAt g q) (au : ∀ᶠ q in 𝓝 p, StationaryAt u q) :
    StationaryAt (R g u) p := by
  intro t
  have h : IsChange (shiftT t) p :=
    ⟨(contDiff_shiftT _).contDiffAt, by rw [jacmat_shiftT, Matrix.det_one]; simp⟩
  refine Eq.trans ?_ (N.invariant h (hg t) (hu t) ?_ ?_)
  · rw [back_real, jacmat_shiftT, Rank.pull_one]
  · filter_upwards [ag] with q hq
    rw [back_real, jacmat_shiftT, Rank.pull_one, hq]
  · filter_upwards [au] with q hq
    rw [back_real, jacmat_shiftT, Rank.pull_one, hq]

lemma both (hg : ∀ q, srad q = srad p → GoodTwo .m true g q)
    (hu : ∀ q, srad q = srad p → GoodTwo k m u q)
    (ag : ∀ᶠ q in 𝓝 p, Rank.m.Both g q) (au : ∀ᶠ q in 𝓝 p, k.Both u q) :
    l.Both (R g u) p where
  time := N.stationary (fun _ => hg _ (srad_shiftT ..)) (fun _ => hu _ (srad_shiftT ..))
    (ag.mono fun _ h => h.time) (au.mono fun _ h => h.time)
  axial z := by
    have h : IsChange (rot z) p :=
      ⟨(contDiff_rot_const _).contDiffAt, by rw [jacmat_rot, det_rotM]; simp⟩
    refine Eq.trans ?_ (N.invariant h (hg _ (srad_rot ..)) (hu _ (srad_rot ..)) ?_ ?_)
    · rw [back_real, jacmat_rot]
    · filter_upwards [ag] with q hq
      rw [back_real, jacmat_rot, hq.axial]
    · filter_upwards [au] with q hq
      rw [back_real, jacmat_rot, hq.axial]
  reverse := by
    have h : IsChange rev p :=
      ⟨contDiff_rev.contDiffAt, by rw [jacmat_rev, det_revM]; simp⟩
    refine Eq.trans ?_ (N.invariant h (hg _ (srad_rev ..)) (hu _ (srad_rev ..)) ?_ ?_)
    · rw [back_real, jacmat_rev]
    · filter_upwards [ag] with q hq
      rw [back_real, jacmat_rev, hq.reverse]
    · filter_upwards [au] with q hq
      rw [back_real, jacmat_rev, hq.reverse]

variable {G : Pair .m} {U : Pair k}

lemma link_normalized (hp : p ∈ overlap) (hG : Linked G) (hU : Linked U)
    (g₁ : GoodTwo .m true G.1 p) (u₁ : GoodTwo k m U.1 p)
    (g₂ : GoodTwo .m true G.2 (whirl p)) (u₂ : GoodTwo k m U.2 (whirl p))
    (sg : ∀ᶠ q in 𝓝 p, StationaryAt G.1 q) (su : ∀ᶠ q in 𝓝 p, StationaryAt U.1 q) :
    back l whirl (C G.2 U.2) p = phase l Complex.I (R G.1 U.1) p := by
  have h : IsChange whirl p := ⟨cd_whirl hp.1, whirl_ne hp⟩
  rw [← N.complex_back h g₂ u₂, ← N.rotate g₁ u₁ sg su Complex.I_ne_zero]
  exact (N.complex_congr (g₂.back h) (u₂.back h)
    ((isOpen_overlap.eventually_mem hp).mono fun q hq => (hG q hq).symm)
    ((isOpen_overlap.eventually_mem hp).mono fun q hq => (hU q hq).symm)).symm

end Natural

/-- Apply the operator, undoing the frame change on the exterior. -/
def pairOp {k l : Rank} (R : Binary k l ℝ) (C : Binary k l ℂ)
    (a : ℝ) (G : Pair .m) (U : Pair k) : Pair l :=
  (center l a (R (out .m a G.1) (out k a U.1)), C G.2 U.2)

structure Input (m : Bool) (U : Pair k) (D : Set (V 4)) : Prop where
  linked : Linked U
  real : ∀ p ∈ D, GoodTwo k m U.1 p
  both : ∀ p ∈ D, k.Both U.1 p
  complex : ∀ y ∈ wickDom, GoodTwo k m U.2 y

structure PairUsable (m : Bool) (U : Pair k) : Prop where
  real : ∀ p ∈ extDom, Usable k m (U.1 p)
  wick : ∀ y ∈ wickDom, Usable k m (U.2 y)

lemma usable_false (U : Pair k) : PairUsable false U :=
  ⟨fun _ _ => True.intro, fun _ _ => True.intro⟩

variable {G : Pair .m} {U : Pair k} {a : ℝ} {D : Set (V 4)}

lemma Valid.input (h : Valid U) (r : Regular 2 U) (hU : PairUsable m U) :
    Input m U extDom where
  linked := h.linked
  real p hp := ⟨r.cd p hp, (isOpen_extDom.eventually_mem hp).mono h.symm, hU.real p hp⟩
  both := h.both
  complex y hy := ⟨r.wick_cd y hy, (isOpen_wickDom.eventually_mem hy).mono h.wick_symm, hU.wick y hy⟩

lemma Input.sub (h : Input m U D) {D' : Set (V 4)} (hs : D' ⊆ D) :
    Input m U D' :=
  ⟨h.linked, fun _ hp => h.real _ (hs hp), fun _ hp => h.both _ (hs hp), h.complex⟩

lemma GoodTwo.out {u : V 4 → k.R} (hu : GoodTwo k m u p) (ha : |a| < 1) (hp : p ∈ extDom) :
    GoodTwo k m (out k a u) p :=
  ⟨cd_out k (n := 2) ha hp hu.cd, hu.sym.mono fun _ h => h.pull _,
   hu.usable.pull (by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero (frame_ne ha p))⟩

lemma Input.out (h : Input m U D) (ha : |a| < 1) (p : V 4) (hp : p ∈ D) :
    k.Both (out k a U.1) p :=
  (both_out _ ha).mpr (h.both p hp)

lemma Input.spiral (h : Input m U overlap) (ha : |a| < 1) (hp : p ∈ overlap) :
    back k (spiral a) (Chart.out k a U.1) =ᶠ[𝓝 p] U.1 := by
  filter_upwards [isOpen_overlap.eventually_mem hp] with q hq
  rw [back_real, ← center_eq_pull k (h.out ha) hq, center_out _ _ ha]

namespace Natural

variable {R : Binary k l ℝ} {C : Binary k l ℂ} {form : Formula k l}
variable (N : Natural k l m R C form)
include N

private lemma op_both (ha : |a| < 1) (hg : Input true G D) (hu : Input m U D)
    (ho : IsOpen D) (hp : p ∈ extDom)
    (hs : ∀ q, srad q = srad p → q ∈ D) :
    l.Both (R (out .m a G.1) (out k a U.1)) p := by
  have e (q : V 4) (h : srad q = srad p) : q ∈ extDom := by
    change 2 < srad q; rwa [h]
  have h := ho.eventually_mem (hs p rfl)
  exact N.both (fun q hq => (hg.real q (hs q hq)).out ha (e q hq))
    (fun q hq => (hu.real q (hs q hq)).out ha (e q hq))
    (h.mono (hg.out ha)) (h.mono (hu.out ha))

lemma pair_overlap (ha : |a| < 1) (hg : Input true G overlap) (hu : Input m U overlap)
    (hp : p ∈ overlap) :
    (pairOp R C a G U).1 p = R G.1 U.1 p := by
  have hr : spiral a p ∈ overlap := by
    simpa only [overlap, Set.mem_ofPred_eq, srad_spiral]
  have h : IsChange (spiral a) p := by
    refine ⟨(cd_spiral a).contDiffAt, ?_⟩
    rw [jac_spiral hp, Matrix.det_mul, det_rotM, one_mul]
    exact frame_ne ha p
  have b : ∀ p' ∈ overlap, l.Both (R (out .m a G.1) (out k a U.1)) p' :=
    fun _ hx => op_both N ha hg hu isOpen_overlap hx.1 fun _ e => by
      simpa only [overlap, Set.mem_ofPred_eq, e]
  refine (center_eq_pull l b hp).trans ?_
  rw [← back_real, ← N.real_back h
    ((hg.real _ hr).out ha hr.1) ((hu.real _ hr).out ha hr.1)]
  exact N.real_congr (hg.real _ hp) (hu.real _ hp) (hg.spiral ha hp) (hu.spiral ha hp)

lemma pair_linked (ha : |a| < 1) (hg : Input true G overlap) (hu : Input m U overlap) :
    Linked (pairOp R C a G U) := by
  intro p hp
  rw [N.pair_overlap ha hg hu hp]
  exact N.link_normalized hp hg.linked hu.linked (hg.real _ hp) (hu.real _ hp)
    (hg.complex _ (whirl_mem hp)) (hu.complex _ (whirl_mem hp))
    ((isOpen_overlap.eventually_mem hp).mono fun _ h => (hg.both _ h).time)
    ((isOpen_overlap.eventually_mem hp).mono fun _ h => (hu.both _ h).time)

lemma valid (ha : |a| < 1) (hg : Input true G extDom) (hu : Input m U extDom) :
    Valid (pairOp R C a G U) where
  linked := N.pair_linked ha (hg.sub overlap_sub) (hu.sub overlap_sub)
  both _ hp := (both_center l ha).mpr (op_both N ha hg hu isOpen_extDom hp fun q e => by
    change 2 < srad q; rwa [e])
  symm p hp :=
    (N.real_symm ((hg.real p hp).out ha hp) ((hu.real p hp).out ha hp)).pull _
  wick_symm y hy := N.complex_symm (hg.complex y hy) (hu.complex y hy)

end Natural

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Chart
