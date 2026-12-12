import OAI.Geometry.ExoticSphere.JetCharts.CoefficientTests

/-!
Short exact sequences of coefficients induce comparison maps with finite-support lifts through the
tensor construction.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false

open scoped Classical TensorProduct

namespace JetCharts
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.RepresentationTheory.Graded
  OAI.RepresentationTheory.Algebraic OAI.CategoryTheory.GroupoidCoefficients _root_.CategoryTheory
  OAI.CategoryTheory.DG

namespace ExactSequences

section

variable {D : Semicategory} {M N : CategoryTheory.BigradedDG.LeftModule D}
  (f : ∀ a, M.C a →ₗ[ℂ] N.C a)
  (R : CategoryTheory.BigradedDG.RightModule D)

def tensorMap : ∀ n b, M.T n b →ₗ[ℂ] N.T n b
  | 0 => f
  | n+1 => fun b =>
    TensorSum.extendL (fun a => ((N.cons n a b).e.flip.comp (tensorMap n a)).flip)

lemma tensorMap_cons (n a b x y) :
    tensorMap f (n+1) b ((M.cons n a b).e x y) =
      (N.cons n a b).e x (tensorMap f n a y) := by
  rw [tensorMap]
  exact TensorSum.extendL_apply ..

lemma tensorMap_tape {n a b} (p : BarWord D n a b) (y) :
    tensorMap f n b (p.applyTo M y) = p.applyTo N (f a y) := by
  induction p with
  | nil => rfl
  | cons _ _ h => rw [BarWord.applyTo_cons,tensorMap_cons,BarWord.applyTo_cons,h]

def layerMap (n) : (R.barData M).layer n →ₗ[ℂ] (R.barData N).layer n :=
  TensorSum.extendL (fun a => (((R.barData N).pairLayer n a).e.flip.comp (tensorMap f n a)).flip)

lemma layerMap_pairLayer (n a x y) :
    layerMap f R n (((R.barData M).pairLayer n a).e x y) =
      ((R.barData N).pairLayer n a).e x (tensorMap f n a y) :=
  TensorSum.extendL_apply ..

lemma layerMap_word {n a b} (p : BarWord D n a b) (x y) :
    layerMap f R n ((R.barData M).word p x y) = (R.barData N).word p x (f a y) := by
  rw [BarData.word_pairLayer, BarData.word_pairLayer, layerMap_pairLayer, tensorMap_tape]

def directSumMap : (R.barData M).bar →ₗ[ℂ] (R.barData N).bar :=
  (R.barData M).lengthComplex.caseL (fun n => (R.barData N).inc n ∘ₗ layerMap f R n)

lemma directSumMap_inc (n x) :
    directSumMap f R ((R.barData M).inc n x) = (R.barData N).inc n (layerMap f R n x) :=
  DoubleComplex.caseL_inc (R.barData M).lengthComplex (fun k => (R.barData N).inc k ∘ₗ layerMap f R
      k) n x

lemma directSumMap_word {n a b} (p : BarWord D n a b) (x y) :
    directSumMap f R ((R.barData M).inc n ((R.barData M).word p x y)) =
      (R.barData N).inc n ((R.barData N).word p x (f a y)) := by
  rw [directSumMap_inc, layerMap_word]

end

variable {A B C : Morita.DGAlgebra} (P : Morita.Bimodule A B) {X Y Z : Morita.Bimodule B C}
  {i : X ⟶ Y} {j : Y ⟶ Z}

def inducedBimoduleMap (f : X.c () () →ₗ[ℂ] Y.c () ()) :
    (P ⊚ X).c () () →ₗ[ℂ] (P ⊚ Y).c () () :=
  directSumMap (M := X.underlying.left ()) (N := Y.underlying.left ()) (fun _ => f)
    (P.underlying.right ())

lemma inducedBimoduleMap_word (f : X.c () () →ₗ[ℂ] Y.c () ())
    {n} (s : BarWord B.semicategory n () ()) (x y) :
    inducedBimoduleMap P f (P.word X s x y) = P.word Y s x (f y) :=
  directSumMap_word (M := X.underlying.left ()) (N := Y.underlying.left ()) (fun _ => f)
    (P.underlying.right ()) s x y

lemma inducedBimoduleMap_bar (i : X ⟶ Y) :
    ((Morita.Bimodule.barMap (𝟙 P) i).app () ()).map = inducedBimoduleMap P (i.app () ()).map := by
  refine LinearMap.ext fun t => ?_
  induction t using Morita.Bimodule.wordInduction P X with
  | zero => simp
  | add => simp only [map_add, *]
  | @word _ a b s x y =>
    cases a; cases b
    change (Morita.Bimodule.barMap (𝟙 P) i).app () () (P.word X s x y) = _
    rw [inducedBimoduleMap_word, Morita.Bimodule.barMap_word, Morita.Bimodule.id_app]
    rfl

lemma inducedBimoduleMap_cord {f : X.c () () →ₗ[ℂ] Y.c () ()} {g : Y.c () () →ₗ[ℂ] Z.c () ()}
    (h : ShortExact f g) :
    ShortExact (inducedBimoduleMap P f) (inducedBimoduleMap P g) := by
  obtain ⟨r, s, d, e, u⟩ := h.split
  have a : Function.LeftInverse (inducedBimoduleMap P r) (inducedBimoduleMap P f) := by
    intro t
    induction t using Morita.Bimodule.wordInduction P X with
    | zero => simp
    | add => simp [*]
    | @word _ a b m x y => cases a; cases b; rw [inducedBimoduleMap_word,inducedBimoduleMap_word,d]
  have b : Function.RightInverse (inducedBimoduleMap P s) (inducedBimoduleMap P g) := by
    intro t
    induction t using Morita.Bimodule.wordInduction P Z with
    | zero => simp
    | add => simp [*]
    | @word _ a b m x y => cases a; cases b; rw [inducedBimoduleMap_word,inducedBimoduleMap_word,e]

  have c (t) :
      inducedBimoduleMap P f (inducedBimoduleMap P r t) + inducedBimoduleMap P s
        (inducedBimoduleMap P g t) = t := by
    induction t using Morita.Bimodule.wordInduction P Y with
    | zero => simp
    | add _ _ h k =>
      simp only [map_add]
      rw [add_add_add_comm, h, k]
    | @word _ a b m x y =>
      cases a; cases b; simp only [inducedBimoduleMap_word]
      rw [← map_add, u]
  refine ⟨a.injective, ?_, fun t et => ⟨inducedBimoduleMap P r t, by simpa [et] using c t⟩,
      b.surjective⟩
  intro t
  induction t using Morita.Bimodule.wordInduction P X with
  | zero => simp
  | add => simp [*]
  | @word _ a b m x y => cases a; cases b; rw [inducedBimoduleMap_word,inducedBimoduleMap_word,h.zero,map_zero]

lemma bar_cord (h : ShortExact (i.app () ()).map (j.app () ()).map) :
    ShortExact ((Morita.Bimodule.barMap (𝟙 P) i).app () ()).map
      ((Morita.Bimodule.barMap (𝟙 P) j).app () ()).map := by
  rw [inducedBimoduleMap_bar, inducedBimoduleMap_bar]
  exact inducedBimoduleMap_cord P h

lemma to_cl {U V : Cochain} (i : Hom U V)
    (h : Function.Injective i.map) {y : V} (cy : V.d y = 0)
    (r : ∃ x, i x = y) :
    ∃ x, Morita.CohomologyMap.ofMap i x = V.cl y cy := by
  obtain ⟨x, rfl⟩ := r
  have cx : U.d x = 0 := h (by
    change i (U.d x) = i 0
    exact (i.comm x).trans (cy.trans i.map_zero.symm))
  exact ⟨U.cl x cx, mapH_cl i cx⟩

lemma middle {U V W : Cochain} (i : Hom U V) (j : Hom V W)
    (h : ShortExact i.map j.map)
    {y : Morita.Cohomology V} (hy : Morita.CohomologyMap.ofMap j y = 0) :
    ∃ x, Morita.CohomologyMap.ofMap i x = y := by
  obtain ⟨y, cy, rfl⟩ := V.surj y
  change mapH j _ = _ at hy
  rw [mapH_cl, ← W.cl_zero (map_zero _), W.cl_eq, sub_zero] at hy
  obtain ⟨z, hz⟩ := hy
  obtain ⟨t, rfl⟩ := h.surj z
  have cb : V.d (y - V.d t) = 0 := by rw [map_sub,V.cx.d_sq,cy,sub_self]
  have e : V.cl y cy = V.cl (y - V.d t) cb := by
    rw [V.cl_eq, sub_sub_cancel]
    exact ⟨t, rfl⟩
  rw [e]
  refine to_cl i h.inj cb (h.lift ?_)
  change j (y - V.d t) = 0
  change W.d (j t) = j y at hz
  rw [j.map_sub, sub_eq_zero]; exact ((j.comm t).trans hz).symm

lemma lift_gr {U V : Cochain} (i : Morita.CohomologyMap U V) {g y}
    (hy : Morita.Homogeneous g y) (h : ∃ x, i x = y) :
    ∃ x, Morita.Homogeneous g x ∧ i x = y := by
  obtain ⟨x, rfl⟩ := h
  exact ⟨U.coh.cx.proj g x, U.coh.cx.mem_component.mpr (U.coh.cx.proj_idempotent ..),
    (U.coh.cx.map_proj V.coh.cx.toGrading i.toLinearMap
      (fun _ _ => i.map_degree) g x).trans (V.coh.cx.mem_component.mp hy)⟩

end ExactSequences

open ModuleTests

variable {P N G : Type} [Group P] [Group N] [Group G]
  {S : DilationGroup P} {R : DilationGroup N} {O : CoordinateRing G}
  (B : SemidirectProduct S R O)
  {X : ParameterSpace S}
  {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module ℂ U] [Module ℂ V] [Module ℂ W]

section

variable {C : DifferentialFamily X U} {D : DifferentialFamily X V} {E : DifferentialFamily X W}

lemma acts_hom (i : C.Hom D) : C.gauge.Intertwines D.gauge i.pull := i.gauge

lemma mapSections_hom (i : C.Hom D) :
    mapSections (.id B) i = B.coeff (acts_hom i) :=
  LinearMap.ext fun _ => Subtype.ext (by
    erw [mapSections_val, raw_id]
    rfl)

lemma mapSections_cord {i : C.Hom D} {j : D.Hom E} (h : ShortExact i.pull j.pull) :
    ShortExact (U := CEComponents B C) (V := CEComponents B D) (W := CEComponents B E)
      (mapSections (.id B) i) (mapSections (.id B) j) := by
  rw [mapSections_hom, mapSections_hom]
  exact (ShortExactComplex.ce ⟨h, i.link, j.link⟩ B C.fit D.fit E.fit
    (acts_hom i) (acts_hom j)).toShortExact

def barAction (i : C.Hom D) (M : Morita.RightModule (ceAlgebra B X)) :
    Hom (barComplex B C M) (barComplex B D M) :=
  (Morita.Bimodule.barMap (𝟙 M) (bimoduleMap (evaluatePolynomialHom B i))).app () ()

lemma barAction_word (i : C.Hom D) (M : Morita.RightModule (ceAlgebra B X))
    {n} (s : BarWord (ceAlgebra B X).semicategory n () ()) (x) (y : CEComponents B C) :
    barAction B i M (M.word (coefficientModule B C) s x y) =
      M.word (coefficientModule B D) s x (mapSections (.id B) i y) :=
  Morita.Bimodule.barMap_word (𝟙 M) (bimoduleMap (evaluatePolynomialHom B i)) s x y

lemma barAction_top (i : C.Hom D) (M : Morita.RightModule (ceAlgebra B X)) :
    applyToModule B i M = Morita.CohomologyMap.ofMap (barAction B i M) := by
  unfold applyToModule
  rw [action_atH]; rfl

lemma barAction_cord {i : C.Hom D} {j : D.Hom E} (h : ShortExact i.pull j.pull)
    (M : Morita.RightModule (ceAlgebra B X)) :
    ShortExact (barAction B i M).map (barAction B j M).map :=
  ExactSequences.bar_cord M (i := bimoduleMap (evaluatePolynomialHom B i))
    (j := bimoduleMap (evaluatePolynomialHom B j)) (mapSections_cord B h)

end

variable {C : DifferentialFamily X V} {K : Submodule ℂ V} (h : C.Slice K)

lemma walk_slice : ShortExact h.inclusion.pull h.projection.pull := by
  have t : ShortExact (U := K) (V := V) (W := V ⧸ K) K.subtype K.mkQ :=
    ⟨K.subtype_injective,fun _ => by simp,
      fun y hy => ⟨⟨y, (Submodule.Quotient.mk_eq_zero K).mp hy⟩, rfl⟩,
      K.mkQ_surjective⟩
  rw [h.inclusion_pull, h.projection_pull]
  exact t.lTensor X.CoordinateRing

lemma walk_middle (M : Morita.RightModule (ceAlgebra B X))
    {y} (hy : applyToModule B h.projection M y = 0) :
    ∃ x, applyToModule B h.inclusion M x = y := by
  rw [barAction_top] at *
  exact ExactSequences.middle (barAction B h.inclusion M) (barAction B h.projection M)
    (barAction_cord B (walk_slice h) M) hy

/-- Terms have finite support in coefficients, detected by projections to quotients. -/
lemma walk_support_form
    (x : R.Form True ⊗[ℂ] (X.CoordinateRing ⊗[ℂ] V)) :
    ∃ s : Finset V, ∀ H : Submodule ℂ V, (∀ y ∈ s, y ∈ H) →
      LinearMap.lTensor (R.Form True) (LinearMap.lTensor X.CoordinateRing H.mkQ) x = 0 := by
  induction x with
  | add _ _ u v =>
    obtain ⟨s, u⟩ := u; obtain ⟨t, v⟩ := v
    exact ⟨s ∪ t, fun H k => by
      rw [map_add, u H (fun _ h => k _ (Finset.mem_union.mpr (.inl h))),
        v H (fun _ h => k _ (Finset.mem_union.mpr (.inr h))), add_zero]⟩
  | tmul a b =>
    simp only [LinearMap.lTensor_tmul]
    induction b with
    | add _ _ u v =>
      obtain ⟨s, u⟩ := u; obtain ⟨t, v⟩ := v
      exact ⟨s ∪ t, fun H k => by
        rw [map_add, TensorProduct.tmul_add, u H (fun _ h => k _ (Finset.mem_union.mpr (.inl h))),
          v H (fun _ h => k _ (Finset.mem_union.mpr (.inr h))), add_zero]⟩
    | tmul b y =>
      exact ⟨{y}, fun H k => by
        have e : H.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero H).mpr (k y (by simp))
        simp [e]⟩

lemma walk_support_coefficientModule (x : CEComponents B C) :
    ∃ s : Finset V, ∀ (H : Submodule ℂ V) (h : C.Slice H), (∀ y ∈ s, y ∈ H) →
      mapSections (.id B) h.projection x = 0 := by
  obtain ⟨s, t⟩ := walk_support_form (X := X) x.val
  refine ⟨s, fun H h k => Subtype.ext ?_⟩
  erw [mapSections_val, raw_id, h.projection_pull]
  exact t H k

lemma walk_support_bar (M : Morita.RightModule (ceAlgebra B X)) (x : barComplex B C M) :
    ∃ s : Finset V, ∀ (H : Submodule ℂ V) (h : C.Slice H), (∀ y ∈ s, y ∈ H) →
      barAction B h.projection M x = 0 := by
  induction x using Morita.Bimodule.wordInduction M (coefficientModule B C) with
  | zero => exact ⟨∅,fun _ _ _ => CochainMap.map_zero _⟩
  | add _ _ u v =>
    obtain ⟨s, u⟩ := u; obtain ⟨t, v⟩ := v
    exact ⟨s ∪ t, fun H h k => by
      rw [CochainMap.map_add, u H h (fun _ d => k _ (Finset.mem_union.mpr (.inl d))),
        v H h (fun _ d => k _ (Finset.mem_union.mpr (.inr d))), add_zero]⟩
  | @word n a b s x y =>
    cases a; cases b
    obtain ⟨t, u⟩ := walk_support_coefficientModule B (C := C) y
    exact ⟨t, fun H h k => by erw [barAction_word, u H h k]; exact map_zero (M.word (coefficientModule B h.quot) s x)⟩

lemma walk_support (M : Morita.RightModule (ceAlgebra B X))
    (x : Morita.Cohomology (barComplex B C M)) :
    ∃ s : Finset V, ∀ (H : Submodule ℂ V) (h : C.Slice H), (∀ y ∈ s, y ∈ H) →
      ∃ y, applyToModule B h.inclusion M y = x := by
  obtain ⟨x, cx, rfl⟩ := (barComplex B C M).surj x
  obtain ⟨s, t⟩ := walk_support_bar B M x
  refine ⟨s, fun H h k => walk_middle B h M ?_⟩
  rw [barAction_top, ← (barComplex B h.quot M).cl_zero (map_zero _)]
  exact (barComplex B h.quot M).cl_congr (t H h k)

lemma walk_projection {b p} (m : (coefficientModule B h.sub).ShiftsBound p)
    (M : Morita.RightModule (ceAlgebra B X)) (l : M.VanishesBelow b)
    {g} (lo : totalDegree g < b+p) {y} (gy : Morita.Homogeneous g y)
    (hy : applyToModule B h.projection M y = 0) :
    y = 0 := by
  obtain ⟨x, gx, rfl⟩ := ExactSequences.lift_gr _ gy (walk_middle B h M hy)
  rw [m l () () lo gx, map_zero]

lemma walk_rel {p} (m : (coefficientModule B h.sub).ShiftsBound p)
    (n : (coefficientModule B h.quot).ShiftsBound p) :
    (coefficientModule B C).ShiftsBound p := by
  intro M b l _ _ g lo y gy
  exact walk_projection B h m M l lo gy
    (n l () () lo ((applyToModule B h.projection M).map_degree gy))

end JetCharts

end

/-! Reduce to single bidegree. -/

noncomputable section

set_option genInjectivity false

open scoped Classical TensorProduct

namespace JetCharts
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.RepresentationTheory.Graded
  OAI.RepresentationTheory.Algebraic OAI.CategoryTheory.GroupoidCoefficients _root_.CategoryTheory
  OAI.CategoryTheory.DG

variable {P N G : Type} [Group P] [Group N] [Group G]
  {S : DilationGroup P} {R : DilationGroup N} {O : CoordinateRing G}
  {X : ParameterSpace S}
  {V : Type} [AddCommGroup V] [Module ℂ V]
  {C : DifferentialFamily X V} {d : ℤ} {K : Submodule ℂ V}

/-- Concentrated in total degree d. -/
abbrev DegreeLayer (L : Grading ℂ V) (d : ℤ) :=
  SupportedIn L (fun i => totalDegree i = d)

/-- Concentrated in a single bidegree. -/
abbrev PureDegree (L : Grading ℂ V) (g : Degree) :=
  SupportedIn L (· = g)

lemma pureDegree_mem {L : Grading ℂ V} {g} (h : PureDegree L g) (x : V) : x ∈ L.component g :=
  on_region (h.mem x) (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
    (fun _ e _ hx => e ▸ hx)

lemma pureDegree_evaluate {L : Grading ℂ V} {g} (h : PureDegree L g) :
    DegreeLayer L (totalDegree g) :=
  h.mono (fun _ e => congrArg totalDegree e)

/-- Horizontal `DifferentialFamily` differential is zero. -/
def ZeroDifferential (C : DifferentialFamily X V) := ∀ x v, C.d x v = 0

lemma ZeroDifferential.diff (h : ZeroDifferential C) (t) : C.diff t = 0 :=
  X.evalTensor_ext fun x => by rw [DifferentialFamily.eval_diff,h,map_zero]

lemma evaluate_zeroDifferential (h : DegreeLayer C.L d) : ZeroDifferential C := by
  intro x v
  have m : C.d x v ∈ diagonal C.L (d+1) := DifferentialFamily.d_diagonal x (h.mem v)
  refine on_region m rfl ?_ ?_
  · intros; simp [*]
  intro i hi v hv
  by_contra hn
  exact (by omega : totalDegree i ≠ d) (h hv hn)

lemma evaluate_slice (h : DegreeLayer C.L d) (g : GradedSubspace C.L K) (j : C.ρ.Stable K) :
    C.Slice K :=
  ⟨g, j, fun x _ _ => by rw [evaluate_zeroDifferential h]; exact K.zero_mem⟩

lemma evaluate_sub (h : DegreeLayer C.L d) (k : C.Slice K) : DegreeLayer k.sub.L d :=
  h.preimage k.grade.into K.subtype_injective

lemma evaluate_quot (h : DegreeLayer C.L d) (k : C.Slice K) : DegreeLayer k.quot.L d :=
  h.image k.grade.out K.mkQ_surjective

lemma evaluate_finite (h : DegreeLayer C.L d) (s : Finset V) :
    ∃ K : Submodule ℂ V, C.Slice K ∧ FiniteDimensional ℂ K ∧ ∀ v ∈ s, v ∈ K := by
  have cup {H K} (h₁ : C.Slice H) (h₂ : C.Slice K) : C.Slice (H ⊔ K) := by
    have m (f : V →ₗ[ℂ] V) (hf : ∀ x ∈ H, f x ∈ H) (hg : ∀ x ∈ K, f x ∈ K)
        (x : V) (hx : x ∈ H ⊔ K) : f x ∈ H ⊔ K := by
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx

      rw [map_add]
      exact Submodule.mem_sup.mpr ⟨_, hf a ha, _, hg b hb, rfl⟩
    exact evaluate_slice h
      (fun z x hx => m (scale C.L z) (fun _ h => h₁.grade z h) (fun _ h => h₂.grade z h) x hx)
      (fun g x hx => m (C.ρ g) (fun _ h => h₁.stable g h) (fun _ h => h₂.stable g h) x hx)
  have each (v : V) : ∃ K : Submodule ℂ V, C.Slice K ∧ FiniteDimensional ℂ K ∧ v ∈ K := by
    induction v using C.L.induction with
    | H i v hv =>
      refine ⟨C.ρ.orbit v, evaluate_slice h ?_ (C.ρ.stable_orbit v),
        inferInstance, C.ρ.mem_orbit v⟩
      intro z
      change C.ρ.orbit v ≤ (C.ρ.orbit v).comap (scale C.L z)
      apply Submodule.span_le.mpr
      rintro _ ⟨p, rfl⟩
      obtain ⟨p, rfl⟩ : ∃ q, S.ν z q = p := ⟨_, S.ν_inv' z p⟩
      change scale C.L z (C.ρ (S.ν z p) v) ∈ C.ρ.orbit v
      rw [C.compat, scale_on hv, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
    | A _ _ hv hw =>
      obtain ⟨H, k, _, m⟩ := hv; obtain ⟨K, l, _, n⟩ := hw
      exact ⟨_, cup k l, by infer_instance, Submodule.mem_sup.mpr ⟨_, m, _, n, rfl⟩⟩

  induction s using Finset.induction with
  | empty =>
    obtain ⟨K, k, f, -⟩ := each 0
    exact ⟨K, k, f, by simp⟩
  | insert v s _ ih =>
    obtain ⟨H, k, _, m⟩ := each v
    obtain ⟨K, l, _, n⟩ := ih
    refine ⟨_, cup k l, by infer_instance, fun w hw => ?_⟩
    rcases Finset.mem_insert.mp hw with rfl|hw
    · exact (show H ≤ H ⊔ K from le_sup_left) m
    · exact (show K ≤ H ⊔ K from le_sup_right) (n w hw)

lemma evaluate_divide (h : DegreeLayer C.L d) (r : ℤ) :
    C.Slice (region C.L (fun i => i.2 ≤ r)) := by
  refine evaluate_slice h (region_gr _ _) ?_
  intro p v hv
  refine on_region hv (by rw [map_zero]; exact Submodule.zero_mem _) ?_ ?_
  · intros; rw [map_add]; exact Submodule.add_mem _ ‹_› ‹_›
  intro g gg v hv
  obtain ⟨_, _, c, w, e, t⟩ := C.compat.homogeneous_coaction hv
  have e' := e p; dsimp only at e'; rw [e']
  refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ ?_)
  obtain ⟨n, -, hw, -⟩ := t i
  exact region_on hw (by rw [Prod.snd_sub, loop_Q]; omega)

lemma evaluate_split [FiniteDimensional ℂ V] (h : DegreeLayer C.L d) :
    (∃ g, totalDegree g = d ∧ PureDegree C.L g) ∨
      ∃ (K : Submodule ℂ V), C.Slice K ∧
        Module.finrank ℂ K < Module.finrank ℂ V ∧
        Module.finrank ℂ (V ⧸ K) < Module.finrank ℂ V := by
  by_cases single : ∃ g, totalDegree g = d ∧ PureDegree C.L g
  · exact .inl single
  right
  have apart (g) (dg : totalDegree g = d) :
      ∃ i x, x ∈ C.L.component i ∧ x ≠ 0 ∧ i.2 ≠ g.2 := by
    by_contra! bad
    exact single ⟨g, dg, fun _ _ hx hn =>
      ofDiagonal_ext ((h hx hn).trans dg.symm) (bad _ _ hx hn)⟩
  obtain ⟨i, x, hx, nx, -⟩ := apart (ofDiagonal d 0) (diagonal_ofDiagonal ..)
  obtain ⟨j, y, hy, ny, ne⟩ := apart i (h hx nx)
  suffices ∀ {i j x y}, x ∈ C.L.component i → x ≠ 0 →
      y ∈ C.L.component j → y ≠ 0 → i.2 < j.2 →
        ∃ (K : Submodule ℂ V), C.Slice K ∧
          Module.finrank ℂ K < Module.finrank ℂ V ∧
          Module.finrank ℂ (V ⧸ K) < Module.finrank ℂ V from
    (lt_or_gt_of_ne ne).elim (this hy ny hx nx) (this hx nx hy ny)

  intro i j x y hx nx hy ny lt
  let K := region C.L fun g => g.2 ≤ i.2
  have hx' : x ∈ K := region_on hx le_rfl
  have hy' : y ∉ K := fun k => lt.not_ge (region_witness hy ny k)
  refine ⟨K, evaluate_divide h i.2, Submodule.finrank_lt (fun e => hy' (by rw [e]; trivial)), ?_⟩
  have : Nontrivial K := ⟨⟨⟨x, hx'⟩, 0, fun e => nx (congrArg Subtype.val e)⟩⟩
  rw [← K.finrank_quotient_add_finrank]
  exact lt_add_of_pos_right _ Module.finrank_pos

lemma evaluate_induction
    (q : ∀ {V : Type} [AddCommGroup V] [Module ℂ V], DifferentialFamily X V → Prop)
    (single : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (C : DifferentialFamily X V)
      {g}, totalDegree g = d → PureDegree C.L g → q C)
    (ext : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {C : DifferentialFamily X V}
      {K} (k : C.Slice K), DegreeLayer C.L d → q k.sub → q k.quot → q C)
    (fin : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {C : DifferentialFamily X V},
      DegreeLayer C.L d → (∀ (s : Finset V), ∃ K, ∃ k : C.Slice K, q k.sub ∧ ∀ v ∈ s, v ∈ K) → q C)
    (h : DegreeLayer C.L d) : q C := by
  have small (n : ℕ) : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      {C : DifferentialFamily X V}, DegreeLayer C.L d → Module.finrank ℂ V < n → q C := by
    induction n with
    | zero => intros; omega
    | succ _ ih =>
      intro V _ _ _ C h t
      rcases evaluate_split h with ⟨g,dg,hg⟩ | ⟨K,k,_,_⟩
      · exact single C dg hg
      · exact ext k h (ih (evaluate_sub h k) (by omega)) (ih (evaluate_quot h k) (by omega))
  refine fin h fun s => ?_
  obtain ⟨K, k, _, t⟩ := evaluate_finite h s
  exact ⟨K, k, small _ (evaluate_sub h k) (Nat.lt_succ_self _), t⟩

/-- Levels above total degree d. -/
def higherDegrees (L : Grading ℂ V) (d : ℤ) := region L (fun i => d < totalDegree i)

lemma high (C : DifferentialFamily X V) (d) : C.Slice (higherDegrees C.L d) :=
  C.slice_region (d < ·) (by omega)

lemma boundedDegrees_high {n} (h : BoundedDegrees C.L d n) :
    BoundedDegrees (high C d).sub.L (d+1) n := by
  intro g v hv ne
  have m := (high C d).grade.into hv
  have nv := (higherDegrees C.L d).subtype_injective.ne ne
  have u := h m nv
  have l := region_witness m nv v.property
  exact ⟨Int.add_one_le_of_lt l, u.2⟩

lemma evaluate_bottom (h : JetCharts.BoundedBelow C.L d) :
    DegreeLayer (high C d).quot.L d := by
  intro g v hv ne
  let K := higherDegrees C.L d
  obtain ⟨x, m, rfl⟩ := (high C d).grade.out.lift (K.mkQ_surjective v) hv
  have r : x ∉ K := fun t => ne ((Submodule.Quotient.mk_eq_zero _).mpr t)
  have l := h m (fun e => r (e.symm ▸ K.zero_mem))
  exact le_antisymm (not_lt.mp (fun i => r (region_on m i))) l

abbrev bottom (C : DifferentialFamily X V) (d : ℤ) := (high C d).quot

abbrev truncateBelow (C : DifferentialFamily X V) (d : ℤ) : C.Hom (bottom C d) :=
  (high C d).projection

variable (B : SemidirectProduct S R O)

lemma respectsLowerBound_evaluate
    (hs : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (C : DifferentialFamily X V) {g},
      PureDegree C.L g → (coefficientModule B C).ShiftsBound (totalDegree g))
    (h : DegreeLayer C.L d) : (coefficientModule B C).ShiftsBound d := by
  refine evaluate_induction (fun C => (coefficientModule B C).ShiftsBound d) ?_
    (fun k _ => walk_rel B k) ?_ h
  · intro V _ _ C g dg hg
    simpa [dg] using hs C hg
  intro V _ _ C _ fin M b l a a' g lo y gy
  cases a; cases a'
  obtain ⟨s, t⟩ := walk_support B M y
  obtain ⟨K, k, m, u⟩ := fin s
  obtain ⟨x, gx, rfl⟩ := ExactSequences.lift_gr _ gy (t K k u)
  rw [m l () () lo gx, map_zero]

lemma respectsLowerBound_of_pureDegree
    (hs : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (C : DifferentialFamily X V) {g},
      PureDegree C.L g → (coefficientModule B C).ShiftsBound (totalDegree g)) :
    RespectsLowerBound B X := by
  intro V _ _ C d n h
  obtain ⟨r, e⟩ : ∃ r : ℕ, n-d ≤ r := ⟨(n-d).toNat, by omega⟩
  induction r generalizing V d with
  | zero => exact respectsLowerBound_evaluate B hs (h.mono (by intros; omega))
  | succ _ ih =>
    have top := ih _ (boundedDegrees_high h) (by omega)
    refine walk_rel B (high C d) ?_ (respectsLowerBound_evaluate B hs
        (evaluate_bottom (boundedDegrees_boundedBelow h)))
    intro M b l a a' g lo
    exact top l a a' (by omega : totalDegree g < b+(d+1))

lemma truncateBelow_monic (r : RespectsLowerBound B X) {n b} (h : BoundedDegrees C.L d n)
    (M : Morita.RightModule (ceAlgebra B X)) (l : M.VanishesBelow b)
    {g} (lo : totalDegree g < b+(d+1)) {y} (gy : Morita.Homogeneous g y)
    (hy : applyToModule B (truncateBelow C d) M y = 0) :
    y = 0 :=
  walk_projection B (high C d) (r _ (boundedDegrees_high h)) M l lo gy hy

end JetCharts

end

end OAI.Geometry.ExoticSphere
