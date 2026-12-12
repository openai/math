import OAI.Geometry.ExoticSphere.Annulus.ParallelCores
import OAI.Geometry.ExoticSphere.JetBounds.Characterization

/-!
Alternating Hochschild chains compute the low-rank diagonals of parallel core strands.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Jet.ParallelCore
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Skein.EnhancedSewing AnnularWords
  JetBounds
open OAI.Algebra.Graded.KoszulDuality OAI.Algebra.ArcAlgebra Annulus.ParallelCores

variable {n : ℕ} {S : Skein.SignedDisk.Sectors} {R : PhasedCategories} {b : CylinderOps}
  {D : AnnularModel R b}

abbrev annularHom (D : AnnularModel R b) {h} (x y : AnnularWords.Word h) : Cochain :=
  (SurfaceCategory R h D.models.annulus).homComplex ((D.model h).words.obj x)
    ((D.model h).words.obj y)

lemma weight_eq (x y : AnnularWords.Word .lifted) : x.weight = y.weight :=
  (x.balanced rfl).trans (y.balanced rfl).symm

lemma length_alternating (n) : (alternates n).n = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [alternates,Word.n_append,ih,Nat.mul_succ]; rfl

def alternatingComparison (w : CoreHomSupport S D) (n) : HochschildComparison S n (TestChain D n) :=
  (w.hasHomSupport .lifted .nil (alternates n)).read n
    (weight_eq .nil (alternates n))
    ((zero_add _).trans (length_alternating n))

lemma change_marking {X : Cochain} [HasMultiplicativeFiltration] (r : HochschildComparison S n X) :
    HomologyIso X (MatchingBoundary.strip n).matchingCategory.hochschildComplex.chain :=
  HomologyIso.trans ⟨r.cohomologyMap, r.bij⟩
    (((MatchingBoundary.strip n).onMatches S).hochschild_homologyIso r.model)

lemma compare_alternating (w : CoreHomSupport S D) {h} (x y : AnnularWords.Word h)
    (e : x.weight = y.weight)
    (m : x.n + y.n = 2*n) :
    HomologyIso (annularHom D x y) (TestChain D n) :=
  letI := hasMultiplicativeFiltration S.formal
  (change_marking ((w.hasHomSupport h x y).read n e m)).trans
    (change_marking (alternatingComparison w n)).symm

lemma exists_even_length {h} (x y : AnnularWords.Word h) (e : x.weight = y.weight) :
    ∃ n, x.n + y.n = 2*n :=
  ⟨(x.n+y.n)/2, by have := x.parity; have := y.parity; omega⟩

/-- Transfer any support estimate on alternating chains. -/
lemma exists_test_class {d} (w : CoreHomSupport S D) {h} {x y : AnnularWords.Word h}
    {u : Morita.Cohomology (annularHom D x y)} (hu : Morita.Homogeneous d u) (nu : u ≠ 0) :
    ∃ n, ∃ v : Morita.Cohomology (TestChain D n), Morita.Homogeneous d v ∧ v ≠ 0 := by
  by_cases e : x.weight = y.weight
  · obtain ⟨n, m⟩ := exists_even_length x y e
    exact ⟨n, (compare_alternating w x y e m).pull hu nu⟩
  · exact (nu (((w.hasHomSupport h x y).vacant e).allEq _ _)).elim

lemma diagonal_bound (w : CoreHomSupport S D) (sec : ∀ n, DiagonalSupport (TestChain D n))
    (h) (x y : AnnularWords.Word h) :
    DiagonalSupport ((SurfaceCategory R h D.models.annulus).homComplex ((D.model h).words.obj x)
        ((D.model h).words.obj y)) := by
  intro d u hu nu
  obtain ⟨n, v, hv, nv⟩ := exists_test_class w hu nu
  exact sec n _ v hv nv

lemma diagonal_bound_of_parallel (w : CoreHomSupport S D) (d : LowDiagonals D) (h)
    (x y : AnnularWords.Word h) :
    DiagonalSupport ((SurfaceCategory R h D.models.annulus).homComplex ((D.model h).words.obj x)
        ((D.model h).words.obj y)) :=
  diagonal_bound w (fun n => d.diagonalSupport .nil (alternates n)) h x y

end Jet.ParallelCore

end

end OAI.Geometry.ExoticSphere

/-! ## Low-rank alternating diagonals -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Jet.Diagonals
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.Algebra.Graded.KoszulDuality OAI.Algebra.Graded.KoszulDuality.Hochschild
open scoped OAI.Algebra.Graded.KoszulDuality.Path

variable {I : Type} {C : PositiveCategory I}

lemma eq_zero_of_support [Subsingleton I] (h : ∀ j (a : C.A j j), a = C.one j)
    {g} {u : C.hochschildComplex.H} (hu : Morita.Homogeneous g u) (nu : u ≠ 0) : g = 0 := by
  by_contra ne
  obtain ⟨x, _, w, p, rfl⟩ := positive_rep hu
  obtain rfl : x = 0 := SupportedOn.empty fun y hy => by
    have wy : Hochschild.degree y = g := w _ hy
    have py := p _ hy
    cases y with
    | @w k i a path =>
      cases path with
      | nil =>
        rw [h _ a] at wy
        refine ne (wy.symm.trans ?_)
        ext <;> simp [Hochschild.degree, Path.degree]
      | @cons _ j _ b =>
        obtain rfl : j = i := Subsingleton.elim ..
        exact ((not_lt_of_ge ((congrArg C.q (h _ b)).trans (C.qone _)).le) py.1)
  exact nu BasedComplex.cls_zero'

structure QuadraticLoop (C : PositiveCategory I) where
  vertex : I
  dot : C.A vertex vertex
  degree_dot : C.q dot = 2
  generator_cases (a : C.A vertex vertex) : a = C.one vertex ∨ a = dot

namespace QuadraticLoop
variable (t : QuadraticLoop C)

def single : Loop C := w (C.one t.vertex) (.cons t.dot .nil)

def double : Loop C := w (C.one t.vertex) (.cons t.dot (.cons t.dot .nil))

lemma nilpotent : C.comp t.dot t.dot = 0 :=
  SupportedOn.empty fun u hu => by
    have := C.qcomp _ _ u hu
    rcases t.generator_cases u with rfl|rfl <;> simp [t.degree_dot] at this

lemma single_cycle : d t.single = 0 := by
  have r := right_snoc (P := C.delta) (C.one t.vertex) .nil t.dot
  change right t.single = _ at r
  rw [d, r]
  simp [single, verticalDiff, innerDiff, left_cons, Path.μ, Path.front]
  exact extend_zero _

lemma double_hit : d t.double = (2 : ℂ) • ⌜w t.dot (.cons t.dot .nil)⌝ := by
  have r := right_snoc (P := C.delta) (C.one t.vertex) (.cons t.dot .nil) t.dot
  change right t.double = _ at r
  rw [d, r]
  simp [double, verticalDiff, innerDiff, left_cons, Path.μ, Path.front, t.nilpotent, two_smul]
  exact extend_zero _

variable [Subsingleton I]
include t

lemma q_eq_two {j k} (a : C.A j k) (h : 0 < C.q a) : C.q a = 2 := by
  obtain rfl : j = t.vertex := Subsingleton.elim ..
  obtain rfl : k = t.vertex := Subsingleton.elim ..
  rcases t.generator_cases a with rfl|rfl
  · simp at h
  · exact t.degree_dot

lemma path_degree {j k} (p : Path C j k) (h : p.Positive) : p.intDegree = 2*p.len := by
  induction p with
  | nil => rfl
  | cons _ _ ih =>
    rw [Path.len, Path.intDegree, t.q_eq_two _ h.1, ih h.2]
    omega

lemma delta_nonnegative (y : Loop C) (p : y.Positive) :
    0 ≤ 2*(Hochschild.degree y).1 + (Hochschild.degree y).2 := by
  cases y with
  | w a path =>
    simp [Hochschild.degree, Path.degree, t.path_degree path p]
    have := C.nonneg a
    omega

omit [Subsingleton I] in
lemma eq_dot (a : C.A t.vertex t.vertex) (h : 0 < C.q a) : a = t.dot :=
  (t.generator_cases a).resolve_left fun e => by simp [e] at h

lemma eq_double (y : Loop C) (p : y.Positive)
    (d : totalDegree (Hochschild.degree y) = 2) (q : 4 ≤ (Hochschild.degree y).2) : y =
      t.double := by
  have bound := t.delta_nonnegative y p
  have gw : Hochschild.degree y = (-2, 4) := by
    unfold totalDegree at d
    ext <;> simp <;> omega
  cases y with
  | @w i j a path =>
    simp [Hochschild.degree, Path.degree, t.path_degree path p, Prod.ext_iff] at gw
    have l : path.len = 2 := by omega
    have qa : C.q a = 0 := by omega
    cases path with
    | nil => simp at l
    | @cons _ k _ b head =>
      cases head with
      | nil => simp at l
      | cons c tail =>
        cases tail with
        | cons => simp at l
        | nil =>
          obtain rfl : i = t.vertex := Subsingleton.elim ..
          obtain rfl : j = t.vertex := Subsingleton.elim ..
          obtain rfl : k = t.vertex := Subsingleton.elim ..
          rw [C.unique _ qa, t.eq_dot b p.1, t.eq_dot c p.2.1]
          rfl

lemma exists_diagonal_class :
    ∃ u : C.hochschildComplex.H, Morita.Homogeneous (-1, 2) u ∧ u ≠ 0 := by
  have g : Hochschild.degree t.single = (-1, 2) := by
    ext <;> simp [single, Hochschild.degree, Path.degree, t.degree_dot]
  have p : t.single.Positive := ⟨by rw [t.degree_dot]; decide, trivial⟩
  have h : extend ⌜t.single⌝ C.hochschildComplex.d = 0 := (extend_basisVec ..).trans t.single_cycle
  exact ⟨C.hochschildComplex.cls _ h, BasedComplex.gr_cls (SupportedOn.basisVec g), fun e => by
    obtain ⟨z, k, l, m⟩ := positive_fill (SupportedOn.basisVec g) (SupportedOn.basisVec p) e
    obtain rfl : z = 0 := SupportedOn.empty fun y hy => by
      have := t.delta_nonnegative y (l y hy)
      rw [show Hochschild.degree y = _ from k y hy] at this
      norm_num [homShift] at this
    rw [extend_zero] at m
    exact basisVec_ne_zero _ m.symm⟩

lemma vanishes_off_diagonal {g} (u : C.hochschildComplex.H) (hu : Morita.Homogeneous g u)
    (hc : totalDegree g = 2) (h4 : 4 ≤ g.2) :
    u = 0 := by
  classical
  obtain ⟨x, dx, h, p, rfl⟩ := positive_rep hu
  have e : x = x t.double • ⌜t.double⌝ := by
    ext y
    by_cases f : t.double = y
    · subst y
      simp [basisVec]
    · simp [basisVec, f]
      by_contra ne
      have hy : Hochschild.degree y = g := h y ne
      exact f (t.eq_double y (p y ne) (hy.symm ▸ hc) (hy.symm ▸ h4)).symm
  have hdx : extend (x t.double • ⌜t.double⌝) d = 0 := by rw [← e]; exact dx
  rw [extend_smul, extend_basisVec, double_hit, smul_eq_zero, smul_eq_zero] at hdx
  have cost := hdx.resolve_right (not_or.mpr ⟨by norm_num, basisVec_ne_zero _⟩)
  rw [cost, zero_smul] at e
  subst x
  exact BasedComplex.cls_zero'

end QuadraticLoop

open OAI.Algebra.ArcAlgebra JetBounds

variable {S : Skein.SignedDisk.Sectors} {X : Cochain}

lemma vacuum_pure (r : HochschildComparison S 0 X)
    {g} {u : Morita.Cohomology X} (hu : Morita.Homogeneous g u) (nu : u ≠ 0) : g = 0 := by
  let := hasMultiplicativeFiltration S.formal
  let := uniqueZero
  let := Function.Injective.subsingleton (MatchingBoundary.strip 0).equiv.symm.injective
  obtain ⟨v, hv, nv⟩ := (ParallelCore.change_marking r).pull hu nu
  exact eq_zero_of_support (C := (MatchingBoundary.strip 0).matchingCategory)
    (fun _ _ => unitZero _ _) hv nv

lemma dual_pair_diagonals (r : HochschildComparison S 1 X) :
    (∃ u : Morita.Cohomology X, Morita.Homogeneous (-1, 2) u ∧ u ≠ 0) ∧
    (∀ g (u : Morita.Cohomology X), Morita.Homogeneous g u → totalDegree g = 2 → 4 ≤ g.2 → u =
        0) := by
  let := hasMultiplicativeFiltration S.formal
  let := uniqueOne
  let f := MatchingBoundary.strip 1
  let := f.equiv.symm.injective.subsingleton
  let i := f.equiv default
  obtain ⟨a, ha, ea⟩ := exists_degree_two_end (f.equiv.symm i)
  let t : QuadraticLoop f.matchingCategory := ⟨i, a, ha, ea⟩
  have e := ParallelCore.change_marking r
  obtain ⟨u, hu, nu⟩ := t.exists_diagonal_class
  refine ⟨e.symm.pull hu nu, ?_⟩
  intro g v h de q
  by_contra n
  obtain ⟨y, hy, ny⟩ := e.pull h n
  exact ny (t.vanishes_off_diagonal y hy de q)

end Jet.Diagonals

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace Jet.Diagonals
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG JetBounds AnnularWords
  Skein.EnhancedSewing Annulus.SimpleObjects

abbrev diagonalDegree : Degree := (-1, 2)

lemma distinct {X : Cochain} {d e} {u : Morita.Cohomology X} (h : Morita.Homogeneous d u)
    (k : Morita.Homogeneous e u)
    (n : u ≠ 0) : d = e :=
  Classical.byContradiction fun ne =>
    n ((X.coh.cx.mem_component.mp h).symm.trans (X.coh.cx.proj_eq_zero_of_ne ne k))

lemma saturate {X : Cochain} {r : ℕ}
    (fee : Injects (diagonal X 1) (Fin r → ℂ))
    (f : (Fin r → ℂ) →ₗ[ℂ] Morita.Cohomology X) (g : ∀ a, Morita.Homogeneous diagonalDegree (f a))
    (i : Function.Injective f)
    {u : Morita.Cohomology X} {d} (hu : Morita.Homogeneous d u) (hd : totalDegree d = 1) :
    ∃ a, f a = u := by
  obtain ⟨p, j⟩ := fee
  have sub (k) (e : totalDegree k = 1) : X.coh.G k ≤ diagonal X 1 := le_iSup₂_of_le k e le_rfl
  let l := f.codRestrict (diagonal X 1) (fun a => sub diagonalDegree (by decide) (g a))
  have h : Function.Injective (p.comp l) := fun _ _ e =>
    i (congrArg Subtype.val (j (show p (l _) = p (l _) from e)))
  obtain ⟨a, ha⟩ := LinearMap.surjective_of_injective h (p ⟨u, sub d hd hu⟩)
  exact ⟨a, congrArg Subtype.val (j (show p (l _) = _ from ha))⟩

abbrev spinOneWeight : HighestWeight .lifted := .lit 1

lemma spin_one_multiplicity (x : Word .lifted) :
    x.weightLabel.copies spinOneWeight = spinOne x.weightLabel := by
  rw [HighestWeight.copies, ite_eq_left (show spinOneWeight.charge = x.weightLabel.charge from rfl)]
  have : (x.weightLabel.symmetricDegree + spinOneWeight.symmetricDegree) / 2 = x.weightLabel + 1 :=
    (show ∀ n : ℕ, (2*n + 2) / 2 = n+1 by omega) x.weightLabel
  rw [this]
  rfl

variable {S : Morita.BundledCategory} {obj : Word .lifted → S} (v : SimpleDecomposition obj)

include v in
lemma exists_dual_pair_projection
    {z : S.cohomology (obj .nil) (obj dualPair)} (hz : Morita.Homogeneous diagonalDegree z)
      (nz : z ≠ 0)
    (low : ∀ u : S.cohomology (obj .nil) (obj .nil), Morita.Homogeneous diagonalDegree u → u = 0) :
    ∃ m : S.cohomology (obj dualPair) (v.simple spinOneWeight), Morita.Homogeneous 0 m ∧ m ⋄ z ≠
      0 := by
  let p := v.biproduct_obj dualPair
  obtain ⟨c, ne⟩ : ∃ c, (p.pieces c).out ⋄ z ≠ 0 := by
    by_contra! h
    apply nz
    rw [← Morita.id_cohomComp z]
    change S.one _ ⋄ z = _
    rw [← p.total, map_sum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun c _ => by rw [Morita.cohomComp_assoc,h,map_zero]
  have h : (c.tag : ℕ) ≤ 1 :=
    Nat.le_of_mul_le_mul_left c.length_le (show 0 < 2 by decide)
  rcases h.eq_or_lt with e | l
  · rw [← show c.tag = spinOneWeight from e]
    exact ⟨_, (p.pieces c).deg_out, ne⟩
  · have e : S.Isomorphic (v.simple c.tag) (obj .nil) := by
      rw [show c.tag = HighestWeight.nil from Nat.lt_one_iff.mp l]
      exact v.simple_nil
    obtain ⟨r⟩ := e
    exfalso
    apply ne
    have g := low _ (show Morita.Homogeneous diagonalDegree (r.val ⋄ (p.pieces c).out ⋄ z) by
      simpa using r.degree.mul ((p.pieces c).deg_out.mul hz))
    rw [← Morita.id_cohomComp ((p.pieces c).out ⋄ z), ← r.inverse_laws.2, Morita.cohomComp_assoc, g,
        map_zero]

variable (x : Word .lifted)

abbrev Multiplicity := Fin (x.weightLabel.copies spinOneWeight)

def summandRetract (i : Multiplicity x) : S.Retract (v.simple spinOneWeight) (obj x) :=
  (v.biproduct_obj x).pieces ⟨spinOneWeight, i⟩

def sumInclusions : (Multiplicity x → ℂ) →ₗ[ℂ] S.cohomology (v.simple spinOneWeight) (obj x) where
  toFun a := ∑ i, a i • (summandRetract v x i).inl
  map_add' a b := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c a := by simp [mul_smul,Finset.smul_sum]

lemma project_sumInclusions (i) (a : Multiplicity x → ℂ) :
    (summandRetract v x i).out ⋄ sumInclusions v x a = a i • S.one _ := by
  rw [show sumInclusions v x a = ∑ j, a j • (summandRetract v x j).inl from rfl,
      map_sum, Finset.sum_eq_single i]
  · rw [map_smul, (summandRetract v x i).id]
  · intro j _ ne
    have h : (summandRetract v x i).out ⋄ (summandRetract v x j).inl = 0 :=
      (v.biproduct_obj x).disj ⟨spinOneWeight, i⟩ ⟨spinOneWeight, j⟩ (fun e =>
        ne (Fin.ext (congrArg (fun c => c.ix.val) e.symm)))
    rw [map_smul, h, smul_zero]
  · simp

lemma sumInclusions_degree (a : Multiplicity x → ℂ) :
    Morita.Homogeneous 0 (sumInclusions v x a) := by
  change Morita.Homogeneous 0 (∑ i, a i • (summandRetract v x i).inl)
  exact Submodule.sum_mem _ fun i _ => (summandRetract v x i).deg_inl.smul _

include v in
lemma factors
    {z : S.cohomology (obj .nil) (obj dualPair)} (hz : Morita.Homogeneous diagonalDegree z)
      (nz : z ≠ 0)
    (low : ∀ u : S.cohomology (obj .nil) (obj .nil), Morita.Homogeneous diagonalDegree u → u = 0)
    (bound : Injects (diagonal (S.homComplex (obj .nil) (obj x)) 1) (Fin (spinOne x.weightLabel) →
          ℂ))
    {u : S.cohomology (obj .nil) (obj x)} {d} (hu : Morita.Homogeneous d u) (hd : totalDegree d =
        1) :
    ∃ m, Morita.Homogeneous 0 m ∧ m ⋄ z = u := by
  obtain ⟨m, mg, mn⟩ := exists_dual_pair_projection v hz nz low
  let f := (S.underlying.mul.flip (m ⋄ z)).comp (sumInclusions v x)
  have g (a) : Morita.Homogeneous diagonalDegree (f a) := by
    change Morita.Homogeneous diagonalDegree (sumInclusions v x a ⋄ m ⋄ z)
    simpa using (sumInclusions_degree v x a).mul (mg.mul hz)
  have i : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr fun a ea => ?_
    ext j
    have e : (summandRetract v x j).out ⋄ sumInclusions v x a ⋄ m ⋄ z = 0 := by
      change _ ⋄ f a = _
      rw [ea, map_zero]
    rw [← Morita.cohomComp_assoc, project_sumInclusions, map_smul, LinearMap.smul_apply,
        Morita.id_cohomComp] at e
    exact (smul_eq_zero.mp e).resolve_right mn
  rw [← spin_one_multiplicity x] at bound
  obtain ⟨a, rfl⟩ := saturate bound f g i hu hd
  exact ⟨sumInclusions v x a ⋄
      m, by simpa using (sumInclusions_degree v x a).mul mg, Morita.cohomComp_assoc ..⟩

end Jet.Diagonals

end

end OAI.Geometry.ExoticSphere

/-! ## Factorization of the first diagonal -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace Jet.Diagonals
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG JetBounds AnnularWords
  Skein.EnhancedSewing Annulus.SimpleObjects OAI.Algebra.Graded.KoszulDuality Annulus.ParallelCores
  _root_.OAI.Geometry.ExoticSphere.Jet.ParallelCore

variable {S : Skein.SignedDisk.Sectors} {R : PhasedCategories} {b : CylinderOps}
  {D : AnnularModel R b}

abbrev VacuumPure (D : AnnularModel R b) :=
  ∀ d (u : Morita.Cohomology (annularHom D (.nil : AnnularWords.Word .lifted) .nil)),
    Morita.Homogeneous d u → u ≠ 0 → d = 0

lemma exists_factor_of_bound (B : Morita.PerfectHulls) (w : CoreHomSupport S D)
    (narrow : ∀ n, FirstDiagonalBound (TestChain D n) n) (unit : VacuumPure D)
    {z : (DiskWords D).cohomHom .nil dualPair} (hz : Morita.Homogeneous diagonalDegree z)
      (nz : z ≠ 0)
    {x : AnnularWords.Word .lifted} {d} {u : (DiskWords D).cohomHom .nil x}
      (hu : Morita.Homogeneous d u) (hd : totalDegree d = 1) :
    ∃ m, Morita.Homogeneous 0 m ∧ m ⋄ z = u := by
  let L := AnnularModelAt.annulusHull B R D.models .lifted
  let q := (D.model .lifted).wordInHull B
  let f {x y : AnnularWords.Word .lifted} :
      Morita.CohomologyMap ((DiskWords D).homComplex x y) (L.category.homComplex (q x) (q y)) :=
    L.inclusion.mapCohomology
  have i (x y : AnnularWords.Word .lifted) : Function.Bijective (f (x := x) (y := y)) :=
    L.fullyFaithful ..
  have low (v : L.category.cohomology (q .nil) (q .nil))
      (hv : Morita.Homogeneous diagonalDegree v) :
      v = 0 := by
    obtain ⟨v, rfl⟩ := (i ..).surjective v
    by_contra ne
    exact (show diagonalDegree ≠ 0 by decide) <|
      unit _ _ (f.reflects_degree (i ..).injective hv) (fun e => ne (by rw [e]; exact map_zero f))
  have cp : HomologyIso (L.category.homComplex (q .nil) (q x)) (TestChain D x.weightLabel) :=
    (HomologyIso.symm ⟨f, i .nil x⟩).trans (compare_alternating w .nil x (weight_eq ..)
      ((zero_add _).trans x.weightLabel_n.symm))
  have live : f z ≠ 0 :=
    fun e => nz ((i ..).injective (e.trans (map_zero _).symm))
  obtain ⟨m, g, h⟩ := factors ((D.model .lifted).simpleSystem B) x (f.map_degree hz) live low
    (injects_trans (cp.diag_inj _) (narrow x.weightLabel).2) (f.map_degree hu) hd
  obtain ⟨m, rfl⟩ := (i ..).surjective m
  exact ⟨m, f.reflects_degree (i ..).injective g,
    (i ..).injective ((L.inclusion.mapCohomology_mul m z).trans h)⟩

def diagonalReduction (B : Morita.PerfectHulls) (w : CoreHomSupport S D) : DiskBound D :=
  fun narrow =>
  have unit : VacuumPure D := fun _ _ => vacuum_pure (alternatingComparison w 0)
  have pair :=
    dual_pair_diagonals ((w.hasHomSupport .lifted .nil dualPair).read 1 (weight_eq .nil dualPair) rfl)
  let z : (DiskWords D).cohomHom .nil dualPair := pair.1.choose
  have hz : Morita.Homogeneous diagonalDegree z := pair.1.choose_spec.1
  have nz : z ≠ 0 := pair.1.choose_spec.2
  {
    diagonalSupport := diagonal_bound w (fun n => (narrow n).1) .lifted
    one := fun x y d u hu hd nu => by
      obtain ⟨n, v, hv, nv⟩ := exists_test_class w (x := x) (y := y) hu nu
      obtain ⟨m, h, rfl⟩ := exists_factor_of_bound B w narrow unit hz nz (x := alternates n) hv hd
      rw [distinct hv (zero_add diagonalDegree ▸ h.mul hz : Morita.Homogeneous diagonalDegree _) nv]
    unit := unit
    generator := z
    generator_degree := hz
    generator_ne_zero := nz
    factors := fun _ _ hu => exists_factor_of_bound B w narrow unit hz nz hu (by decide)
    two := pair.2 }

end Jet.Diagonals

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Jet

def alternatingTrace :
    ∀ n, JetBounds.HochschildComparison Skein.SignedDisk.webSectors n
      (JetBounds.TestChain Annulus.parallelCores n) :=
  ParallelCore.alternatingComparison Annulus.ParallelCores.coreHomSupport

end Jet

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Jet

def parallelDiagonals : JetBounds.DiskBound Annulus.parallelCores :=
  Diagonals.diagonalReduction CategoryTheory.BigradedDG.perfectHulls
    Annulus.ParallelCores.coreHomSupport

end Jet

end

end OAI.Geometry.ExoticSphere
