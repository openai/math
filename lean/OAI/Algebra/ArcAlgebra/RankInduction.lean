import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import OAI.CategoryTheory.BigradedDG.Morita.PerfectTriangles

/-!
Exact triangles and a detecting family reduce diagonality of morphism homology to a rank-ordered
collection of extensions.
-/

namespace OAI.Algebra.ArcAlgebra

noncomputable section

open BigradedComplex OAI.CategoryTheory.BigradedDG Function

/-- A graded category, using chain cohomology spaces for convenience. Allows for literal
(sign-free) opposites. -/
structure HomologyCategory where
  Obj : Type
  c : Obj → Obj → Cochain
  one : ∀ X, Morita.Cohomology (c X X)
  mul : ∀ {X Y Z}, Morita.Cohomology (c Y Z) →ₗ[ℂ] Morita.Cohomology (c X Y) →ₗ[ℂ] Morita.Cohomology (c X Z)
  left {X Y} (f : Morita.Cohomology (c X Y)) : mul (one Y) f = f
  right {X Y} (f : Morita.Cohomology (c X Y)) : mul f (one X) = f
  assoc {W X Y Z} (f : Morita.Cohomology (c Y Z)) (g : Morita.Cohomology (c X Y)) (h : Morita.Cohomology (c W X)) :
    mul (mul f g) h = mul f (mul g h)
  gr_one X : Morita.Homogeneous 0 (one X)
  gr {X Y Z r s} {f : Morita.Cohomology (c Y Z)} {g : Morita.Cohomology (c X Y)} :
    Morita.Homogeneous r f → Morita.Homogeneous s g → Morita.Homogeneous (r+s) (mul f g)

namespace HomologyCategory

instance : CoeSort HomologyCategory Type := ⟨HomologyCategory.Obj⟩

variable {D : HomologyCategory} {X Y Z W : D} {r s t : Degree}

abbrev h (D : HomologyCategory) (X Y : D) := Morita.Cohomology (D.c X Y)

scoped infixr:80 " ⋇ " => mul _

abbrev pre (f : D.h X Y) (W : D) : D.h Y W →ₗ[ℂ] D.h X W := D.mul.flip f

abbrev push (f : D.h Y Z) (W : D) : D.h W Y →ₗ[ℂ] D.h W Z := D.mul f

lemma pre_app (f : D.h X Y) (g : D.h Y W) : pre f W g = g ⋇ f :=
  _root_.LinearMap.flip_apply ..

lemma push_app (f : D.h Y Z) (g : D.h W Y) : push f W g = f ⋇ g := rfl

lemma gr_left {f : D.h Y Z} {g : D.h X Y} (hf : Morita.Homogeneous r f)
    (hg : Morita.Homogeneous s g) :
    Morita.Homogeneous (s+r) (f ⋇ g) := add_comm r s ▸ D.gr hf hg

lemma pre_mul (f : D.h Y Z) (g : D.h X Y) :
    (pre (f ⋇ g) W : D.h Z W → D.h X W) = pre g W ∘ pre f W := by
  ext; rw [comp_apply, pre_app, pre_app, pre_app, assoc]

lemma push_mul (f : D.h Y Z) (g : D.h X Y) :
    (push (f ⋇ g) W : D.h W X → D.h W Z) = push f W ∘ push g W :=
  funext (fun _ => D.assoc ..)

abbrev op (D : HomologyCategory) : HomologyCategory where
  Obj := D
  c X Y := D.c Y X
  one := D.one
  mul := D.mul.flip
  left f := by rw [LinearMap.flip_apply,D.right]
  right f := by rw [LinearMap.flip_apply,D.left]
  assoc f g h := by simp only [LinearMap.flip_apply,D.assoc]
  gr_one := D.gr_one
  gr hf hg := by rw [LinearMap.flip_apply]; exact gr_left hg hf

structure ExactTriangle (r s t : Degree) (f : D.h X Y) (g : D.h Y Z) (k : D.h Z X) : Prop where
  first_degree : Morita.Homogeneous r f
  second_degree : Morita.Homogeneous s g
  third_degree : Morita.Homogeneous t k
  postcompose (W : D) : Morita.GradedExactTriangle r s t (push f W) (push g W) (push k W)
  precompose (W : D) : Morita.GradedExactTriangle s r t (pre g W) (pre f W) (pre k W)

variable {f : D.h X Y} {g : D.h Y Z} {k : D.h Z X}

lemma ExactTriangle.of_cycle (hf : Morita.Homogeneous r f) (hg : Morita.Homogeneous s g)
    (hk : Morita.Homogeneous t k)
    (post : ∀ W, Morita.CyclicExact (push f W) (push g W) (push k W))
    (back : ∀ W, Morita.CyclicExact (pre g W) (pre f W) (pre k W)) :
    ExactTriangle r s t f g k := by
  refine ⟨hf, hg, hk, fun W => ?_, fun W => ?_⟩
  · exact {
      fg := ⟨⟨_, rfl⟩, gr_left hf, (post W).fg⟩
      gh := ⟨⟨_, rfl⟩, gr_left hg, (post W).gh⟩
      hf := ⟨⟨_, rfl⟩, gr_left hk, (post W).hf⟩
    }
  · exact {
      fg := ⟨⟨_, rfl⟩, fun hu => by rw [pre_app]; exact D.gr hu hg, (back W).fg⟩
      gh := ⟨⟨_, rfl⟩, fun hu => by rw [pre_app]; exact D.gr hu hf, (back W).gh⟩
      hf := ⟨⟨_, rfl⟩, fun hu => by rw [pre_app]; exact D.gr hu hk, (back W).hf⟩
    }

def HasCones (D : HomologyCategory) : Prop :=
  ∀ {X Y : D} {f : D.h X Y} {r s t}, Morita.Homogeneous r f → r+s+t = step →
    ∃ Z, ∃ g : D.h Y Z, ∃ k : D.h Z X, ExactTriangle r s t f g k

lemma HasCones.op (deep : HasCones D) : HasCones D.op := by
  intro X Y f r s t hf sum
  obtain ⟨Z, k, g, l⟩ := deep (X := Y) (Y := X) (s := t) (t := s) hf (by rw [←sum]; abel)
  exact ⟨Z, g, k, l.first_degree, l.third_degree, l.second_degree, fun W => (l.precompose W).rotate,
      fun W => (l.postcompose W).rotate.rotate⟩

lemma HasCones.cone (deep : HasCones D) (hf : Morita.Homogeneous r f) :
    ∃ Z, ∃ g : D.h Y Z, ∃ k : D.h Z X, ExactTriangle r 0 (step-r) f g k :=
  deep hf (by abel)

abbrev ofDG (S : Morita.BundledCategory) : HomologyCategory where
  Obj := S
  c := S.homComplex
  one := S.underlying.one
  mul := S.underlying.mul
  left := Morita.id_cohomComp
  right := Morita.cohomComp_id
  assoc := Morita.cohomComp_assoc
  gr_one := S.underlying.one_degree
  gr hf hg := hf.mul hg

open OAI.CategoryTheory.DGCat

lemma ofDG_dominates {S : Morita.BundledCategory} (ok : GradedTriangles.HasTriangles S.dgCategory) :
    HasCones (ofDG S) := by
  intro X Y f r s t hf sum
  obtain ⟨Z, g, k, h⟩ :=
    GradedTriangles.complete_triangle (R := S.dgCategory) (X := X) (Y := Y) ok sum f
    ((CategoryTheory.Bigraded.hasDegree_iff_mem ..).mpr hf)
  obtain ⟨_, _, hg, hk⟩ := h.degrees
  refine ⟨Z, g, k, ExactTriangle.of_cycle hf
    ((CategoryTheory.Bigraded.hasDegree_iff_mem ..).mp hg) ((CategoryTheory.Bigraded.hasDegree_iff_mem ..).mp hk) ?_ ?_⟩
  · intro W
    have q := h.exact_post (W := W)
    exact ⟨q.exact₁₂, q.exact₂₃, q.exact₃₁⟩
  · intro W
    have q := h.exact_pre (W := W)
    exact ⟨q.exact₃₁, q.exact₁₂, q.exact₂₃⟩

end HomologyCategory

variable {X Y Z : Cochain}
variable {r s t : Degree} {f : Morita.Cohomology X → Morita.Cohomology Y}
  {g : Morita.Cohomology Y → Morita.Cohomology Z} {k : Morita.Cohomology Z → Morita.Cohomology X}

/-- Pure finite object of the graded vector space category. -/
structure FiniteDiagonal (X : Cochain) : Prop where
  fin : FiniteDimensional ℂ (Morita.Cohomology X)
  pure {d} {x : Morita.Cohomology X} : Morita.Homogeneous d x → x ≠ 0 → totalDegree d = 0

lemma FiniteDiagonal.nil (z : Subsingleton (Morita.Cohomology X)) : FiniteDiagonal X :=
  ⟨inferInstance, fun _ ne => (ne (Subsingleton.elim ..)).elim⟩

lemma FiniteDiagonal.image (x : FiniteDiagonal X) (seq : Morita.GradedExact 0 f g)
    (sur : Surjective f) : FiniteDiagonal Y := by
  obtain ⟨f, rfl⟩ := seq.linear
  have := x.fin
  refine ⟨FiniteDimensional.of_surjective f sur, ?_⟩
  intro d y hy ne
  obtain ⟨a, ha, rfl⟩ := seq.graded_zero hy ((seq.exact y).mpr (sur y))
  exact x.pure ha (fun e => ne (by rw [e, map_zero]))

lemma FiniteDiagonal.middle (seq : Morita.GradedExactTriangle r s t f g k)
    (dr : totalDegree r = 0) (ds : totalDegree s = 0)
    (x : FiniteDiagonal X) (z : FiniteDiagonal Z) : FiniteDiagonal Y := by
  obtain ⟨f, rfl⟩ := seq.fg.linear
  obtain ⟨g, rfl⟩ := seq.gh.linear
  constructor
  · have := x.fin
    have := z.fin
    refine Module.Finite.of_exact (f := f) (g := g.rangeRestrict) ?_ (by
      rintro ⟨_, y, rfl⟩
      exact ⟨y, rfl⟩)
    intro y
    exact Subtype.ext_iff.trans (seq.fg.exact y)
  · intro d y hy ne
    by_cases e : g y = 0
    · obtain ⟨a, ha, rfl⟩ := seq.fg.graded (d := d-r) (by simpa) e
      have h := x.pure ha (fun he => ne (by rw [he, map_zero]))
      simp [totalDegree] at h dr ⊢
      omega
    · have h := z.pure (seq.gh.degree hy) e
      simp [totalDegree] at h ds ⊢
      omega

lemma surjective_of_exact (seq : Morita.GradedExactTriangle r s t f g k)
    (ker : ∀ x, f x = 0 → x = 0) : Surjective g :=
  fun z => seq.gh.lift (ker _ (seq.hf.comp z))

lemma exists_nonzero_homogeneous (big : ¬ Subsingleton (Morita.Cohomology X)) :
    ∃ d, ∃ x : Morita.Cohomology X, Morita.Homogeneous d x ∧ x ≠ 0 := by
  by_contra! z
  have all (x : Morita.Cohomology X) : x = 0 := by
    induction x using X.coh.cx.toGrading.induction with
    | A => simp [*]
    | H _ _ h => exact z _ _ h
  exact big ⟨fun x y => (all x).trans (all y).symm⟩

lemma FiniteDiagonal.ray {x : Morita.Cohomology X} (hx : Morita.Homogeneous 0 x)
    (span : ∀ y, ∃ c : ℂ, y = c • x) :
    FiniteDiagonal X := by
  constructor
  · refine FiniteDimensional.of_surjective (LinearMap.toSpanSingleton ℂ _ x) ?_
    intro y
    obtain ⟨c, rfl⟩ := span y
    exact ⟨c, rfl⟩
  · intro d y hy ne
    obtain ⟨c, rfl⟩ := span y
    by_cases e : d = 0
    · rw [e]; rfl
    exact (ne ((X.coh.cx.mem_component.mp hy).symm.trans (X.coh.cx.proj_eq_zero_of_ne e
            (hx.smul c)))).elim

end

end OAI.Algebra.ArcAlgebra

namespace OAI.Algebra.ArcAlgebra

noncomputable section

open BigradedComplex OAI.CategoryTheory.BigradedDG Function
open HomologyCategory

variable {I : Type} {D : HomologyCategory} {X Y Z : D} {r : I → ℤ} {P : I → D} {v i : I}

structure RankExtension (r : I → ℤ) (P : I → D) (i : I) {X : D}
    (u : D.h (P i) X) : Prop where
  preB (W) : (∀ j, r j < r i → Subsingleton (D.h (P j) W)) → Bijective (pre u W)
  pushB (W) : (∀ j, r j < r i → Subsingleton (D.h W (P j))) → Bijective (push u W)
  preL {W} : (∀ j, FiniteDiagonal (D.c (P j) W)) → FiniteDiagonal (D.c X W)
  pushL {W} : (∀ j, FiniteDiagonal (D.c W (P j))) → FiniteDiagonal (D.c W X)

lemma RankExtension.start : RankExtension r P i (D.one (P i)) := by
  refine ⟨fun W _ => ?_, fun W _ => ?_, fun h => h _, fun h => h _⟩
  · have e : (pre (D.one (P i)) W : _ → _) = id := by ext; rw [pre_app,D.right]; rfl
    rw [e]; exact bijective_id
  · have e : (push (D.one (P i)) W : _ → _) = id := funext fun _ => D.left ..
    rw [e]; exact bijective_id

private lemma subsingleton_of_injective {V W : Type} {f : V → W}
    (hf : Injective f) (h : Subsingleton W) : Subsingleton V :=
  ⟨fun _ _ => hf (Subsingleton.elim ..)⟩

private lemma subsingleton_of_surjective {V W : Type} {f : V → W}
    (hf : Surjective f) (h : Subsingleton V) : Subsingleton W := by
  constructor
  intro a b
  obtain ⟨x, rfl⟩ := hf a
  obtain ⟨y, rfl⟩ := hf b
  exact congrArg f (Subsingleton.elim ..)

lemma RankExtension.splitCycle {u : D.h (P v) X} {w : D.h (P i) Y}
    (x : RankExtension r P v u) (y : RankExtension r P i w) (lt : r v < r i)
    {f : D.h X Y} {g : D.h Y Z} {k : D.h Z X}
    {a t : Degree} (l : ExactTriangle a 0 t f g k) (ltip : totalDegree t = 0) :
    RankExtension r P i (g ⋇ w) := by
  constructor
  · intro W h
    rw [pre_mul]
    exact (y.preB W h).comp ((l.precompose W).bijective_iff.mpr
      (subsingleton_of_injective (x.preB W (fun j hj => h j (hj.trans lt))).1 (h v lt)))
  · intro W h
    rw [push_mul]
    exact ((l.postcompose W).rotate.bijective_iff.mpr
      (subsingleton_of_surjective (x.pushB W (fun j hj => h j (hj.trans lt))).2 (h v lt))).comp
        (y.pushB W h)
  · intro W h
    exact FiniteDiagonal.middle (l.precompose W).rotate.rotate ltip rfl (x.preL h) (y.preL h)
  · intro W h
    exact FiniteDiagonal.middle (l.postcompose W).rotate rfl ltip (y.pushL h) (x.pushL h)

structure RankExtensions (r : I → ℤ) (P : I → D) where
  Q : I → D
  lift (j : I) : D.h (P j) (Q j)
  edge (j : I) : RankExtension r P j (lift j)
  gr (j : I) : Morita.Homogeneous 0 (lift j)
  ne (j : I) : lift j ≠ 0
  span (j : I) (a : D.h (P j) (Q j)) : ∃ c : ℂ, a = c • lift j
  subsingleton_of_le {a b : I} (lt : r a ≤ r b) (ne : a ≠ b) : Subsingleton (D.h (P a) (Q b))

variable (L : RankExtensions (D := D.op) r P) (R : RankExtensions r P)

abbrev weight (j : I) : D.h (L.Q j) (P j) := L.lift j

lemma read_bij (i : I) (low : ∀ j, r j < r i → Subsingleton (D.h (P j) X)) :
    Bijective (pre (weight L i) X) :=
  (L.edge i).pushB X low

lemma pair_bij (le : r i ≤ r v) :
    Bijective (pre (weight L i) (R.Q v)) :=
  read_bij L i (fun _ lt => R.subsingleton_of_le (lt.trans_le le).le
      (ne_of_apply_ne r (lt.trans_le le).ne))

lemma subsingleton_of_index_ne (ne : i ≠ v) : Subsingleton (D.h (L.Q i) (R.Q v)) := by
  rcases le_total (r i) (r v) with le|le
  · exact subsingleton_of_surjective (pair_bij L R le).2 (R.subsingleton_of_le le ne)
  · let clear (j : I) (lt : r j < r v) : Subsingleton (D.h (L.Q i) (P j)) :=
      L.subsingleton_of_le (lt.trans_le le).le (ne_of_apply_ne r (lt.trans_le le).ne)
    exact subsingleton_of_surjective ((R.edge v).pushB (L.Q i) clear).2
      (L.subsingleton_of_le le (Ne.symm ne))

abbrev pairingMap (i : I) : D.h (L.Q i) (R.Q i) := R.lift i ⋇ weight L i

lemma pairingMap_span (i : I) (a : D.h (L.Q i) (R.Q i)) : ∃ c : ℂ, a = c • pairingMap L R i := by
  obtain ⟨u, rfl⟩ := (pair_bij L R le_rfl).2 a
  obtain ⟨c, rfl⟩ := R.span i u
  exact ⟨c, (map_smul _ _ _).trans (congrArg _ (pre_app ..))⟩

lemma pairingMap_gr (i : I) : Morita.Homogeneous 0 (pairingMap L R i) :=
  D.gr (r := 0) (s := 0) (R.gr i) (show Morita.Homogeneous 0 (weight L i) from L.gr i)

lemma exists_nonzero_composite
    (low : ∀ j, r j < r i → Subsingleton (D.h (P j) X))
    (big : ¬ Subsingleton (D.h (P i) X)) :
    ∃ d, ∃ f : D.h (R.Q i) X, Morita.Homogeneous d f ∧ f ⋇ pairingMap L R i ≠ 0 := by
  have b := (R.edge i).preB X low
  obtain ⟨d, f, hf, ne⟩ :=
    exists_nonzero_homogeneous (fun e => big (subsingleton_of_surjective b.2 e))
  refine ⟨d, f, hf, fun e => ne (b.1 ((read_bij L i low).1 ?_))⟩
  rw [map_zero, map_zero, pre_app, pre_app, HomologyCategory.assoc]
  exact e

lemma ker_push_eq_zero {f : D.h (R.Q i) X} (ne : f ⋇ pairingMap L R i ≠ 0)
    (j : I) (a : D.h (L.Q j) (R.Q i))
    (e : push f (L.Q j) a = 0) : a = 0 := by
  by_cases eq : j = i
  · subst j
    obtain ⟨c, rfl⟩ := pairingMap_span L R i a
    rw [map_smul, push_app, smul_eq_zero] at e
    rw [e.resolve_right ne, zero_smul]
  · exact (subsingleton_of_index_ne L R eq).elim ..

def Detects (P : I → D) : Prop :=
  ∀ X, (∀ i, Subsingleton (D.h (P i) X)) → ∀ Y, Subsingleton (D.h X Y)

private lemma exists_minimal_rank [Fintype I] (r : I → ℤ) (detect : Detects P)
    (big : ¬ Subsingleton (D.h X Y)) :
    ∃ i, (∀ j, r j < r i → Subsingleton (D.h (P j) X)) ∧
      ¬ Subsingleton (D.h (P i) X) := by
  classical
  let s := Finset.univ.filter fun i => ¬ Subsingleton (D.h (P i) X)
  have h : s.Nonempty := by
    by_contra e
    exact big (detect X (fun i => not_not.mp fun ne =>
      e ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne⟩⟩) Y)
  obtain ⟨i, hi, m⟩ := Finset.exists_min_image s r h
  exact ⟨i, fun j lt => not_not.mp fun ne => lt.not_ge
    (m j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne⟩)), (Finset.mem_filter.mp hi).2⟩

def DiagonalHoms (X : D) := ∀ i, FiniteDiagonal (D.c (L.Q i) X)

def totalDim [Fintype I] (X : D) := ∑ i, Module.finrank ℂ (D.h (L.Q i) X)

lemma cone_dim_lt [Fintype I] (x : DiagonalHoms L X) {d t}
    {f : D.h (R.Q i) X} {g : D.h X Z} {k : D.h Z (R.Q i)}
    (l : ExactTriangle d 0 t f g k) (ne : f ⋇ pairingMap L R i ≠ 0) :
    DiagonalHoms L Z ∧ totalDim L Z < totalDim L X := by
  have sur j : Surjective (push g (L.Q j)) :=
    surjective_of_exact (l.postcompose _) (ker_push_eq_zero L R ne j)
  have z : DiagonalHoms L Z :=
    fun j => (x j).image (l.postcompose _).gh (sur j)
  have le j : Module.finrank ℂ (D.h (L.Q j) Z) ≤ Module.finrank ℂ (D.h (L.Q j) X) := by
    have := (x j).fin
    exact LinearMap.finrank_le_finrank_of_surjective (sur j)
  refine ⟨z, Finset.sum_lt_sum (fun j _ => le j) ⟨i, Finset.mem_univ _, ?_⟩⟩
  apply (le i).lt_of_ne
  intro e
  have := (x i).fin
  have := (z i).fin
  apply ne
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e.symm).mpr (sur i)
  rw [map_zero]
  exact (l.postcompose _).fg.comp _

lemma diagonal_of_rank_extensions [Finite I] (deep : HasCones D) (detect : Detects P)
    (y : ∀ i, FiniteDiagonal (D.c (R.Q i) Y)) (x : DiagonalHoms L X) :
    FiniteDiagonal (D.c X Y) := by
  let := Fintype.ofFinite I
  induction X using (measure (totalDim L)).wf.induction with
  | h X ih =>
    by_cases h : Subsingleton (D.h X Y)
    · exact .nil h
    obtain ⟨i, low, big⟩ := exists_minimal_rank r detect h
    obtain ⟨d, f, hf, ne⟩ := exists_nonzero_composite L R low big
    have pure : totalDegree d = 0 := by
      simpa only [add_zero] using (x i).pure (D.gr hf (pairingMap_gr L R i)) ne
    obtain ⟨Z, g, k, l⟩ := deep.cone hf
    obtain ⟨z, lt⟩ := cone_dim_lt L R x l ne
    exact FiniteDiagonal.middle (l.precompose Y) rfl pure (ih Z lt z) (y i)

include L R in
/-- Koszul test. -/
theorem diagonalHoms [Finite I] (deep : HasCones D) (detect : Detects P)
    (x : ∀ i, FiniteDiagonal (D.c (P i) X)) (y : ∀ i, FiniteDiagonal (D.c (P i) Y)) :
    FiniteDiagonal (D.c X Y) :=
  diagonal_of_rank_extensions L R deep detect (fun i => (R.edge i).preL y)
    (fun i => (L.edge i).pushL (W := X) x)

end

end OAI.Algebra.ArcAlgebra
