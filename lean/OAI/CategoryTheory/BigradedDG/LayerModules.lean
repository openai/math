import Mathlib.Data.Int.LeastGreatest
import OAI.CategoryTheory.BigradedDG.Morita.DerivedEvaluation
import OAI.CategoryTheory.BigradedDG.Morita.ThickClosure
import OAI.CategoryTheory.DG.Height

/-!
Detector modules recover the simple summands of a quantum grading layer by projection from the bar
complex.
-/

namespace OAI.CategoryTheory.BigradedDG.GradedLayers

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {S : Morita.BundledCategory} {I : Type} {f : I → S} {x y z : S} {d e : Degree}
  {X Y Z : Cochain}

/-- Degree with some nonzero cohomology. -/
def Support (X : Cochain) (d : Degree) := ∃ w : Morita.Cohomology X, Morita.Homogeneous d w ∧ w ≠ 0

lemma eq_zero_of_not_support (n : ¬ Support X d) {w : Morita.Cohomology X}
    (g : Morita.Homogeneous d w) :
    w = 0 :=
  by_contra fun ne => n ⟨w, g, ne⟩

lemma support_mid {f : Morita.Cohomology X → Morita.Cohomology Y} {g : Morita.Cohomology Y →
      Morita.Cohomology Z} {h : Morita.Cohomology Z → Morita.Cohomology X}
    (s : Morita.GradedExactTriangle 0 0 e f g h) (m : Support Y d) : Support X d ∨ Support Z d := by
  obtain ⟨y, gy, ne⟩ := m
  by_cases k : g y = 0
  · obtain ⟨x, gx, rfl⟩ := s.fg.graded_zero gy k
    obtain ⟨m, rfl⟩ := s.fg.linear
    exact .inl ⟨_, gx, fun z => ne ((congrArg m z).trans (map_zero m))⟩
  · exact .inr ⟨_, by simpa using s.gh.degree gy, k⟩

lemma support_second {f : Morita.Cohomology X → Morita.Cohomology Y}
    {g : Morita.Cohomology Y → Morita.Cohomology Z} {h : Morita.Cohomology Z → Morita.Cohomology X}
    (s : Morita.GradedExactTriangle 0 0 e f g h) (n : ¬ Support X (d+e)) (m : Support Z d) :
      Support Y d := by
  obtain ⟨z, gz, ne⟩ := m
  obtain ⟨y, gy, rfl⟩ := s.gh.graded_zero gz (eq_zero_of_not_support n (s.hf.degree gz))
  obtain ⟨p, rfl⟩ := s.gh.linear
  exact ⟨_, gy, fun z => ne ((congrArg p z).trans (map_zero p))⟩

lemma support_first {f : Morita.Cohomology X → Morita.Cohomology Y}
    {g : Morita.Cohomology Y → Morita.Cohomology Z} {h : Morita.Cohomology Z → Morita.Cohomology X}
    (s : Morita.GradedExactTriangle 0 0 e f g h) (n : ¬ Support Z (d-e)) (m : Support X d) :
      Support Y d := by
  obtain ⟨x, gx, ne⟩ := m
  refine ⟨f x, by simpa using s.fg.degree gx, fun k => ?_⟩
  obtain ⟨z, gz, rfl⟩ := s.hf.graded (d := d-e) (by simpa using gx) k
  obtain ⟨p, rfl⟩ := s.hf.linear
  exact ne ((congrArg p (eq_zero_of_not_support n gz)).trans (map_zero p))

abbrev evalChain (M : Morita.RightModule S.underlying) (x : S) := M.c () x

lemma act_zero {M : Morita.RightModule S.underlying} (z : S.one x = 0)
    (w : Morita.Cohomology (evalChain M x)) :
    w = 0 :=
  (Morita.rightAction_one w).symm.trans ((congrArg (M.rightAction w) z).trans (map_zero _))

lemma act_inj {M : Morita.RightModule S.underlying} {a : S.cohomology x y} {b}
    (r : a ⋄ b = S.underlying.one y) :
    Function.Injective (fun w : M.cohomology () y => w ◁ a) :=
  Function.LeftInverse.injective (g := (· ◁ b)) fun w => by dsimp only; rw [Morita.rightAction_assoc,r,Morita.rightAction_one]

lemma act_support {M : Morita.RightModule S.underlying} {a : S.cohomology x y} {b}
    (r : a ⋄ b = S.underlying.one y) (g : Morita.Homogeneous e a)
    (m : Support (evalChain M y) d) : Support (evalChain M x) (d+e) := by
  obtain ⟨w, gw, ne⟩ := m
  exact ⟨_, Morita.Homogeneous.rightAction (P := M) gw g, fun k => ne
      (act_inj (M := M) r (by simpa using k))⟩

lemma post_inj {a : S.cohomology x y} {b} (r : b ⋄ a = S.underlying.one x) :
    Function.Injective (fun w : S.cohomology z x => a ⋄ w) :=
  Function.LeftInverse.injective (g := (b ⋄ ·)) fun w => by dsimp only; rw [← Morita.cohomComp_assoc,r,Morita.id_cohomComp]

lemma post_support {a : S.cohomology x y} {b} (r : b ⋄ a = S.underlying.one x)
    (g : Morita.Homogeneous e a)
    (m : Support (S.homComplex z x) d) : Support (S.homComplex z y) (d+e) := by
  obtain ⟨w, gw, ne⟩ := m
  rw [add_comm]
  exact ⟨_, g.mul gw, fun k => ne (post_inj r (by simpa using k))⟩

variable {ok : I → Degree → Prop}

lemma support_at_generator (M : Morita.RightModule S.underlying) (b : S.GeneratedInDegrees f ok x)
    (m : Support (evalChain M x) d) :
    ∃ i e, ok i e ∧ Support (evalChain M (f i)) (d+e) := by
  induction b with
  | cell i e a _ c => exact ⟨_,_,a, act_support c.cancel.1 c.gr m⟩
  | zero _ z =>
    obtain ⟨w, _, ne⟩ := m
    exact (ne (act_zero z w)).elim
  | retract r _ i => exact i (by simpa using act_support r.id r.deg_out m)
  | ext t _ _ i j =>
    obtain ⟨_, _, _, u⟩ := t.perfectTriangle
    exact (support_mid (u.right M ()).rotate.rotate m).elim j i

lemma support_at_source_generator (b : S.GeneratedInDegrees f ok x)
    (m : Support (S.homComplex x z) d) :
    ∃ i e, ok i e ∧ Support (S.homComplex (f i) z) (d+e) :=
  support_at_generator (S.yoneda z) b m

lemma support_at_target_generator (b : S.GeneratedInDegrees f ok x)
    (m : Support (S.homComplex z x) d) :
    ∃ i e, ok i e ∧ Support (S.homComplex z (f i)) (d-e) := by
  induction b with
  | cell i e a _ c => exact ⟨_,_,a, sub_eq_add_neg d e ▸ post_support c.cancel.1 c.grInv m⟩
  | zero _ h =>
    obtain ⟨w, _, ne⟩ := m
    unfold Morita.BundledCategory.one at h
    exact (ne (by rw [← Morita.id_cohomComp w, h, map_zero]; rfl)).elim
  | retract r _ i => exact i (by simpa using post_support r.id r.deg_inl m)
  | ext t _ _ i j =>
    obtain ⟨_, _, _, u⟩ := t.perfectTriangle
    exact (support_mid (u.post z) m).elim i j

lemma build_mono {ok' : I → Degree → Prop} (h : ∀ i d, ok i d → ok' i d)
    (b : S.GeneratedInDegrees f ok x) : S.GeneratedInDegrees f ok' x := by
  induction b with
  | cell i d a x c => exact .cell i d (h i d a) x c
  | zero x z => exact .zero x z
  | retract r _ i => exact .retract r i
  | ext t _ _ i j => exact .ext t i j

lemma exists_finite_build (b : S.GeneratedInDegrees f ok x) :
    ∃ K : Set (I × Degree), K.Finite ∧ S.GeneratedInDegrees f (fun i d => (i, d) ∈ K) x := by
  induction b with
  | cell i d _ x c => exact ⟨_, Set.finite_singleton (i,d), .cell i d rfl x c⟩
  | zero x z => exact ⟨_, Set.finite_empty, .zero x z⟩
  | retract r _ i =>
    obtain ⟨_, h, b⟩ := i
    exact ⟨_, h, .retract r b⟩
  | ext t _ _ i j =>
    obtain ⟨_, h, b⟩ := i
    obtain ⟨_, h', b'⟩ := j
    exact ⟨_, h.union h', .ext t (build_mono (fun _ _ => Or.inl) b)
        (build_mono (fun _ _ => Or.inr) b')⟩

variable (φ : Hom X Y)

lemma inc_inj (n : ¬ Support X d) {y : Morita.Cohomology Y} (gy : Morita.Homogeneous d y)
    (k : Morita.Cone.inc φ y = 0) :
    y = 0 := by
  have p := (mapH_extract (Y := Morita.Cone.chain φ) φ.coneInclusion gy).symm
  change _ = (Morita.Cone.chain φ).extract d (Morita.Cone.inc φ y) at p
  rw [k, map_zero] at p
  obtain ⟨x, hx⟩ := (φ.coneInclusion_ker_eq_range _).mp p
  rw [← Y.includeDegree_extract gy, ← hx, ← mapH_degree, eq_zero_of_not_support n
      (X.includeDegree_mem d x), CochainMap.map_zero]

lemma inc_lift (j : ∀ x : Morita.Cohomology X, Morita.Homogeneous (d+step) x → mapH φ x = 0 → x = 0)
    {z : Morita.Cohomology (Morita.Cone.chain φ)} (gz : Morita.Homogeneous d z) :
    ∃ y : Morita.Cohomology Y, Morita.Homogeneous d y ∧ Morita.Cone.inc φ y = z := by
  have h : Function.Injective (φ.cohomologyMap (d+step)) := by
    refine (injective_iff_map_eq_zero _).mpr fun x k => ?_
    have n := j _ (X.includeDegree_mem _ x) (by rw [mapH_degree, k, map_zero])
    rw [← X.extract_includeDegree _ x, n, map_zero]
  obtain ⟨y, e⟩ := φ.surjective_inclusion_of_injective h ((Morita.Cone.chain φ).extract d z)
  exact ⟨_, Y.includeDegree_mem _ y, (mapH_degree (Y := Morita.Cone.chain φ) φ.coneInclusion _
        y).trans
    (((congrArg ((Morita.Cone.chain φ).includeDegree d) e).trans ((Morita.Cone.chain φ).includeDegree_extract gz)))⟩

lemma h_nonpositive (l : S.PositiveGenerators f) {i j} (m : Support (S.homComplex (f i) (f j)) d) :
    d.1 ≤ 0 ∧ (0 < totalDegree d ∨ (d = 0 ∧ i = j)) := by
  obtain ⟨w, g, n⟩ := m
  exact l.diagonal i j d w g n

end

end OAI.CategoryTheory.BigradedDG.GradedLayers

namespace OAI.CategoryTheory.BigradedDG.GradedLayers

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {S : Morita.BundledCategory} {I : Type} {f : I → S} {x y z : S} {d e : Degree}
  {X Y Z : Cochain}

/-! ## q-boundary lemma -/

def HomQBound (f : I → S) (x : S) (p : ℤ) :=
  ∀ i d, Support (S.homComplex x (f i)) d → p ≤ d.2

lemma q_nonnegative (l : S.PositiveGenerators f) {i j} (m : Support (S.homComplex (f i) (f j)) d) :
    0 ≤ d.2 := by
  obtain ⟨h,g|⟨rfl,_⟩⟩ := h_nonpositive l m
  · unfold totalDegree at g; omega
  · exact le_rfl

lemma exists_homQBound (l : S.PositiveGenerators f) (x : S) : ∃ p, HomQBound f x p := by
  obtain ⟨_, h, b⟩ := exists_finite_build (l.generates.build l.isComplete x)
  obtain ⟨k, hk⟩ := (h.image (fun a => a.2.2)).bddAbove
  refine ⟨-k, fun i d m => ?_⟩
  obtain ⟨j, e, u, v⟩ := support_at_source_generator b m
  have q : 0 ≤ d.2 + e.2 := q_nonnegative l v
  have hq : e.2 ≤ k := hk ⟨(j, e), u, rfl⟩
  omega

def GeneratorQBound (f : I → S) (M : Morita.RightModule S.underlying) (q : ℤ) :=
  ∀ i d, Support (evalChain M (f i)) d → q ≤ d.2

variable {M N : Morita.RightModule S.underlying} {p q : ℤ}

lemma generatorQBound_cone (u : Morita.BimoduleMap M N) (a : GeneratorQBound f M q)
    (b : GeneratorQBound f N q) :
    GeneratorQBound f u.cone q := by
  rintro i d ⟨w, gw, n⟩
  by_contra! t
  have j : ¬ Support (evalChain M (f i)) (d+step) := fun m => by
    have h : q ≤ d.2 + 0 := a _ _ m
    omega
  obtain ⟨y, gy, e⟩ := inc_lift (u.app () (f i)) (fun _ g _ => eq_zero_of_not_support j g) gw
  exact t.not_ge (b _ _ ⟨y, gy, fun k => n (e.symm.trans (by rw [k, map_zero]; rfl))⟩)

lemma generatorQBound_repr (l : S.PositiveGenerators f) {i} (c : S.ShiftedIso (f i) y d)
    (h : q ≤ d.2) : GeneratorQBound f (S.yoneda y) q := by
  intro j e m
  have a : 0 ≤ e.2 + -d.2 := q_nonnegative l (post_support c.cancel.1 c.grInv m)
  omega

/-- A map preserving a class range at x. -/
def InjectiveAt (x : S) (d : Degree) (t : Morita.BimoduleMap M N) :=
  ∀ w : M.cohomology () x, Morita.Homogeneous d w → t.mapCohomology w = 0 → w = 0

lemma injectiveAt_inc (u : Morita.BimoduleMap M N) (n : ¬ Support (evalChain M x) d) :
    InjectiveAt x d u.coneInclusion := fun _ g k => inc_inj (u.app () x) n g k

lemma injectiveAt_comp {O : Morita.RightModule S.underlying} {t : Morita.BimoduleMap M N}
    {u : Morita.BimoduleMap N O}
    (k : InjectiveAt x d t) (j : InjectiveAt x d u) : InjectiveAt x d (u.comp t) := by
  intro w g n
  rw [Morita.BimoduleMap.comp_h] at n
  exact k _ g (j _ (t.mapCohomology.graded g) n)

lemma injectiveAt_id : InjectiveAt x d (.id M) :=
  fun _ _ k => (Morita.BimoduleMap.id_h _).symm.trans k

lemma from_shift (c : S.ShiftedIso y z e) {w : M.cohomology () y} (g : Morita.Homogeneous e w) :
    ∃ u : Morita.BimoduleMap (S.yoneda z) M, u.mapCohomology (i := ()) (j := y) c.val = w := by
  have g' := g.rightAction c.grInv
  rw [add_neg_cancel] at g'
  obtain ⟨r, gr, cr, h⟩ := (M.c ..).surj_G g'
  refine ⟨Morita.BimoduleMap.fromYoneda gr cr, ?_⟩
  exact (Morita.BimoduleMap.evalClass_app (Morita.BimoduleMap.fromYoneda gr cr) _).symm.trans (by
    rw [Morita.BimoduleMap.evalClass_fromYoneda, h, Morita.rightAction_assoc, c.cancel.2, Morita.rightAction_one])

lemma vanishes_below_generator_bound (l : S.PositiveGenerators f) (F : HomQBound f x p)
    (t : d.2 < p + q) (a : GeneratorQBound f M q) {i} {w : M.cohomology () (f i)}
      (g : Morita.Homogeneous e w) :
    ∃ N : Morita.RightModule S.underlying, GeneratorQBound f N q ∧ ∃ s : Morita.BimoduleMap M N,
      InjectiveAt x d s ∧ s.mapCohomology w = 0 := by
  by_cases n : w = 0
  · exact ⟨_, a, .id _, injectiveAt_id, (Morita.BimoduleMap.id_h _).trans n⟩
  have h := a i e ⟨w, g, n⟩
  let c := l.isComplete.shift.some.iso e (f i)
  obtain ⟨u, E⟩ := from_shift c g
  refine ⟨_, generatorQBound_cone u (generatorQBound_repr l c h) a, u.coneInclusion,
      injectiveAt_inc u ?_, E ▸ u.coneInclusion_zero _⟩
  intro m
  have : p ≤ d.2 + -e.2 := F _ _ (post_support c.cancel.1 c.grInv m)
  omega

lemma vanishes_below_bound (l : S.PositiveGenerators f) (F : HomQBound f x p)
    (t : d.2 < p + q) (a : GeneratorQBound f M q) (w : M.cohomology () y)
      (g : Morita.Homogeneous d w) :
    ∃ N : Morita.RightModule S.underlying, GeneratorQBound f N q ∧ ∃ s : Morita.BimoduleMap M N,
      InjectiveAt x d s ∧ s.mapCohomology w = 0 := by
  induction l.generates.build l.isComplete y generalizing M with
  | cell i e _ _ c =>
    obtain ⟨N, b, s, k, h⟩ := vanishes_below_generator_bound l F t a (g.rightAction c.gr)
    exact ⟨N, b, s, k, act_inj (M := N) c.cancel.1 (by simpa [s.rightAction] using h)⟩
  | zero _ z => exact ⟨_,a,.id _,injectiveAt_id,(Morita.BimoduleMap.id_h _).trans (act_zero z w)⟩
  | retract r _ ih =>
    obtain ⟨N, b, s, k, h⟩ := ih a (w ◁ r.out) (by simpa using g.rightAction r.deg_out)
    exact ⟨N, b, s, k, act_inj (M := N) r.id (by simpa [s.rightAction] using h)⟩
  | ext T _ _ i j =>
    obtain ⟨r, z, _, U⟩ := T.perfectTriangle
    obtain ⟨N, b, s, k, h⟩ := i a (w ◁ r) (by simpa using g.rightAction U.gr₁)
    rw [s.rightAction] at h
    obtain ⟨v, gv, E⟩ := (U.right N ()).hf.graded_zero (s.mapCohomology.map_degree g) h
    obtain ⟨_, b', u, k', n⟩ := j b v gv
    exact ⟨_, b', u.comp s, injectiveAt_comp k k', by
      rw [Morita.BimoduleMap.comp_h, ← E, u.rightAction, n, map_zero, LinearMap.zero_apply]⟩

/-- If x has maps into the generators supported in q ≥ p, evaluation at x of a module supported
on generators in q ≥ q₀ has support in q ≥ p + q₀. -/
lemma bound (l : S.PositiveGenerators f) (F : HomQBound f x p)
    (a : GeneratorQBound f M q) (m : Support (evalChain M x) d) :
    p + q ≤ d.2 := by
  by_contra! t
  obtain ⟨w, g, n⟩ := m
  obtain ⟨_, _, _, k, h⟩ := vanishes_below_bound l F t a w g
  exact n (k w g h)

lemma exists_hom_to_generator (l : S.PositiveGenerators f) (n : S.one x ≠ 0) :
    ∃ i d, Support (S.homComplex x (f i)) d ∧ HomQBound f x d.2 := by
  let W : Set ℤ := {p | ∃ i d, Support (S.homComplex x (f i)) d ∧ d.2 = p}
  have ne : W.Nonempty := by
    obtain ⟨i, e, _, m⟩ :=
      support_at_target_generator (l.generates.build l.isComplete x) ⟨_, S.underlying.one_degree x,
          n⟩
    exact ⟨_, i, _, m, rfl⟩
  obtain ⟨p, F⟩ := exists_homQBound l x
  obtain ⟨_, ⟨i, d, m, rfl⟩, h⟩ := Int.exists_least_of_bdd (P := (· ∈ W))
    ⟨p, by rintro _ ⟨i, d, m, rfl⟩; exact F i d m⟩ ne
  exact ⟨i, d, m, fun j e u => h _ ⟨j, e, u, rfl⟩⟩

end

end OAI.CategoryTheory.BigradedDG.GradedLayers

namespace OAI.CategoryTheory.BigradedDG.GradedLayers

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {S : Morita.BundledCategory} {I : Type} {f : I → S} {x y z : S} {d e : Degree}
  {X Y Z : Cochain}

open Function

/-! A right-module model for reading off q-layers by simple labels. On generators take the
quotient of a representable by its positive-q part, in the derived sense. For taking this
part as an actual submodule, we work over a good truncation of the category of generators. -/

structure Detector (f : I → S) (i : I) where
  module : Morita.RightModule S.underlying
  quotient : Morita.BimoduleMap (S.yoneda (f i)) module
  support_generator (j d) : Support (evalChain module (f j)) d → i = j ∧ d = 0
  injective_below_bound {x p d} : HomQBound f x p → d.2 ≤ p →
    ∀ w : S.cohomology x (f i), Morita.Homogeneous d w → quotient.mapCohomology (i := ()) (j := x) w = 0 → w = 0
  surjective_below_bound {x p d} : HomQBound f x p → d.2 ≤ p →
    ∀ v : module.cohomology () x, Morita.Homogeneous d v → ∃ w, Morita.Homogeneous d w ∧ quotient.mapCohomology w = v

/-- Exhibiting the positive-q part on generators. -/
structure PositiveQPart (φ : Morita.Cohomology X → Morita.Cohomology Y) : Prop where
  inj : Injective φ
  image {d : Degree} (y : Morita.Cohomology Y) : Morita.Homogeneous d y → y ≠ 0 → ((∃ x, φ x = y) ↔ 0 < d.2)

lemma PositiveQPart.extend {φ : Morita.Cohomology X → Morita.Cohomology Y} (p : PositiveQPart φ)
    (ψ : Morita.Cohomology Z → Morita.Cohomology Y)
    {e : Morita.Cohomology X → Morita.Cohomology Z} (b : Surjective e) (sq : ∀ x, ψ (e x) = φ x) :
    PositiveQPart ψ where
  inj := by
    intro z z' h
    obtain ⟨x, rfl⟩ := b z
    obtain ⟨x', rfl⟩ := b z'
    rw [sq, sq] at h
    exact congrArg e (p.inj h)
  image y g n := by rw [b.exists]; simp_rw [sq]; exact p.image y g n

/-- Extend such a submodule along a fully faithful embedding. -/
lemma extend {A : Morita.IndexedCategory I} (F : Morita.DGFunctor A S.underlying)
    (ff : (Morita.toQuasiFunctor F).FullyFaithful)
    {M : Morita.RightModule S.underlying} {L : Morita.RightModule A}
      (t : Morita.BimoduleMap L (M.resR F))
    (h : ∀ j, PositiveQPart (t.mapCohomology (i := ()) (j := j))) :
    ∃ K : Morita.RightModule S.underlying, ∃ u : Morita.BimoduleMap K M, ∀ j,
      PositiveQPart (u.mapCohomology (i := ()) (j := F.obj j)) := by
  refine ⟨_, (M.returnMap F).comp (t.barMap (.id _)), fun j => ?_⟩
  refine (h j).extend _ ((ff.corep j).barPairing_bij L ()).surjective (fun x => ?_)
  rw [Morita.BimoduleMap.comp_h, Morita.BimoduleMap.barMap_barPairing, Morita.BimoduleMap.id_h]
  exact M.returnMap_barPairing F _

def slope : DG.Height where
  weight d := d.1 - d.2
  add := by
    intro d e
    change (d.1+e.1)-(d.2+e.2) = _
    omega
  step := rfl

lemma cut_positive (h : ∀ d, Support X d → d.1 ≤ 0 ∧ (0 < totalDegree d ∨ d = 0)) :
    PositiveQPart (Morita.CohomologyMap.ofMap (slope.cut (-1) X).inc) where
  inj := slope.class_injective
  image {d} y g n := by
    obtain ⟨a, b⟩ := h d ⟨_, g, n⟩

    constructor
    · intro m
      rcases b with b | rfl
      · unfold totalDegree at b; omega
      let φ := Morita.CohomologyMap.ofMap (slope.cut (-1) X).inc
      obtain ⟨x, gx, rfl⟩ := Morita.Homogeneous.exists_lift (r := 0) (d := 0) φ.toLinearMap
        (fun v => by rw [add_zero]; exact φ.graded v) (by simpa using g) m
      exact (n (by rw [slope.class_high gx (by rw [slope.zero]; omega), map_zero])).elim
    · intro t
      obtain ⟨x, _, e⟩ := slope.class_lift (k := -1) g (by change d.1 - d.2 ≤ _; omega)
      exact ⟨x, e⟩

/-- Our strict embedding (written out to avoid index transports). -/
def embedding (f : I → S) :
    Morita.DGFunctor (slope.truncateCategory (S.underlying.restrict f)) S.underlying where
  obj := f
  map i j := (slope.cut 0 (S.homComplex (f i) (f j))).inc
  map_comp _ _ := rfl
  map_unit _ := rfl

lemma embedding_ff (l : S.PositiveGenerators f) :
    (Morita.toQuasiFunctor (embedding f)).FullyFaithful := by
  intro i j
  rw [funext (Morita.toQuasiFunctor_cohomology (embedding f) i j)]
  refine slope.class_bij (X := S.homComplex (f i) (f j)) (k := 0) (fun d t x g => ?_)
  change 0 < d.1 - d.2 at t
  by_contra n
  have m : Support (S.homComplex (f i) (f j)) d := ⟨x, g, n⟩
  exact (not_lt_of_ge (sub_nonpos.mpr ((h_nonpositive l m).1.trans (q_nonnegative l m)))) t

lemma make_positive (l : S.PositiveGenerators f) (i : I) :
    ∃ K : Morita.RightModule S.underlying, ∃ u : Morita.BimoduleMap K (S.yoneda (f i)), ∀ j,
      PositiveQPart (u.mapCohomology (i := ()) (j := f j)) := by
  let L := slope.truncateRightModule (-1) ((S.yoneda (f i)).resR (S.underlying.inclusionFunctor f))
  refine extend (embedding f) (embedding_ff l) (M := S.yoneda (f i)) L.inc (fun j => ?_)
  exact cut_positive (X := S.homComplex (f j) (f i))
    (fun _ m => ⟨(h_nonpositive l m).1, (h_nonpositive l m).2.imp_right And.left⟩)

lemma detector (l : S.PositiveGenerators f) (i : I) : Nonempty (Detector f i) := by
  obtain ⟨K, u, b⟩ := make_positive l i
  have low : GeneratorQBound f K 1 := by
    rintro j d ⟨w, g, n⟩
    have ne : u.mapCohomology (i := ()) (j := f j) w ≠ 0 := fun k =>
      n ((b j).inj (k.trans (map_zero _).symm))
    exact Int.add_one_le_of_lt (((b j).image _ (u.mapCohomology.map_degree g) ne).mp ⟨w, rfl⟩)
  have nil {x p d} (F : HomQBound f x p) (a : d.2 ≤ p) : ¬ Support (evalChain K x) d :=
    fun m => by have := bound l F low m; omega
  refine ⟨⟨u.cone, u.coneInclusion, ?_, ?_, ?_⟩⟩
  · rintro j d ⟨v, g, n⟩
    have ker (w : K.cohomology () (f j)) (h : u.mapCohomology w = 0) : w = 0 :=
      (b j).inj (h.trans (map_zero _).symm)

    obtain ⟨w, gw, rfl⟩ := inc_lift (u.app () (f j)) (fun x _ => ker x) g
    change u.coneInclusion.mapCohomology w ≠ 0 at n
    have ne : w ≠ 0 := fun h => n (by rw [h, map_zero])
    obtain ⟨a,t|⟨e,h⟩⟩ := l.diagonal j i d w gw ne
    · obtain ⟨w, rfl⟩ := ((b j).image _ gw ne).mpr (by unfold totalDegree at t; omega)
      exact (n (u.coneInclusion_zero w)).elim
    exact ⟨h.symm, e⟩
  · intro x p d F a
    exact injectiveAt_inc u (nil F a)
  · intro x p d F a v g
    have no := nil (d := d+step) F (by change d.2+0 ≤ _; omega)
    exact inc_lift (u.app () x) (fun _ h _ => eq_zero_of_not_support no h) g

namespace Detector
variable {i : I} (D : Detector f i)

lemma generator_q_nonnegative : GeneratorQBound f D.module 0 := by
  intro j d m
  rw [(D.support_generator j d m).2]
  exact le_rfl

def unit : D.module.cohomology () (f i) := D.quotient.evalClass

lemma act_unit (w : S.cohomology x (f i)) :
    D.unit ◁ w = D.quotient.mapCohomology (i := ()) (j := x) w := D.quotient.evalClass_app w

lemma span (l : S.PositiveGenerators f) (w : D.module.cohomology () (f i)) :
    ∃ a : ℂ, w = a • D.unit := by
  induction w using (D.module.c () (f i)).coh.cx.toGrading.induction with
  | A x y h k =>
    obtain ⟨a, rfl⟩ := h
    obtain ⟨b, rfl⟩ := k
    exact ⟨_, (add_smul a b D.unit).symm⟩
  | H d x g =>
    by_cases n : x = 0
    · exact ⟨0, n.trans (zero_smul _ _).symm⟩
    obtain rfl := (D.support_generator _ _ ⟨x, g, n⟩).2
    have F : HomQBound f (f i) 0 := fun _ _ => q_nonnegative l
    obtain ⟨y, gy, e⟩ := D.surjective_below_bound F le_rfl x g
    obtain ⟨a, rfl⟩ := l.scalar i y gy
    exact ⟨a, e.symm.trans ((D.act_unit _).symm.trans (by rw [map_smul]; rw [Morita.BundledCategory.one, Morita.rightAction_one]))⟩

lemma gen_zero {j} (ne : i ≠ j) (w : D.module.cohomology () (f j)) : w = 0 := by
  induction w using (D.module.c () (f j)).coh.cx.toGrading.induction with
  | A _ _ a b => rw [a,b,add_zero]
  | H d x g => exact by_contra fun n => ne (D.support_generator _ _ ⟨x,g,n⟩).1

end Detector

end

end OAI.CategoryTheory.BigradedDG.GradedLayers
