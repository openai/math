import OAI.CategoryTheory.BigradedDG.Morita.EndAlgebraReduction
import OAI.Geometry.ExoticSphere.AnnularWords.SkeinTriple
import OAI.Geometry.ExoticSphere.Decomposition.HeightAndSeams
import OAI.Geometry.ExoticSphere.Pages.CornerData

/-!
We express bounds on the western pages in terms of the support and generation of phase classes.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Western.Cap
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Decomposition Skein.EnhancedSewing AnnularWords Pages

variable {h : Morita.PerfectHulls} {R : PhasedCategories} {s : Page h R}
variable {W : Manifold.Collars.CollaredPiece 2}

inductive Side
| B
| C

variable {r : HeightSplitting} {p : SeamDecomposition r} {o : WestComplement p}

abbrev orientedPagePiece (a : WestPages o) : Side → Manifold.Collars.CollaredPiece 2
| .B => a.leftPrism.page.toCollaredPiece
| .C => a.rightPrism.page.toCollaredPiece.neg

variable (h R W) in
abbrev perfectCategory := WritheCorrection.category h R W

variable (h R) in
abbrev obj {W : Manifold.Collars.CollaredPiece 2} := (WritheCorrection.perfectHull h R W).includeObj

structure PageBounds (W : Manifold.Collars.CollaredPiece 2) (s : Page h R) where
  emb : Manifold.Collars.OrientedEmbedding s.surface.cylinder.inside W.inside
  num : s.Label → ℕ
  elem : Picture W → Prop
  elementaryPicture : Picture W → Prop
  elementary : ∀ t, elementaryPicture t → elem t
  noHalves : WritheCorrection.HasPhaseLift W

namespace PageBounds
variable (C : PageBounds W s)

abbrev loop (i : s.Label) := (R.emptyBoundaryOps.one .lifted _ _ C.emb).obj (s.tangle i)

abbrev page (i : s.Label) := obj h R (C.loop i)

end PageBounds

/-- Supports conditions needed for single-side testing. -/
structure PhaseInvariantBound (p : perfectCategory h R W → Set Degree) : Prop
    extends Morita.BundledCategory.DegreeSupport _ p where
  top x : Morita.BoundedAbove (p x)
  phase : ∀ (x y : nil .lifted W), x.tangle = y.tangle → p (obj h R x) = p (obj h R y)

namespace PageBounds
variable (C : PageBounds W s) (bare : WritheResolutions h R)

def RepresentedBy (t : Picture W) (x : perfectCategory h R W) :=
  ∃ w, (⟨x, w⟩ : WrithedObject _) ∈ (bare W).realizations t

def Elementary (x : perfectCategory h R W) := ∃ t, C.elem t ∧ RepresentedBy bare t x

def Vanishing (x : perfectCategory h R W) := ∃ t, C.elementaryPicture t ∧ RepresentedBy bare t x

variable {C bare} in
lemma Vanishing.good {x} (r : C.Vanishing bare x) : C.Elementary bare x := by
  obtain ⟨t, f, k⟩ := r
  exact ⟨_, C.elementary t f, k⟩

structure Checks (p : perfectCategory h R W → Set Degree) (n : ℤ) :
    Prop extends PhaseInvariantBound p where
  hasDeltaLowerBound x : C.Elementary bare x → Morita.HasDeltaLowerBound (p x) n
  vanishes x : C.Vanishing bare x → p x = ∅

def UniformBound : Prop :=
  ∀ p n, C.Checks bare p n → ∀ i, Morita.HasDeltaLowerBound (p (C.page i)) n

def GeneratedAbove (k : ℤ) :=
  (perfectCategory h R W).GeneratedInDegrees id
    (fun x d => (C.Elementary bare x ∧ k ≤ totalDegree d) ∨ C.Vanishing bare x)

variable {C bare}

lemma Checks.generatedAbove {p n} (P : C.Checks bare p n) {x k}
    (e : C.GeneratedAbove bare k x) : Morita.HasDeltaLowerBound (p x) (n+k) := by
  intro d v
  obtain ⟨y, r, hg, v⟩ := P.toDegreeSupport.exists_generator e v
  rcases hg with ⟨g,l⟩|f
  · have := P.hasDeltaLowerBound _ g _ v
    rw [Morita.delta_sub] at this
    omega
  · exact False.elim (Set.notMem_empty _ ((P.vanishes y f) ▸ v))

end PageBounds

end Western.Cap

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Western.Cap
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Decomposition Skein.EnhancedSewing AnnularWords Pages

variable {h : Morita.PerfectHulls} {R : PhasedCategories} {s : Page h R}
variable {W : Manifold.Collars.CollaredPiece 2}

abbrev center (n : ℤ) (x : perfectCategory h R W) :=
  (WritheCorrection.perfectHull h R W).shift (writheShift n) x

def SupportDominated (x y : perfectCategory h R W) :=
  ∀ p, PhaseInvariantBound p → p x ⊆ p y

namespace PageBounds

variable (C : PageBounds W s)

def ComparisonOfTriples (i j : s.Label) (d e : ℤ)
    (L L' : perfectCategory h R W → Prop) : Prop :=
  ∃ g m x g' m' x',
    (perfectCategory h R W).FormsTriangle (center d g) m x ∧
    (perfectCategory h R W).FormsTriangle x' m' (center (-e) g') ∧
    SupportDominated (C.page i) g ∧ SupportDominated m m' ∧ SupportDominated g' (C.page j) ∧
    L x ∧ L' x'

variable {C} {p : perfectCategory h R W → Set Degree}

lemma periodic {d : Degree} (n : ℤ) : totalDegree (d + writheShift n) = totalDegree d := by
  change d.1+n+(d.2+-n) = d.1+d.2
  omega

lemma jumped {i j d e L L'} (a : C.ComparisonOfTriples i j d e L L')
    (P : PhaseInvariantBound p)
    (n : ℤ)
    (u : ∀ x, L x → Morita.HasDeltaLowerBound (p x) (n-1))
    (v : ∀ x, L' x → Morita.HasDeltaLowerBound (p x) n)
    (k : Degree) (lo : totalDegree k < n) (occ : k ∈ p (C.page i)) :
    k + writheShift d + writheShift e ∈ p (C.page j) := by
  obtain ⟨g, m, x, g', m', x', t, t', r, s, y, l, l'⟩ := a
  have shift (b h' k') :
      k' + writheShift b ∈ p (center b h') ↔ k' ∈ p h' :=
    P.shift ((WritheCorrection.perfectHull h R W).perfect.shift.some.iso _ _) k'
  rcases P.lift t _ ((shift d g k).mpr (r _ P occ)) with o|o
  · have := u _ l _ o
    rw [Morita.delta_sub, periodic, show totalDegree step = 1 from rfl] at this
    omega
  rcases P.ext t' (s _ P o) with l0|l0
  · have := v _ l' _ l0
    rw [periodic] at this
    omega
  apply y _ P
  apply (shift (-e) g' _).mp
  rw [add_assoc, show writheShift e + writheShift (-e) = 0 from by
    apply Prod.ext
    · exact add_neg_cancel e
    · exact add_neg_cancel (-e), add_zero]
  exact l0

end PageBounds

end Western.Cap

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Western.Cap
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Decomposition Skein.EnhancedSewing AnnularWords Pages

variable {h : Morita.PerfectHulls} {R : PhasedCategories} {s : Page h R}
variable {W : Manifold.Collars.CollaredPiece 2}

namespace PageBounds
variable (C : PageBounds W s) (bare : WritheResolutions h R)

def VacuumBound : Prop :=
  ∀ i, C.num i = 0 → C.GeneratedAbove bare 0 (C.page i)

def GeneratedTriple (list : Fin 3 → Picture W) :=
  (perfectCategory h R W).GeneratedInDegrees id
    (fun x d => (∃ j, RepresentedBy bare (list j) x) ∧ totalDegree d = 0)

def DegreeBound (t : Picture W) :=
  ∀ x, RepresentedBy bare t x → C.GeneratedAbove bare 0 x

structure BaseComparison (i : s.Label) where
  low : Fin 3 → Picture W
  high : Fin 3 → Picture W
  generatedTriple : C.ComparisonOfTriples i i 1 1 (GeneratedTriple bare low) (GeneratedTriple bare high)

def BaseComparisons := ∀ i, C.num i = 1 → C.BaseComparison bare i

variable {C bare} (k : C.BaseComparisons bare)

namespace BaseComparisons

def lowerBound := ∀ i e j, C.DegreeBound bare ((k i e).low j)

def headBound := ∀ i e, C.DegreeBound bare ((k i e).high 0)

def tailBound := ∀ i e j, j ≠ 0 → C.DegreeBound bare ((k i e).high j)

end BaseComparisons

def BaseBound (C : PageBounds W s) (bare : WritheResolutions h R) :=
  ∀ p n, C.Checks bare p n → ∀ i, C.num i = 1 → Morita.HasDeltaLowerBound (p (C.page i)) n

theorem BaseComparisons.bound_single_pages (a : k.lowerBound) (u : k.headBound) (v : k.tailBound) :
    C.BaseBound bare := by
  intro p n P i e d occ
  by_contra! lo
  have pays {list} (ok : ∀ j, C.DegreeBound bare (list j))
      (x) (g : GeneratedTriple bare list x) : Morita.HasDeltaLowerBound (p x) n := by
    intro b hb
    obtain ⟨y, r, ⟨⟨j, f⟩, h0⟩, m⟩ := P.toDegreeSupport.exists_generator g hb
    have := P.generatedAbove (ok j _ f) _ m
    rw [Morita.delta_sub, h0] at this
    omega
  have safe (j) : C.DegreeBound bare ((k i e).high j) := by
    by_cases z : j = 0
    · subst j; exact u _ _
    · exact v _ _ _ z
  have push := jumped (k i e).generatedTriple P.toPhaseInvariantBound n
    (fun x g _ m => (show n-1 ≤ n by omega).trans (pays (a i e) x g _ m))
    (pays safe)
  have (r : ℕ) : ∃ b ∈ p (C.page i), totalDegree b < n ∧ b.1 ≥ d.1+r := by
    induction r with
    | zero => exact ⟨d,occ,lo,by simp⟩
    | succ r ih =>
      obtain ⟨b, m, hb, l⟩ := ih
      refine ⟨_, push _ hb m, by rwa [periodic, periodic], ?_⟩
      change d.1+_ ≤ b.1+1+1
      omega
  obtain ⟨l, roof⟩ := P.top (C.page i)
  obtain ⟨b, m, _, h⟩ := this (l-d.1+1).toNat
  have := roof b m
  omega

end PageBounds

end Western.Cap

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Western.Cap
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Decomposition Skein.EnhancedSewing AnnularWords Pages

variable {h : Morita.PerfectHulls} {R : PhasedCategories} {s : Page h R}
variable {W : Manifold.Collars.CollaredPiece 2}

namespace PageBounds
variable (C : PageBounds W s) (bare : WritheResolutions h R)

open Skein.TangleCategory

variable (b : CylinderOps)

def GeneratedBelow (i : s.Label) :=
  s.category.GeneratedInDegrees s.simple (fun r _ => C.num r < C.num i)

abbrev stackedPage (u v) :=
  obj h R ((R.emptyBoundaryOps.one .lifted _ _ C.emb).obj
    ((stackingOperation b s.surface .lifted).obj (s.tangle u) (s.tangle v)))

/-- In-page two-triangle jump, cycling after placement. -/
def CheckerReduction : Prop :=
  ∀ i, 2 ≤ C.num i → ∃ j : s.Label, ∀ k : ℤ,
    ∃ d e i' u v u' v' x x', k ≤ d+e ∧
      s.category.FormsTriangle (s.hull.shift (writheShift d) (s.generator i')) (s.stack b u v) x ∧
      s.category.FormsTriangle x' (s.stack b u' v') (s.hull.shift (writheShift (-e))
          (s.generator j)) ∧
      Nonempty (s.category.Retract (s.generator i) (s.generator i')) ∧
      SupportDominated (C.stackedPage b u v) (C.stackedPage b u' v') ∧
      C.GeneratedBelow i x ∧ C.GeneratedBelow i x'

def LowerComplexity (i : s.Label) (n : ℤ) :=
  (perfectCategory h R W).GeneratedInDegrees C.page (fun r d => C.num r < C.num i ∧ n ≤
      totalDegree d)

def InductiveBound : Prop :=
  ∀ i, 2 ≤ C.num i → ∃ j, ∀ k : ℤ,
    ∃ d e, k ≤ d+e ∧ C.ComparisonOfTriples i j d e (C.LowerComplexity i (-1))
      (C.LowerComplexity i 0)

def BoundsOfChecker :=
  s.GeneratorLaws → s.category.PositiveGenerators s.simple → s.StackLaws b → C.CheckerReduction b →
    C.InductiveBound

variable {C bare}

theorem bound_all_pages (a : C.VacuumBound bare) (l : C.BaseBound bare) (c : C.InductiveBound) :
    C.UniformBound bare := by
  intro p n P
  suffices ∀ t i, C.num i = t → Morita.HasDeltaLowerBound
      (p (C.page i)) n from fun i => this _ i rfl
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro i ti
    by_cases zero : C.num i = 0
    · simpa using P.generatedAbove (a i zero)
    by_cases one : C.num i = 1
    · exact l _ _ P _ one
    have hDelta k x (hx : C.LowerComplexity i k x) : Morita.HasDeltaLowerBound (p x) (n+k) := by
      intro b hb
      obtain ⟨r, d, ⟨lt, pay⟩, m⟩ := P.toDegreeSupport.exists_generator hx hb
      have := ih (C.num r) (by omega) r rfl _ m
      rw [Morita.delta_sub] at this
      omega
    obtain ⟨j, go⟩ := c i (by omega)
    obtain ⟨h, roof⟩ := P.top (C.page j)
    intro b hb
    by_contra! lo
    obtain ⟨d, e, f, g⟩ := go (h+1-b.1)
    have :=
      jumped g P.toPhaseInvariantBound n (hDelta _) (fun x u => by simpa using hDelta _ x u) b lo hb
    have := roof _ this
    change b.1+d+e ≤ h at this
    omega

end PageBounds

end Western.Cap

end

end OAI.Geometry.ExoticSphere
