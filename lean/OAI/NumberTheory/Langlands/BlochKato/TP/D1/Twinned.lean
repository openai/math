module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Day
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Leak
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Oars
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Badge

/-!
# Synchronized high-width section diagrams at regular cuts

Interface predicate `Twinned` and supporting structures, for the specialized
bootstrap in the TP strategy. Its claim, *if* established, is that for
any countable width family away from a catalyst axis, and all cutoffs outside
a countable set, on high widths at vertex or single-edge slots, the two
sites' (transferred, doubled) section spaces are isomorphic, compatibly with
width increases, cutoff increases, edge insertions and positive-tariff
movement. The countable set depends on the family but not on the edge.

This is intended first for first cohomology with a negative catalyst width;
then via the catalyst also for global sections at the baseline catalyst
width, as used for FIN.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Scale Studio

variable {K : Type} [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {E : Point}

namespace Duo

/-- Edge parameters used for movement. -/
structure Visa (S : Finset (Place ℚ)) (k : ℝ) (x : ℕ)
    (B : Seam K) (l h b c a : ℝ) (r : Paint K) : Prop where
  sash : B.Sash l h b
  thin : h - l ≤ Real.log 2 / 10
  positive : 0 < b
  small : b < c
  early : a < Real.exp l * c
  tariff : r = ENV.tariff K S k x b

def Thin : Boom K → Prop
  | .nil => True
  | .edge _ B _ _ =>
      ∃ l h b, B.Sash l h b ∧ h - l ≤ Real.log 2 / 10 ∧ 0 < b

variable (K) in
abbrev Screen :=
  Boom K → ℕ → ℝ → Set (Paint K) → Paint K → Prop

/-- An isomorphism of diagrams. May depend also on the allowance witnesses
within `Boom`: no uniqueness assumption across presentations needed. -/
structure Diagram (T : Zoom E) (D D' : Day K E) (S : Finset (Place ℚ))
    (k : ℝ) (Good : Screen K) (j : ℤ) where
  iso {b x c J d} (h : Good b x c J d) :
    D.room T x c J d j ≃ₗ[T.target.R] D'.room T x c J d j
  iso_grow {b x c J d e} (h : Good b x c J d) (h' : Good b x c J e)
      (le : d ≤ e) (v) :
    iso h' (grow T _ J le j v) = grow T _ J le j (iso h v)
  iso_raise {b x a c J d} (h : Good b x a J d) (h' : Good b x c J d)
      (le : a ≤ c) (v) :
    iso h' (D.raise T x a c J d j v) = D'.raise T x a c J d j (iso h v)
  iso_inlay {b x c J d} (h : Good .nil x c ∅ d) (h' : Good b x c J d) (v) :
    iso h' (inlay T _ (Set.empty_subset J) d j v) =
      inlay T _ (Set.empty_subset J) d j (iso h v)
  iso_move {x z} {B : Seam K} {s' t' s t a c J d e l u b r}
      (h : Good (.edge x B.flip s' t') z a J d)
      (h' : Good (.edge z B s t) x c J e)
      (visa : Visa S k x B l u b c a r)
      (sub : {seam x z B} ⊆ J) (pay : d + r ≤ e) (v) :
    iso h' (D.move T x z B c a r sub pay j v) =
      D'.move T x z B c a r sub pay j (iso h v)

variable (q : Floor K) (y : ℕ) (bad : Set ℝ) (W : Set (Paint K))

/-- Node eligibility, width to be supplied. -/
structure Port (b : Boom K) (x : ℕ) (c : ℝ) (J : Set (Paint K)) : Prop where
  legal : b.Legal q x
  out : y ∉ b.axes x
  thin : Thin b
  pos : 0 < c
  reg : c ∉ bad
  cuts : J = b.cuts x

structure Base (b : Boom K) (x : ℕ) (c : ℝ) (J : Set (Paint K)) (d : Paint K)
    : Prop extends Port q y bad b x c J where
  mem : d ∈ W

structure High (C : ℝ) (b : Boom K) (x : ℕ) (c : ℝ) (J : Set (Paint K)) (d : Paint K)
    : Prop extends Base q y bad W b x c J d where
  space : Space b q x y (hem x (C * c)) d

end Duo

open Duo Filter

/-- High-width synchronization in degree zero. -/
def Twinned (T : Zoom E) (q : Floor K) (D D' : Day K E)
    (S : Finset (Place ℚ)) (y : ℕ) : Prop :=
  ∀ᶠ k : ℝ in atTop, ∃ C ≥ (0 : ℝ), ∀ W : Set (Paint K), W.Countable →
    (∀ d ∈ W, d.2 = 0) → (∀ d ∈ W, d.1 y = 0) →
    ∃ bad : Set ℝ, bad.Countable ∧
      Nonempty (Diagram T D D' S k (High q y bad W C) 0)

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
