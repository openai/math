module

public import OAI.NumberTheory.Langlands.BZ.LowerAssociation
public import OAI.NumberTheory.Langlands.BZ.Occurs
public import OAI.NumberTheory.Langlands.BZ.LengthTheory
public import Mathlib.Data.Multiset.Bind

/-!
# Positive Grothendieck group operations

We use multisets of irreducible classes as the positive cone (graded
by rank), not an actual Grothendieck group; with product (induction)
and coproduct (all binary Jacquet modules).

Internal proof API. `PairTheory` = admissibility of irreducibles
for a pair of groups. `HopfTheory` combines this with LengthTheory, LowerAssociation,
commutativity (we prove by GK duality), duality, and compatibility
(we prove by the geometric lemma).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

/-- A two-part weak composition. -/
@[ext]
structure Split (n : ℕ) where
  a : ℕ
  b : ℕ
  eqn : a + b = n
  deriving DecidableEq

namespace Split

variable {n : ℕ}

lemma a_le (s : Split n) : s.a ≤ n := (Nat.le_add_right ..).trans_eq s.eqn
lemma b_le (s : Split n) : s.b ≤ n := (Nat.le_add_left ..).trans_eq s.eqn

lemma a_injective : Function.Injective (a (n := n)) := by
  intro s t h
  refine Split.ext h ?_
  have := s.eqn
  have := t.eqn
  omega

instance : Finite (Split n) :=
  Finite.of_injective (fun s => (⟨s.a, s.a_le⟩ : Set.Iic n))
    fun _ _ h => a_injective (congrArg Subtype.val h)

instance : Fintype (Split n) := Fintype.ofFinite _

def proper (s : Split n) : Prop := 0 < s.a ∧ 0 < s.b

def swap (s : Split n) : Split n := ⟨s.b, s.a, (add_comm ..).trans s.eqn⟩

def swapEquiv (n : ℕ) : Split n ≃ Split n where
  toFun := swap
  invFun := swap
  left_inv _ := rfl
  right_inv _ := rfl

end Split

/-- Internal API. -/
class PairTheory (K : Type) [NontriviallyNormedField K] : Prop where
  pair_admissible [LocalFld K] [IsUltrametricDist K] {a b : ℕ} {τ : SmRep (MGL a K × MGL b K)}
      (h : τ.Irred) : τ.Admissible

abbrev AllPairTheory : Prop := ∀ (K : Type) [NontriviallyNormedField K], PairTheory K

export PairTheory (
  pair_admissible)

section

variable {K : Type} [NontriviallyNormedField K] {n a b : ℕ}

open scoped Classical in
/-- The two factors of an irrep of the pair group. -/
def splitPair (τ : SmRep (MGL a K × MGL b K)) :
    SmRep.Irr (MGL a K) × SmRep.Irr (MGL b K) :=
  if h : ∃ p : SmRep.Irr (MGL a K) × SmRep.Irr (MGL b K),
      τ.IsIso (p.1.out.outer p.2.out) then h.choose
  else ((Irr.triv K a).val, (Irr.triv K b).val)

/-- As a pair of bundled classes. -/
def pairOf (τ : SmRep (MGL a K × MGL b K)) : Irr K × Irr K :=
  (⟨a, (splitPair τ).1⟩, ⟨b, (splitPair τ).2⟩)

/-- JH constituents for a pair (finite length). -/
def pairs (τ : SmRep (MGL a K × MGL b K)) : Multiset (Irr K × Irr K) :=
  τ.factors.map fun x => pairOf x.out

variable [LocalFld K] [IsUltrametricDist K]

/-- Induction product, irreducible inputs. -/
def Irr.cross (x y : Irr K) : Multiset (Irr K) := constituents (prod x.rep y.rep)

/-- Product, extended additively in both variables. -/
def fusion (m n : Multiset (Irr K)) : Multiset (Irr K) :=
  m.bind fun x => n.bind (x.cross)

/-- Componentwise product on pairs. -/
def box (m n : Multiset (Irr K × Irr K)) : Multiset (Irr K × Irr K) :=
  m.bind fun x => n.bind fun y => (x.1.cross y.1) ×ˢ (x.2.cross y.2)

/-- Iterated product. -/
def packet (l : List (Irr K)) : Multiset (Irr K) := constituents (induce l)

/-- Subrepresentation of an ordered product. -/
def Irr.Lies (x : Irr K) (l : List (Irr K)) : Prop := x.Embeds (induce l)

/-- Constituents of all binary Jacquet modules. -/
def cutsRep (π : SmRep (MGL n K)) : Multiset (Irr K × Irr K) :=
  ∑ s : Split n, pairs (jacquet s.a s.b s.eqn π)

/-- Coproduct on an irreducible input. -/
def Irr.cuts (x : Irr K) : Multiset (Irr K × Irr K) := cutsRep x.rep

/-- Coproduct. -/
def coprod (m : Multiset (Irr K)) : Multiset (Irr K × Irr K) := m.bind Irr.cuts

end

/-- Internal API. -/
class HopfTheory (K : Type) [NontriviallyNormedField K] : Prop
    extends LengthTheory K, PairTheory K, LowerAssociation K where
  cross_comm [LocalFld K] [IsUltrametricDist K] (x y : Irr K) : x.cross y = y.cross x
  cross_dual [LocalFld K] [IsUltrametricDist K]
      (x y : Irr K) : x.dual.cross y.dual = (x.cross y).map Irr.dual
  cuts_dual [LocalFld K] [IsUltrametricDist K] (x : Irr K) :
    x.dual.cuts = x.cuts.map fun p => (p.2.dual, p.1.dual)
  coprod_cross [LocalFld K] [IsUltrametricDist K]
      (x y : Irr K) : coprod (x.cross y) = box x.cuts y.cuts

abbrev AllHopfTheory : Prop := ∀ (K : Type) [NontriviallyNormedField K], HopfTheory K

namespace Irr

export HopfTheory (
  cross_comm
  cross_dual
  cuts_dual
  coprod_cross)

end Irr

end OAI.NumberTheory.Langlands.BZ
