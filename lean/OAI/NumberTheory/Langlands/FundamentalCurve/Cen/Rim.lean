module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Venue
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Eval

/-!
# Deploying, reorienting and querying a set of rim challenges
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cen

open ArithmeticIntersections Arith TimeGroup Filter Topology
open scoped Ac

variable {R : Arith} [Ambient R]
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {p : PrimePlaces R} {s : Sample p G}

open Ctx
variable {T U V : Room R}

def Trace.nil (T : Room R) : Trace T := ⟨⊥, T.space.rational_bot⟩

namespace Wing

/-- Single unmasked demand. -/
def demand (g : Guest s T) (P : LProfile G) : Wing s T :=
  let a : Emb one T := ⟨Empty.elim, fun i => Empty.elim i, fun i => Empty.elim i⟩
  single (.ask ⟨g,P,one,a,fun _ j => Empty.elim j,Trace.nil _⟩)

@[simp] lemma eval_demand (g : Guest s T) (P : LProfile G) (a : T.Emb U) (h : Guest s U) :
    (demand g P).eval a h = bond h (g.map a) P := by
  simp [demand, Atom.eval, Request.side, Trace.nil]

@[simp] lemma opp_demand (g : Guest s T) (P : LProfile G) (z : TimeGroup G) :
    (demand g P).opp z = cyl g.port (g.x.kernel (P.right z)) := by
  simp [demand, Atom.opp, Request.side, Trace.nil]

variable (a : T.Emb U) (g : Guest s U) (d : a.Disjoint g.port)
  (E : Finset (Pattern G T)) (P : LProfile G)

/-- Querying a full rim, from the first endpoint. -/
def rim : Wing s U :=
  (demand g P).merge <| all E fun q =>
    single (.ask ⟨g,P + q.Q,T,a,d.symm,q.mask⟩)

@[simp] lemma eval_rim (b : U.Emb V) (h : Guest s V) :
    (rim a g d E P).eval b h = rimCut (a.trans b) h (g.map b) E P := by
  simp [rim, rimCut, Atom.eval, Request.side, cyl_cyl]

lemma opp_rim (z : TimeGroup G) :
    (rim a g d E P).opp z =
      cyl g.port (g.x.kernel (P.right z)) ⊓ E.inf (fun q =>
        cyl g.port (g.x.kernel ((P + q.Q).right z)) ⊔ cyl a q.mask.val) := by
  simp [rim, Atom.opp, Request.side]

end Wing

namespace Rim

open Classical in
def map (a : T.Emb U) (E : Finset (Pattern G T)) : Finset (Pattern G U) :=
  E.image fun q => ⟨q.Q,q.mask.map a⟩

open Classical in
def flip (E : Finset (Pattern G T)) : Finset (Pattern G T) :=
  E.image fun q => ⟨q.Q.rev,q.mask⟩

variable (a : T.Emb U)

lemma cut_map (b : U.Emb V) (g h : Guest s V)
    (E : Finset (Pattern G T)) (P : LProfile G) :
    rimCut b g h (map a E) P = rimCut (a.trans b) g h E P := by
  simp [map, rimCut, Finset.inf_image, Function.comp_def, Trace.map, cyl_cyl]

variable (g h : Guest s U) (E : Finset (Pattern G T)) (P : LProfile G)

lemma cyl_cut (b : U.Emb V) :
    cyl b (rimCut a g h E P) = rimCut (a.trans b) (g.map b) (h.map b) E P := by
  simp [rimCut, cyl_bond, cyl_cyl]

@[simp] lemma cut_empty : rimCut a g h ∅ P = bond g h P := by simp [rimCut]

variable [T2Space G] [SecondCountableTopology G] [KernelAPI]

lemma rational : U.space.Rational (rimCut a g h E P) :=
  (bond_rational ..).inf (rational_inf fun q _ =>
    (bond_rational ..).sup (rational_cyl _ q.mask.rat))

lemma cut_flip :
    rimCut a g h (flip E) P.rev = rimCut a h g E P := by
  simp [flip, rimCut, Finset.inf_image, Function.comp_def, ← LProfile.rev_add, ← bond_rev h g]

end Rim

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen
