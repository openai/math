module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Wing
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Bond

/-!
# Wing operations

Deployment is functorial. Wing and atom evaluations are rational, unlike
opposite cuts in general.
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

omit [Ambient R] in
lemma rational_inf {A : R.Bundle} {ι : Type*} {s : Finset ι} {f : ι → A.Cut}
    (h : ∀ i ∈ s, A.Rational (f i)) : A.Rational (s.inf f) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s _ ih =>
    rw [Finset.inf_insert]
    exact (h i (by simp)).inf (ih fun i hi => h i (by simp [hi]))

omit [Ambient R] in
def Trace.map (L : Trace T) (a : T.Emb U) : Trace U :=
  ⟨cyl a L.val, rational_cyl a L.rat⟩

omit [Ambient R] in
def Request.map (r : Request s T) (b : T.Emb U) : Request s U :=
  ⟨r.tip.map b, r.P, r.V, r.a.trans b, r.sep.trans b, r.mask⟩

omit [Ambient R] in
lemma Request.side_map (r : Request s T) (b : T.Emb U) :
    (r.map b).side = cyl b r.side := (cyl_cyl ..).symm

namespace Atom

variable (r : Atom s T)

def map (b : T.Emb U) : Atom s U :=
  match r with
  | .off L => .off (L.map b)
  | .ask e => .ask (e.map b)

lemma eval_map (a : T.Emb U) (b : U.Emb V) (g : Guest s V) :
    (r.map a).eval b g = r.eval (a.trans b) g := by
  cases r with
  | off => exact cyl_cyl ..
  | ask =>
    simp only [map, eval, Request.side_map, cyl_cyl]
    rfl

lemma opp_map (a : T.Emb U) (z : TimeGroup G) :
    (r.map a).opp z = cyl a (r.opp z) := by
  cases r with
  | off => rfl
  | ask =>
    simp only [map, opp, Request.side_map, cyl_sup, cyl_cyl]
    rfl

lemma cyl_eval (a : T.Emb U) (g : Guest s U) (b : U.Emb V) :
    cyl b (r.eval a g) = r.eval (a.trans b) (g.map b) := by
  cases r <;> simp only [eval, cyl_sup, cyl_bond, cyl_cyl]
  rfl

variable [T2Space G] [SecondCountableTopology G] [KernelAPI]

lemma eval_rat (a : T.Emb U) (g : Guest s U) :
    U.space.Rational (r.eval a g) := by
  cases r with
  | off L => exact rational_cyl a L.rat
  | ask e =>
    exact (bond_rational ..).sup (rational_cyl a (rational_cyl e.a e.mask.rat))

lemma cut_rat (x : Slot s) : (T.pair x.room).space.Rational (r.cut x) :=
  r.eval_rat _ _

end Atom

namespace Wing

variable (W : Wing s T)

open Classical in
def map (a : T.Emb U) : Wing s U :=
  ⟨W.atoms.image (fun r => r.map a)⟩

@[simp] lemma eval_map (a : T.Emb U) (b : U.Emb V) (g : Guest s V) :
    (W.map a).eval b g = W.eval (a.trans b) g := by
  simp [map, eval, Finset.inf_image, Function.comp_def, Atom.eval_map]

@[simp] lemma opp_map (a : T.Emb U) (z : TimeGroup G) :
    (W.map a).opp z = cyl a (W.opp z) := by
  simp [map, opp, Finset.inf_image, Function.comp_def, Atom.opp_map]

lemma cyl_eval (a : T.Emb U) (g : Guest s U) (b : U.Emb V) :
    cyl b (W.eval a g) = W.eval (a.trans b) (g.map b) := by
  simp [eval, Atom.cyl_eval]

lemma cyl_cut (a : T.Emb U) (x : Slot s) (b : x.room.Emb U) (d : a.Disjoint b) :
    cyl (a.join b d) (W.cut x) = W.eval a ⟨x,b⟩ :=
  W.cyl_eval _ _ _

lemma cut_eq (x : Slot s) : W.cut x = W.atoms.inf (fun r => r.cut x) := rfl

def single (r : Atom s T) : Wing s T := ⟨{r}⟩

@[simp] lemma eval_single (r : Atom s T) (a : T.Emb U) (g : Guest s U) :
    (single r).eval a g = r.eval a g := by simp [single, eval]

@[simp] lemma opp_single (r : Atom s T) (z : TimeGroup G) :
    (single r).opp z = r.opp z := by simp [single, opp]

def empty : Wing s T := ⟨∅⟩

@[simp] lemma eval_empty (a : T.Emb U) (g : Guest s U) :
    empty.eval a g = ⊤ := by simp [empty, eval]

@[simp] lemma opp_empty (z : TimeGroup G) :
    (empty : Wing s T).opp z = ⊤ := by simp [empty, opp]

open Classical in
def merge (W' : Wing s T) : Wing s T := ⟨W.atoms ∪ W'.atoms⟩

@[simp] lemma eval_merge (W' : Wing s T) (a : T.Emb U) (g : Guest s U) :
    (W.merge W').eval a g = W.eval a g ⊓ W'.eval a g := by
  simp [merge, eval, Finset.inf_union]

@[simp] lemma opp_merge (W' : Wing s T) (z : TimeGroup G) :
    (W.merge W').opp z = W.opp z ⊓ W'.opp z := by
  simp [merge, opp, Finset.inf_union]

section
variable {ι : Type*} (S : Finset ι) (f : ι → Wing s T)

open Classical in
def all : Wing s T := ⟨S.biUnion (fun i => (f i).atoms)⟩

@[simp] lemma eval_all (a : T.Emb U) (g : Guest s U) :
    (all S f).eval a g = S.inf (fun i => (f i).eval a g) := by
  simp [all, eval, Finset.inf_biUnion]

@[simp] lemma opp_all (z : TimeGroup G) :
    (all S f).opp z = S.inf (fun i => (f i).opp z) := by
  simp [all, opp, Finset.inf_biUnion]
end

variable [T2Space G] [SecondCountableTopology G] [KernelAPI]

lemma eval_rat (a : T.Emb U) (g : Guest s U) :
    U.space.Rational (W.eval a g) :=
  rational_inf fun r _ => r.eval_rat _ _

lemma cut_rat (x : Slot s) : (T.pair x.room).space.Rational (W.cut x) :=
  W.eval_rat _ _

end Wing

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen
