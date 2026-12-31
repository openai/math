module

public import OAI.NumberTheory.Langlands.SmRep.Irred
public import OAI.NumberTheory.Langlands.MGL.MatrixGroupDefs
public import Mathlib.Topology.Instances.Matrix

/-!
# Smooth irreducibles of GL in all ranks

Here and throughout BZ, rank zero is allowed.

`Irr K` bundles a rank and an irreducible isomorphism class. Access the
representative with `x.rep`; given also `h : x.rank = n`, with `x.repAt h`.
To pass from a representation to its class use `Irr.ofRep π` (with fallback
for non-irreducible input).

To say that `π` is in class `x`, one can write:
* `π.Irred ∧ Irr.ofRep π = x` (no rank equality needed);
* `(x.repAt h).IsIso π` or `π.IsIso (x.repAt h)` if h given;
* `x.rep.IsIso π` when definitionally at the right rank.
Prefer the first for rewriting in `x`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

variable {K : Type} [NontriviallyNormedField K] {n m : ℕ}

/-- Irreducible isomorphism class with rank. -/
structure Irr (K : Type) [NontriviallyNormedField K] where
  rank : ℕ
  val : SmRep.Irr (MGL rank K)

namespace Irr

/-- Representative. -/
def rep (x : Irr K) : SmRep (MGL x.rank K) := x.val.out

lemma irred (x : Irr K) : x.rep.Irred := x.val.irred

instance (x : Irr K) : Nontrivial x.rep := x.irred.nontrivial

/-- Representative at a specified rank. -/
@[instance_reducible]
def repAt (x : Irr K) (h : x.rank = n) : SmRep (MGL n K) := h ▸ x.rep

lemma irred_repAt (x : Irr K) (h : x.rank = n) : (x.repAt h).Irred := by
  subst n; exact x.irred

@[simp] lemma repAt_rfl (x : Irr K) : x.repAt rfl = x.rep := rfl

lemma repAt_congr {x y : Irr K} (he : x = y) (hx : x.rank = n) (hy : y.rank = n) :
    x.repAt hx = y.repAt hy := by cases he; rfl

lemma mk_injective : Function.Injective (mk (K := K) n) := by
  intro x y h; injection h

lemma rep_mk (x : SmRep.Irr (MGL n K)) : (mk n x).rep = x.out := rfl

/-- Class of a representation (if irreducible; fallback: trivial). -/
@[instance_reducible]
def ofRep (π : SmRep (MGL n K)) : Irr K := ⟨n, .ofRep π⟩

@[simp] lemma rank_ofRep (π : SmRep (MGL n K)) : (ofRep π).rank = n := rfl

@[simp] lemma ofRep_rep (x : Irr K) : ofRep x.rep = x := by
  rcases x with ⟨n, x⟩
  rw [rep_mk, ofRep, SmRep.Irr.ofRep_eq_irr _ x.irred, SmRep.Irr.irr_out]

@[simp] lemma ofRep_repAt (x : Irr K) (h : x.rank = n) : ofRep (x.repAt h) = x := by
  subst n; exact ofRep_rep x

variable {π σ : SmRep (MGL n K)}

lemma ofRep_eq_ofRep_iff (hπ : π.Irred) (hσ : σ.Irred) :
    ofRep π = ofRep σ ↔ π.IsIso σ := by
  rw [ofRep, ofRep, mk_injective.eq_iff, SmRep.Irr.ofRep_eq_irr π hπ,
    SmRep.Irr.ofRep_eq_irr σ hσ, SmRep.irr_eq_irr]

lemma ofRep_congr (h : π.IsIso σ) : ofRep π = ofRep σ := by
  by_cases hπ : π.Irred
  · exact (ofRep_eq_ofRep_iff hπ (h.irred_iff.mp hπ)).mpr h
  · have hσ : ¬ σ.Irred := h.irred_iff.not.mp hπ
    rw [ofRep, ofRep, SmRep.Irr.ofRep, dite_eq_right hπ, SmRep.Irr.ofRep, dite_eq_right hσ]

lemma isIso_ofRep (hπ : π.Irred) : (ofRep π).rep.IsIso π :=
  (ofRep_eq_ofRep_iff (ofRep π).irred hπ).mp (ofRep_rep _)

lemma ofRep_eq_iff (hπ : π.Irred) {x : Irr K} (hx : x.rank = n) :
    ofRep π = x ↔ π.IsIso (x.repAt hx) := by
  rw [← ofRep_eq_ofRep_iff hπ (x.irred_repAt hx), ofRep_repAt]

@[simp] lemma repAt_isIso_repAt_iff {x y : Irr K} (hx : x.rank = n) (hy : y.rank = n) :
    (x.repAt hx).IsIso (y.repAt hy) ↔ x = y := by
  rw [← ofRep_eq_iff (x.irred_repAt hx) hy, ofRep_repAt]

lemma ext {x y : Irr K} (hr : x.rank = y.rank) (h : (x.repAt hr).IsIso y.rep) :
    x = y :=
  (repAt_isIso_repAt_iff hr rfl).mp h

variable (K) in
/-- Trivial representation class. -/
@[instance_reducible]
def triv (n : ℕ) : Irr K := ofRep (.trivial _ ℂ : SmRep (MGL n K))

@[simp] lemma rank_triv (n : ℕ) : (triv K n).rank = n := rfl

lemma rep_triv (n : ℕ) : (triv K n).rep.IsIso (.trivial _ ℂ) :=
  isIso_ofRep (SmRep.irred_trivial _)

/-- Rank-zero class. -/
instance : One (Irr K) := ⟨triv K 0⟩

@[simp] lemma rank_one : (1 : Irr K).rank = 0 := rfl

lemma rep_one : (1 : Irr K).rep.IsIso (.trivial _ ℂ) := rep_triv 0

instance : Inhabited (Irr K) := ⟨1⟩

end Irr

end OAI.NumberTheory.Langlands.BZ
