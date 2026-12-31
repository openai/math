module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Docks
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Raft.Retest

/-!
# Interleaving two slots

If slots interleave, with cost an active-pin twist, they use the
same meromorphic ambient. And if each satisfies port axioms, they
can use the same curve, changing only the filtration. Does not
require any movement laws of the interleaving beyond compatibility
of **down** in the twist.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {R : Type} [Ring R]

namespace Port
variable {F F' : Fabric R (Paint K)} {k k' : Set (Paint K)} {Z : DC R}
  {s : Finset ℕ} {i : ℕ}
  {u : Paint K}

abbrev Toll (F : Fabric R (Paint K)) (k : Set (Paint K)) (F' : Fabric R (Paint K))
    (k' : Set (Paint K)) (u : Paint K) :=
  ∀ d, F.slot k d ⟶d F'.slot k' (d+u)

lemma double (d : Paint K) (n : 0 ≤ u) : d ≤ d+u+u :=
  (le_add_of_nonneg_right n).trans (le_add_of_nonneg_right n)

/-- Hypothesis for refitting, with target slot F' regular. -/
structure Refit (s : Finset ℕ)
    (down : Toll F' k' F k u) (back : Toll F k F' k' u) : Prop where
  dry : Dry F' k' s
  fee : Pegs K s u
  nonneg : 0 ≤ u
  left d x : (back _).f ((down d).f x) = (F'.up k' (double d nonneg)).f x
  right d x : (down _).f ((back d).f x) = (F.up k (double d nonneg)).f x
  comm {d e} (h : d ≤ e) x :
    (down e).f ((F'.up k' h).f x) =
      (F.up k (add_le_add_left h u)).f ((down d).f x)

variable {down : Toll F' k' F k u} {back : Toll F k F' k' u}
variable (r : Port F k Z s i)

/-- Retain same ambient complex, change to new fabric and cuts. -/
def refit (g : Refit s down back) : Port F' k' Z s i where
  toFog := r.toFog.refit down
  here := r.here
  good := by
    refine r.good.refit down (fun _ p => Pegs.add p g.fee) ?_ (fun _ _ => g.comm) ?_
    · intro d p x y e
      apply g.dry.inj p ((Pegs.add p g.fee).add g.fee) (double d g.nonneg)
      rw [← g.left, ← g.left, e]
    · intro d p
      refine ⟨d+u, Pegs.add p g.fee, double d g.nonneg, ?_⟩
      rintro _ ⟨x,rfl⟩
      exact ⟨_,g.right d x⟩

variable (g : Refit s down back)

lemma refit_emb (d x) : ((r.refit g).emb d).f x = (r.emb (d+u)).f ((down d).f x) := rfl

lemma refit_fit_back {d} (p : Pegs K s d) :
    r.Fits (r.refit g) Z.id (back d) := by
  intro x; rw [refit_emb, g.right, r.up p ((p.add g.fee).add g.fee)]
  rfl

lemma refit_fare : (r.refit g).Fare r Z.id u where
  axes := by rfl
  fee := g.fee
  travels := by rintro d _ _ ⟨x,rfl⟩; exact ⟨_,(r.refit_emb g d x).symm⟩

lemma refit_fare_back : r.Fare (r.refit g) Z.id u where
  axes := by rfl
  fee := g.fee
  travels := by
    rintro d p _ ⟨x,rfl⟩
    exact ⟨_,(r.refit_fit_back g p x).symm⟩

lemma retest {C : Curve R} {f : C.Fil} {σ : C.A →ₗ[R] Z} (o : r.raft.On f σ)
    {r' : Port F' k' Z s i}
    (o' : r'.raft.OK) (j : r.Joined) (j' : r'.Joined) (h : r.Fare r' Z.id u)
    (h' : r'.Fare r Z.id u) :
    r'.raft.On (r'.raft.tuned f σ) σ ∧ Raft.Retest f (r'.raft.tuned f σ) σ :=
  o.tune o' (h.bound j' j') (h'.bound j j)

end Port

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
