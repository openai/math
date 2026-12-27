module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Aft.Sounding
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Aft.Dock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Facet

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Aft

open _root_.CategoryTheory CategoryTheory Log

open Module

variable {C : Context} {I : Type} (V : Primary)

abbrev shortD (P : I → Pool C) :
    Tuned C V.tangent (waters P) (fun i => ((P i).J V).rational) where
  cols i := (P i).jetJ V
  over i := (P i).jetJ_over V

abbrev shortN (Q : I → Pool C) :
    Tuned C (Covecs V.tangent) (waters Q) (fun i => ((Q i).JN V).rational) where
  cols i := (Q i).jetJN V
  over i p := (Pool.shows_jetJN C V p).over (Q i)

lemma knotted (P Q : I → Pool C)
    (hd : ∀ i, Disjoint (P i).supp (Q i).supp) {d} (e : Aft.Basis V d) :
    Knotted e (.basic 0) (D V P) (N V Q) :=
  have d := fun i => (hd i).symm
  have h := towed_N V (Budget.light_basic 0) Q P d e
  ⟨h.1, Laced.symm h.2 d⟩

lemma see {X Y : Pool C → Raw C.R.A} {a : ∀ P, X P ⟶ Y P}
    (h : Pool.Shows C a) (P : I → Pool C) :
    Sight C (.basic 0) (waters P) (fun i => (a (P i)).rational) :=
  (h.reindex P).map C.R.W.aAQHom (fun _ _ => C.R.aAQ_mem_aqSupport.mpr)


abbrev tag (p : Nat.Primes) : Log.Shape :=
  .mk (Fin (finrank ℚ_[p] (V.tangent p)))

def tang (p : Nat.Primes) : Module.Basis (tag V p) ℚ_[p] (V.tangent p) :=
  have := Module.Finite.of_surjective (V.tan p) (V.tan_surjective p)
  Module.finBasis ℚ_[p] _

lemma short_knotted (P Q : I → Pool C)
    (hd : ∀ i, Disjoint (P i).supp (Q i).supp)
    {d : Nat.Primes → Log.Shape} (e : ∀ p, Module.Basis (d p) ℚ_[p] (V.tangent p)) :
    Knotted e (.basic 0) (shortD V P) (shortN V Q) := by
  refine descend _ _ (knotted V P Q hd (canon V)) hd V.tan
    (see (Pool.shows_projJ C V) P) (see (Pool.shows_incJN C V) Q)
    (see (Pool.shows_incJ C V) P) (see (Pool.shows_projJN C V) Q)
    (fun i => (P i).jetD_projJ V) (fun i => (Q i).jetJN_inc V) ?_
    (fun i => (Q i).incJN_projJN_finite V)
  intro i p
  let F := Pool.dip C p
  change F.map _ ≫ F.map _ = _
  rw [← F.map_comp,Pool.incJ_projJ,F.map_id]


lemma exists_pairing (P Q : Pool C) (hd : Disjoint P.supp Q.supp) :
    ∃ E : Matrix (P.J V).shape (Q.JN V).shape C.R.W.AQ,
      ∀ p l, E.map (C.R.af p) * ((Q.jetJN V p).col l).matrix =
        ((P.jetJ V p).row l).matrix.transpose := by
  let i (_ : Unit) := P
  let j (_ : Unit) := Q
  obtain ⟨E,_,_,e⟩ := capStone _ (short_knotted V i j (fun _ => hd) (tang V))
    (fun _ => hd) ((Pool.showsJ C V).fits.comp i) ((Pool.showsJN C V).fits.comp j)
  exact ⟨_, e ()⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Aft
