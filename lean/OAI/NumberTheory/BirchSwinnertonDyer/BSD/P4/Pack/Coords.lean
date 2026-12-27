module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Armed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack.Col
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.ShowsColumns

/-!
# Packing coordinates over pools
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack
open Log CategoryTheory

variable {C : Context}
variable {R K V : Type*} [Ring R] [Field K] [Algebra K R] [AddCommGroup V] [Module K V]
variable {L : Plot R} {M : Support ℝ R} {W : Pool C → Window R}
variable {x y : Pool C → ℕ → Raw R} {X Y : Pool C → Raw R}

abbrev TrialColumns (L : Plot R) (M : Support ℝ R)
    (c : ∀ P n, Columns K V (x P n) (y P n)) :=
  L.ShowsColumns (.basic 0) (fun j => M (j.1.trialSet j.2)) (fun j : Pool C × ℕ => c j.1 j.2)

structure Packed (L : Plot R) (M : Support ℝ R)
    (p : ∀ P, Patch (W P) (x P) (X P)) (q : ∀ P, Patch (W P) (y P) (Y P))
    (c : ∀ P n, Columns K V (x P n) (y P n))
    (d : ∀ P, Columns K V (X P) (Y P)) : Prop where
  has (P) : (p P).HasColumns (q P) (c P) (d P)
  shows : L.ShowsColumns (.basic 0) (fun P => M P.supp) d

variable {p : ∀ P, Patch (W P) (x P) (X P)} {q : ∀ P, Patch (W P) (y P) (Y P)}
    {c : ∀ P n, Columns K V (x P n) (y P n)}

theorem Armed.packed (h : Armed L M W) (hp : Aligned L M W x X p) (hq : Aligned L M W y Y q)
    (hc : TrialColumns L M c) :
    ∃ d, Packed L M p q c d :=
  ⟨_, h.readyAll.hasColumns (.basic _) hp hq _ hc.col hc.row,
    h.readyAll.shows_col (.basic _) hp hq _ hc.col hc.row,
    h.readyAll.shows_row (.basic _) hp hq _ hc.col hc.row⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack
