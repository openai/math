module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Writer
public import OAI.NumberTheory.Langlands.BlochKato.SR.Repertory

/-!
# Supply to book, keeping chamber witnesses
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

section
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {n m : ℕ} (B : Movie K n m) (S : Roll K)

/-- Supply where one may choose screens satisfying `On`. -/
def SupplyOn (On : Screen B S → Prop) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ζ : ℝ, 0 < ζ → ∀ l : ℕ, ∃ T : Screen B S,
    T.Rented ∧ T.price ≤ C ∧ T.ζ ≤ ζ ∧ l ≤ T.top ∧ On T

variable {B S}

/-- Game with staged chambers at one of the screens.

* Ports decks are literally rack stages (`Sky.Stage.present`,
  using `Colored.ports`). Thus their degree pairs are recovered from
  those of the given screen engines (in baseline renders),
  via `Thread.recover`.
* We retain also calibration conditions (Ride and Lit measurements).
* We do not try to record **all** choices that can enter the further
  proofs. E.g., this is not a provenance predicate on a spectral
  response or a pressure correction. It identifies the *decks*,
  whose surpluses are measured in the stability profile.
* No claim matching the k and δ of a campaign here. -/
def Mounted (On : Screen B S → Prop) (g : Game (Entries n)) : Prop :=
  ∃ (T : Screen B S) (Y : Sky T),
    On T ∧ T.Rented ∧ Y.Ready ∧ Y.Thread ∧
    ∃ (k δ : ℝ) (p q : Y.Ports) (v : p.Mirror q), g = ⟨_,p,q,v⟩ ∧
      Nonempty (Y.Ride p) ∧ Y.Colored false p k δ ∧ Y.Colored true q k δ

end

/-- For any distinguished class of screens supplying the pressure
premises, the book can use mounted chambers. -/
def Reprise : Prop :=
  ∀ {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {n m : ℕ} (B : Movie K n m) (S : Roll K) (c : Cast B) {b : ℝ}
    (On : Screen B S → Prop),
    B.SR S b → SupplyOn B S On →
      Repertory (R := c.music S) Device.Ripe ((m : ℝ)/n) (Mounted On)

theorem Reprise.writer (r : Reprise) : Writer := by
  intro K _ _ _ n m B S c b h supply
  refine (r B S c (fun _ => True) h ?_).book
  obtain ⟨C,hC,a⟩ := supply
  refine ⟨C,hC,fun ε e l => ?_⟩
  obtain ⟨T,x,y,z,w⟩ := a ε e l
  exact ⟨T,x,y,z,w,trivial⟩

end OAI.NumberTheory.Langlands.BlochKato.SR
