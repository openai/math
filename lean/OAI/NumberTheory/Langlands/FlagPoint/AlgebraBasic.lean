module

public import OAI.NumberTheory.Langlands.FlagShape.Shape
public import OAI.NumberTheory.Langlands.QuotientPoint

/-!
# Flag variety points

See also `AG.FlagB`. Flags are descending, exhaustive and separated.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

/-- A descending filtration with given graded ranks. -/
@[ext]
structure FlagPoint (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
    {m : ℕ} (w : Fin m → ℕ) where
  F : Fin (m+1) → Submodule R M
  anti : Antitone F
  zero : F 0 = ⊤
  last : F (Fin.last m) = ⊥
  hasRank : ∀ i, HasRank R (M ⧸ F i) (Fin.partialSum w i)

namespace FlagPoint

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {M N P : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
  [AddCommGroup P] [Module T P]
variable {m : ℕ} {w : Fin m → ℕ}

lemma step (x : FlagPoint R M w) (i : Fin m) : x.F i.succ ≤ x.F i.castSucc :=
  x.anti Fin.castSucc_lt_succ.le

/-- Projecting to a Grassmannian. -/
def project (x : FlagPoint R M w) (i : Fin (m+1)) :
    QuotientPoint R M (Fin.partialSum w i) := ⟨_, x.hasRank i⟩

lemma ambient (x : FlagPoint R M w) : HasRank R M (∑ i, w i) := by
  have h := x.hasRank (Fin.last m)
  rw [x.last, FlagShape.sum_last] at h
  exact h.equiv (Submodule.quotEquivOfEqBot _ rfl)

variable {σ : R →+* S} {f : M →ₛₗ[σ] N}

/-- Base change of a flag. -/
def map (hf : IsBC f) (x : FlagPoint R M w) : FlagPoint S N w where
  F i := spanMap f (x.F i)
  anti := fun _ _ h => spanMap_mono (x.anti h)
  zero := by rw [x.zero, hf.spanMap_top]
  last := by rw [x.last]; exact bot_unique (spanMap_le.mpr bot_le)
  hasRank i := (x.hasRank i).baseChange (hf.mapQ _)

lemma map_F (hf : IsBC f) (x : FlagPoint R M w) (i) :
    (map hf x).F i = spanMap f (x.F i) := rfl

@[simp]
lemma map_id (x : FlagPoint R M w) : map IsBC.id x = x :=
  FlagPoint.ext (funext fun _ => spanMap_id)

variable {τ : S →+* T} {ρ : R →+* T} [RingHomCompTriple σ τ ρ]

lemma map_comp {g : N →ₛₗ[τ] P} (hg : IsBC g) (hf : IsBC f) (x : FlagPoint R M w) :
    map (hg.comp hf) x = map hg (map hf x) :=
  FlagPoint.ext (funext fun _ => spanMap_comp ..)

end FlagPoint
end OAI.NumberTheory.Langlands
