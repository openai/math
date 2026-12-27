module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Portal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Local.Slot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Map
public import OAI.NumberTheory.BirchSwinnertonDyer.Iter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Covers.Backstep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Dissolve
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Telescope
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess

/-!
# The local shift and one-layer descent

At finite precision. Physical cutoff in log coordinates.
All comparisons for one turn fixed in a single cabin.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Opposite
namespace BSD.P3.Raw
open P4 Local Wide

variable {C : Context}

namespace Sheet

/-- The primary band at the coefficient prime. -/
abbrev hull (D : Sheet C) (a : Spokes) (A : Primary) (c : ℝ) (p : Nat.Primes) (n : ℕ) :=
  (D.deck a A c p n).band (.finite p)

end Sheet

namespace Cabin.Covers

variable {D E : Sheet C} {a b : Spokes} {r : Cabin C}
variable (ha : r.Covers D a)
variable (A : Primary) (c : ℝ) (p : Nat.Primes) (n : ℕ)

/-- Multiplication by the k-th power of `[p♭]`. -/
noncomputable def turn (ha : r.Covers D a) (A : Primary) (c : ℝ) (p : Nat.Primes) (n k : ℕ) :
    D.hull a A c p n ⟶ D.hull a A c p n := by
  exact (ha.capstan p n (A.pitch c) k).hom

lemma turn_zero :
    ha.turn A c p n 0 = 𝟙 _ := by
  exact ha.capstan_zero p n (A.pitch c)

lemma turn_add (k l : ℕ) :
    ha.turn A c p n (k+l) = ha.turn A c p n k ≫ ha.turn A c p n l := by
  exact ha.capstan_add p n (A.pitch c) k l

lemma turn_isIso (k : ℕ) : IsIso (ha.turn A c p n k) := by
  exact inferInstanceAs (IsIso (ha.capstan p n (A.pitch c) k).hom)

instance turn_iso (k : ℕ) : IsIso (ha.turn A c p n k) :=
  ha.turn_isIso A c p n k

lemma turn_gain (k : ℕ) (t : ℝ) :
    (ha.turn A c p n k).Allows t (t + (k : ℝ) / (p : ℕ) * Real.log (p : ℕ)) := by
  exact ha.capstan_gain p n (A.pitch c) k t

lemma turn_allows (k : ℕ) (t : ℝ) :
    (ha.turn A c p n k).Allows t t :=
  (ha.turn_gain A c p n k t).mono le_rfl
    (le_add_of_nonneg_right (mul_nonneg (by positivity) (log_pos p).le))

lemma turn_loss (k : ℕ) (t : ℝ) :
    (inv (ha.turn A c p n k)).Allows (t + k * Real.log (p : ℕ)) t := by
  unfold turn; erw [IsIso.Iso.inv_hom]; exact ha.capstan_loss p n (A.pitch c) k t

@[reassoc] lemma turn_res (hb : r.Covers E b) (k) (i : D ≤ E) (j : a ≤ b)
    (h : a.root = b.root) {d : ℝ} (w : c ≤ d) :
    ha.turn A c p n k ≫ (D.deckRes E a b A c d p n).localMap (.finite p) =
      (D.deckRes E a b A c d p n).localMap (.finite p) ≫ hb.turn A d p n k := by
  exact ha.capstan_patch A p n hb i j h k w

variable {n} in
@[reassoc] lemma turn_melt (k) {m : ℕ} (u : op n ⟶ op m) :
    ha.turn A c p n k ≫ (D.deckMelt a A c p u).localMap (.finite p) =
      (D.deckMelt a A c p u).localMap (.finite p) ≫ ha.turn A c p m k := by
  exact ha.capstan_drip (A.pitch c) p u k

lemma turn_step (q : ℕ) :
    ∃ f : D.hull a A (grid p (q+1)) p n ⟶ D.hull a A (grid p q) p n,
      (∀ t, f.Allows t t) ∧
      f ≫ (D.deckRes D a a A (grid p q) (grid p (q+1)) p n).localMap (.finite p) =
        SharedCat.Adic.iter
          (ha.turn A (grid p (q+1)) p n ((p : ℕ)^(q+1)) - (p : ℕ) • 𝟙 _) A.height := by
  exact ha.capstan_down A p q A.height n _
      ((A.height_spec.localRep p).tau_mul_tauBack (by unfold P4.Pin.rindex; omega))

abbrev turnJ (k : ℕ) (t : ℝ) :=
  (ha.turn A c p n k).mapJ (ha.turn_allows A c p n k t)

end Cabin.Covers
end BSD.P3.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
