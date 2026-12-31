module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Twos
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.FilmAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Upper
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Venue.Count

/-!
# Assembling compact comparison

Here the two elementary arithmetic inputs are assumed explicitly:
existence of sign data, and any given finite Galois level being
unramified outside a finite set. Closure is to supply both.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open GroupTheory.Langlands

noncomputable section
open DC Function Finset

open Album Album.Library
open scoped ENNReal Classical

open Filter

variable [SysAPI] [JoinAPI] [Cello.CellAPI]

namespace Venue

variable {E : Point} {W : Nominal E.R} {B : Album W} (V : Venue B)
variable (stock : Stock V.b) (arcs : B.RecoversArcs)
variable {p : ℕ} (hp : p.Prime)
variable (cell : V.lib.CellReady V.b p)
include stock arcs hp cell

private theorem high (D : Signs) :
    ∃ H : ℝ, ∀ {S : Finset VPlace}, D.place ∈ S → ∀ {h}, H ≤ h →
      ∀ (c : Scene S h), p = 2 ∨ B.Boot p S →
      ∀ (A : Coat S), A.dye.Tate p 1 → ∀ (q : ↥S), V.Run A q →
        ENNReal.ofReal (Real.log p) ≤ E.length ((V.geo c A).H 3) := by
  obtain ⟨H,est⟩ := Cello.CellAPI.estimate
  refine ⟨max H (Real.log 3), fun there _ le c boot A t q run => ?_⟩
  have lower : Real.log p ≤ delta12 (V.geo c A) := by
    rcases boot with eq|boot
    · subst p
      rw [Nat.cast_ofNat]
      exact V.dyadic_lower c A t D there arcs ((le_max_right ..).trans le)
    · exact V.boot_lower c hp.pos boot A t
  obtain ⟨s,b⟩ := cell c A.good t
  have many : Set.Infinite {i | V.b i = 1} := by simpa using stock 1 zero_lt_one le_rfl
  let l (i) := E.length ((V.geo c A).H i)
  have zero (i : ℤ) (hi : 3 < i) : l i = 0 := by
    rw [← Int.toNat_of_nonneg (by omega : 0 ≤ i)]
    exact V.van_length c A q run stock i.toNat (by omega)
  have sum : l 2 = l 1 + l 3 :=
    (est ((le_max_left ..).trans le) many (V.palm c A) s b zero).2
  have n : l 1 ≠ ⊤ := V.finite c A 1
  have m : l 3 ≠ ⊤ := V.finite c A 3
  change _ ≤ (l 2).toReal - (l 1).toReal at lower
  rw [sum, ENNReal.toReal_add n m, add_sub_cancel_left] at lower
  exact (ENNReal.ofReal_le_ofReal lower).trans (ENNReal.ofReal_toReal m).le

private theorem projects (D : Signs)
    (levels : ∀ N : Level, ∀ᶠ S in atTop, ∀ g, GS.pi S g = 1 → g ∈ N)
    (punct : V.lib.Punctual p) :
    B.Projects p := by
  intro N
  obtain ⟨r,pos,recov⟩ := arcs.any N
  obtain ⟨H,high⟩ := V.high stock arcs hp cell D
  obtain ⟨T,q,m,punct⟩ := punct
  filter_upwards [scenes (h := max r H) (lt_max_of_lt_left pos),
    eventually_ge_atTop (insert D.place T), levels N] with S c big large boot
  refine ⟨V.reel c, ?_⟩
  constructor
  · intro e A v T l hl k J
    exact V.count c A v l hl J
  · intro A triv
    exact V.recover c A pos (le_max_left ..) recov triv large
  · intro A t U inc
    obtain ⟨there,sub⟩ := insert_subset_iff.mp big
    let v : ↥S := ⟨q,sub m⟩
    have run : V.Run A v := fun _ le _ c' g => punct _ (sub.trans le) c' g t
    exact (high there (le_max_right ..) c boot A t v run).trans
      (V.shoot_full c A v run stock U inc)

end Venue

theorem film_given [GCXAPI] (signs : Nonempty Signs)
    (levels : ∀ N : Level, ∀ᶠ S in atTop, ∀ g, GS.pi S g = 1 → g ∈ N) :
    FilmAPI where
  checked B L b scale sky pos book cubes :=
    Venue.checked (B := B) ⟨b,pos,scale,sky,L,book,cubes⟩
  benchmark B L b p scale sky pos book cubes stock arcs hp punct cell :=
    let V : Venue B := ⟨b,pos,scale,sky,L,book,cubes⟩
    GCXAPI.benchmark B p hp V.exact scale
      (V.projects stock arcs hp cell signs.some levels punct)

end
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
