module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.ArcCenter
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Seed

/-!
# The creator seed of the two lists as an explicitly bounded flag cycle

Provenance [C].
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Config

open LatticeModifications AG AG.Space
open _root_.CategoryTheory

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
    (g : Config F) (l : g.setup.Scope p)

variable [ChowBM l.ground.k] [Biv (Space l.ground.k)]
  [TileOrientation p.val l.ground.k g.n g.setup.Emb]

/-- Flag cycle in the radius-zero piece of the marked space. -/
abbrev seed := (g.sashMosaic l).seed p.val l.ground.k l.perm

variable [TileOrientationLaws p.val l.ground.k g.n g.setup.Emb]

theorem seed_degree : (g.seed l).HasDegree (-(↑(g.clock.totalDim / 2) : ℤ)) := by
  rw [g.sash_degree l _, Nat.mul_div_cancel_left _ (by decide)]
  exact (g.sashMosaic l).seed_degree ..

variable [ChainOrientation p.val l.ground.k g.n g.setup.Emb]
    [ChainOrientationLaws p.val l.ground.k g.n g.setup.Emb]
    [PairProper p.val l.ground.k g.n g.setup.Emb]
    [MarkActionLaws p.val l.ground.k g.n g.setup.Emb]
    [MarkProper p.val l.ground.k g.n g.setup.Emb]
    [ProperCancel (Space l.ground.k)]
    [Good (pt l.ground.k)] [HaveLocale]

theorem grant_seed (w : l.Weight) :
    g.grant l w = MarkCH.inject _ (g.seed l) (l.weightsUnit w) := by
  rw [g.grant_mosaic l (g.sashMosaic_eq l)]
  exact (g.sashMosaic l).act_seed ..

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Config

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists

variable {n : ℕ} {E : Type} (d : Lists n E)

/-- The sign in P5 cyc:flag over all low pairs is +1. -/
theorem even_low_sign [Finite E] (h : Even d.L) :
    Even ((n-1) * (d.outbounds.flatten.filter Letter.down).length) := by
  cases n
  · simp
  rename_i n
  classical
  let := Fintype.ofFinite E
  have sum (ls : List (Letter E)) :
      (ls.filter Letter.down).length = ∑ e, ls.count ⟨e,true⟩ := by
    induction ls with
    | nil => simp
    | cons a ls ih =>
      rcases a with ⟨e,_|_⟩ <;> simp [List.count_cons,ih,Finset.sum_add_distrib]
  rw [sum]
  simp only [d.count_out,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  obtain ⟨k,hk⟩ := h
  rw [hk,← two_mul,mul_left_comm (n+1) 2 _,Nat.mul_div_cancel_left _ (by decide)]
  rcases Nat.even_or_odd n with h|h
  · exact h.mul_right _
  · exact (((Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr h)).mul_right k).mul_left _).mul_left _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists
