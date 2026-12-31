module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset.Frame
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset.Square
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset.Koszul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import OAI.NumberTheory.Langlands.AFExact

/-!
# Constructing a good frame from data at large offsets
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset

open scoped Ac
open Arith

variable {R : Arith}

open Filter

theorem exists_frame
    {U : ℝ → R.Bundle} {s : Bool → (a b : ℝ) → Mor (U b).obj (U a).obj}
    {v : Bool → R.Place}
    (cp : (v false).Coprime (v true))
    (cp' : (v true).Coprime (v false))
    (tr : ∀ᶠ a in atTop, ∀ b c, a ≤ b → b ≤ c → ∀ i,
      s i b c ≫ₐ s i a b = s i a c)
    (sq : ∀ᶠ a in atTop, ∀ b b' c, a ≤ b → a ≤ b' → b - a = c - b' → ∀ i j,
      s j b c ≫ₐ s i a b = s i b' c ≫ₐ s j a b')
    (hs : ∀ᶠ a in atTop, ∀ b, a ≤ b → ∀ i, (v i).Sharp (s i a b))
    {d slope : ℝ} (hd : ∀ᶠ a in atTop, R.deg (U a).obj = d - slope * a) :
    ∃ (V : R.Bundle) (f : Bool → (a : ℝ) → Mor (U a).obj V.obj),
      (Frame.mk U s V f).Good v ∧ R.deg V.obj = d := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 0).and (tr.and (sq.and (hs.and hd))))
  obtain ⟨h0, htr, hsq, hsh, hdeg⟩ := ha a le_rfl
  have haa : a ≤ a+a := le_add_of_nonneg_right h0
  obtain ⟨V, t, r, hV, hVd, eq, it, ir, -⟩ :=
    koszul cp (hsh _ haa false) (hsh _ haa true)
  rw [hdeg, (ha _ haa).2.2.2.2] at hVd
  have deg : R.deg V = d := by rw [hVd]; ring
  let k (i : Bool) := if i then t else r
  let f i b := s i a b ≫ₐ k i
  have fi {b} (hb : a ≤ b) (i) : (R.η.map (f i b)).IsIso := by
    unfold f
    rw [AF.map_seq]
    exact (hsh b hb i).generic.seq (by cases i <;> assumption)
  have swap {b} (hb : a ≤ b) :
      s false b (b+b) ≫ₐ f true b = s true b (b+b) ≫ₐ f false b := by
    have hb' : b ≤ a+b := by linarith only [h0]
    have hb'' : a+b ≤ b+b := add_le_add_left hb _
    have hab : a+a ≤ a+b := add_le_add_right hb _
    have e i j : s i b (b+b) ≫ₐ f j b =
        (s i (a+b) (b+b) ≫ₐ s j (a+a) (a+b)) ≫ₐ s i a (a+a) ≫ₐ k j := by
      unfold f
      rw [← (ha b hb).2.1 _ _ hb' hb'', Mor.seq_assoc, ← Mor.seq_assoc _ _ (k j),
        hsq _ _ _ hb haa (by ring), Mor.seq_assoc, Mor.seq_assoc]
    have e' : s false a (a+a) ≫ₐ k true = s true a (a+a) ≫ₐ k false := eq
    rw [e, e, e', (ha _ haa).2.2.1 _ _ _ hab hab (by ring)]
  refine ⟨Bundle.of V, f, ?_, deg⟩
  refine {
    same := (eventually_ge_atTop a).mono fun b hb c hc i => ?_
    swap := (eventually_ge_atTop a).mono fun b hb => swap hb
    cp := cp
    step := (eventually_ge_atTop a).mono fun b hb =>
      (ha b hb).2.2.2.1 _ (le_add_of_nonneg_right (h0.trans hb))
    leg := (eventually_ge_atTop a).mono fun b hb i => ?_
  }
  · change s i b c ≫ₐ s i a b ≫ₐ _ = s i a c ≫ₐ _
    rw [← Mor.seq_assoc, htr _ _ hb hc]
  · have hbb := le_add_of_nonneg_right (a := b) (h0.trans hb)
    have hs' := (ha b hb).2.2.2.1 _ hbb
    have ee : R.deg (U b).obj - R.deg (U (b+b)).obj = R.deg V - R.deg (U b).obj := by
      rw [(ha b hb).2.2.2.2, (ha _ (hb.trans hbb)).2.2.2.2, deg]
      ring
    cases i
    · exact sharp_square cp' (hs' _) (hs' _) (fi hb _) (swap hb) ee
    · exact sharp_square cp (hs' _) (hs' _) (fi hb _) (swap hb).symm ee

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset
