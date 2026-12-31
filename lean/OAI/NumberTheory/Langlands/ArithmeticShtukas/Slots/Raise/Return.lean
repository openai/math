module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Label
import Mathlib.Tactic.Linarith

/-!
# Return circuit: a two-shift diagram through a fixed width

The local algebra for getting cokernel witnesses in the slots. Uses
two exact shifts intertwined by a morphism of circuits
(the slot action).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise

open scoped Ac
variable {C : Ac} [Abel C] [Measured C]
local notation "L" => (len C)
local notation "ℓ" => Length.sb (len C)

variable {A B R S : C}

omit [Measured C] in
/-- Pulling a shift along an epi. -/
lemma through_epi {e : Mor A B} (he : e.Epic)
    {p : Mor B S} {u : Mor A A} {v : Mor B B}
    (hu : u.range = (e ≫ₐ p).ker) (comm : e ≫ₐ v = u ≫ₐ e) :
    v.range = p.ker := by
  rw [← he.range_seq v, comm, Mor.range_seq, hu, Mor.ker_seq, he.push_pull]

/--
Big slots A, B; origin slot R; short slot S.

 * V : A ↪ B with quotient S;
 * u : A → A with quotient R, via q;
 * U : B → B with quotient R, via e.
 * V intertwines u and U;
 * B → S factors e then p.
-/
structure Return (V : Mor A B) (q : Mor A R) (e : Mor B R) (p : Mor R S)
    (u : Mor A A) (U : Mor B B) : Prop where
  V_mono : V.Monic
  q_epi : q.Epic
  e_epi : e.Epic
  p_epi : p.Epic
  rangeV : V.range = (e ≫ₐ p).ker
  range_u : u.range = q.ker
  range_U : U.range = e.ker
  radix : V ≫ₐ U = u ≫ₐ V

variable {V : Mor A B} {q : Mor A R} {e : Mor B R} {p : Mor R S}
  {u : Mor A A} {U : Mor B B}

omit [Measured C] in
/-- Descend a quotient shift and divide the other shift through V.
Produces the small exact circuit `S -(w)→ R -(v)→ R -(p)→ S`. -/
lemma Return.shifts (h : Return V q e p u U) :
    ∃ (v : Mor R R) (z : Mor B A) (w : Mor S R),
      q ≫ₐ v = V ≫ₐ e ∧ v.range = p.ker ∧ z ≫ₐ V = U ∧
      (e ≫ₐ p) ≫ₐ w = z ≫ₐ q ∧ w.range = v.ker := by
  obtain ⟨v, hv⟩ := h.q_epi.exists_desc (V ≫ₐ e) (by
    rw [← h.range_u, Mor.range_le_ker_iff, ← Mor.seq_assoc, ← h.radix, Mor.seq_assoc,
      Mor.range_le_ker_iff.mp h.range_U.le, Mor.seq_zero])
  obtain ⟨z, hz⟩ := h.V_mono.exists_lift U (by
    rw [h.range_U, h.rangeV]
    exact Mor.ker_le_seq ..)
  have hzu : V ≫ₐ z = u := h.V_mono.cancel.mp (by rw [Mor.seq_assoc, hz, h.radix])
  have hp := h.e_epi.seq h.p_epi
  obtain ⟨w, hw⟩ := hp.exists_desc (z ≫ₐ q) (by
    rw [← h.rangeV, Mor.range_le_ker_iff, ← Mor.seq_assoc, hzu]
    exact Mor.range_le_ker_iff.mp h.range_u.le)
  refine ⟨v, z, w, hv, ?_, hz, hw, ?_⟩
  · rw [← h.q_epi.range_seq v, hv, Mor.range_seq, h.rangeV, Mor.ker_seq, h.e_epi.push_pull]
  · rw [← hp.range_seq w, hw, Mor.range_seq, ← h.V_mono.pull_push z.range,
      ← Mor.range_seq, hz, h.range_U, ← Mor.ker_seq, ← hv, Mor.ker_seq, h.q_epi.push_pull]

/-- Backward comparison for a map of circuits. -/
lemma Return.read
    {A' B' R' S' : C} {V' : Mor A' B'} {q' : Mor A' R'} {e' : Mor B' R'} {p' : Mor R' S'}
    {u' : Mor A' A'} {U' : Mor B' B'}
    (h : Return V q e p u U) (h' : Return V' q' e' p' u' U')
    {i : Mor S' B'} (hi : i ≫ₐ e' ≫ₐ p' = aid _)
    {a : Mor A A'} {b : Mor B B'} {r : Mor R R'} {s : Mor S S'}
    (cV : V ≫ₐ b = a ≫ₐ V')
    (cq : q ≫ₐ r = a ≫ₐ q')
    (ce : e ≫ₐ r = b ≫ₐ e')
    (cp : p ≫ₐ s = r ≫ₐ p')
    (cU : U ≫ₐ b = b ≫ₐ U') :
    ∃ k, k ≫ₐ V' = i ≫ₐ U' ∧
      s.range ≤ (k ≫ₐ q').pull r.range ∧
      ℓ ((k ≫ₐ q').pull r.range) = L S - ℓ (p.push r.ker) := by
  obtain ⟨v, z, w, hv, rv, hz, hw, _⟩ := h.shifts
  obtain ⟨v', z', w', hv', rv', hz', hw', rw'⟩ := h'.shifts
  have cv : v ≫ₐ r = r ≫ₐ v' := h.q_epi.cancel.mp (by
    rw [← Mor.seq_assoc, hv, Mor.seq_assoc, ce, ← Mor.seq_assoc, cV, Mor.seq_assoc,
      ← hv', ← Mor.seq_assoc, ← cq, Mor.seq_assoc])
  have cz : z ≫ₐ a = b ≫ₐ z' := h'.V_mono.cancel.mp (by
    rw [Mor.seq_assoc, ← cV, ← Mor.seq_assoc, hz, Mor.seq_assoc, hz', cU])
  have cut : (e ≫ₐ p) ≫ₐ s = b ≫ₐ e' ≫ₐ p' := by
    rw [Mor.seq_assoc, cp, ← Mor.seq_assoc, ce, Mor.seq_assoc]
  have cw : s ≫ₐ w' = w ≫ₐ r := (h.e_epi.seq h.p_epi).cancel.mp (by
    rw [← Mor.seq_assoc, cut, Mor.seq_assoc, hw', ← Mor.seq_assoc, ← cz, Mor.seq_assoc,
      ← cq, ← Mor.seq_assoc, ← hw, Mor.seq_assoc])
  refine ⟨i ≫ₐ z', by rw [Mor.seq_assoc, hz'], ?_⟩
  rw [Mor.seq_assoc, ← hw', ← Mor.seq_assoc, hi, Mor.aid_seq]
  constructor
  · rw [← Mor.push_le_iff, ← Mor.range_seq, cw]
    exact Mor.range_seq_le ..
  · have hw' : ℓ w'.ker = 0 := by
      have hw' := (L).ker_add_rk w'
      have hv' := (L).ker_add_rk v'
      have hp' := (L).ker_add_rk p'
      rw [Length.rk, rw'] at hw'
      rw [Length.rk, rv'] at hv'
      rw [(L).rk_epic h'.p_epi] at hp'
      linarith
    have push := (L).sb_push_add v' r.range
    rw [← Mor.range_seq, ← cv, Mor.range_seq, rv, ← Length.rk] at push
    rw [(L).sb_pull, rw', hw', ← (L).rk_epic h.p_epi]
    linarith [restrict_loss r p]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise
