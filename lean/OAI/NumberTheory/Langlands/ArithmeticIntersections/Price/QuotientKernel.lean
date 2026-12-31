module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Evaluation
public import OAI.NumberTheory.Langlands.Sq.SqSquare
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Locality
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PlaceLen

/-!
# Interval reading of the aperture kernel

Elementary subquotient calculus. Given the interval encoding, one can
literally take quotient objects in the abelian category, and the kernel
of the induced map between them. Both the containment statements and
the (evaluated) lengths have the same meaning.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open scoped Ac

set_option autoImplicit false

section
variable {C : Ac} [Abel C] {X Y : C}

private theorem short (q : Sq X Y) :
    ShortExactA (Sb.ofLE q.lo_le_hi) q.proj := by
  refine ⟨Sb.ofLE_monic _, ExactA.iff_range.mpr ?_, q.proj_epic⟩
  rw [← q.hi.incl_monic.pull_push (Sb.ofLE q.lo_le_hi).range,
    ← Mor.range_seq, Sb.ofLE_incl, Sb.range_incl, q.ker_proj]

private theorem pull_exact (q : Sq X Y) (V : Sb Y) :
    ∃ (f : Mor q.lo.obj (q.pull V).obj) (g : Mor (q.pull V).obj V.obj), ShortExactA f g := by
  let r := q.seq (Sq.mono V.incl V.incl_monic)
  have lo : r.lo = q.lo := by
    rw [Sq.seq_lo, Sq.mono_lo]
    rfl
  have hi : r.hi = q.pull V := by rw [Sq.seq_hi, Sq.mono_hi, Sb.range_incl]
  rw [← lo, ← hi]
  exact ⟨_, _, short r⟩

/-- Kernel of a change-of-base map of subquotients. -/
public theorem change_kernel {l a b u : Sb X}
    (hla : l ≤ a) (hbu : b ≤ u) (hlb : l ≤ b) (hau : a ≤ u) :
    ∃ f, (Sq.interval l a).Square (Sq.interval b u) (aid X) f ∧
      (Sq.interval l a).pull f.ker = a ⊓ b ∧
      (a ⊓ b = l → a ⊔ b = u → f.IsIso) := by
  have h : (Sq.interval l a).Carries (Sq.interval b u) (aid X) :=
    ⟨by simpa only [Mor.aid_push, Sq.interval_lo hla, Sq.interval_lo hbu] using hlb,
     by simpa only [Mor.aid_push, Sq.interval_hi] using hau⟩
  refine ⟨_, h.square, ?_, fun he hj => Mor.Monic.isIso ?_ ?_⟩
  · rw [← Mor.pull_bot, h.square.pull_pull, Mor.aid_pull, Sq.interval_hi]
    rw [← Sq.lo, Sq.interval_lo hbu, inf_comm]
  · rw [h.square.monic_iff, Mor.aid_pull, Sq.interval_hi, Sq.interval_lo hla, Sq.interval_lo hbu,
      inf_comm, he]
  · rw [h.square.epic_iff, Mor.aid_push, Sq.interval_hi, Sq.interval_hi, Sq.interval_lo hbu, hj]

/-- Image of the prefix subquotient. -/
public theorem prefix_map (i : Mor X Y)
    {l a : Sb X} {l' a' : Sb Y} (h : l ≤ a) (h' : l' ≤ a')
    (hl : i.pull l' = l) (ha : i.pull a' = a) :
    ∃ f, (Sq.interval l a).Square (Sq.interval l' a') i f ∧ f.Monic ∧
      (Sq.interval l' a').pull f.range = l' ⊔ i.push a := by
  have hh : (Sq.interval l a).Carries (Sq.interval l' a') i :=
    ⟨by rw [Mor.push_le_iff, Sq.interval_lo h, Sq.interval_lo h', hl],
     by rw [Mor.push_le_iff, Sq.interval_hi, Sq.interval_hi, ha]⟩
  refine ⟨_, hh.square, hh.square.monic ?_, ?_⟩
  · rw [Sq.interval_lo h, Sq.interval_lo h', hl]
  · rw [← Mor.push_top, hh.square.pull_push, ← Sq.hi, Sq.interval_hi, Sq.interval_lo h', sup_comm]

end

variable {R : Arith} {v : R.Place} {X : R.C}

/-- Length of a subobject of a subquotient, via upper endpoint. -/
public theorem interval_len (hx : v.IsLocal X) {l a : Sb X} (h : l ≤ a) (V : Sb (Sq.piece l a)) :
    let U := (Sq.interval l a).pull V
    v.len U.obj = v.len l.obj + v.len V.obj ∧
      ∀ e : v.Eval, e.len U.obj = e.len l.obj + e.len V.obj := by
  intro U
  obtain ⟨f, g, hfg⟩ := pull_exact (Sq.interval l a) V
  constructor
  · simpa only [Sq.interval_lo h] using v.len_exact hfg
  · intro e
    simpa only [Sq.interval_lo h] using e.len_exact (hx.of_monic U.incl_monic) hfg

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
