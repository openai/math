module

public import Mathlib.Data.Rat.Encodable
public import Mathlib.Order.Filter.CardinalInter
public import Mathlib.Order.Filter.Cocardinal
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Scalar counting lemmas for epochs
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
namespace Abundance

open Set Filter

variable {ι β : Type*}

scoped instance ci : CountableInterFilter (cocountable : Filter ι) :=
  cardinalInterFilter_aleph_one_iff.mp inferInstance

scoped instance neBot [Uncountable ι] : (cocountable : Filter ι).NeBot := by
  constructor
  rw [Ne, ← empty_mem_iff_bot, mem_cocountable, compl_empty]
  exact not_countable_univ

lemma ev_notMem {s : Set ι} (hs : s.Countable) : ∀ᶠ i in cocountable, i ∉ s := by
  change sᶜ ∈ cocountable
  simpa only [mem_cocountable, compl_compl]

lemma infinite {p : ι → Prop} (h : ∃ᶠ i in cocountable, p i) : {i | p i}.Infinite :=
  fun hfin => h (ev_notMem hfin.countable)

lemma choose [Countable β] {p : ι → β → Prop} (h : ∃ᶠ i in cocountable, ∃ b, p i b) :
    ∃ b, ∃ᶠ i in cocountable, p i b := by
  by_contra h'
  push Not at h'
  apply h
  filter_upwards [eventually_countable_forall.mpr h'] with i hi
  exact not_exists.mpr hi

/-- Thin for a positive margin. -/
lemma margin {p : ι → ℝ → Prop} {a : ℝ}
    (h : ∃ᶠ i in cocountable, ∃ x > a, p i x) :
    ∃ b > a, ∃ᶠ i in cocountable, ∃ x > b, p i x := by
  have hq : ∃ᶠ i in cocountable, ∃ q : ℚ, a < q ∧ ∃ x > (q : ℝ), p i x := by
    refine h.mono ?_
    rintro i ⟨x,hx,hp⟩
    obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn hx
    exact ⟨q,h₁,x,h₂,hp⟩
  obtain ⟨q,hq⟩ := choose hq
  obtain ⟨_,hq₁,_⟩ := hq.exists
  exact ⟨_,hq₁,hq.mono fun _ h => h.2⟩

/-- If at each of a frequent set of epochs we have some positive amount, and any candidate
can improve by that amount (except on a countable set depending on candidate), we clear
any threshold. We allow predicates for the amounts and for candidate validity. -/
lemma clear {p : ι → ℝ → Prop} {q : ℝ → Prop} {b : ℝ}
    (h : ∃ᶠ i in cocountable, ∃ x > 0, p i x)
    (hne : ∃ x, q x)
    (hi : ∀ y, q y → y ≤ b → ∀ᶠ i in cocountable, ∀ x > 0, p i x → ∃ z, y+x ≤ z ∧ q z) :
    ∃ y, q y ∧ b < y := by
  by_contra! hn
  obtain ⟨a,ha,h⟩ := margin h
  have hb : BddAbove {x | q x} := ⟨b,fun y => hn y⟩
  obtain ⟨y,hy,hy'⟩ := exists_lt_of_lt_csSup (s := {x | q x}) hne (sub_lt_self _ ha)
  obtain ⟨i,⟨x,hx,hp⟩,hi⟩ := (h.and_eventually (hi y hy (hn y hy))).exists
  obtain ⟨z,hz,hz'⟩ := hi x (ha.trans hx) hp
  exact (le_csSup hb hz').not_gt (((sub_lt_iff_lt_add.mp hy').trans
    (by simpa [add_comm] using add_lt_add_left hx y)).trans_le hz)

end Abundance
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
