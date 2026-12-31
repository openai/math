module

public import OAI.NumberTheory.Langlands.ED.Torsion

/-!
# Periods of torsion evaluations

The deck lattice and quotient.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Torsion

/-- Deck lattice of periods. -/
def lattice : AddSubgroup P := GaussRat.ofInt.toAddMonoidHom.range

lemma mem_lattice {x : P} : x ∈ lattice ↔ Period x := Iff.rfl

@[simp] lemma period_ofInt (z : GaussianInt) : Period (GaussRat.ofInt z) :=
  ⟨_, rfl⟩

@[simp] lemma period_zero : Period 0 := lattice.zero_mem
@[simp] lemma period_one : Period 1 := ⟨_, map_one _⟩

namespace Period

variable {x y : P}

lemma add (hx : Period x) (hy : Period y) : Period (x + y) :=
  lattice.add_mem hx hy

lemma neg (hx : Period x) : Period (-x) :=
  lattice.neg_mem hx

lemma sub (hx : Period x) (hy : Period y) : Period (x - y) :=
  lattice.sub_mem hx hy

lemma nsmul (hx : Period x) (n : ℕ) : Period (n • x) :=
  lattice.nsmul_mem hx n

lemma zsmul (hx : Period x) (n : ℤ) : Period (n • x) :=
  lattice.zsmul_mem hx n

lemma mul (hx : Period x) (hy : Period y) : Period (x * y) := by
  obtain ⟨_,rfl⟩ := hx
  obtain ⟨_,rfl⟩ := hy
  exact ⟨_, map_mul _ _ _⟩

lemma sum {ι : Type*} {s : Finset ι} {x : ι → P} (hx : ∀ i ∈ s, Period (x i)) :
    Period (∑ i ∈ s, x i) := lattice.sum_mem hx

end Period

@[simp] lemma period_natCast (n : ℕ) : Period n := ⟨_, map_natCast _ _⟩
@[simp] lemma period_intCast (n : ℤ) : Period n := ⟨_, map_intCast _ _⟩
@[simp] lemma period_neg {x : P} : Period (-x) ↔ Period x := lattice.neg_mem_iff

/-- Points modulo periods. -/
abbrev DeckMod := P ⧸ lattice

/-- Projection modulo periods. -/
def red : P →+ DeckMod := QuotientAddGroup.mk' _

lemma red_surjective : Function.Surjective red :=
  QuotientAddGroup.mk'_surjective lattice

@[simp] lemma red_eq_zero {x : P} : red x = 0 ↔ Period x :=
  QuotientAddGroup.eq_zero_iff _

lemma red_eq_iff {x y : P} : red x = red y ↔ Period (x - y) := by
  rw [← red_eq_zero, map_sub, sub_eq_zero]

lemma Period.red_eq {x : P} (hx : Period x) : red x = 0 := red_eq_zero.mpr hx

lemma period_iff (x : P) :
    Period x ↔ (∃ z : ℤ, z = x.re) ∧ (∃ z : ℤ, z = x.im) := by
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨⟨_, (GaussRat.re_ofInt z).symm⟩, ⟨_, (GaussRat.im_ofInt z).symm⟩⟩
  · rintro ⟨⟨a,h₁⟩,⟨b,h₂⟩⟩
    exact ⟨⟨a,b⟩, by ext <;> simp [h₁,h₂]⟩

lemma red_nsmul_surjective {n : ℕ} (hn : 0 < n) :
    Function.Surjective (fun x : DeckMod => n • x) := by
  intro y
  obtain ⟨x,rfl⟩ := red_surjective y
  use red (x / n)
  dsimp only
  rw [← map_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast hn.ne')]

lemma not_period_half : ¬Period (1/2) := by
  rw [period_iff, show ((1/2 : P)).re = 1/2 by
    have h : (1/2 : P) = ((1/2 : ℚ) : P) := by norm_num
    rw [h]; exact QuadraticAlgebra.re_ratCast _]
  rintro ⟨⟨z,h⟩,_⟩
  rw [eq_div_iff (by decide)] at h
  have : z * 2 = 1 := by exact_mod_cast h
  omega

instance : Infinite DeckMod := by
  refine ⟨fun h => ?_⟩
  let := Fintype.ofFinite DeckMod
  obtain ⟨x,hx⟩ := red_nsmul_surjective (Fintype.card_pos (α := DeckMod)) (red (1/2))
  dsimp only at hx
  rw [card_nsmul_eq_zero] at hx
  exact not_period_half (red_eq_zero.mp hx.symm)

end OAI.NumberTheory.Langlands.ED.Torsion
