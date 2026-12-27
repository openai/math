module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck.Datum

/-!
# Finite part of deck group and Frobenius
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck
open _root_.CategoryTheory CategoryTheory

universe v u
variable {D G W : Type} [Group D] [TopologicalSpace D] [Group G] [TopologicalSpace G] [Group W]
variable (ι : D →ₜ* G) (deg : D →ₜ* Multiplicative ZHat)
variable (F : OpenNormalSubgroup G) (w : W →* D)

abbrev quo : G →* (G ⧸ F.toSubgroup) := QuotientGroup.mk' _
abbrev π : D →* (G ⧸ F.toSubgroup) := (quo F).comp ι.toMonoidHom

lemma π_one (d : D) : π ι F d = 1 ↔ ι d ∈ F :=
  QuotientGroup.eq_one_iff _

abbrev J : Subgroup (G ⧸ F.toSubgroup) :=
  deg.ker.map (π ι F)

/-- Choice of a Frobenius element, integer degree, and lifts of elements
of the finite inertia quotient. -/
structure Choices where
  φ : W
  φdeg : deg (w φ) = ZHat.gen
  slope : W → ℤ
  degree x : deg (w x) = ZHat.gen ^ (slope x)
  fill d : deg d = 1 → ∃ x, w x = d
  rep : J ι deg F → W
  inert j : deg (w (rep j)) = 1
  image j : π ι F (w (rep j)) = j

lemma choices (hs : Function.Surjective deg)
    (hr : ∀ d, d ∈ w.range ↔ ∃ n : ℤ, deg d = ZHat.gen ^ n) :
    Nonempty (Choices ι deg F w) := by
  obtain ⟨d, hd⟩ := hs ZHat.gen
  obtain ⟨φ, rfl⟩ := (hr d).mpr ⟨1, by rw [zpow_one]; exact hd⟩
  choose slope degree using fun x ↦ (hr (w x)).mp ⟨x, rfl⟩
  have fill (d) (h : deg d = 1) : ∃ x, w x = d :=
    (hr d).mpr ⟨0, by rw [h, zpow_zero]⟩
  have lift (j : J ι deg F) : ∃ x, deg (w x) = 1 ∧ π ι F (w x) = j := by
    obtain ⟨t, h, e⟩ := j.property
    obtain ⟨x, rfl⟩ := fill t h
    exact ⟨x, h, e⟩
  choose rep inert image using lift
  exact ⟨⟨φ, hd, slope, degree, fill, rep, inert, image⟩⟩

lemma gen_injective : Function.Injective (fun n : ℤ ↦ ZHat.gen ^ n) := by
  have : CharZero ZHat := ⟨by
    intro m n h
    let k : ℕ+ := ⟨m+n+1, by omega⟩
    have h' := congrArg (ZHat.eval k) h
    rw [map_natCast, map_natCast] at h'
    have h'' := congrArg ZMod.val h'
    rw [ZMod.val_natCast_of_lt (by dsimp [k]; omega),
      ZMod.val_natCast_of_lt (by dsimp [k]; omega)] at h''
    exact h''⟩
  intro m n h
  simpa [ZHat.gen, ← ofAdd_zsmul] using h

namespace Choices
variable {ι deg F w}
variable (c : Choices ι deg F w)

lemma slope_eq (x y) : c.slope x = c.slope y ↔ deg (w x) = deg (w y) := by
  rw [c.degree, c.degree y]
  exact gen_injective.eq_iff.symm

lemma slope_mul_φ (x) : c.slope (x * c.φ) = c.slope x + 1 := by
  apply gen_injective
  dsimp only
  rw [zpow_add, zpow_one, ← c.degree, ← c.degree, map_mul, map_mul, c.φdeg]

lemma slope_pow (n : ℤ) : c.slope (c.φ ^ n) = n := by
  apply gen_injective
  dsimp only
  rw [← c.degree, map_zpow, map_zpow, c.φdeg]

variable {C : Type u} [Category.{v} C] {A B : C}
variable (ρ : W →* End A) (h : ∀ x, w x ∈ K ι deg F → ρ x = 𝟙 A)
include h

lemma act_eq (x y) (hd : deg (w x) = deg (w y))
    (he : π ι F (w x) = π ι F (w y)) : ρ x = ρ y := by
  have hk : w (x * y⁻¹) ∈ K ι deg F := by
    constructor
    · change deg _ = 1
      rw [map_mul, map_mul, map_inv, map_inv, hd, mul_inv_cancel]
    · apply (π_one ..).mp
      rw [map_mul, map_mul, map_inv, map_inv, he, mul_inv_cancel]
  have eq : ρ (x * y⁻¹) = 1 := h _ hk
  calc
    ρ x = ρ (x * y⁻¹ * y) := by simp
    _ = ρ y := by rw [map_mul, eq, one_mul]

lemma act_rep (x) (hx : deg (w x) = 1) : ∃ j, ρ (c.rep j) = ρ x := by
  let j : J ι deg F := ⟨_, _, hx, rfl⟩
  exact ⟨j, act_eq ρ h _ _ ((c.inert j).trans hx.symm) (c.image j)⟩

/-- Deck datum induced by a Weil action trivial over `K`. -/
def datum (i : B ⟶ A) : Datum (J ι deg F) A B where
  ρ j := ρ (c.rep j)
  φ := ρ c.φ
  i := i
  one := h _ ⟨c.inert _, (π_one ..).mp (c.image 1)⟩
  mul j k := by
    have e : ρ (c.rep (j*k)) = ρ (c.rep j * c.rep k) := by
      apply act_eq ρ h
      · rw [map_mul, map_mul, c.inert, c.inert, c.inert, one_mul]
      · rw [map_mul, map_mul, c.image, c.image, c.image]; rfl
    rw [e, map_mul]; rfl
  normal j := by
    have hd : deg (w (c.φ⁻¹ * c.rep j * c.φ)) = 1 := by
      simp only [map_mul, map_inv, c.inert, mul_one, inv_mul_cancel]
    obtain ⟨k, hk⟩ := c.act_rep ρ h _ hd
    refine ⟨k, ?_⟩
    change ρ (c.rep j) * ρ c.φ = ρ c.φ * ρ (c.rep k)
    rw [hk, ← map_mul, ← map_mul, mul_assoc c.φ⁻¹, mul_inv_cancel_left]

end Choices

section
variable {H : Type} [Group H] (S : Subgroup H)

/-- Selector for the right action. -/
def Marked (x : H) : Prop := Quotient.out (x : H ⧸ S) = x

lemma unique_marked (x : H) : ∃! j : S, Marked S (x * j) := by
  let q : H ⧸ S := x
  let j : S := ⟨x⁻¹ * Quotient.out q, QuotientGroup.eq.mp (QuotientGroup.out_eq' q).symm⟩
  have e : x * j = Quotient.out q := mul_inv_cancel_left ..
  refine ⟨j, ?_, fun k hk ↦ ?_⟩
  · change Marked S _
    rw [e, Marked, QuotientGroup.out_eq']
  · apply Subtype.ext
    apply mul_left_cancel (a := x)
    have h : q = ↑(x * (k : H)) :=
      QuotientGroup.eq.mpr (by rw [inv_mul_cancel_left]; exact k.property)
    rw [e, h]
    exact Eq.symm hk

lemma not_marked (x : H) (hx : Marked S x) (j : S) (hj : j ≠ 1) :
    ¬ Marked S (x * j) :=
  fun h ↦ hj ((unique_marked S x).unique h (by simpa using hx))

lemma sum_single [Fintype S] {T : Type*} [AddCommMonoid T] (x : H)
    (f : S → T) (v : T)
    (h : ∀ j : S, Marked S (x*j) → f j = v)
    (h' : ∀ j : S, ¬ Marked S (x*j) → f j = 0) :
    ∑ j, f j = v := by
  obtain ⟨j, hj, hu⟩ := unique_marked S x
  rw [Finset.sum_eq_single j, h j hj]
  · exact fun k _ ne ↦ h' k (fun hk ↦ ne (hu k hk))
  · simp
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck
