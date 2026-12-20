module
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Base
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Expand

/-!
# Deriving the line stabilizer and shear laws from windows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C02
open OAI.NumberTheory.HeckeWeil.G SlotsLA

namespace SlotsLA

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

lemma only_eq_single (I : Slots) [DecidableEq I] (i : I)
    {T : Type*} [Zero T] (x : T) : I.only i x 0 = Pi.single i x := by
  funext j
  simp [Slots.only, Pi.single_apply]

lemma mem_rect_only (I : Slots) [DecidableEq I] (i : I) (B : Submodule ℚ V) (x : I → V) :
    x ∈ rect I (I.only i B ⊥) ↔ ∃ v ∈ B, Pi.single i v = x := by
  rw [mem_rect]
  constructor
  · intro h
    refine ⟨x i, by simpa [Slots.only] using h i, ?_⟩
    funext j
    by_cases hj : j = i
    · subst j; simp
    rw [Pi.single_eq_of_ne hj]
    exact Eq.symm (by simpa [Slots.only, hj] using h j)
  · rintro ⟨v, hv, rfl⟩ j
    by_cases hj : j = i
    · subst j; simpa [Slots.only] using hv
    rw [Pi.single_eq_of_ne hj]
    exact Submodule.zero_mem _

lemma rect_map_only (I : Slots) (B : Submodule ℚ V)
    (g : I.GLQ) (i j : I) (hg : I.Single g i j) :
    (rect I (I.only i B ⊥)).map (expand V g.toLinearMap) = rect I (I.only j B ⊥) := by
  classical
  obtain ⟨c, hc⟩ := hg
  rw [only_eq_single, only_eq_single] at hc
  have cn : c ≠ 0 := by
    rintro rfl
    rw [Pi.single_zero, map_eq_zero_iff _ g.injective] at hc
    simpa using congrFun hc i
  have h (v : V) :
      expand V g.toLinearMap (Pi.single i v) = Pi.single j (c • v) := by
    funext k
    rw [expand_single, LinearEquiv.coe_coe, hc]
    by_cases hk : k = j
    · subst k; simp
    rw [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hk, zero_smul]
  ext x
  rw [Submodule.mem_map, mem_rect_only]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨v, hv, rfl⟩ := (mem_rect_only ..).mp hy
    exact ⟨_, B.smul_mem c hv, (h v).symm⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨_, (mem_rect_only ..).mpr ⟨_, B.smul_mem c⁻¹ hv, rfl⟩, ?_⟩
    rw [h, smul_smul, mul_inv_cancel₀ cn, one_smul]

/-- A pair on Bool slots. -/
def bi {T : Type*} (x y : T) : Bool → T := fun | false => x | true => y

lemma expand_boolShear (x : Bool → V) :
    expand V Slots.boolShear.toLinearMap x = bi (x false) (x false + x true) := by
  funext i
  refine dual_ext fun φ => ?_
  rw [eval_expand]
  cases i
  · rfl
  · exact (map_add φ _ _).symm

/-- Ordered pair rectangle. -/
abbrev tile (B D : Submodule ℚ V) : Submodule ℚ (Bool → V) :=
  rect .two (bi B D)

lemma mem_tile {B D : Submodule ℚ V} {x : Bool → V} :
    x ∈ tile B D ↔ x false ∈ B ∧ x true ∈ D := by
  rw [tile, mem_rect]
  exact ⟨fun h => ⟨h false, h true⟩, fun h => fun | false => h.1 | true => h.2⟩

lemma mem_tilt {B D : Submodule ℚ V} {x : Bool → V} :
    x ∈ (tile B D).map (expand V Slots.boolShear.toLinearMap) ↔
      x false ∈ B ∧ x true - x false ∈ D := by
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [expand_boolShear]
    change _ ∧ y false + y true - y false ∈ D
    rw [add_sub_cancel_left]
    exact mem_tile.mp hy
  · intro h
    refine ⟨bi (x false) (x true - x false), mem_tile.mpr h, ?_⟩
    rw [expand_boolShear]
    funext i
    cases i
    · rfl
    · exact add_sub_cancel _ _

lemma tilt_inf (B D : Submodule ℚ V) :
    (tile B D).map (expand V Slots.boolShear.toLinearMap) ⊓ tile ⊤ ⊥ = tile (B ⊓ D) ⊥ := by
  ext x
  rw [Submodule.mem_inf, mem_tilt, mem_tile, mem_tile, Submodule.mem_inf,
    Submodule.mem_bot]
  by_cases h : x true = 0 <;> simp [h]

lemma tilt_sup (B D : Submodule ℚ V) :
    (tile B D).map (expand V Slots.boolShear.toLinearMap) ⊔ tile ⊤ ⊥ = tile ⊤ (B ⊔ D) := by
  refine le_antisymm (sup_le ?_ ?_) ?_
  · intro x hx
    obtain ⟨hB, hD⟩ := mem_tilt.mp hx
    exact mem_tile.mpr ⟨Submodule.mem_top,
      Submodule.mem_sup.mpr ⟨_, hB, _, hD, add_sub_cancel _ _⟩⟩
  · intro x hx
    have : x true = 0 := (Submodule.mem_bot ..).mp (mem_tile.mp hx).2
    exact mem_tile.mpr ⟨Submodule.mem_top, this.symm ▸ Submodule.zero_mem _⟩
  · intro x hx
    obtain ⟨a, ha, b, hb, eq⟩ := Submodule.mem_sup.mp (mem_tile.mp hx).2
    let y := bi a (x true)
    refine Submodule.mem_sup.mpr ⟨y, mem_tilt.mpr ⟨ha, ?_⟩, x - y, ?_, add_sub_cancel _ _⟩
    · change x true - a ∈ D
      rwa [← eq, add_sub_cancel_left]
    · exact mem_tile.mpr ⟨Submodule.mem_top, (Submodule.mem_bot ..).mpr (sub_self _)⟩

end SlotsLA

namespace Cell

variable {X : Type*} {Pt : Slots → Type*} [∀ I, Lattice (Pt I)]
  {c : Cell Pt} {pack : ∀ I : Slots, (I → X) → Pt I}

lemma Cover.tile_pack {V : Type*} [AddCommGroup V] [Module ℚ V]
    {lo hi : X} (d : c.Cover (basedEnd pack lo) (basedEnd pack hi) V)
    (b : c.Based pack)
    {x y : X} {B D} (hx : d.Under x B) (hy : d.Under y D) :
    d.rel (pack .two (bi x y)) (tile B D) :=
  d.rel_pack b .two (B := bi B D) fun | false => hx | true => hy

theorem Win.mix_only {x u : X}
    (w : c.Win (basedEnd pack u) (basedEnd pack x))
    (b : c.Based pack)
    (I : Slots) (g : I.GLQ) (i j : I) (hg : I.Single g i j) :
    c.mix I g (pack I (I.only i x u)) = pack I (I.only j x u) := by
  obtain ⟨V, add, mod, ⟨d⟩⟩ := w
  have h (k) : d.rel (pack I (I.only k x u)) (rect I (I.only k ⊤ ⊥)) := by
    refine d.rel_pack b I fun l => ?_
    simp only [Slots.only]
    split
    · exact d.ceiling
    · exact d.bottom
  have t := d.mix I g (h i)
  rw [rect_map_only _ _ _ i j hg] at t
  exact d.uniq t (h j)

theorem Win.shear_elim [Lattice X] {u v : X}
    (w : c.Win (basedEnd pack u) (basedEnd pack v))
    (b : c.Based pack) (l : BasedLat pack)
    (x y : X) (h₁ : u ≤ x) (h₂ : u ≤ y) (h₃ : x ≤ v) (h₄ : y ≤ v) :
    let z := c.mix .two Slots.boolShear (pack .two (bi x y))
    z ⊓ pack .two (bi v u) = pack .two (bi (x ⊓ y) u) ∧
    z ⊔ pack .two (bi v u) = pack .two (bi v (x ⊔ y)) := by
  obtain ⟨V, add, mod, ⟨d⟩⟩ := w
  obtain ⟨B, hx⟩ := d.exists_under l x h₁ h₃
  obtain ⟨D, hy⟩ := d.exists_under l y h₂ h₄
  have t := d.mix .two Slots.boolShear (d.tile_pack b hx hy)
  have a := d.tile_pack b d.ceiling d.bottom
  constructor
  · have := d.inf t a
    rw [tilt_inf B D] at this
    exact d.uniq this (d.tile_pack b (d.under_inf l hx hy) d.bottom)
  · have := d.sup t a
    rw [tilt_sup B D] at this
    exact d.uniq this (d.tile_pack b d.ceiling (d.under_sup l hx hy))

end Cell
end OAI.NumberTheory.BSD.RADCOM.C02

namespace OAI.NumberTheory.HeckeWeil.G.Web

open OAI.NumberTheory.BSD.RADCOM.C02

variable {F : Frame} [Copies F] {W : Web F} [Lat W] [BlockData W]

theorem Windows.mix_only (w : W.Windows) (b : W.BaseData)
    (I : Slots) {A : F} (g : I.GLQ) (i j : I) (hg : I.Single g i j)
    (x u : W A) (h : u ≤ x) :
    mix I g (stack I (I.only i x u)) = stack I (I.only j x u) :=
  Cell.Win.mix_only (pack := W.pack A) (w u x h) (b.based A) I g i j hg

theorem Windows.shear_elim (w : W.Windows) (b : W.BaseData)
    {A : F} (x y u v : W A) (h₁ : u ≤ x) (h₂ : u ≤ y)
    (h₃ : x ≤ v) (h₄ : y ≤ v) :
    shear x y ⊓ (v ⊕ᵍ u) = ((x ⊓ y) ⊕ᵍ u) ∧
    shear x y ⊔ (v ⊕ᵍ u) = (v ⊕ᵍ (x ⊔ y)) :=
  Cell.Win.shear_elim (pack := W.pack A)
    (w u v (h₁.trans h₃)) (b.based A) (b.lat A) x y h₁ h₂ h₃ h₄

end OAI.NumberTheory.HeckeWeil.G.Web
