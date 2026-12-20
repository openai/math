module
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Defs

/-!
# The base of a cell

`Cell.Based` on packing: regrouping from singleton packs agrees.
Then in a cover we can relate base points directly to subspaces of V.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02

open OAI.NumberTheory.HeckeWeil.G

namespace SlotsLA

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Coordinatewise subspace. -/
def rect (I : Slots) (B : I → Submodule ℚ V) : Submodule ℚ (I → V) :=
  Submodule.pi Set.univ B

theorem mem_rect {I : Slots} {B : I → Submodule ℚ V} {x : I → V} :
    x ∈ rect I B ↔ ∀ i, x i ∈ B i := by simp [rect, Submodule.mem_pi]

theorem rect_top (I : Slots) : rect (V := V) I (fun _ => ⊤) = ⊤ := by
  ext; simp [mem_rect]

theorem rect_bot (I : Slots) : rect (V := V) I (fun _ => ⊥) = ⊥ := by
  ext; simp only [mem_rect, Submodule.mem_bot]
  exact funext_iff.symm

theorem rect_inf (I : Slots) (B D : I → Submodule ℚ V) :
    rect I (fun i => B i ⊓ D i) = rect I B ⊓ rect I D := by
  ext; simp only [mem_rect, Submodule.mem_inf, forall_and]

theorem rect_sup (I : Slots) (B D : I → Submodule ℚ V) :
    rect I (fun i => B i ⊔ D i) = rect I B ⊔ rect I D := by
  ext x
  simp only [mem_rect, Submodule.mem_sup]
  constructor
  · intro h
    choose y hy z hz eq using h
    exact ⟨y, hy, z, hz, funext eq⟩
  · rintro ⟨y, hy, z, hz, rfl⟩ i
    exact ⟨_, hy i, _, hz i, rfl⟩

/-- Singleton slots. -/
abbrev singleSlot : Slots := .of Unit

theorem exists_rect_singleSlot (x : Submodule ℚ (singleSlot → V)) :
    ∃ B : Submodule ℚ V, rect singleSlot (fun _ => B) = x := by
  let f : V →ₗ[ℚ] (singleSlot → V) := LinearMap.pi (fun _ => LinearMap.id)
  refine ⟨x.comap f, ?_⟩
  ext y
  rw [mem_rect]
  simp only [Submodule.mem_comap]
  have e (i) : f (y i) = y := funext fun j => congrArg y (Subsingleton.elim _ _)
  simp only [e, forall_const]

theorem rect_relabel (I J : Slots) (e : I ≃ J) (B : I → Submodule ℚ V) :
    (rect I B).map (relabel V e).toLinearMap = rect J (fun j => B (e.symm j)) := by
  ext v
  obtain ⟨v, rfl⟩ := (relabel V e).surjective v
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, EmbeddingLike.apply_eq_iff_eq,
    exists_eq_right, mem_rect, relabel_apply]
  exact e.symm.surjective.forall

theorem striped_rect (K I : Slots) (B : K → I → Submodule ℚ V) :
    striped V (fun k => rect I (B k)) = rect (K.prod I) (fun p => B p.1 p.2) := by
  ext
  rw [mem_striped, mem_rect]
  simp only [mem_rect]
  exact ⟨fun h p => h p.1 p.2, fun h k i => h (k,i)⟩

end SlotsLA
open SlotsLA

namespace Cell

variable {X : Type*} {Pt : Slots → Type*} [∀ I, Lattice (Pt I)]
  (c : Cell Pt)
  (pack : ∀ I : Slots, (I → X) → Pt I)

/-- Regrouping of singleton-slot packs. -/
def Based : Prop :=
  ∀ (I : Slots) (x : I → X),
    c.perm (I.prod singleSlot) I (Equiv.prodPUnit I)
      (c.stack I singleSlot fun i => pack singleSlot fun _ => x i)
    = pack I x

variable {c pack}

abbrev basedEnd (pack : ∀ I : Slots, (I → X) → Pt I) (x : X) : ∀ I, Pt I :=
  fun I => pack I fun _ => x

namespace Cover
variable {V : Type*} [AddCommGroup V] [Module ℚ V]
  {lo hi : X}
  (d : c.Cover (basedEnd pack lo) (basedEnd pack hi) V)

/-- Base-point relation. -/
def Under (x : X) (B : Submodule ℚ V) : Prop :=
  d.rel (pack singleSlot (fun _ => x)) (rect singleSlot fun _ => B)

lemma bottom : d.Under lo ⊥ := by
  rw [Under, rect_bot]; exact d.bot _

lemma ceiling : d.Under hi ⊤ := by
  rw [Under, rect_top]; exact d.top _

lemma rel_pack (h : c.Based pack)
    (I : Slots) {x : I → X} {B : I → Submodule ℚ V} (hx : ∀ i, d.Under (x i) (B i)) :
    d.rel (pack I x) (rect I B) := by
  have t := d.perm (I.prod singleSlot) I (Equiv.prodPUnit I)
    (d.stack I singleSlot hx)
  rw [h I x, striped_rect, rect_relabel (I.prod singleSlot) I] at t
  exact t

end Cover

variable [Lattice X]

/-- The singleton stack preserves meets and joins. -/
structure BasedLat (pack : ∀ I : Slots, (I → X) → Pt I) : Prop where
  inf (x y) :
    pack singleSlot (fun _ => x ⊓ y) =
      pack singleSlot (fun _ => x) ⊓ pack singleSlot (fun _ => y)
  sup (x y) :
    pack singleSlot (fun _ => x ⊔ y) =
      pack singleSlot (fun _ => x) ⊔ pack singleSlot (fun _ => y)

namespace Cover
variable {V : Type*} [AddCommGroup V] [Module ℚ V]
  {lo hi : X}
  (d : c.Cover (basedEnd pack lo) (basedEnd pack hi) V)

lemma under_inf (h : BasedLat pack) {x y : X} {B D}
    (hx : d.Under x B) (hy : d.Under y D) : d.Under (x ⊓ y) (B ⊓ D) := by
  rw [Under, h.inf, rect_inf]
  exact d.inf hx hy

lemma under_sup (h : BasedLat pack) {x y : X} {B D}
    (hx : d.Under x B) (hy : d.Under y D) : d.Under (x ⊔ y) (B ⊔ D) := by
  rw [Under, h.sup, rect_sup]
  exact d.sup hx hy

lemma exists_under (h : BasedLat pack) (x : X) (hx : lo ≤ x) (h'x : x ≤ hi) :
    ∃ B, d.Under x B := by
  have hm : Monotone (fun y => pack singleSlot fun _ => y) := by
    intro y z hy
    have t := h.inf y z
    rw [inf_eq_left.mpr hy] at t
    exact inf_eq_left.mp t.symm
  obtain ⟨y, h⟩ := d.total (pack singleSlot fun _ => x) (hm hx) (hm h'x)
  obtain ⟨B, rfl⟩ := exists_rect_singleSlot y
  exact ⟨B, h⟩

end Cover
end Cell
end OAI.NumberTheory.BSD.RADCOM.C02

namespace OAI.NumberTheory.HeckeWeil.G.Web

open OAI.NumberTheory.BSD.RADCOM.C02

variable {F : Frame} [Copies F] (W : Web F)

abbrev pack [BlockData W] (A : F) (I : Slots) :
    (I → W A) → W (F.copy I ▣ A) := stack I

variable [Lat W]

/-- Weak stack laws sufficient to relate base points in window covers. -/
structure BaseData [BlockData W] : Prop where
  based (A : F) : (W.cell A).Based (W.pack A)
  lat (A : F) : Cell.BasedLat (W.pack A)

theorem baseData_of [BlockData W]
    (perm_stack : ∀ (I J : Slots) {A : F} (e : I ≃ J) (x : I → W A),
      (F.perm I J e ⊠ᵍ F.id A) ▷ᵍ stack I x = stack J (fun j => x (e.symm j)))
    (fuse_stack : ∀ (I J : Slots) {A : F} (x : I → J → W A),
      ((F.assoc _ _ _)⁻¹ᵍ ≫ᵍ F.fuse I J ⊠ᵍ F.id A) ▷ᵍ stack I (fun i => stack J (x i)) =
        stack (I.prod J) (fun ij => x ij.1 ij.2))
    (stack_inf : ∀ (I : Slots) {A : F} (x y : I → W A),
      stack I (fun i => x i ⊓ y i) = stack I x ⊓ stack I y)
    (stack_sup : ∀ (I : Slots) {A : F} (x y : I → W A),
      stack I (fun i => x i ⊔ y i) = stack I x ⊔ stack I y) :
    W.BaseData where
  based A I x := by
    simp only [cell, pack, Frame.rowsPerm, Frame.rowsFuse]
    rw [fuse_stack I SlotsLA.singleSlot (fun i _ => x i), perm_stack]
    rfl
  lat A := {
    inf _ _ := stack_inf _ _ _
    sup _ _ := stack_sup _ _ _
  }

theorem baseData [Blocks W] : W.BaseData :=
  W.baseData_of Blocks.perm_stack Blocks.fuse_stack Blocks.stack_inf Blocks.stack_sup

end OAI.NumberTheory.HeckeWeil.G.Web
