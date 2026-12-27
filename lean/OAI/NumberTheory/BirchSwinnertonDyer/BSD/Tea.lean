module
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Dispatch

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Margin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Rotor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.QuotConc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist.Wide

/-!
# Corner concentration at high active widths

Uniform in spectators, using an allowance choice just on the
face of the star.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P3.Raw.Tea
open P2 SharedCat P4
variable {C : Context} {b : Cabin C} {a : Spokes}

abbrev active (a : Spokes) := ↥a.face

abbrev Block (a : Spokes) := Twist (active a) Pole Seam

def emb (h : b.Fits a) : active a ↪ b.I :=
 ⟨fun i => b.axis i, fun x y e => Subtype.ext (b.axis_inj (h x.2) (h y.2) e)⟩

lemma wide_add (a : Spokes) (z : Block a) :
    ∃ r : ℝ, ∀ {b : Cabin C} (h : b.Fits a) (D : Sheet C),
      (∀ i ∈ a.face, r ≤ D.width i) → (b.rect D + z.extend (emb h)).Wide := by
  obtain ⟨r,-,e⟩ := z.exists_wideWith_gain 0
  refine ⟨r,fun {b} h D g => ?_⟩
  let p : Block a := .rectangle (fun i => D i)
  have u : (z+p).Wide := e p (.rectangle _) (fun i => by simpa [p,Sheet.width] using g i i.2)
  rw [add_comm]
  refine (u.extend (emb h)).mono_width ?_ ?_
  · rw [Twist.extend_add,add_sub_add_left_eq_sub]
    intro i j
    simp [p,Cabin.rect]
  rw [Twist.extend_add,Twist.width_add,Twist.width_add]
  apply add_le_add le_rfl
  intro i
  rw [Cabin.rect,Twist.width_rectangle]
  by_cases m : i ∈ Set.range (emb h)
  · obtain ⟨i,rfl⟩ := m
    rw [Twist.width_extend,show b.k (emb h i) = i from b.k_axis (h i.2)]
    simp [p]
  · simp [m]
    exact (D.pos _).le

lemma corners (a : Spokes) (z : Block a) (l : List ℝ) (hl : ∀ i ∈ l, i ∈ a.face) :
    ∃ r : ℝ, ∀ {b : Cabin C} (h : b.Fits a) (D : Sheet C),
      (∀ i ∈ a.face, r ≤ D.width i) →
      Corners (l.map (b.seam a)) (b.rect D + z.extend (emb h)) Twist.Wide := by
  induction l generalizing z with
  | nil => simpa using wide_add (C := C) a z
  | cons i l ih =>
    simp at hl
    let w : Block a := Twist.pair ⟨i,hl.1⟩ ⟨a.root,a.root_mem⟩ (a.spoke i).seam
    obtain ⟨r,g⟩ := ih z hl.2
    obtain ⟨s,k⟩ := ih (z-w) hl.2
    refine ⟨max r s, fun {b} h D v => ?_⟩
    rw [List.map_cons,Corners.cons]
    refine ⟨g h D (fun i m => (le_max_left ..).trans (v i m)),?_⟩
    have e := k h D (fun i m => (le_max_right ..).trans (v i m))
    rw [Twist.extend_sub,Twist.extend_pair,← add_sub_assoc] at e
    exact e

lemma all (a : Spokes) :
    ∃ r : ℝ, ∀ (b : Cabin C), b.Fits a → ∀ D : Sheet C,
      (∀ i ∈ a.face, r ≤ D.width i) →
      Corners (b.spokes a) (b.rect D) Twist.Wide := by
  obtain ⟨r,p⟩ := corners (C := C) a 0 (leaves a).toList
    (fun _ m => Finset.mem_of_mem_erase (Finset.mem_toList.mp m))
  exact ⟨r,fun b h D g => by simpa [Cabin.spokes,leaves] using p h D g⟩

end BSD.P3.Raw.Tea

namespace BSD.SharedCat.QSlot

open Subobject

variable {C T : Type*} [Category* C] [Abelian C] [SubobjectComplete C]
variable [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

lemma IsProjection.kernel {F : T ⥤ C} {ps} {x A} {f : F.obj x ⟶ A} (h : IsProjection F ps f) :
    kernelSubobject f = ⨆ p ∈ ps, imageSubobject (inc F p x) := by
  set S := ⨆ p ∈ ps, imageSubobject (inc F p x)
  apply le_antisymm
  · obtain ⟨g,e⟩ := h.factors S.proj (fun p m => image_le_kernel_iff.mp (by
      rw [← pull_bot,pull_proj_bot]; exact le_iSup₂_of_le p m le_rfl))
    conv_rhs => rw [← pull_proj_bot S, pull_bot, ← e, kernel_comp]
    exact kernel_le_pull ..
  exact iSup_le fun _ => iSup_le fun m => image_le_kernel_iff.mpr (h.kills _ m)

end BSD.SharedCat.QSlot

namespace BSD.P3.Raw.Tea
open P2 SharedCat P4 Subobject

variable {C : Context} {b : Cabin C} {a : Spokes} {D : Sheet C}
variable (h : b.Covers D a) (M : FAb)

abbrev seam (p : Cut b.T) := imageSubobject (QSlot.inc (Γ (b.X M)) p (b.rect D))

abbrev trim (p : Cut b.T) :=
  (seam M (D := D) p).push (h.room.rectSec M).hom

abbrev hot (b : Cabin C) (D : Sheet C) (a : Spokes) :=
  Corners (b.spokes a) (b.rect D) Twist.Wide

variable (c : hot b D a)
include h c

lemma projection :
    QSlot.IsProjection (Γ (b.X M)) (b.spokes a) (x := b.rect D)
      (b.res M (b.cover_le_page D a)) := by
  rw [Cabin.Covers.res_cover_page]
  exact (h.fits.regular M.obj).isProjection
    (c.mono fun _ hw => (C.R.studio_frame ..).concentrated hw)

lemma trigger_image :
    imageSubobject (D.trigger a M) = (D.wide a M).cap 0 := by
  have : Epi (b.res M (b.cover_le_page D a)) := (projection h M c).epi
  rw [← image_comp_epi (h.room.rectSec M).hom,h.seed,image_comp_epi,h.sendPage_image]

lemma trigger_kernel :
    kernelSubobject (D.trigger a M) = ⨆ p ∈ b.spokes a, trim h M p := by
  rw [← push_pull_of_epi (h.room.rectSec M).hom (kernelSubobject (D.trigger a M)), ← kernel_comp,h.seed,
    kernel_comp,kernel_eq_bot_iff.mpr (h.mono_sendPage M),pull_bot]
  erw [(projection h M c).kernel]
  let f : (Γ (b.X M)).obj (b.rect D) ⟶ _ := (h.room.rectSec M).hom
  change push f _ = _
  simp_rw [push_iSup]
  rfl

end BSD.P3.Raw.Tea

end OAI.NumberTheory.BirchSwinnertonDyer
