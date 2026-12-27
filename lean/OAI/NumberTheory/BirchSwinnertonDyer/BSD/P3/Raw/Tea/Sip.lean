module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tea
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Clearing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ZeroCart

/-! # Spoke trim lies in the vanishing subspace -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Subobject
namespace BSD.P3.Raw.Tea
open P2 SharedCat P4

attribute [local instance 2000] Preorder.smallCategory

lemma incidence' {I T 𝒞 : Type*} [Finite I] [LinearOrder I]
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [Category* 𝒞] [Abelian 𝒞] (X : Sh I T 𝒞)
    {p q g : Cut T} (h : IsGuard (RΓ X) [p,q] g)
    (d) (c : Concentrated X (d-p-q)) :
    imageSubobject (QSlot.inc (Γ X) g d) ≤
      imageSubobject (QSlot.inc (Γ X) p d) ⊔ imageSubobject (QSlot.inc (Γ X) q d) := by
  have r : incImage (H0 (RΓ X)) d g ≤ incImage (H0 (RΓ X)) d p ⊔ incImage (H0 (RΓ X)) d q :=
    h.incidence d 0 (c.isZero 1 one_ne_zero)
  have k := push_mono ((ΓzeroIso X).hom.app d) r
  rw [push_sup,incImage_push_eq,incImage_push_eq,incImage_push_eq,
    incImage_eq,incImage_eq,incImage_eq] at k
  exact k

variable {C : Context} {b : Cabin C} {a : Spokes} {D E F : Sheet C}
variable (h : b.Covers D a) (M : FAb)

lemma incidence {p q g : Cut b.T} (f : FrameRule p q g)
    (c : (b.rect D - p - q).Wide) :
    trim h M g ≤ trim h M p ⊔ trim h M q := by
  unfold trim
  erw [← push_sup]
  exact push_mono _ (incidence' _ ((C.R.studio_frame ..).guard f) _ ((C.R.studio_frame ..).concentrated c))

private lemma image_rect {T 𝒞 : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [Category* 𝒞] [Abelian 𝒞] (G : T ⥤ 𝒞) (p : Cut T)
    {d e : T} (m : e ⟶ d) (u : e = d-p) {Z} (f : G.obj d ⟶ Z) :
    imageSubobject (G.map m ≫ f) = (imageSubobject (QSlot.inc G p d)).push f := by
  subst e
  rw [Subobject.image_comp]; rfl

lemma trim_rect (e : E ≤ D) (g : b.Room E) (p : Cut b.T) (u : b.rect E = b.rect D - p) :
    imageSubobject ((Sheet.inc e).app M.obj) = trim h M p := by
  rw [← image_comp_epi (g.rectSec M).hom,g.rect_increase h.room]
  have q : b.res M (b.cover_mono e) = (Γ (b.X M)).map (homOfLE (b.rect_mono e)) :=
    Folio.Sends.res_of_deg _
  rw [q]
  exact image_rect (Γ (b.X M)) p _ u (h.room.rectSec M).hom

abbrev tick (b : Cabin C) (i : ℝ) (x : Tick) : Cut b.T :=
  unaryCut (b.axis i) ⟨x.pole,x.nonneg⟩

variable {i j : ℝ} (hi : i ∈ b.range) (hj : j ∈ b.range)
variable {x y : Tick}
include hi

lemma rect_tick (e : D.Drop i x E) :
    b.rect E = b.rect D - tick b i x := by
  rw [eq_sub_iff_add_eq]
  exact (b.rect_add E hi (by rw [e]; simp) (fun j n => by rw [e]; simp [n])).symm

lemma trim_tick (e : D.Drop i x E) :
    imageSubobject ((Sheet.inc e.le).app M.obj) = trim h M (tick b i x) := by
  refine trim_rect h M _ ?_ _ (rect_tick hi e)
  intro j hj
  obtain rfl|n := eq_or_ne j i
  · exact hi
  · rw [e] at hj
    exact h.room (by simpa [n] using hj)

include hj

lemma ticks_wide (n : i ≠ j) (e : D.Drop i x E) (f : D.Drop j y F) :
    (b.rect D - (tick b i x).val - (tick b j y).val).Wide := by
  have t : Twist.Null (b.rect D - (tick b i x).val - (tick b j y).val) := by
    intro s t; simp [tick,Cabin.rect]
  refine t.wide_iff.mpr (fun s => ?_)
  obtain rfl|p := eq_or_ne s (b.axis j)
  · have m : b.axis j ≠ b.axis i := fun e => n (b.axis_inj hi hj e.symm)
    rw [sub_right_comm,← rect_tick hj f]
    simp [tick,Cabin.rect,m]
    exact (F.pos _).le
  · rw [← rect_tick hi e]
    simp [tick,Cabin.rect,p]
    exact (E.pos _).le

abbrev twig (b : Cabin C) (i j : ℝ) (w : Spoke) : Cut b.T :=
  seamCut (b.axis i) (b.axis j) ⟨w.seam,w.seam_nonneg⟩

lemma trim_le (n : i ≠ j) (w : Spoke) :
    trim h M (twig b i j w) ≤ D.van M w i j := by
  simp only [Sheet.van,le_iInf_iff]
  intro x y q E F e f
  rw [trim_tick h M hi e, trim_tick h M hj f]
  exact incidence h M (.covers (fun u => n (b.axis_inj hi hj u)) w.compact
    ((Seam.covers_pole ..).mpr ⟨x.nonneg,y.nonneg,q.covers⟩)) (ticks_wide hi hj n e f)

end BSD.P3.Raw.Tea

end OAI.NumberTheory.BirchSwinnertonDyer
