module

public import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight
public import OAI.NumberTheory.Langlands.CutWindow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutMap
public import OAI.NumberTheory.Langlands.RawPP.Closed.PPClosedBasic
public import OAI.NumberTheory.Langlands.RawPP.Height.HeightZeros
public import OAI.NumberTheory.Langlands.RankPP.Window.ExactOn.WindowExact
import OAI.NumberTheory.Langlands.RawPP.Height.Pays.PaysBasic

/-!
# Payment and exactness on flat cuts

`W.FlatExact h` means the observation is exact on the subsystem of flat cuts.
Such observations preserve flat graphs as graphs; in particular the incidence
with a flat map persists even for observations of nonflat predicates.

This holds when the window is paid with positive weight.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections.Packet Cut

namespace RawPP.Height
variable {S : PP Mat} (h : S.Height)

/-- Inclusion of the zero-height subsystem, with PP-system domain. -/
abbrev zerosIncl : h.zeros.pp.Hom S := h.zeros.incl

theorem flat_zerosIncl (X : Cut h.zeros.pp) : h.Flat (X.map h.zerosIncl) := by
  obtain ⟨_,_,p,rfl⟩ := X.exists_place
  rw [map_place, flat_place]
  exact p.property

theorem Flat.zeros {h : S.Height} {X : Cut S} (hx : h.Flat X) :
    ∃ Y, X = Cut.map h.zerosIncl Y := by
  obtain ⟨_,e,p,rfl⟩ := X.exists_place
  rw [flat_place] at hx
  exact ⟨place e ⟨p,hx⟩, by erw [map_place]; rfl⟩

end RawPP.Height

variable {S : RankPP Mat ℝ} {h : S.Height} {X Y R V : Cut S}

namespace RankPP.Window

variable {W : S.Window}

theorem ExactOn.cut_map {T : PP Mat} {F : T.Hom S} (a : W.ExactOn F) (X : Cut T) :
    W.cut (X.map F) = X.map a.hom := by
  obtain ⟨_,_,_,rfl⟩ := X.exists_place
  rw [map_place, Obs.cut_place, map_place]; rfl

/-- Exactness on the subsystem of flat cuts. -/
def FlatExact (W : S.Window) (h : S.Height) : Prop :=
  ∀ ⦃a⦄ (p q : S.pred a), h p = 0 → h q = 0 → W.bonus p q = 0

namespace FlatExact

variable (a : W.FlatExact h)
include a

theorem exactOn {T : PP Mat} {F : T.Hom S}
    (hf : ∀ {b} (p : T.pred b), h (F p) = 0) : W.ExactOn F :=
  fun p q => a _ _ (hf p) (hf q)

theorem zeros : W.ExactOn h.zerosIncl := a.exactOn (F := h.zerosIncl) fun p => p.property

theorem cutBonus_zero (hx : h.Flat X) (hy : h.Flat Y) :
    W.cutBonus X Y = 0 := by
  obtain ⟨_,_,_,_,rfl,rfl⟩ := X.exists_joint Y
  rw [cutBonus_place]
  rw [RawPP.Height.flat_place] at hx hy
  exact a _ _ hx hy

theorem regular (hr : h.Flat R) : W.Regular R :=
  W.regular_of_bonus_zero le_rfl (a.cutBonus_zero hr (h.flat_bot.prod hr.ran))

theorem hom {I J} (hr : h.Flat R) (hh : R.Hom I J) :
    (W.cut R).Hom (W.interval I) (W.interval J) :=
  (a.regular hr).hom hh

theorem iso {I J} (hr : h.Flat R) (hi : R.Iso I J) :
    (W.cut R).Iso (W.interval I) (W.interval J) :=
  (a.regular hr).iso (a.regular hr.rev) hi

theorem image_le (hr : h.Flat R) (hx : X ≤ R.dom) :
    (W.cut R).image (W.cut X) ≤ W.cut (R.image X) :=
  (a.regular hr).image_le hx

theorem cut_image_iso {I J} (hr : h.Flat R) (hi : R.Iso I J) (hx : I.Has X) :
    W.cut (R.image X) = (W.cut R).image (W.cut X) :=
  ((a.regular hr).image_of_iso (a.regular hr.rev) hi hx).symm

theorem cut_sup (hx : h.Flat X) (hy : h.Flat Y) :
    W.cut (X ⊔ Y) = W.cut X ⊔ W.cut Y :=
  W.cutBonus_zero_iff_sup.mp (a.cutBonus_zero hx hy)

theorem cut_inf (hx : h.Flat X) (hy : h.Flat Y) :
    W.cut (X ⊓ Y) = W.cut X ⊓ W.cut Y :=
  W.cutBonus_zero_iff_inf.mp (a.cutBonus_zero hx hy)

theorem cut_dom (hr : h.Flat R) : W.cut R.dom = (W.cut R).dom :=
  (a.regular hr).dom.symm

theorem cut_mulVal (hr : h.Flat R) : W.cut R.mulVal = (W.cut R).mulVal :=
  (a.regular hr).mulVal.symm

theorem cut_ran (hr : h.Flat R) : W.cut R.ran = (W.cut R).ran := by
  simpa using a.cut_dom hr.rev

theorem cut_ker (hr : h.Flat R) : W.cut R.ker = (W.cut R).ker := by
  simpa using a.cut_mulVal hr.rev

theorem cut_seq (hr : h.Flat R) (hv : h.Flat V) :
    W.cut (R ≫ₖ V) = (W.cut R) ≫ₖ (W.cut V) := by
  obtain ⟨_,rfl⟩ := hr.zeros
  obtain ⟨_,rfl⟩ := hv.zeros
  simp only [← Cut.map_seq, ExactOn.cut_map (W := W) (F := h.zerosIncl) a.zeros]

theorem cut_image (hr : h.Flat R) (hx : h.Flat X) :
    W.cut (R.image X) = (W.cut R).image (W.cut X) := by
  obtain ⟨_,rfl⟩ := hr.zeros
  obtain ⟨_,rfl⟩ := hx.zeros
  simp only [← Cut.map_image, ExactOn.cut_map (W := W) (F := h.zerosIncl) a.zeros]

theorem cut_add (hr : h.Flat R) (hv : h.Flat V) :
    W.cut (R + V) = (W.cut R) + (W.cut V) := by
  obtain ⟨_,rfl⟩ := hr.zeros
  obtain ⟨_,rfl⟩ := hv.zeros
  simp only [← Cut.map_add, ExactOn.cut_map (W := W) (F := h.zerosIncl) a.zeros]

theorem cut_neg (hr : h.Flat R) :
    W.cut (-R) = -(W.cut R) := by
  obtain ⟨_,rfl⟩ := hr.zeros
  simp only [← Cut.map_neg, ExactOn.cut_map (W := W) (F := h.zerosIncl) a.zeros]

theorem cut_sub (hr : h.Flat R) (hv : h.Flat V) :
    W.cut (R - V) = (W.cut R) - (W.cut V) := by
  obtain ⟨_,rfl⟩ := hr.zeros
  obtain ⟨_,rfl⟩ := hv.zeros
  simp only [← Cut.map_sub, ExactOn.cut_map (W := W) (F := h.zerosIncl) a.zeros]

theorem cut_tensor (hx : h.Flat X) (hy : h.Flat Y) :
    W.cut (X ⊗ᵤ Y) = (W.cut X) ⊗ᵤ (W.cut Y) := by
  obtain ⟨_,rfl⟩ := hx.zeros
  obtain ⟨_,rfl⟩ := hy.zeros
  simp only [← Cut.map_tensor, ExactOn.cut_map (W := W) (F := h.zerosIncl) a.zeros]

end FlatExact
end RankPP.Window

namespace RawPP.Height.Pays

open scoped ENNReal

variable {ι : Type*} [Fintype ι] {w : ι → ℝ} {W : ι → S.Window} (p : h.Pays w W)
include p

theorem pay_cut (X Y : Cut S) :
    h.cut (X ⊔ Y) + h.cut (X ⊓ Y) +
      ENNReal.ofReal (∑ i, w i * (W i).cutBonus X Y) ≤ h.cut X + h.cut Y := by
  obtain ⟨_,_,_,_,rfl,rfl⟩ := X.exists_joint Y
  simp only [← place_sup, ← place_inf, Height.cut_place, RankPP.Window.cutBonus_place]
  exact p ..

variable (hw : ∀ i, 0 ≤ w i)
include hw

theorem single_cut (i : ι) (X Y : Cut S) :
    h.cut (X ⊔ Y) + h.cut (X ⊓ Y) +
      ENNReal.ofReal (w i * (W i).cutBonus X Y) ≤ h.cut X + h.cut Y := by
  obtain ⟨_,_,_,_,rfl,rfl⟩ := X.exists_joint Y
  simp only [← place_sup, ← place_inf, Height.cut_place, RankPP.Window.cutBonus_place]
  exact p.single hw ..

theorem flatExact {i} (hi : 0 < w i) : (W i).FlatExact h :=
  fun _ _ _ => p.bonus_zero hw hi

end RawPP.Height.Pays

end OAI.NumberTheory.Langlands
