module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul.Stable
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul.Trip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.CRT
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sliced


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat BSD.Bound Log Filter

variable {α β I : Type} {b : Budget α}

variable [Finite I] [LinearOrder I]
variable {t : Track b I} {m : I → Ctrl b.u ℝ} {D : OTb b I}

variable {P : Type*} [Category* P] [Preadditive P]

/-- An ordinary-dial system with symmetric frame allowances. -/
structure Paired (m : I → Ctrl b.u ℝ) (X : Sh I (OTb b I) (Obj P)) : Prop where
  frame : IsFrame m m FrameRule (RΓ X)
  pm : IsPMat (Dial.ord b I).rays X

variable {X : Sh I (OTb b I) (Obj P)}

lemma Paired.single (h : Paired m X) (p) : QSlot.Regular X [p] :=
  h.frame.regular_single h.pm.toIsSheaf _

namespace Track
namespace Stable

open scoped Cut

omit [LinearOrder I] in
private lemma corner_fit (j : I) (q : Cut (Ctrl b.u Pole))
    {δ : I → Ctrl b.u ℝ} (hw : D.WideWith m)
    (h : ∀ v ∈ t.ends, D.width v + D.width v ≤
      δ v + (unaryCut j q : Cut (OTb b I)).val.width v) :
    let x := D - (unaryCut j q).val
    x.seam.Fits t.ends (δ - x.width - m) := by
  simp only [Twist.seam_sub, unaryCut, Twist.seam_unary, sub_zero,Twist.width_sub]
  apply (hw.bigOn t.ends).fits.mono
  intro v hv
  rw [Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,sub_le_sub_iff_right,
    le_sub_iff_add_le,← add_sub_assoc,sub_le_iff_le_add]
  exact h v hv

end Stable

def Invoice (t : Track b I) (D : OTb b I) (s : Ctrl b.u ℝ) :=
  t.Tip (D.width t.x + D.width t.x) (s - (D.width t.y + D.width t.y))

namespace Stable

open scoped Cut

private lemma ge (hw : Paired m X) (h : t.Stable m D)
    (q : Cut (Ctrl b.u Pole)) (p : t.Invoice D (mass q.val)) :
    ((KSlot (RΓ X) t.cuts).obj (D - (unaryCut t.y q).val)).IsGE 1 := by
  obtain ⟨_,_,_,_,h₁,h₂,l,r,g,e⟩ := p
  have mov := hw.frame.move_edge h₁ h₂ g l r
  rw [show (1:ℤ) = t.ends.ncard - (t.cuts.length : ℤ) by simp [ends,t.ne,cuts]]
  apply hw.frame.toInertia.lower_move mov
  suffices hh : ∀ v ∈ t.ends, D.width v + D.width v ≤ _ by
    simp only [Corners.cons,Corners.nil]
    refine ⟨corner_fit _ _ h.wide hh,?_⟩
    rw [sub_right_comm]
    refine corner_fit _ _ h.sub (fun v hv => (add_le_add ?_ ?_).trans (hh v hv)) <;>
      exact Twist.width_mono (sub_le_self _ t.cut.property) v
  rintro v (rfl|rfl)
  · simp [t.ne]
  · simp [t.ne.symm]
    rw [← neg_add_rev, neg_add_eq_sub]
    exact le_sub_comm.mp e

lemma conc (hw : Paired m X) (h : t.Stable m D) :
    Corners t.cuts D (Concentrated X) := by
  simp only [cuts,Corners.cons,Corners.nil]
  exact ⟨hw.frame.toInertia.inZero h.wide,hw.frame.toInertia.inZero h.sub⟩

lemma conc_slot (hw : Paired m X) (h : t.Stable m D) :
    Concentrated (QSlot X t.cuts) D :=
  (hw.single _).concentrated (h.conc hw)

variable [HasFiniteBiproducts P] [IsIdempotentComplete P]

lemma split_π (hw : Paired m X) (h : t.Stable m D) :
    IsSplitEpi ((Γmap (QSlot.π X t.cuts)).app D) :=
  hw.pm.splitEpi (hw.single _) (h.conc hw)

lemma contact (hw : Paired m X) (h : t.Stable m D)
    {q} {E} (hq : Contact t.cut q) (e : D + q.val = E) :
    IsSplitMono ((Γ (QSlot X t.cuts)).map
      (homOfLE ((le_add_of_nonneg_right q.property).trans e.le))) := by
  have reg := (hw.frame.regular_contact hw.pm.toIsSheaf hq).subperm
    (List.Perm.swap ..).subperm
  have u := reg.head
  have mono := u.sections.mono_map (homOfLE ((le_add_of_nonneg_right q.property).trans e.le)) e.ge
  have pm := hw.pm.qslot (hw.single t.cut)
  exact pm.splitMono (pm.repr (h.conc_slot hw)) _

private lemma detector
    (pm : IsPMat (Dial.ord b I).rays X)
    {q ps} (reg : QSlot.Regular X (q::ps)) (hc : Concentrated (QSlot X ps) D)
    (ge : ((KSlot (RΓ X) ps).obj (D - q.val)).IsGE 1) :
    IsSplitMono ((Γmap (QSlot.π (QSlot X ps) [q])).app D) := by
  have mono := reg.head.mono_sections (reg.tail.Γ_zero_iff.mpr ge)
  have pm' := pm.qslot reg.tail
  exact (pm'.qslot (QSlot.regular_singleton.mpr reg.head)).splitMono (pm'.repr hc) _

lemma detector_y (hw : Paired m X) (h : t.Stable m D)
    (q : Cut (Ctrl b.u Pole)) (p : t.Invoice D (mass q.val)) :
    IsSplitMono ((Γmap (QSlot.π (QSlot X t.cuts) [unaryCut t.y q])).app D) := by
  have reg := (hw.frame.regular_contact hw.pm.toIsSheaf (t.contact t.y_mem q)).subperm
    (List.Perm.swap ..).subperm
  exact detector hw.pm reg (h.conc_slot hw) (h.ge hw q p)

lemma detector_x (hw : Paired m X) (h : t.Stable m D)
    (q : Cut (Ctrl b.u Pole)) (p : t.flip.Invoice D (mass q.val)) :
    IsSplitMono ((Γmap (QSlot.π (QSlot X t.cuts) [unaryCut t.x q])).app D) := by
  rw [cuts,← t.cut_flip]
  exact h.flip.detector_y hw q p

end Stable
end Track

variable {R : Realization} [R.World] {M : Model R} {B : α → AxBlock ℝ I}
variable {V U : α → Wrd I} {f : ∀ i, WOp (U i) (V i)}
variable {d A : OTb b I}

namespace Track

def Detect (t : Track b I) (v : I) (D : OTb b I) (s : Ctrl b.u ℝ) : Prop :=
  v = t.x ∧ t.flip.Invoice D s ∨ v = t.y ∧ t.Invoice D s

variable [HasFiniteBiproducts P] [IsIdempotentComplete P]

lemma Stable.detector_q (hw : Paired m X) (h : t.Stable m D)
    {v} (q : Cut (Ctrl b.u Pole)) (p : t.Detect v D (mass q.val)) :
    IsSplitMono ((Γmap (QSlot.π (QSlot X t.cuts) [unaryCut v q])).app D) := by
  rcases p with ⟨rfl,p⟩|⟨rfl,p⟩
  · exact h.detector_x hw q p
  · exact h.detector_y hw q p

end Track

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model.paired (M : Model R) (hw : M.Valid b B V) :
    Paired hw.margin (M.X b B V) :=
  ⟨M.frame hw, M.isPMat hw⟩

namespace Track

lemma Stable.at_mark (hw : M.Valid b B V) (h : t.Stable hw.margin D)
    (p : (M.station b B).Pledge t.cuts d f)
    {v s} (hs : t.Detect v D s.val)
    (hm : (M.station b B).Has (t.marked v s) d f)
    (hl : A + d ≤ D) :
    p.Lifts A D hl := by
  apply p.of_res hm.pledge (Station.restr _ (List.subset_cons_of_subset _ (.refl _)))
    hl _ (hm.pledge.lifts hm _ _ hl)
  unfold Station.Slot.res
  rw [QSlot.res_cons_pi ((M.station b B).X V) t.cuts (arch v s)]
  exact h.detector_q (M.paired hw) _ (by simpa)

end Track
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul
