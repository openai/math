module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.MatrixRectangle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectWire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AxBlock.Single
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Through
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot

/-!
# Building the unary comparison by rectangle identification
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits P3 SharedCat Log

/-! ## Critical slots in a unary frame -/

namespace IsFrame
variable {P S : Type*} {W : Type}
variable [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
variable [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
variable [IsOrderedAddMonoid W] [IsDirectedOrder W]
variable {C : Type*} [Category* C] [Abelian C]
variable [HasColimitsOfShape (Cut W) C] [HasExactColimitsOfShape (Cut W) C]

variable {G : Rules (Twist Unit P S)} {X : Sh Unit (Twist Unit P S) C}
variable {r : RayData Unit W (Twist Unit P S)}
variable (h : IsFrame 0 0 G (RΓ X)) (hx : r.IsSheaf X)
include h hx

theorem critical (d : Twist Unit P S) (z : Cut (Twist Unit P S))
    (hw : d.width () = z.val.width ()) :
    IsIso ((Γmap (QSlot.π X [z])).app d) := by
  apply (h.reg hx z).iso_sections
  · exact Γ_zero_iff.mpr (h.toInertia.ge_one_of_width (i := ()) (by simp [hw]))
  · have ac := h.toInertia.acyclic (D := d-z.val) (U := {()}) (V := {()})
      (by simp [hw]) (by simp [hw]) (by simp)
    exact (ac 1).isZero_homology

theorem inert {p q : P} (z : Cut P) (l : p ≤ q) (ha : apart z.val (q-p)) :
    IsIso ((Γ (QSlot X [unaryCut () z])).go ((Twist.unaryHom ()).monotone' l)) := by
  let k : Cut P := ⟨q-p, sub_nonneg.mpr l⟩
  have iso := (h.regular_single hx (unaryCut () z)).iso_of_mem hx List.mem_cons_self
    (q := unaryCut () k) (h.cr _ ha) (Twist.unary () q)
  have e : (Twist.unary () q - (unaryCut () k).val : Twist Unit P S) =
      Twist.unary () p := by
    change (Twist.unaryHom _ q - Twist.unaryHom _ (q-p)) = _
    rw [map_sub,sub_sub_cancel]
    rfl

  suffices ∀ r, Twist.unary () q - (unaryCut () k).val = r →
    ∀ hr : r ≤ Twist.unary () q, IsIso ((Γ (QSlot X [unaryCut () z])).go hr) from this _ e _
  rintro _ rfl _
  change IsIso ((sections Unit C).map (QSlot.inc ..))
  infer_instance

end IsFrame

/-- Singleton rectangle tuple, chosen for strict compatibility with twist syntax. -/
def solo {P : Type*} [Zero P] (p : P) (j : Unit) : P :=
  @ite P (j = ()) (Classical.propDecidable _) p 0

@[simp] lemma solo_apply {P : Type*} [Zero P] (p : P) (j : Unit) : solo p j = p := by
  simp [solo]

lemma solo_le {P : Type*} [Zero P] [LE P] {p q : P} (h : p ≤ q) : solo p ≤ solo q :=
  fun j => by simpa using h

lemma solo_win {A : Type} {P : Type*} [AddCommGroup P] (r : P) (a : A) (p : P) :
    Box.window r (AxBlock.spot a) (solo p) = Box.single a p := by
  ext1 i
  by_cases h : i = a
  · subst i; simpa using Box.window_hit (r := r) (AxBlock.spot a) (solo p) ()
  · rw [Box.window_miss]; simp [h]
    rintro ⟨j,e⟩; exact h e.symm

lemma rectangle_solo (d : Pole) :
    (Twist.rectangle (solo d) : Twist Unit Pole Seam) = Twist.unary () d := rfl

namespace Realization
attribute [local instance 2000] Preorder.smallCategory

variable (R : Realization) [R.World] (x : ℝ)

/-- Changing from single wire to unary box opening. -/
def soloIso (p : Pole) : (R.sWire x).obj p ≅ (R.rectDeck (.single x)).obj (solo p) :=
  let d : Box.On {x} (Box.single x p : R.Rect) := (R.singleSlice x).onBox p
  let e : Box.On {x} (Box.window R.ref (AxBlock.spot x) (solo p)) := by rw [solo_win]; exact d
  let h := (solo_win R.ref x p).ge
  let k := (solo_win R.ref x p).le
  { hom := R.supported.move d e h
    inv := R.supported.move e d k
    hom_inv_id := (R.supported.move_move d e d h k).trans (R.supported.move_id d)
    inv_hom_id := (R.supported.move_move e d e k h).trans (R.supported.move_id e) }

lemma soloIso_raw (p : Pole) :
    (R.soloIso x p).hom.raw = R.rectW.go (solo_win ..).ge := rfl

lemma soloIso_nat {p q : Pole} (h : p ≤ q) :
    (R.sWire x).go h ≫ (R.soloIso x q).hom =
      (R.soloIso x p).hom ≫ (R.rectDeck (.single x)).go (solo_le h) := by
  apply Proj.Hom.raw_ext
  let i := R.single_mono x h
  let j := Box.window_mono (r := R.ref) (AxBlock.spot x) (solo_le h)
  exact (R.rectW.go_go i (solo_win ..).ge).trans (R.rectW.go_go (solo_win ..).ge j).symm

/-- Comparison on the singleton via rectangle sections. -/
def soloTxn :
    Through (reps _) (TMap.ofHom (Twist.unaryHom ()))
      (R.sWire x) (R.frame.mat (.single x)) where
  app p := (reps _).mapIso (R.soloIso x p) ≪≫ ((R.rectΓ (.single x)).app (solo p)).symm
  naturality {p q} h := by
    simp only [Iso.trans_hom,Functor.mapIso_hom,Category.assoc]
    rw [← Functor.map_comp_assoc, R.soloIso_nat x h, Functor.map_comp_assoc]
    exact congrArg _ ((R.rectΓ (.single x)).inv.naturality (homOfLE (solo_le h)))
  binary := R.binary_sWire x
  critical p c h := (R.frame.frame_min _).critical (R.frame.isSheaf _) (Twist.unary () p)
    (unaryCut () c) (by simpa)
  inert l a := (R.frame.frame_min _).inert (R.frame.isSheaf _) _ l <|
    (Pole.apart_iff (Subtype.property _) (sub_nonneg.mpr l)).mpr ((inf_comm ..).trans a)

end Realization
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
