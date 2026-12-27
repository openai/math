module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GermRig
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ShortWorks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Restr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.BleachAvail

/-!
# Lift bleaching on any slot

* `Station.BleachHas.lIso_bleach`, `Catalog.lIso_read`.
They apply at any slot guarded by an arch pin of controlled duration.
* Also step reading splits when the first stripe term is zero.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4
open P2 SharedCat Short Log
open scoped Kronecker

variable {I : Type}

namespace WW

variable {w : Wrd I} {i : I} {c : ℝ} (h : w.All (Bleaching i c))

include h

lemma All.bleach_axes : w.axes ⊆ {i} := by
  intro j hj
  obtain ⟨a,d,hm⟩ := (mem_axes_iff_occurs ..).mp hj
  exact (h _ _ hm).1

lemma All.bleach_length : (w.bleach i c).length = 0 := by
  rw [← axes_empty_iff_short]
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨a,d,hm⟩ := (mem_axes_iff_occurs ..).mp hx
  have e : (w.bleach i c).All (fun _ _ => False) :=
    (all_erase ..).mpr fun _ _ m hn => hn (h _ _ m)
  exact e _ _ hm

def All.bleachWeave : Weave (w.bleach i c) (.base w.ι) :=
  .scalar h.bleach_length rfl (.refl _)

@[simp] lemma All.bleachWeave_mat : h.bleachWeave.mat = (1 : Matrix w.ι w.ι ℤ) := rfl

end WW

namespace Short.Wash

variable (w : Wrd I) (i : I) (c : ℝ) (s : Cut ℝ)

@[simps]
def bleachAt : Wash {i} w (w.bleach i c) where
  hom := {
    op := (WAtom.bleachOut w i c s).op
    avail := by exact WOp.bleachOut_avail w i c s
    fees := rfl
    keys := by simp [BrushKey]
  }
  inv := {
    op := (WAtom.bleachIn w i c s).op
    avail := by exact WOp.bleachIn_avail w i c s
    fees := rfl
    keys := by simp [BrushKey]
  }
  hom_inv p g := WAtom.bleachIn_out w i c s p (g i)
  inv_hom p g := WAtom.bleachOut_in w i c s p (g i)

def bleach : Wash {i} w (w.bleach i c) :=
  bleachAt w i c 0

variable (p : Nat.Primes) (g : I → GQ)

lemma bleach_hom_mat :
    (bleach w i c).hom.op.mat p g = w.bleachMat i c p (ArchSector.ofRep (g i)).gal := rfl

lemma bleach_inv_mat :
    (bleach w i c).inv.op.mat p g = w.bleachMat i c p ((ArchSector.ofRep (g i)).gal⁻¹) := rfl

variable {w i c}

lemma bleach_read (h : w.All (WW.Bleaching i c)) :
    ((bleach w i c).trans (.weave _ h.bleachWeave)).hom.op.mat p g =
      (read w i h.bleach_axes).hom.op.mat p g := by
  simp only [trans_hom, Brush.comp_op, WOp.mat_comp, bleach_hom_mat, read_hom_mat]
  change (1 : Matrix w.ι w.ι ℤ).castInt _ * _ = _
  rw [Matrix.castInt_one, Matrix.one_mul]
  exact WW.bleachMat_all _ _ _ _ _ h

end Short.Wash
end BSD.P4

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4
open P2 SharedCat Short Log

variable {α I : Type} {b : Budget α} [Finite I] [LinearOrder I]
variable {R : Realization} [R.World] {B : α → AxBlock ℝ I}

variable {P Q U : Panel b I} {x y z : OTb b I}
variable {w u v : α → Wrd I}
variable {S : Station R B (.ord b I)}
variable {V V' : Set I}

lemma Station.restr_of_guard (S : Station R B (.ord b I)) {ps : List (Cut (OTb b I))}
    (hg : ∀ p ∈ ps, P.Guard p) :
    S.Restr ps P.cuts := by
  cases P
  intro s w g h
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  exact (hg p hp).killed s w

variable {i : I} {t : Cut (Ctrl b.u ℝ)}

omit [Finite I] [LinearOrder I] in
lemma Gate.arch_ord : (Gate.arch i t).cuts (.ord b I) = [archMark i t] := rfl

lemma Short.Panel.Guard.restr_arch (hg : P.Guard (archMark i t)) :
    S.Restr ((Gate.arch i t).cuts (.ord b I)) P.cuts := by
  rw [Gate.arch_ord]
  exact S.restr_of_guard (by simpa)

namespace Station.BleachHas

variable {c : α → ℝ}

lemma lIso_bleach (h : S.BleachHas)
    (hc : Bound.Lin b.u c) (hg : P.Guard (archMark i t)) (hs : Slate c t.val)
    (hw : S.Slot P.cuts w)
    (hu : S.Slot P.cuts (fun j => (w j).bleach i (c j)))
    (x : OTb b I) :
    (hw.seatRig P x).LIso (hu.seatRig P x)
      ((hg.armed.openOn R B).iso (fun j => .bleach (w j) i (c j)) x) := by
  let a := hg.armed.openOn R B
  rw [a.iso_eq a (fun j => .bleach (w j) i (c j))
    (fun j => .bleachAt (w j) i (c j) (t.atIndex j)) x (fun _ _ _ => rfl)]
  constructor
  · have hf := (h.bleachOut hw.valid i hc t hs).res hw hu hg.restr_arch
    exact (hf.vote P (by simp)).lift hf (by simp)
  · have hf := (h.bleachIn hw.valid i hc t hs).res hu hw hg.restr_arch
    exact (hf.vote P (by simp)).lift hf (by simp)

end Station.BleachHas

namespace Catalog

variable {M : ModelPlan} {n : ℕ∞} (C : Catalog R M n)
variable (h : (C.station b B).BleachHas)
variable {c : α → ℝ} (hc : Bound.Lin b.u c)
variable (hp : P.Safe) (hg : P.Guard (archMark i t)) (hs : Slate c t.val)
variable (hw : (C.station b B).Slot P.cuts w)
variable (hu : (C.station b B).Slot P.cuts u)
variable (k : ∀ j, WW.Weave ((w j).bleach i (c j)) (u j))

include h hc hp hg hs

lemma lIso_bleach_weave (x : OTb b I) :
    (hw.seatRig P x).LIso (hu.seatRig P x)
      ((hg.armed.openOn R B).iso
        (fun j => (.bleach (w j) i (c j) : Wash _ _ _).trans (.weave _ (k j))) x) := by
  have ok : M.OK n b B w := hw.valid
  let hm := hp.slot C (ok.bleach i c)
  rw [OpenOn.iso_trans]
  exact (h.lIso_bleach hc hg hs hw hm x).trans
    (C.lIso_weave (hg.armed.openOn R B) hm hu k x)

lemma lIso_read (ha : ∀ j, (w j).All (WW.Bleaching i (c j)))
    (hu : (C.station b B).Slot P.cuts (fun j => .base (w j).ι))
    (x : OTb b I) :
    (hw.seatRig P x).LIso (hu.seatRig P x)
      ((hg.armed.openOn R B).iso (fun j => .read (w j) i (ha j).bleach_axes) x) := by
  let a := hg.armed.openOn R B
  rw [← a.iso_eq a _ _ x (fun j p g => Wash.bleach_read p g (ha j))]
  exact C.lIso_bleach_weave h hc hp hg hs hw hu _ x

/-- Equality up to lifted isomorphism between two washed rigs,
if their residual words are related by a bleach specified on matrices. -/
lemma rewash_bleach (a : OpenOn R B P V) (hi : i ∈ V)
    (e : WashAll V v w) (d : WashAll V v u)
    (he : ∀ j p g, (d j).hom.op.mat p g =
      ((k j).mat.castInt _ *
       (w j).bleachMat i (c j) p (ArchSector.ofRep (g i)).gal) *
      (e j).hom.op.mat p g)
    (x : OTb b I) :
    (a.washRig e hw x).LIso (a.washRig d hu x) (.refl _) := by
  let f : WashAll {i} w u := fun j =>
    (Wash.bleach (w j) i (c j)).trans (.weave _ (k j))
  let sub := Set.singleton_subset_iff.mpr hi
  have hf : (hw.seatRig P x).LIso (hu.seatRig P x)
      (a.iso (fun j => (f j).mono sub) x) :=
    C.lIso_bleach_weave h hc hp hg hs hw hu k x
  rw [← a.iso_refl]
  refine a.wash_lIso e d hw hu _ _ x hf ?_
  intro j p g
  simp only [Wash.refl_hom, Brush.id_op, WOp.mat_id, Matrix.mul_one,
    f, Wash.mono_hom, Brush.mono_op, Wash.trans_hom, Brush.comp_op, WOp.mat_comp]
  exact he j p g

end Catalog

namespace Short

lemma Step.lsm (h : Step R B x P y Q)
    (hp : S.HotSeat w x P) (hq : S.Slot Q.cuts w)
    (hm : Mono (h.model hq).arrow) :
    (hp.slot.seatRig P x).LSM (hq.seatRig Q y) (h.arrow w) := by
  have := h.model_splitMono hp hq hm
  rw [← h.ap hp.slot hq]
  exact @Rig.lsm_ap _ _ _ _ _ _ _ _ _ _ this

lemma Stripe.lsm (h : Stripe x y P Q U)
    (hq : S.HotSeat w y Q) (hu : S.Slot U.cuts w)
    (hz : IsZero (QSlot.seat (S.X w) x P.cuts)) :
    (hq.slot.seatRig Q y).LSM (hu.seatRig U y) ((h.snd R B).arrow w) :=
  (h.snd R B).lsm hq hu
    ((QSlot.Stripe.arrow_exact h hu.reg).mono_iff.mpr (hz.eq_of_src ..))

lemma Stripe.wash_lsm (h : Stripe x y P Q U)
    (aq : OpenOn R B Q V) (au : OpenOn R B U V) (e : WashAll V u w)
    (hq : S.HotSeat w y Q) (hu : S.Slot U.cuts w)
    (hz : IsZero (QSlot.seat (S.X w) x P.cuts)) :
    (aq.washRig e hq.slot y).LSM (au.washRig e hu y) ((h.snd R B).arrow u) :=
  (h.lsm hq hu hz).of_conjugate (aq.lIso_washRig ..) (au.lIso_washRig ..) (aq.step_hom ..)

end Short
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
