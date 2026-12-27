module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Reel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RawPrice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
public import Mathlib.CategoryTheory.Idempotents.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlotBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Expected.Sum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CutCalc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Switch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Place
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Components

/-!
# Verifying the tray

Inputs at one finite coefficient level to the phase approximation
construction: the ordinary frame on the reserved axis together with
the axes in a finite set, with its entropy evaluation, numerical
Riemann–Roch (P2), and a phase readout.

Here: passive comparison in the reserved slot; representability.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P3.Track
open P2 SharedCat
open scoped Cut RootOrder
attribute [local instance] Abelian.hasFiniteBiproducts


variable {I : Type} [Fintype I] [LinearOrder I]
variable {C A : Type*} [Category* C] [Preadditive C]
variable [Category* A] [Abelian A] [LengthInf A]

variable {p : Nat.Primes} {b : ℝ}
variable {X : Sh (Option I) (Root I) (Obj C)}
variable {r : Pole} {c : ℝ} {P : Obj C ⥤ A}
variable [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]

variable {a : RayData (Option I) ℝ (Root I)}

variable (b X r c P a) in
structure Stage : Prop where
  pos : 0 < b
  eq : mass r = b
  sh : a.IsSheaf X
  priced : Priced X (LocalLen.weigh P) c
  repr {D : Root I} : D.Wide → (reps C).essImage ((Γ X).obj D)
  probe : PMatProbe P
  reflect {U V} (hu : (reps C).essImage U) (hv : (reps C).essImage V)
    (f : U ⟶ V) : IsIso (P.map f) → IsIso f

namespace Stage
variable (h : Stage b X r c P a)
include h

theorem regular (p) : QSlot.Regular X [seat p b] :=
  h.priced.frame.regular_single h.sh _

theorem finite (p D) : elen (P.obj ((Rows p b X).obj D)) ≠ ⊤ :=
  h.priced.finite_slot (h.regular p) _

abbrev tray (F : Reel p b X) := F.tray r (c*b) P (h.finite p)

theorem ses {D : Root I} (hw : (D - (seat p b).val).Wide) :
    IsSES (QSlot.inc (Γ X) (seat p b) D) ((seatπ p b X).app D) :=
  (h.priced.frame.reg h.sh (seat p b)).ses_sections
    (h.priced.frame.toInertia.concentrated hw)

theorem passive (p) {d : Plain I} (hd : Fits (shape d)) :
    IsIso ((seatπ p b X).app (hang r d)) := by
  have k := drain hd (h.eq.symm ▸ h.pos.le) p
  rw [h.eq] at k
  obtain ⟨hn, hw, hz⟩ := k
  apply (h.ses hw).isIso_g_iff.mpr
  let D := hang r d - (seat p b).val
  have hl : (LocalLen.weigh P).len ((Γ X).obj D) = 0 := by
    rw [h.priced.len_null hn, Finset.prod_eq_zero (Finset.mem_univ none), mul_zero]
    rw [hz, max_self]
  have hv : IsZero (P.obj ((Γ X).obj D)) :=
    LocalLen.gauge_faithful (h.priced.ok D) hl
  rw [IsZero.iff_id_eq_zero]
  exact RankProbe.injective_essImage h.probe (h.repr hw) (h.repr hw) (hv.eq_of_src ..)

theorem repr_warm [IsIdempotentComplete C] {D : Root I} (hw : Warm D) :
    (reps C).essImage ((Rows p b X).obj D) := by
  obtain ⟨q,hq,hw₁,hw₂⟩ := hw.bilateral p b
  let u : Cut (Root I) := unaryCut none q
  let E := D + u.val
  have he : (reps C).essImage ((Rows p b X).obj E) :=
    Obj.repr_right (h.ses hw₂) (h.repr hw₂) (h.repr hw₁)
  have ha : SlotAcyclic (RΓ X) [seat p b, u] := by
    rw [seat_wet]
    exact h.priced.frame.cr _ (Apart.symm hq)
  have := (h.regular p).iso_of_mem h.sh List.mem_cons_self ha E
  let f := QSlot.inc (Rows p b X) u E
  have : IsIso f :=
    (sections _ _).map_isIso (QSlot.inc (QSlot X [seat p b]) u E)
  rw [show D = E - u.val from (add_sub_cancel_right ..).symm]
  exact he.ofIso (asIso f).symm

theorem stamp_expected (p i x) : Expected (RΓ X) [Track.stamp i x, seat p b] := by
  rw [← pin_tab x, map_add, stamp_pin, stamp_tab]
  apply Expected.plus
  · rw [seat_wet]; exact h.priced.frame.contact (.unary (by simp) _ _)
  · rw [seat_wet, ← seamCut_rev]
    exact h.priced.frame.contact (.seam (by simp) _ _)

theorem plain_expected (p) (a' : Cut (Plain I)) : Expected (RΓ X) [sprout a', seat p b] := by
  induction a' using Twist.cut_induction
  · rw [map_zero]
    exact SlotAcyclic.zero.expected
  · rw [map_add]
    exact Expected.plus ‹_› ‹_›
  · rw [sprout_unary,seat_wet]
    exact h.priced.frame.contact (.unary (by simp) _ _)
  · rename_i i j hn s
    have forest (i j : I) (hn : i ≠ j) (s : Cut Seam) (hc : s.val.Capped) :
        Expected (RΓ X) [seamCut (some i) (some j) s, seat p b] := by
      rw [seat_wet]
      refine h.priced.frame.forest Pays.seam ?_
      exact ⟨[some i, none], (fun u => if u = some i then 1 else 0), by simp,
        .cons (.edge (some j) (by simp [Ne.symm hn]) ⟨s,hc,rfl⟩) (.cons (.mark ⟨_,rfl⟩) .nil)⟩
    obtain ⟨s,t,e,cs,ct⟩ := Seam.split_capped s
    rw [sprout_seam]
    convert (forest i j hn s cs).plus (forest j i hn.symm t ct) using 3
    apply Subtype.ext
    simp [e, Twist.pair_add]

theorem regular_pair {x} (hx : Expected (RΓ X) [x,seat p b]) :
    QSlot.Regular X [x,seat p b] :=
  h.sh.regular (.pair h.priced.frame.toInertia.ge
    (h.priced.frame.regular_single h.sh _).clean.nonneg
    (h.regular p).clean.nonneg hx.ge)

theorem mono (F : Reel p b X) (D) {x} (hx : Expected (RΓ X) [x,seat p b]) :
    Mono ((h.tray F).E.down D x) := by
  have hr : QSlot.Reg (QSlot X [seat p b]) x := h.regular_pair hx _ _ (.refl _)
  have := hr D
  have : Mono (QSlot.inc (Rows p b X) x D) :=
    (sections _ _).map_mono (QSlot.inc (QSlot X [seat p b]) _ D)
  exact Tray.fold.mono_of_mono_map (P.map_mono (QSlot.inc (Rows p b X) _ _))

theorem clean_of_valid [IsIdempotentComplete C] [HasFiniteBiproducts C]
    (F : Reel p b X) [(h.tray F).E.Valid] : (h.tray F).Clean where
  valid := inferInstance
  probe := h.probe
  rep := by
    rintro _ ⟨d,rfl⟩ hd
    exact h.repr_warm (warm_hang r d (by simpa using hd))
  pair := by
    rintro _ i f t x ⟨d,rfl⟩ ht hr hx
    have hd := warm_hang r d (by simpa using ht.fits)
    apply h.reflect (Obj.repr_biprod (h.repr_warm ?_) (h.repr_warm ?_)) (h.repr_warm hd)
    · rw [Duo.iso_map_iff]
      exact ((h.tray F).duoE ht hx).map Tray.fold
    · apply hd.downStamp
      · rw [hx.eq]; exact ht.left
      · rw [hx.eq, ← ht.eq]; exact lt_add_of_pos_right _ hr
    · exact hd.downAux i t ht.right hr.le (by simp)

theorem stats {D : Root I} (hd : Fits (shapeZ D)) :
    ((LocalLen.weigh P).slotStat (RΓ X)).At [seat p b] D 0 (vol (c*b) (shapeZ D)) := by
  have k := h.priced.agrees.root (Finset.mem_univ none) (wet p b)
  rw [mass_wet p h.pos.le, ← seat_wet] at k
  have e : vol (c*b) (shapeZ D) = c*b * ∏ i ∈ Finset.univ.erase none, D.width i := by
    unfold vol
    congr 1
    apply Finset.prod_bij (fun i _ => some i)
    · simp
    · simp
    · rintro (_|i) hi
      · simp at hi
      · exact ⟨i,mem_axes _,rfl⟩
    · intros; rfl
  rw [e]
  apply k.at_null
  · rintro (_|i) hi
    · simp at hi
    rintro (_|j) hj
    · simp at hj
    exact hd.null i j
  · rintro (_|i) hi
    · simp at hi
    · exact hd.nn i

theorem volume (F : Reel p b X) {D : Root I} (hd : Fits (shapeZ D)) :
    len ((h.tray F).E.V.obj D) = vol (c*b) (shapeZ D) :=
  (h.priced.len_slot (h.regular p) D).trans (h.stats hd).betti

theorem zero_one {D : Root I} (hd : Fits (shapeZ D)) :
    IsZero (P.obj ((cohom (RΓ (QSlot X [seat p b])) 1).obj D)) :=
  LocalLen.gauge_faithful (h.priced.ok_cohom_slot (h.regular p) D 1)
    ((h.priced.len_cohom_slot (h.regular p) D 1).trans ((h.stats hd).betti_ne one_ne_zero))

end Stage
end BSD.P3.Track

end OAI.NumberTheory.BirchSwinnertonDyer
