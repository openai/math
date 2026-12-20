module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.Cal
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.MaskPEC
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.JointTheory
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Kernel
public import OAI.NumberTheory.BSD.RADCOM.C06.QGram.API
import OAI.NumberTheory.BSD.RADCOM.C07.E.Cal.Event
import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.CalPair
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.CutGram
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Coh
import OAI.NumberTheory.BSD.RADCOM.HMat.Analysis
import OAI.NumberTheory.BSD.RADCOM.ST.Z
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Basic

/-!
# Profile calibration

For the calibration entry of the Gram matrix, extend the formula on
mask rectangles to profiles by `JoinInputs.formula` and the Gram
valuation and continuity results. The rectangle case itself results
from mask calibration on a shorter box with the same band: restriction
exhibits isomorphic quotient pens.

Completes `PhaseV.ProfileTheory`.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.PhaseV

open Sheet Cones MeasureTheory

variable [Pen.Laws]

section
variable {T : Tower} [T.Laws]
  {C : Sheet} [C.Linear KB] [C.Ab] [C.Tensor] [C.Compatible KB] [C.Length]
  [C.Biexact] [C.Rectangle] [C.ProductLength]
  {Y : Tests T C} (hy : Y.Good) {F G : Pen T C} (hf : F.Fine)

include hy hf

/-- Gram preservation for corresponding quotient kernels under an epi. -/
lemma gram_preimage (hg : G.Fine) (hs : F.supp = G.supp)
    {r} (hr : F.Hom G r) (epi : ∀ A, (r A).Epi)
    {X Z} (hx : F.FlatCut X) (hz : G.FlatCut Z)
    (he : ∀ A ∈ F.dom ∩ G.dom, (r A).comap (Z A) = X A)
    (A : HMat ℕ) :
    (F.quot X).gram Y Ob.rk A = (G.quot Z).gram Y Ob.rk A := by
  have b := (hz.proj.mono Set.inter_subset_right).comp hr
  refine hy.gram_iso (hf.fine_quot hx) (hg.fine_quot hz) hs
    (b.iso_outOf (hx.proj.mono Set.inter_subset_left) ?_ (fun _ _ => F.epi_proj ..) ?_) _
  · intro D hd
    exact (G.epi_proj ..).comp (epi _) (by rw [hr.tgt hd, Pen.src_proj])
  · intro D hd
    rw [Arr.ker_comp (by rw [hr.tgt hd, Pen.src_proj]), hz.ker_proj hd.2, hx.ker_proj hd.1, he D hd]

lemma gram_law [Eul.GramTheory] {A} (ha : A ∈ F.dom) (i j : ℕ) :
    QuotLaw F (fun X => (F.quot X).gram Y Ob.rk A i j) where
  add {X X' Z} hx hx' span inf := by
    have full := hf.flatCut_full
    have sup := full.congr span.symm
    have meet := hx.inf_of_sup hx' hf.toLex sup.toLexCut
    have eq {x y} (h : F.FlatCut x) (e : Set.EqOn x y F.dom) :
        (F.quot x).gram Y Ob.rk A = (F.quot y).gram Y Ob.rk A :=
      le_antisymm (hy.gram_quot_anti hf (h.congr e) h (fun _ hu => (e hu).ge) ha)
        (hy.gram_quot_anti hf h (h.congr e) (fun _ hu => (e hu).le) ha)
    have v := hy.gram_quot_sup_inf hf hx hx' meet A
    rw [eq sup span, hy.gram_quot_full hf ha, zero_add, eq meet inf.symm] at v
    exact congrArg (fun M : HMat ℕ => M i j) v
  lim h h' le ht :=
    (((QMat.continuous_entry i j).comp HMat.continuous_mat).tendsto _).comp
      (hy.tendsto_gram_quot_of_le hf h' h le ht ha)

end

variable [Eul.GramTheory]

section
variable {T : Tower} [T.CoreBridge] [T.Laws] {W : Coh} [W.Coords] {P : GoodSet}
  [W.RRegular P] {G : QGroup} {v : PhaseV T W P G} {c : ℝ}

lemma PrefixInputs.cross {Y : Tests T W.N} {i j : ℕ} (h : v.PrefixInputs {j} c)
    (hy : Y.Good) (cal : v.Calibration Y v.y c)
    {B e l A} (p : CalPair v.y B i j e l A)
    {f} (hf : f ≤ B.profile) (w) :
    (v.preQ {j} B w (.one i j) (.coneConst {i} e l) f).gram Y.g Ob.rk A i j =
      (c * ∏ k ∈ v.y.erase i, A.diagonal k) •
        ∫ x in f.hypo, Trials.D e l (x.1.t,x.2) • x.1.s ∂v.intensity.μ := by
  have b : v.JoinInputs {j} c B (.one i j) (.coneConst {i} e l) :=
    ⟨h, p.pairing, p.signed, p.valid⟩
  refine b.formula (w := w) (gram_law hy.good_g b.fine p.mem_tail i j) ?_ ?_ hf
  · have ct : Continuous (fun x : Z G × ℝ => Trials.D e l (x.1.t,x.2) • x.1.s) := by
      unfold Trials.D
      fun_prop (disch := intro; positivity)
    exact (ct.continuousOn.integrableOn_compact B.profile.isCompact_closure_hypo).mono_set
      subset_closure
  · intro S U hs he hu
    have p' : CalPair v.y S i j e l A :=
      { p with
        slope := by rw [he]; exact p.slope
        small := by rw [he]; exact p.small }
    have s : v.JoinInputs {j} c S (.one i j) (.coneConst {i} e l) :=
      ⟨h, p'.pairing, p'.signed, p'.valid⟩
    have hr : (v.calSlot B w i j e l).gen.Hom (v.calSlot S w i j e l).gen
        (v.gres {j} B S w) :=
      ((h.pec.gres_hom hs w).over _ _).mono (fun _ ht =>
        ⟨b.sub (w := w) ht.1, s.sub (w := w) ht.2⟩)
    refine Eq.trans ?_ (cal.cross p' hu w)
    refine congrArg (fun M : HMat ℕ => M i j)
      (gram_preimage hy.good_g b.fine s.fine rfl hr (h.pec.gres_epi hs w)
        (b.flat ((Profile.piece_le _).trans (Box.profile_mono hs)))
        ((s.masked_event hu).pec w).flat ?_ A)
    intro D hd
    rw [b.rect hs hu hd.1]
    exact (b.masked_event hu).comap hs p'.valid
      (h.slot_iff.mp (b.sub (w := w) hd.1)) w

lemma profileLaw
    (h : ∀ {z}, VMark.Room .E v.y z → v.PrefixInputs z c) :
    v.ProfileLaw v.y c where
  prefixes room _ _ := (h room).law
  anti room _ _ _ _ hle hg := (h room).anti hle hg
  event room hp hs he _ _ hf := JoinInputs.eventLaw ⟨h room, hp, hs, he⟩ hf
  cross hy cal _ _ _ _ _ _ p := (h p.room).cross hy cal p

end

public theorem profileTheory [VMark.JointTheory] [VMark.PECTheory]
    [MaskTheory] [PhaseRF.KernelTheory] : ProfileTheory where
  law good valid masks := by
    obtain rfl := valid.y_eq
    refine profileLaw fun room => ?_
    exact ⟨room.disjoint, valid.jointLaw room.disjoint, valid.pec good room,
      masks.maskLaw valid good room, fun ha => (masks.phase ha).k⟩

end OAI.NumberTheory.BSD.RADCOM.PhaseV
