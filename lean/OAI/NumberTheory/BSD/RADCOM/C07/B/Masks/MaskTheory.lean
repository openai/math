module
import OAI.NumberTheory.BSD.RADCOM.C07.B.Masks.Panel
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.MaskPEC
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.JointTheory
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Paired
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.HJetAPI
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Core
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
import OAI.NumberTheory.BSD.RADCOM.C07.A.FracBasic
import OAI.NumberTheory.BSD.RADCOM.C07.E.Rectangle
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Grid
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Basic

/-!
# Rank of masked events

Directly from the masked paired theorem. Take clock measure by
projecting intensity restricted to the mask. On a box, this has
mass of box-mask profile (endpoints null by domination); the
projector on that box realizes the mass. Compatibility with
restriction identifies this with clipped rank on the larger box.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Cones MeasureTheory

namespace Intensity

open Set
variable {G : QGroup} (i : Intensity G)

def clockMeasure (U : Set (Z G)) : Measure (ℝ × ℝ) :=
  (i.μ.restrict (Prod.fst ⁻¹' U)).map (fun x => (x.1.t,x.2))

lemma clockMeasure_le (U) : i.clockMeasure U ≤ volume := by
  apply (Measure.map_mono Measure.restrict_le_self i.marginal_preserving.measurable).trans
  rw [i.marginal]
  exact Measure.prod_mono le_rfl Measure.restrict_le_self

lemma integral_clockMeasure (B : Box) {U} (hu : MeasurableSet U)
    {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    ∫ x in B.cell.half, f x ∂(i.clockMeasure U) =
      ∫ x in (B.profile.piece U).hypo, f (x.1.t,x.2) ∂i.μ := by
  let s := Ioo B.lo B.hi ×ˢ Ico 0 B.h
  have hs : MeasurableSet s := measurableSet_Ioo.prod measurableSet_Ico
  have e : s =ᵐ[volume] B.cell.half :=
    Measure.set_prod_ae_eq Ioo_ae_eq_Ioc Ico_ae_eq_Ioc
  have m := i.marginal_preserving.measurable
  rw [setIntegral_congr_set (e.symm.filter_mono (ae_mono (i.clockMeasure_le U))),
    clockMeasure, setIntegral_map hs hf.aestronglyMeasurable m.aemeasurable,
    Measure.restrict_restrict (m hs), Profile.hypo_piece _ hu, Box.hypo_profile]
  rfl

lemma mass_clockMeasure (B : Box) {U} (hu : MeasurableSet U) :
    (i.clockMeasure U).real B.cell.half = i.m (B.profile.piece U) := by
  simpa only [setIntegral_const, smul_eq_mul, mul_one, m] using
    i.integral_clockMeasure B hu (f := fun _ => 1) measurable_const

end Intensity

namespace PhaseV
open Sheet OAI.NumberTheory.HeckeWeil.AR

set_option linter.unusedSectionVars false

lemma clip_rank {C : Sheet} [C.Length] {p q r : C.Arr} {X Y : C.Ob}
    (hp : p.Proj X) (hq : q :ₒ Y ⟶ Y) (hr : r :ₒ X ⟶ Y) (epi : r.Epi)
    (stable : p.map r.ker ≤ r.ker) (sq : q ⊚ r = r ⊚ p) :
    len X.full - len (r.ker ⊔ p.ker) = len q := by
  rwₒ [← hp.comap_eq_sup_ker _ stable, ← Arr.ker_comp, ← sq]
  have j := (q ⊚ r).len_add_ker
  rwₒ [epi.len_comp, Arr.src_comp, hr.src] at j
  exact sub_eq_of_eq_add j.symm

variable {T : Tower} [T.Laws] [T.Levels] [T.Bridge] {W : Coh} [W.Coords]
  {P : GoodSet} [W.RRegular P] {G : QGroup}

namespace Panel

variable [Pen.Laws] [PairedThm.{0,1}] [Coh.HJetAPI]
  {v : PhaseV T W P G} {y z : Finset ℕ} {c : ℝ} {m : Pairing T.E.dyadic}
  (h : Panel v y z c m)
  {A C D : HMat ℕ} {U : Set (Z G)} {e : Event}

include h

section
variable (ha : A.DP y) (hc : C.DP z) (hu : MeasurableSet U) (B : Box) (w : ℝ)
include ha hc hu

local notation "net" => Loom.net (v.loom A C) B w
local notation "X" => W.η.ob (Loom.obj (v.loom A C) B w)
local notation "M" => v.mask z B w U (A+C)
local notation "sh" => Shape.diag y z A C

lemma len_mask :
    len M = (v.loom A C).mult * v.intensity.m (B.profile.piece U) := by
  have j : len (v.proj A B w U) =
      (v.q.rf A).ρ * v.intensity.m (B.profile.piece U) :=
    (h.masks.phase ha).len_proj B w hu
  rw [h.dp ha hc hu, Arr.len_mul, Ob.len_id, j, mul_right_comm]
  rfl

lemma maskMass : (net).MaskMass B len (M).ker
    (v.intensity.clockMeasure U) (v.loom A C).mult := by
  refine ⟨(h.law ha hc B w).mass.nonneg,
    Measure.restrict_le_self.trans (v.intensity.clockMeasure_le _), ?_⟩
  intro b hb
  have s := h.pbox ha hc hu B w hb
  rw [h.box ha hc] at s ⊢
  change len (X).full - _ = _
  rw [← h.obj ha hc, Intensity.mass_clockMeasure _ _ hu, ← h.len_mask ha hc hu _ w]
  have hd := (ha.add_union hc).toPD
  exact clip_rank (h.proj hu hd B w) (h.proj hu hd b w).toOn
    ((h.gres_hom hb w).on (h.mem hd)) (h.pec.gres_epi hb w _) s (h.gres_mask hb hu hd w)

lemma rank_aux (he : e.Valid B m.s) :
    ((v.maskedQ z B w m e U).obj (A+C)).rk =
      (v.loom A C).mult *
        ∫ x in (B.profile.piece U).hypo, e.frac ((sh).cap m) (x.1.t,x.2) ∂v.intensity.μ := by
  have l := (h.maskedPEC he hu w).lex.le
    (h.mem (B := B) (w := w) (ha.add_union hc).toPD)
  refine (Ob.rk_quot l).trans ?_
  rw [h.obj ha hc, maskedKer, Pi.sup_apply, h.events.dp he ha hc]
  exact ((h.law ha hc B w).paired.mask (Finset.Subset.refl _) he
    (h.invariant ha hc hu B w) (h.maskMass ha hc hu B w)).trans
    (congrArg (_ * ·) (v.intensity.integral_clockMeasure B hu
      (he.meas_frac (fun _ _ => (sh).meas_cap ..))))

end

variable {B : Box}

lemma rank (he : e.Valid B m.s) (hu : MeasurableSet U) (hd : D.DP (y ∪ z)) (w) :
    ((v.maskedQ z B w m e U).obj D).rk =
      (c * ∏ i ∈ y ∪ z, D.diagonal i) *
      ∫ x in (B.profile.piece U).hypo,
        e.frac (fun i => cap (D.diagonal i) (D.diagonal (m.j i))) (x.1.t,x.2) ∂v.intensity.μ := by
  have dis := h.room.disjoint
  obtain ⟨A,C,ha,hc,rfl⟩ := hd.split dis
  rw [h.rank_aux ha hc hu B w he, h.pec.mult ha hc, Finset.prod_union dis, mul_assoc c]
  have da i (hi : i ∈ y) : (A+C).diagonal i = A.diagonal i := by
    simp [hc.on.diagonal_eq_zero (Finset.disjoint_left.mp dis hi)]
  have dc i (hi : i ∈ z) : (A+C).diagonal i = C.diagonal i := by
    simp [ha.on.diagonal_eq_zero (Finset.disjoint_left.mp dis.symm hi)]
  have f : e.frac ((Shape.diag y z A C).cap m) =
      e.frac (fun i => cap ((A+C).diagonal i) ((A+C).diagonal (m.j i))) := by
    funext x
    refine he.frac_congr ?_
    intro i hi
    rw [da i (h.pairing.left hi), dc _ (h.pairing.right i hi)]
    rfl
  rw [Finset.prod_congr rfl da, Finset.prod_congr rfl dc, f]

variable [Coh.HorizontalAPI]

lemma masked (he : e.Valid B m.s) (hu : MeasurableSet U) :
    v.MaskedCuts y z c m B e U where
  pec := h.maskedPEC he hu
  preserve := h.preserve he hu
  ker := h.ker he hu
  stable := h.stable he hu
  piece := h.piece he hu
  comap := h.comap he hu
  rank := h.rank he hu
  spec_dp := h.masked_spec_dp he hu

end Panel

variable [Pen.Laws] [PairedThm.{0,1}] [Coh.HJetAPI] [Coh.HorizontalAPI]
  [VMark.JointTheory] [VMark.PECTheory]

section

variable [W.TorComplete]
  {v : PhaseV T W P G} {y z : Finset ℕ} {c K : ℝ}
  (hm : v.Masks y) (hv : v.Valid y c K) (good : ∀ p ∈ P, T.E.Good p)
  (room : VMark.Room .E y z)
include hm hv good room

lemma screen : Screen v y z c :=
  ⟨hm,hv.toActions,room,hv.jointLaw room.disjoint,hv.pec good room⟩

lemma panel {m : Pairing T.E.dyadic} (pair : m.Valid y z) (sig : m.Signed) : Panel v y z c m :=
  ⟨screen hm hv good room,hv.full.toCore,pair,sig⟩

lemma mask_law : v.MaskLaw y z c := by
  have h := screen hm hv good room
  exact {
    dp := h.dp
    dp_ker := h.dp_ker
    hom := fun hu B w => (h.extension hu B w).1
    proj := h.proj
    compl := h.compl
    inter := h.inter
    flat := h.flat
    masked := fun pair sig => (panel hm hv good room pair sig).masked
  }

end

public theorem maskTheory : MaskTheory where
  law := mask_law
  spec hm hv good room _ _ hp hd _ _ _ _ pair sig he hu :=
    (panel hm hv.toValid good room pair sig).masked_spec he hu hp hd
      (hv.spec_pec good room hp hd)

end PhaseV
end OAI.NumberTheory.BSD.RADCOM
