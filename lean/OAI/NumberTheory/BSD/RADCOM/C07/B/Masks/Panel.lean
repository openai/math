module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Masks.Action
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Paired
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.HJetAPI
import OAI.NumberTheory.BSD.RADCOM.C07.A.PairedBasic
import OAI.NumberTheory.BSD.RADCOM.C07.A.BandStable
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Sheet
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Extend
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Grid
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg
import OAI.NumberTheory.BSD.RADCOM.Pencil.Wall.WallPD

/-!
# Masked events

The mask preserves packets, hence rectangles and events;
its kernel is an invariant mask in the sense of the paired theorem.
Thus masked events are PECs, including specialization PECs
if given specialization PECs before masking.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.PhaseV
open Cones Sheet

set_option linter.unusedSectionVars false

variable {T : Tower} [T.Laws] [T.Levels] [T.Bridge] {W : Coh} [W.Coords]
  {P : GoodSet} [W.RRegular P] {G : QGroup}

/-- Context including a signed pairing. -/
structure Panel (v : PhaseV T W P G) (y z : Finset ℕ) (c : ℝ)
    (m : Pairing T.E.dyadic) : Prop extends Screen v y z c where
  core : v.q.Core y c
  pairing : m.Valid y z
  signed : m.Signed

namespace Panel

private lemma map_ker {C : Sheet} {f p q : C.Arr} {X Y : C.Ob}
    (hf : f :ₒ X ⟶ Y) (hp : p :ₒ X ⟶ X) (hq : q :ₒ Y ⟶ Y)
    (e : q ⊚ f = f ⊚ p) :
    p.map f.ker ≤ f.ker := by
  rwₒ [Arr.map_le_iff_le_comap, ← Arr.ker_comp, ← e, Arr.ker_comp]
  exact f.comap_mono bot_le

variable [Pen.Laws] [PairedThm.{0,1}] [Coh.HJetAPI]
  {v : PhaseV T W P G} {y z : Finset ℕ} {c : ℝ} {m : Pairing T.E.dyadic}
  (h : Panel v y z c m)
  {A C D : HMat ℕ} {U : Set (Z G)} {e : Event}

include h

lemma events : v.EventCuts y z c m :=
  h.pec.events h.pairing h.signed

section

variable (ha : A.DP y) (hc : C.DP z) (hu : MeasurableSet U) (B : Box) (w : ℝ)

local notation "net" => Loom.net (v.loom A C) B w
local notation "X" => W.η.ob (Loom.obj (v.loom A C) B w)
local notation "M" => v.mask z B w U (A+C)
local notation "sh" => Shape.diag y z A C

include ha hc

lemma obj : (v.slot z B w).gen.obj (A+C) = X :=
  congrArg W.η.ob (h.pec.obj_dp ha hc B w)

lemma law : (net).Law B sh OAI.NumberTheory.HeckeWeil.AR.len (v.loom A C).mult m :=
  (h.pec.loom ha hc h.pairing h.signed).generic B w

lemma box (b) : (net).box b = (v.gres z B b w (A+C)).ker := by
  rw [h.gres_dp ha hc, Arr.ker_mul_id]; rfl

include hu

lemma on : M :ₒ X ⟶ X := by
  rw [← h.obj ha hc]
  exact (h.proj hu (ha.add_union hc).toPD B w).toOn

lemma pbox {b} (hb : b ≤ B) :
    (M).map ((net).box b) ≤ (net).box b := by
  rw [h.box ha hc]
  have hd := (ha.add_union hc).toPD
  exact map_ker ((h.gres_hom hb w).on (h.mem hd)) (h.proj hu hd B w).toOn
    (h.proj hu hd b w).toOn (h.gres_mask hb hu hd w)

private lemma py {i} (hi : i ∈ y) (g d) :
    (M).map ((net).y i g d) ≤ (net).y i g d := by
  rw [h.dp ha hc hu]
  have r : v.q.axes A i B w g d ≤ (v.proj A B w U).src.full := by
    rw [src_proj]; exact h.core.le ha.wallPD.valid (.axis hi) ..
  exact (Arr.map_mul_id r le_rfl).le.trans
    (mul_le_mul' (h.masks.proj_packet ha B w hu hi g d) le_rfl)

private lemma pz {i} (hi : i ∈ z) (g d) :
    (M).map ((net).z i g d) ≤ (net).z i g d := by
  rw [h.dp ha hc hu]
  have r : (v.q.gS A B w).full ≤ (v.proj A B w U).src.full := by rw [src_proj]
  have j : W.hdy T.E .E C i g d ≤ (W.η.ob (W.horiz T.E C)).full :=
    W.hjet_le T.E hc hi (h.room.color hi) g d
  have k : (v.proj A B w U).map (v.q.gS A B w).full ≤ (v.q.gS A B w).full := by
    exact (Arr.map_le_full ..).trans (by rw [tgt_proj])
  exact (Arr.map_mul_id r j).le.trans (mul_le_mul' k le_rfl)

lemma invariant : (net).Invariant B sh m m.s (M).ker := by
  have l := h.law ha hc B w
  have o := h.on ha hc hu B w
  have hb {b} (hb : b ≤ B) := h.pbox ha hc hu B w hb
  refine ⟨⟨⟨bot_le, show (M).ker ≤ (X).full by wt⟩, ?_⟩, ?_, ?_⟩
  · intro L R hlr
    have k := l.grid.compl hlr
    exact SplitMap.comap_splits ⟨o,k,k,hb hlr.left,hb hlr.right⟩ k.splits_lo
  · intro i hi
    have hi := l.pairing.left hi
    have f := l.fan_y hi
    exact FanMap.ker_stable ⟨o,f,f,h.py ha hc hu B w hi⟩
  · intro i hi
    have hi := l.pairing.right _ hi
    have f := l.fan_z hi
    exact FanMap.ker_stable ⟨o,f,f,h.pz ha hc hu B w hi⟩

omit h ha hc hu in
private lemma pfjoin {S : Sheet} {p : S.Arr} {b : S.Cut} {s : Finset ℕ} {x : ℕ → S.Cut}
    (hb : p.map b ≤ b) (hx : ∀ i ∈ s, p.map (x i) ≤ x i) :
    p.map (fjoin b s x) ≤ fjoin b s x := by
  induction s using Finset.induction_on with
  | empty => exact hb
  | @insert i s hi ih =>
    rw [fjoin_insert, Arr.map_sup]
    exact sup_le_sup (hx i (Finset.mem_insert_self ..))
      (ih fun j hj => hx j (Finset.mem_insert_of_mem hj))

private lemma prect {r : Grant T.E.dyadic} (hb : r.b ≤ B) :
    (M).map ((net).rect m m.s r) ≤ (net).rect m m.s r := by
  refine pfjoin (h.pbox ha hc hu B w hb) ?_
  intro i hi
  rw [Arr.map_sup]
  exact sup_le_sup (h.py ha hc hu B w (h.pairing.left hi) _ _)
    (h.pz ha hc hu B w (h.pairing.right _ hi) _ _)

private lemma pdp (he : e.Valid B m.s) :
    (M).map (v.eventKer z B w m e (A+C)) ≤ v.eventKer z B w m e (A+C) := by
  rw [h.events.dp he ha hc]
  have l := h.law ha hc B w
  refine l.le_event (Finset.Subset.refl _) he ?_ fun r hr => ?_
  · exact (Arr.map_le_full ..).trans (((h.on ha hc hu B w).tgt) ▸ le_rfl)
  exact ((M).map_mono (l.event_le_rect (Finset.Subset.refl _) he hr)).trans
    (h.prect ha hc hu B w hr.1.sub)

end

variable {B : Box}

lemma preserve' (he : e.Valid B m.s) (hu : MeasurableSet U) (w)
    {D} (hd : D ∈ (v.slot z B w).dom) :
    (v.mask z B w U D).map (v.eventKer z B w m e D) ≤ v.eventKer z B w m e D := by
  have j := (h.events.pec he w).lex
  refine (h.hom hu B w).map_le_cofinal j.toStable j (h.ex B w).toDomain
    (Set.Subset.refl _) (h.sub B w) (h.co B w) ?_ D hd
  intro R hr
  obtain ⟨_,_,ha,hc,rfl⟩ := HMat.DP.split hr h.room.disjoint
  exact h.pdp ha hc hu B w he

variable (he : e.Valid B m.s) (hu : MeasurableSet U)
include he hu

lemma preserve (hd : D.PD (y ∪ z)) (w) :
    (v.mask z B w U D).map (v.eventKer z B w m e D) ≤ v.eventKer z B w m e D :=
  h.preserve' he hu w (h.mem hd)

omit hu in
lemma event_le (hd : D.PD (y ∪ z)) (w) :
    v.eventKer z B w m e D ≤ ((v.slot z B w).gen.obj D).full :=
  (h.events.pec he w).lex.le (h.mem (B := B) (w := w) hd)

lemma maskedPEC (w) :
    (v.slot z B w).PEC (e.tail (v.y ∪ z) B m) (v.maskedKer z B w m e U) :=
  (h.events.pec he w).sup_ker_proj (h.hom hu B w) (h.projector hu B w) (h.preserve' he hu w)

lemma ker (hd : D.PD (y ∪ z)) (w) :
    v.maskedKer z B w m e U D =
      (v.mask z B w U D).comap (v.eventKer z B w m e D) :=
  ((h.proj hu hd B w).comap_eq_sup_ker (h.event_le he hd w) (h.preserve he hu hd w)).symm

lemma stable {S} (hs : MeasurableSet S) (hd : D.PD (y ∪ z)) (w) :
    (v.mask z B w S D).map (v.maskedKer z B w m e U D) ≤ v.maskedKer z B w m e U D := by
  have pu := h.proj hu hd B w
  have ps := h.proj hs hd B w
  rw [maskedKer, Pi.sup_apply, Arr.map_sup]
  refine sup_le_sup (h.preserve he hs hd w)
    (map_ker pu.toOn ps.toOn ps.toOn ?_)
  rw [← h.inter hu hs hd, ← h.inter hs hu hd, Set.inter_comm]

lemma piece {S} (hs : MeasurableSet S) (hd : D.PD (y ∪ z)) (w) :
    (v.mask z B w S D).comap (v.maskedKer z B w m e U D) =
      v.maskedKer z B w m e (U ∩ S) D := by
  have pu := h.proj hu hd B w
  have ps := h.proj hs hd B w
  rwₒ [h.ker he hu hd, h.ker he (hu.inter hs) hd, h.inter hu hs hd, Arr.comap_comp]

lemma comap {b} (hb : b ≤ B) (he' : e.Valid b m.s) (hd : D.PD (y ∪ z)) (w) :
    (v.gres z B b w D).comap (v.maskedKer z b w m e U D) =
      v.maskedKer z B w m (.inf e (Event.box b)) U D := by
  have pb := h.proj hu hd b w
  have pu := h.proj hu hd B w
  have f := (h.gres_hom hb w).on (h.mem hd)
  rwₒ [h.ker he' hu hd, ← Arr.comap_comp, h.gres_mask hb hu hd, Arr.comap_comp,
    h.events.comap he hb he' hd]
  exact (h.ker (he.inf (Event.valid_box.mpr hb)) hu hd w).symm

variable [Coh.HorizontalAPI] {p : Nat.Primes} {d : ℝ}

lemma masked_spec_dp (ha : A.DP y) (hc : C.DP z) (hp : p ∈ P) (hd : 0 ≤ d) (w) :
    (v.slot z B w).spec (W.place p) d (v.maskedKer z B w m e U) (A+C) =
      ((v.phase A).loc p d B w U * ((W.place p).red d (W.horiz T.E C)).id).comap
        (((v.loom A C).locNet B w p d).event B m e) := by
  rw [← h.events.spec_dp he ha hc hp hd]
  have ht := (ha.add_union hc).toPD
  exact (h.spec_dp ha hc hu hp hd B w).spec_sup_ker (W.extended _) (h.proj hu ht B w)
    (h.event_le he ht w) (h.preserve he hu ht w)

lemma masked_spec (hp : p ∈ P) (hd : 0 ≤ d) (s : v.SpecPECLaw y z p d) (w) :
    (v.slot z B w).SpecPEC (e.tail (v.y ∪ z) B m)
      (v.maskedKer z B w m e U) (W.place p) d :=
  (s.event h.pairing h.signed he w).sup_ker_proj (h.events.pec he w)
    (h.hom hu B w) (h.projector hu B w) (h.preserve' he hu w)
    (W.extended _) (h.spec hu hp hd B w)

end Panel
end OAI.NumberTheory.BSD.RADCOM.PhaseV
