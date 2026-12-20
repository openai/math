module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.MaskPEC
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.JointTheory
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Masks.Split
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Core
import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.SplitDP
import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Operations
import OAI.NumberTheory.BSD.RADCOM.Pencil.SoundAPI
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Bundle
import OAI.NumberTheory.BSD.RADCOM.Pencil.HomBox
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Rectangle
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.LawMap

/-!
# Mask action on slot pens

On split DP widths, the tensor of a mask with the horizontal
identity. Extend to all PD widths by naturality. Prove projector
identities, restriction compatibility and specializability.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.PhaseV
open Sheet Cones

set_option linter.unusedSectionVars false

variable {T : Tower} [T.Laws] [T.Levels] [T.Bridge] {W : Coh} [W.Coords]
  {P : GoodSet} [W.RRegular P] {G : QGroup}

/-- MaskTheory proof context. -/
structure Screen (v : PhaseV T W P G) (y z : Finset ℕ) (c : ℝ) : Prop where
  masks : v.Masks y
  actions : v.Actions y
  room : VMark.Room .E y z
  joint : v.JointLaw y z
  pec : v.PECLaw y z c

namespace Screen

variable [Pen.Laws]
  {v : PhaseV T W P G} {y z : Finset ℕ} {c : ℝ} (h : Screen v y z c)
  {A C D : HMat ℕ} {m n : Set (Z G)}

include h

lemma vy : v.y = y := h.actions.pd.supp

lemma ex (B w) : (v.slot z B w).gen.Ex :=
  (h.joint.slot_pd B w).ex.gen

lemma mem {B w} (hd : D.PD (y ∪ z)) : D ∈ (v.slot z B w).dom :=
  (h.joint.slot_pd B w).mem hd

lemma pd {B w} (hd : D ∈ (v.slot z B w).dom) : D.PD (y ∪ z) := by
  rwa [(h.joint.slot_pd B w).dom] at hd

lemma sub (B w) : Pen.dpDom (y ∪ z) ⊆ (v.slot z B w).dom :=
  fun _ hd => h.mem (HMat.DP.toPD hd)

lemma co (B w) : Pen.Cofinal (v.slot z B w).gen.supp (Pen.dpDom (y ∪ z)) := by
  rw [Pen.gen_supp, (h.joint.slot_pd B w).supp]; exact Pen.dp_cofinal _

local notation "hor" M:arg => W.η.ob (W.horiz T.E M)

lemma obj (ha : A.DP y) (hc : C.DP z) (B w) :
    (v.slot z B w).gen.obj (A+C) = v.q.gS A B w * hor C := by
  rw [Pen.gen_obj, h.pec.obj_dp ha hc]
  exact W.η.ob_mulT ..

lemma vert (ha : A.DP y) (B w) :
    (v.vertical B w).gen.obj A = v.q.gS A B w :=
  congrArg (W.gv P (.slot B w)).ob (h.actions.obj ha)

omit h in
lemma mul_comm_sq {C : Sheet} [C.Tensor] {X Y U V : C.Ob} {p q f g : C.Arr}
    (hp : p :ₒ X ⟶ X) (hq : q :ₒ Y ⟶ Y)
    (hf : f :ₒ X ⟶ Y) (hg : g :ₒ U ⟶ V) (e : q ⊚ f = f ⊚ p) :
    (q * V.id) ⊚ (f*g) = (f*g) ⊚ (p * U.id) := by
  rwₒ [← Arr.comp_mul_comp, ← Arr.comp_mul_comp, Arr.id_comp, Arr.comp_id, e]

lemma box (hm : MeasurableSet m) (B w) :
    (v.slot z B w).gen.HomBox (v.slot z B w).gen
      (fun A C => v.proj A B w m * (hor C).id) (Pen.dpDom y) (Pen.dpDom z) := by
  apply Pen.HomBox.of_mul
  · intro A C ha hc
    rw [h.obj ha hc]
    exact (v.proj_on ..).mul ⟨rfl,rfl⟩
  intro A A' C C' s t ha ha' hc hc' hs ht
  have j : (v.slot z B w).gen.Product (v.vertical B w).gen (W.marker T z).gen :=
    (h.joint.slot_product B w).pushT W.η
  have my {A : HMat ℕ} (ha : A.DP y) := h.actions.pd.mem ha.toPD
  rw [j.map (my ha) (my ha') (HMat.DP.toPD hc) (HMat.DP.toPD hc') hs ht]
  symm
  have hf := (v.vertical B w).gen.map_on A A' s
  rw [h.vert ha, h.vert ha'] at hf
  exact mul_comm_sq (v.proj_on ..) (v.proj_on ..) hf
    ((W.marker T z).gen.map_on ..) (h.masks.proj_map ha ha' hs B w hm)

lemma extension (hm : MeasurableSet m) (B w) :
    (v.slot z B w).gen.Hom (v.slot z B w).gen (v.mask z B w m) ∧
    Set.EqOn (v.mask z B w m)
      (splitDP y z (fun A C => v.proj A B w m * (hor C).id)) (Pen.dpDom (y ∪ z)) := by
  rw [mask, h.vy]
  have e := h.ex B w
  exact ((h.box hm B w).splitDP h.room.disjoint e.toAct e.toAct
      (by rw [Set.inter_self]; exact h.sub B w)).extend e.toAct e.toLex
    (by rw [Set.inter_self]; exact h.sub B w) (h.co B w)

lemma dp (ha : A.DP y) (hc : C.DP z) (hm : MeasurableSet m) (B w) :
    v.mask z B w m (A+C) = v.proj A B w m * (hor C).id :=
  ((h.extension hm B w).2 (ha.add_union hc)).trans (splitDP_add _ h.room.disjoint ha hc)

lemma dp_ker (ha : A.DP y) (hc : C.DP z) (hm : MeasurableSet m) (B w) :
    v.maskKer z B w m (A+C) = (v.proj A B w m).ker * (hor C).full := by
  rw [maskKer, h.dp ha hc hm, Arr.ker_mul_id]

lemma hom (hm : MeasurableSet m) (B w) :
    (v.slot z B w).gen.HomOn (v.slot z B w).gen (v.mask z B w m) (v.slot z B w).dom := by
  have e := (h.extension hm B w).1
  rw [Pen.Hom, Set.inter_self] at e
  exact e

lemma propagate {B B' w a b}
    (p : (v.slot z B w).gen.HomOn (v.slot z B' w).gen a (v.slot z B w).dom)
    (q : (v.slot z B w).gen.HomOn (v.slot z B' w).gen b (v.slot z B w).dom)
    (hd : D.PD (y ∪ z))
    (e : ∀ {A C : HMat ℕ}, A.DP y → C.DP z → a (A+C) = b (A+C)) :
    a D = b D := by
  apply p.eq_of_cofinal q (h.ex B' w).toLex (Set.Subset.refl _)
    (h.sub B w) (h.co B' w) _ (h.mem hd)
  intro H hr
  obtain ⟨_,_,ha,hc,rfl⟩ := HMat.DP.split hr h.room.disjoint
  exact e ha hc

lemma inter (hm : MeasurableSet m) (hn : MeasurableSet n) (hd : D.PD (y ∪ z)) (B w) :
    v.mask z B w (m ∩ n) D = v.mask z B w m D ⊚ v.mask z B w n D := by
  apply h.propagate (h.hom (hm.inter hn) B w) ((h.hom hm B w).comp (h.hom hn B w)) hd
  intro A C ha hc
  rw [h.dp ha hc (hm.inter hn), h.dp ha hc hm, h.dp ha hc hn]
  have e := (h.masks.phase ha).proj_inter B w hm hn
  rw [phase_proj] at e
  have := v.proj_on A B w m
  have := v.proj_on A B w n
  rwₒ [← Arr.comp_mul_comp, Arr.id_comp, e]

lemma compl (hm : MeasurableSet m) (hd : D.PD (y ∪ z)) (B w) :
    v.mask z B w mᶜ D = ((v.slot z B w).gen.obj D).id - v.mask z B w m D := by
  apply h.propagate (h.hom hm.compl B w)
    ((Pen.HomOn.refl ..).subArr (h.hom hm B w)) hd
  intro A C ha hc
  rw [h.dp ha hc hm.compl, Pen.id, h.obj ha hc, h.dp ha hc hm]
  have e : v.proj A B w mᶜ = (v.q.gS A B w).id - v.proj A B w m :=
    (h.masks.phase ha).proj_compl B w hm
  have := v.proj_on A B w m
  rwₒ [e, Arr.sub_mul_arr, Ob.id_mul]

lemma proj (hm : MeasurableSet m) (hd : D.PD (y ∪ z)) (B w) :
    (v.mask z B w m D).Proj ((v.slot z B w).gen.obj D) where
  toOn := (h.hom hm B w).on (h.mem hd)
  idem := by rw [← h.inter hm hm hd, Set.inter_self]

lemma projector (hm : MeasurableSet m) (B w) {D} (hd : D ∈ (v.slot z B w).dom) :
    (v.mask z B w m D).Proj ((v.slot z B w).gen.obj D) :=
  h.proj hm (h.pd hd) B w

lemma flat (hm : MeasurableSet m) (B w) :
    (v.slot z B w).gen.FlatCut (v.maskKer z B w m) :=
  (h.hom hm B w).flatCut_ker_proj (h.ex B w) (h.projector hm B w)

lemma gres_hom {B B' : Box} (hb : B' ≤ B) (w) :
    (v.slot z B w).gen.HomOn (v.slot z B' w).gen (v.gres z B B' w) (v.slot z B w).dom :=
  (h.pec.gres_hom hb w).mono (fun _ a => ⟨a,a⟩)

lemma gres_dp (ha : A.DP y) (hc : C.DP z) (B B' w) :
    v.gres z B B' w (A+C) = W.η.arr ((v.q.rf A).res B B' w) * (hor C).id := by
  rw [VMark.gres, VMark.res, h.pec.rf_dp ha hc, Table.res_right, W.η.arr_mulT, W.η.arr_idT]

lemma gres_mask {B B' : Box} (hb : B' ≤ B) (hm : MeasurableSet m) (hd : D.PD (y ∪ z)) (w) :
    v.mask z B' w m D ⊚ v.gres z B B' w D = v.gres z B B' w D ⊚ v.mask z B w m D := by
  apply h.propagate (B := B) ((h.hom hm B' w).comp (h.gres_hom hb w))
    ((h.gres_hom hb w).comp (h.hom hm B w)) hd
  intro A C ha hc
  rw [h.dp ha hc hm, h.dp ha hc hm, h.gres_dp ha hc]
  exact mul_comm_sq (v.proj_on ..) (v.proj_on ..)
    (W.η.arr_on ((h.masks.phase ha).rf.valid (SlotE.res B B' w))) ⟨rfl,rfl⟩
    ((h.masks.phase ha).proj_res B B' w hm)

variable [Coh.HorizontalAPI] {p : Nat.Primes} {d : ℝ}

lemma spec_dp (ha : A.DP y) (hc : C.DP z) (hm : MeasurableSet m)
    (hp : p ∈ P) (hd : 0 ≤ d) (B w) :
    (W.place p).Specializes d ((v.slot z B w).obj (A+C)) ((v.slot z B w).obj (A+C))
      (v.mask z B w m (A+C))
      ((v.phase A).loc p d B w m * ((W.place p).red d (W.horiz T.E C)).id) := by
  rw [h.dp ha hc hm, h.pec.obj_dp ha hc]
  exact ((h.masks.phase ha).specializes hp hd B w hm).mul_red_id
    (W.extended _) (W.neutral_horiz _ hc.toPD).bundle

lemma spec (hm : MeasurableSet m) (hp : p ∈ P) (hd : 0 ≤ d) (B w)
    {D} (hD : D ∈ (v.slot z B w).dom) :
    (W.place p).Specializable d ((v.slot z B w).obj D) ((v.slot z B w).obj D)
      (v.mask z B w m D) := by
  apply (h.hom hm B w).specializable_of_cofinal (h.joint.slot_pd B w).ex
    (v.slot_bun ..) (W.extended _) (h.co B w) (h.sub B w) _ hD
  intro M hM
  obtain ⟨_,_,ha,hc,rfl⟩ := HMat.DP.split hM h.room.disjoint
  exact (h.spec_dp ha hc hm hp hd B w).specializable

end Screen
end OAI.NumberTheory.BSD.RADCOM.PhaseV
