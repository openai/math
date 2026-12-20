module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Rebase.Packets
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.CalPair
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.JointTheory
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.MarkerAPI
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Unary.Coupon
import OAI.NumberTheory.BSD.RADCOM.Pencil.SoundProduct
import OAI.NumberTheory.BSD.RADCOM.Pencil.SoundAPI
import OAI.NumberTheory.BSD.RADCOM.C07.B.LegalAPI
import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdMap
public import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Rank

/-!
# Presenting a calibrated pair on two axes

Work on a calibration slice through a calibration width, freezing
all but one vertical axis. The vertical action can be replaced by
any presentation (agreeing on positive diagonal widths), and
the cut need only be specified on split widths. Reading this coupon
computes exactly the cross-entry of calibration.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rot

open Sheet Pen Filter
open scoped Quaternion

variable {T : Tower} {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {G : QGroup}

open HMat PhaseV Drill Cones

/-- Calibration sample, with the pair/passive splitting of the width.
We bundle the parameters (before masking), to simplify notation and
tracking smallness. -/
structure Panel (T : Tower) (y : Finset ℕ) (x : ℕ) where
  z : ℕ
  B : Box
  w : ℝ
  e : ℝ
  l : ℝ
  b : HMat ℕ
  point : HMat ℕ
  passive : b.DP (y.erase x)
  dp : point.DP ({z} ∪ {x})
  cal : CalPair y B x z e l (point+b)

namespace Panel

variable {y : Finset ℕ} {x : ℕ} (g : Panel T y x)
variable {v : PhaseV T W P G} {m : Set (Z G)} {c u d : HMat ℕ}

abbrev A := g.point + g.b
abbrev plane : Finset ℕ := {g.z} ∪ {x}

lemma sep : Disjoint ({g.z} : Finset ℕ) {x} := by simp [Ne.symm g.cal.ne]
lemma sub : g.plane ⊆ y ∪ {g.z} := by simp [plane, g.cal.mem]

lemma vert (hu : u.DP {x}) : (u+g.b).DP y := dp_add g.cal.mem hu g.passive

section
variable [T.CoreBridge]

abbrev planeQ (v : PhaseV T W P G) (m : Set (Z G)) :=
  (v.calQ g.B g.w x g.z g.e g.l m).slice g.plane g.b

abbrev cross (Y : Tests T W.N) (v : PhaseV T W P G) (m : Set (Z G)) :=
  v.calGram Y g.B g.w x g.z g.e g.l m g.A x g.z

abbrev planeSlot (v : PhaseV T W P G) :=
  (v.slot {g.z} g.B g.w).gen.slice g.plane g.b

abbrev calSlot (v : PhaseV T W P G) :=
  (v.calSlot g.B g.w x g.z g.e g.l).gen

/-- The cut on the ambient slot pair. -/
abbrev ker (v : PhaseV T W P G) (m : Set (Z G)) :=
  v.calKer g.B g.w x g.z g.e g.l m

/-- Grid: positive diagonal widths on the pair
with full width in calibration tail. -/
def grid :=
  dpDom g.plane ∩ {d : HMat ℕ | d.Width g.plane ∧
    d+g.b ∈ (Event.coneConst {x} g.e g.l).tail (y ∪ {g.z}) g.B
      (Pairing.one (Λ := T.E.dyadic) x g.z)}

/-- Vertical presentation over positive unary widths. -/
abbrev arm (v : PhaseV T W P G) := solo (gv v g.B g.w) x g.b

structure Matches (v : PhaseV T W P G) (F : Pen T W.G) : Prop where
  supp : F.supp = {x}
  dom : F.dom = dpDom {x}
  fine : F.Fine
  eqOn : (g.arm v).EqOn F (dpDom {x})

/-- Horizontal pen. -/
def hor (W : Coh) [W.Coords] :=
  ((W.marker T {g.z}).gen).over (dpDom {g.z})

def coupon (X : HMat ℕ → W.G.Cut) : Coupon T W.G :=
  ⟨g.hor W,g.grid,X⟩

/-- The calibrated cut convention is vertical-first.
For coupon calculations we want horizontal-first.
Criterion: my cut agrees on grid after swapping. -/
def Swapped (v : PhaseV T W P G) (m : Set (Z G)) (X : HMat ℕ → W.G.Cut) : Prop :=
  ∀ ⦃c u⦄, c.DP {g.z} → u.DP {x} → c+u ∈ g.grid →
    (((g.hor W).obj c).swap (v.q.gS (u+g.b) g.B g.w)).comap
      (g.ker v m ((u+g.b)+c)) = X (c+u)

end

/-- Data required for coupon readings. -/
structure Ready (v : PhaseV T W P G) (y : Finset ℕ) (K : ℝ) : Prop where
  valid : v.toVMark.Valid y 1 K
  masks : v.Masks y
  good : ∀ q ∈ P, T.E.Good q

variable {K : ℝ} {F : Pen T W.G} {X : HMat ℕ → W.G.Cut}

lemma grid_ok : Pen.Grid g.plane g.grid :=
  (dp_grid _).inter (((Event.Valid.domain g.cal.valid g.cal.pairing).slice g.sub _).grid)

lemma point_mem : g.point ∈ g.grid := ⟨g.dp,g.dp.width,g.cal.mem_tail⟩

lemma split (hd : d ∈ g.grid) : ∃ c u, c.DP {g.z} ∧ u.DP {x} ∧ d = c+u :=
  DP.split hd.1 g.sep

lemma arm_ok (h : Ready v y K) : g.Matches v (g.arm v) where
  supp := rfl
  dom := rfl
  fine := solo_fine ⟨h.valid.pd.ex.pushT _, h.valid.pd.linear.pushT _,
    h.valid.pd.supp, h.valid.pd.dom⟩ g.cal.mem g.passive
  eqOn := .refl ..

lemma match_obj (h : Ready v y K) (hf : g.Matches v F) (hu : u.DP {x}) :
    F.obj u = v.q.gS (u+g.b) g.B g.w :=
  (hf.eqOn.obj hu).symm.trans (congrArg (W.gv P _).ob (h.valid.obj (g.vert hu)))

lemma grid_cal [T.CoreBridge] (h : Ready v y K) (hd : d ∈ g.grid) :
    d + g.b ∈ (g.calSlot v).dom :=
  h.valid.event_mem hd.2.2

lemma grid_q [T.CoreBridge] (h : Ready v y K) (hd : d ∈ g.grid) (m) :
    d ∈ (g.planeQ v m).dom :=
  ⟨hd.2.1,g.grid_cal h hd⟩

variable [T.Laws] [T.Levels] [T.Bridge] [Coh.MarkerAPI]

lemma hor_supp : (g.hor W).supp = {g.z} :=
  (W.marker_pd T _).supp

lemma hor_fine : (g.hor W).Fine := by
  have h := W.marker_pd T {g.z}
  have sub : dpDom {g.z} ⊆ (W.marker T {g.z}).dom := by
    rw [h.dom]; exact dpDom_subset_pdDom
  exact (show ((W.marker T {g.z}).over _).Fine from
    ⟨h.ex.over sub (h.supp.symm ▸ unary_domain _),
      h.linear.over sub, dp_nonempty _⟩).pushT _

lemma stage (hf : g.Matches v F) (X) : (g.coupon X).Stage F where
  left := g.hor_fine
  right := hf.fine
  disjoint := by simpa [coupon,g.hor_supp,hf.supp] using g.sep
  grid := by simpa [coupon,g.hor_supp,hf.supp] using g.grid_ok
  nonempty := ⟨_,g.point_mem⟩
  subset := by
    rw [hf.dom]
    intro d hd
    obtain ⟨c,u,hc,hu,rfl⟩ := g.split hd
    exact mem_boxDom hc hu

variable [VMark.JointTheory] (h : Ready v y K)
include h

omit [Coh.MarkerAPI] in
private lemma slot_pd : (v.slot {g.z} g.B g.w).PD (y ∪ {g.z}) :=
  (h.valid.jointLaw g.cal.room.disjoint).slot_pd ..

omit [Coh.MarkerAPI] in
private lemma slot_steps : (g.planeSlot v).Lex :=
  ((g.slot_pd h).ex.pushT W.η).toLex.slice
    (show g.plane ⊆ (v.slot _ _ _).supp by rw [(g.slot_pd h).supp]; exact g.sub) _

/-- On split widths the sliced slot pencil is a joint product
(vertical first) also with the replacement vertical presentation. -/
lemma joint (hf : g.Matches v F) : (g.planeSlot v).Joint F (g.hor W) := by
  have j := ((h.valid.jointLaw g.cal.room.disjoint).slot_product g.B g.w).toJoint.pushT W.η
  have left {u} (hu : u ∈ F.dom) : u + g.b ∈ (gv v g.B g.w).dom :=
    h.valid.pd.mem (g.vert (hf.dom.subset hu)).toPD
  have right {c} (hc : c ∈ (g.hor W).dom) : c ∈ (W.marker T {g.z}).gen.dom :=
    (W.marker_pd T _).mem (DP.toPD hc)
  refine ⟨by rw [hf.supp, g.hor_supp, Finset.union_comm]; rfl,
    by rw [hf.supp, g.hor_supp]; exact g.sep.symm, ?_, ?_, ?_⟩
  · intro u c hu hc
    refine ⟨?_,?_⟩
    · rw [add_comm]
      exact (DP.add_union hc (hf.dom.subset hu)).width
    · rw [add_right_comm]
      exact j.mem (left hu) (right hc)
  · intro u c hu hc
    rw [← hf.eqOn.obj (hf.dom.subset hu), planeSlot, slice_obj, add_right_comm]
    exact j.obj (left hu) (right hc)
  · intro u u' c c' s t hu hu' hc hc' hs ht
    rw [← hf.eqOn.map (hf.dom.subset hu) (hf.dom ▸ hu') hs,
      planeSlot, slice_map, add_right_comm u, add_right_comm u']
    exact j.map (left hu) (left hu') (right hc) (right hc') (left_mem _ hs) ht

variable [PhaseV.MaskTheory] [W.TorComplete] [Laws]

omit [Coh.MarkerAPI] [PhaseV.MaskTheory] [W.TorComplete] [Laws] in
private lemma q_sub (m) : g.plane ⊆ (v.calQ g.B g.w x g.z g.e g.l m).supp :=
  (g.slot_pd h).supp.symm ▸ g.sub

lemma exhibits (hf : g.Matches v F) (hm : MeasurableSet m) (hs : g.Swapped v m X) :
    (g.coupon X).Exhibits F (g.planeQ v m) := by
  have st := g.stage hf X
  have j := g.joint h hf
  obtain ⟨a, iso, formula⟩ : ∃ a,
      ((g.coupon X).pair F).IsoOn (g.planeSlot v) a g.grid ∧
      ∀ ⦃c u⦄, c ∈ (g.hor W).dom → u ∈ F.dom →
        a (c+u) = ((g.hor W).obj c).swap (F.obj u) := by
    obtain ⟨iso,f⟩ := st.product.toJoint.swap j st.prod.lex (g.slot_steps h)
      st.left.board st.right.board
    have sub : g.grid ⊆ (g.planeSlot v).dom := by
      intro d hd
      obtain ⟨c,hc,u,hu,rfl⟩ := st.subset hd
      rw [add_comm]
      exact j.mem hu hc
    exact ⟨_,(iso.mono (Set.subset_inter st.subset_prod sub)).of_eqOn
      ⟨fun _ => rfl, fun _ _ _ => rfl⟩ (.refl ..), f⟩
  let f := (g.calSlot v).proj (g.ker v m)
  have p : (g.calSlot v).Presents _ _ f :=
    (g.cal.flat h.valid h.masks h.good hm g.w).presents
  have q : (g.planeSlot v).HomOn (g.planeQ v m) (fun d => f (d+g.b)) g.grid :=
    ⟨fun hd => p.on (g.grid_cal h hd),
     fun hd hd' ht => p.natural (g.grid_cal h hd) (g.grid_cal h hd') (left_mem _ ht)⟩
  refine ⟨(g.cal.fine h.valid h.masks h.good hm g.w).slice (g.q_sub h _)
      ⟨_,g.grid_q h g.point_mem _⟩,
    by rw [coupon,hf.supp,g.hor_supp]; rfl, fun _ hd => g.grid_q h hd _, _,
    q.comp iso.toHomOn, ?_, ?_⟩
  · intro d hd
    exact (p.epi (g.grid_cal h hd)).comp (iso.isIso hd).epi
      ((iso.tgt hd).trans (q.src hd).symm)
  · intro d hd
    rw [Arr.ker_comp ((iso.tgt hd).trans (q.src hd).symm), p.ker (g.grid_cal h hd)]
    obtain ⟨c,u,hc,hu,rfl⟩ := g.split hd
    rw [formula hc (by rw [hf.dom]; exact hu), g.match_obj h hf hu,
      show c+u+g.b=u+g.b+c by abel]
    exact hs hc hu hd

lemma read [Eul.GramTheory] {Y : Tests T W.N} (hy : Y.g.Good) (hf : g.Matches v F)
    (hm : MeasurableSet m) (hs : g.Swapped v m X) :
    (g.coupon X).gram Y.g F g.point x g.z = g.cross Y v m := by
  rw [(g.exhibits h hf hm hs).gram (g.stage hf X) hy.valid, planeQ,
    hy.gram_slice (g.cal.fine h.valid h.masks h.good hm g.w) (g.q_sub h _)
      ⟨_,g.grid_q h g.point_mem _⟩ g.dp.on, onSet_apply]
  simp [plane]

end Panel
end OAI.NumberTheory.BSD.RADCOM.Rot
