module

public import OAI.NumberTheory.BSD.C06.Orient.Geometry
public import OAI.NumberTheory.BSD.C06.Orient.SplitInto
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import OAI.NumberTheory.BSD.Prob.Label.Ops
import OAI.NumberTheory.BSD.C06.Orient.Events
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat
import OAI.NumberTheory.BSD.C06.Split.MulRel

/-!
# Orienting a live frame

At this stage we only need Euler labels of arities 1–3 with
the face relations; the conditioning predicate can be left abstract.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C06.Orient.Path

open ShaFiniteness ShaFiniteness.Stage MeasureTheory

variable {S T : RankStage} {A : S.C.Obj}

@[expose] public section

/-- Single-copy face. -/
def proj (b : Bool) (y : Frame.Good Bool) : Frame.Good Unit :=
  y.res (fun _ => b)

/-- Two-copy face. -/
def face (i j : Fin 3) (z : Frame.Good (Fin 3)) : Frame.Good Bool :=
  z.res (fun b => if b then j else i)

structure Pairing (r : ℝ) (x : Label A.Cut (Frame.Good Unit))
    (y : Label (A ⊗ₒ A).Cut (Frame.Good Bool)) : Prop where
  lt : r < 1
  pos : 0 < A.vol
  live : ∀ᵐ F ∂x.mass, F.Live r ()
  left : x.left A = y.map (proj false)
  right : x.right A = y.map (proj true)

def Trio (y : Label (A ⊗ₒ A).Cut (Frame.Good Bool)) : Prop :=
  ∃ z : Label ((A ⊗ₒ A) ⊗ₒ A).Cut (Frame.Good (Fin 3)),
    y.edge12 A = z.map (face 0 1) ∧
    y.edge23 A = z.map (face 1 2) ∧
    y.edge13 A = z.map (face 0 2)

/-- Admissibility predicate for conditioning. -/
structure Policy (x : Label A.Cut (Frame.Good Unit))
    (y : Label (A ⊗ₒ A).Cut (Frame.Good Bool))
    (ok : Cell (A ⊗ₒ A).Cut → Prop) : Prop where
  closed : Cell.Closed ok
  ok_y : y.All ok
  ok_right (p : Cell A.Cut) : ok (p.right A)
  comm (p : Cell A.Cut) : ok (p.left A) → ∀ U, (x.cell U).Comm p

def square (p : Cell A.Cut) : Cell (A ⊗ₒ A).Cut :=
  (p.left A).meet (p.right A)

/-- Under any admissibility policy we can condition a positive cell on which
mixed inequalities hold (measured on the external square). -/
def Aligned (r : ℝ) (x : Label A.Cut (Frame.Good Unit))
    (y : Label (A ⊗ₒ A).Cut (Frame.Good Bool)) : Prop :=
  ∀ ok, Policy x y ok → ∀ ε : ℝ, 0 < ε →
    ∃ p : Cell A.Cut, ok (p.left A) ∧ 0 < HeckeWeil.AR.len p.yes ∧
      square p ≤ y.cell {F | F.Mixed r ε false true}

end

variable {r : ℝ} {x : Label A.Cut (Frame.Good Unit)}
  {y : Label (A ⊗ₒ A).Cut (Frame.Good Bool)}

section rotate

lemma mproj (b) : Measurable (proj b) :=
  (Frame.Good.continuous_res _).measurable

lemma mface (i j) : Measurable (face i j) :=
  (Frame.Good.continuous_res _).measurable

lemma Pairing.transport (h : Pairing r x y) (f : S.Map T) :
    Pairing r (f.F.label x) (((f.F.root A).tens (f.F.root A)).label y) := by
  let l := f.F.root A
  have hx := x.rel_functor f.F
  have hy := (l.tens l).rel_label y
  refine ⟨h.lt, by rw [AddFun.vol_obj]; exact h.pos, ?_, ?_, ?_⟩
  · rw [hx.mass]; exact h.live
  · exact (hx.left l).unique (h.left ▸ hy.map (mproj false))
  · exact (hx.right l).unique (h.right ▸ hy.map (mproj true))

lemma Pairing.live₂ (h : Pairing r x y) (b : Bool) :
    ∀ᵐ F ∂y.mass, F.Live r b := by
  have hx : ∀ᵐ F ∂(y.map (proj b)).mass, F.Live r () := by
    cases b
    · rw [← h.left]
      exact (x.push_left A).ac h.live
    · rw [← h.right]
      exact (x.push_right A).ac h.live
  simpa only [proj, Frame.Good.live_res] using y.of_ae_map (mproj b).aemeasurable hx

variable {z : Label ((A ⊗ₒ A) ⊗ₒ A).Cut (Frame.Good (Fin 3))}

lemma Pairing.live₃ (h : Pairing r x y)
    (h₁ : y.edge12 A = z.map (face 0 1)) (h₂ : y.edge23 A = z.map (face 1 2)) :
    ∀ᵐ F ∂z.mass, F.Live r 0 ∧ F.Live r 1 ∧ F.Live r 2 := by
  have ht (b : Bool) : ∀ᵐ F ∂(z.map (face 0 1)).mass, F.Live r b := by
    rw [← h₁]; exact (y.push_left A).ac (h.live₂ b)
  have hr : ∀ᵐ F ∂(z.map (face 1 2)).mass, F.Live r true := by
    rw [← h₂, Label.edge23, Label.mass_iso]
    exact (y.push_right A).ac (h.live₂ true)
  filter_upwards [z.of_ae_map (mface ..).aemeasurable (ht false),
    z.of_ae_map (mface ..).aemeasurable (ht true), z.of_ae_map (mface ..).aemeasurable hr]
    with F hf hg hh
  simp only [face, Frame.Good.live_res] at *
  exact ⟨hf,hg,hh⟩

variable [TableKit]

def d (F : Frame.Good Bool) : Rot := F.rot false true

lemma md : Measurable d := Frame.Good.measurable_rot ..

def cocycle (y : Label (A ⊗ₒ A).Cut (Frame.Good Bool)) : Label (A ⊗ₒ A).Cut Rot :=
  y.map d

lemma cocycle_transport (f : S.Map T) :
    ((f.F.root A).tens (f.F.root A)).label (cocycle y) =
      cocycle (((f.F.root A).tens (f.F.root A)).label y) :=
  (((f.F.root A).tens (f.F.root A)).rel_label y).map md

lemma d12 : (cocycle y).edge12 A = (y.edge12 A).map d :=
  ((y.map d).rel_left A).unique ((y.rel_left A).map md)

lemma d23 : (cocycle y).edge23 A = (y.edge23 A).map d := by
  have hr : (cocycle y).right A = (y.right A).map d :=
    ((y.map d).rel_right A).unique ((y.rel_right A).map md)
  unfold Label.edge23
  rw [hr]
  exact (Label.rel_iso ..).unique ((Label.rel_iso ..).map md)

lemma d13 : (cocycle y).edge13 A = (y.edge13 A).map d := by
  unfold Label.edge13
  rw [d23]
  exact (Label.rel_iso ..).unique ((Label.rel_iso ..).map md)

lemma dmap (i j : Fin 3) : (z.map (face i j)).map d = z.map (fun F => F.rot i j) := by
  rw [Label.map_map _ md (mface ..)]
  simp [Function.comp_def, d, face]

lemma cocycle_ok (h : Pairing r x y) (trio : Trio y) :
    (cocycle y).IsCocycle := by
  obtain ⟨z,h₁,h₂,h₃⟩ := trio
  rw [Label.IsCocycle, Label.Triangle, d12, d23, d13, h₁,h₂,h₃, dmap,dmap,dmap]
  refine (z.has_map (Frame.Good.measurable_rot ..)).mulRel
    (z.has_map (Frame.Good.measurable_rot ..)) (z.has_map (Frame.Good.measurable_rot ..)) ?_
  filter_upwards [h.live₃ h₁ h₂] with F hf
  exact Frame.Good.triangle h.lt.le hf.1 hf.2.1 hf.2.2

end rotate

section integral

open HeckeWeil.AR Frame.Good

lemma len_square (p : Cell A.Cut) :
    len (square p).yes = len p.yes ^ 2 := by
  rw [square, (p.comm_left_right p).yes_meet, Cell.yes_left_inf_yes_right, sq, Obj.Cut.len_tens]

public lemma estimates [Frame.GoodCompact] (p : Cell A.Cut) {ε : ℝ}
    (h : y.Preserves (square p).yes)
    (hp : square p ≤ y.cell {F | F.Mixed r ε false true}) (c : Color) :
    (len p.yes ^ 2 * (1 - ε) ≤
      ∫ F, F.traceTest c false true ∂(y.massOn (square p).yes)) ∧
    (∫ F, F.phaseTest false true ∂(y.massOn (square p).yes)) ≤ len p.yes ^ 2 * r := by
  let μ := y.massOn (square p).yes
  let t := {F : Frame.Good Bool | F.Mixed r ε false true}
  have ht : MeasurableSet t :=
    (measurableSet_le measurable_const (continuous_traceTest ..).measurable).inter
      ((measurableSet_le measurable_const (continuous_traceTest ..).measurable).inter
       (measurableSet_le (continuous_phaseTest ..).measurable measurable_const))
  have ha : ∀ᵐ F ∂μ, F.Mixed r ε false true := by
    have he : μ = μ.restrict t := by
      unfold μ
      rw [← h.massOn_inf_ev, inf_eq_left.mpr (show _ ≤ y.ev t from hp.1)]
    rw [he]
    exact ae_restrict_mem ht
  have hc (b : ℝ) : (∫ _, b ∂μ) = len p.yes ^ 2 * b := by
    rw [integral_const, h.massOn_real, Label.ev_univ, inf_top_eq, len_square, smul_eq_mul]
  rw [← hc, ← hc]
  constructor
  · apply integral_mono_ae (integrable_const _)
      ((continuous_traceTest ..).integrable_of_hasCompactSupport (.of_compactSpace _))
    filter_upwards [ha] with F hF
    cases c
    · exact hF.1
    · exact hF.2.1
  · exact integral_mono_ae
      ((continuous_phaseTest ..).integrable_of_hasCompactSupport (.of_compactSpace _))
      (integrable_const _) (ha.mono fun _ hF => hF.2.2)

end integral

section condition

lemma square_left {p q : Cell A.Cut} (h : p ≤ q) : square p ≤ q.left A :=
  (p.comm_left_right p).meet_le_left.trans ((p.rel_left A).le (q.rel_left A) h)

lemma square_right {p q : Cell A.Cut} (h : p ≤ q) : square p ≤ q.right A :=
  (p.comm_left_right p).meet_le_right.trans ((p.rel_right A).le (q.rel_right A) h)

lemma le_inter {L : Type*} [HeckeWeil.AR.RankLat L] {α : Type} [MeasurableSpace α]
    {x : Label L α} {p : Cell L} {s t : Set α}
    (ht : MeasurableSet t) (hf : p ≤ x.cell s) (hg : p ≤ x.cell t) :
    p ≤ x.cell (s ∩ t) := by
  rw [x.cell_inter ht, (x.comm_self s t).le_meet]
  exact ⟨hf,hg⟩

variable [TableKit]

lemma dominates (h : Pairing r x y) (U : Set (Frame.Good Unit)) (V : Set Rot)
    (hU : MeasurableSet U) (hV : MeasurableSet V) (ε : ℝ)
    (loc : ∀ F, proj false F ∈ U → proj true F ∈ U → d F ∈ V → F.Mixed r ε false true)
    (p : Cell A.Cut) (px : p ≤ x.cell U)
    (py : square p ≤ (cocycle y).cell V) :
    square p ≤ y.cell {F | F.Mixed r ε false true} := by
  have hl : square p ≤ y.cell (proj false ⁻¹' U) := by
    rw [← y.cell_map (mproj false) hU, ← h.left, Label.cell_left]
    exact square_left px
  have hr : square p ≤ y.cell (proj true ⁻¹' U) := by
    rw [← y.cell_map (mproj true) hU, ← h.right, Label.cell_right]
    exact square_right px
  rw [cocycle, Label.cell_map _ md hV] at py
  exact (le_inter (md hV) (le_inter (mproj true hU) hl hr) py).trans
    (y.cell_mono fun _ hz => loc _ hz.1.1 hz.1.2 hz.2)

omit [TableKit] in
lemma joint_ok (h : Pairing r x y)
    {ok} (pol : Policy x y ok)
    (s : Label A.Cut Rot) (hs : (s.left A).All ok) :
    x.Comm s ∧ ∀ U W, ok (((x.cell U).meet (s.cell W)).left A) := by
  have ss (W) : ok ((s.cell W).left A) := by rw [← Label.cell_left]; exact hs W
  have xx (U) : ok ((x.cell U).left A) := by
    rw [← Label.cell_left, h.left]
    exact pol.ok_y.map (mproj false) U
  have comm : x.Comm s := fun _ _ => pol.comm _ (ss _) _
  refine ⟨comm, fun U W => ?_⟩
  have hx := (x.cell U).rel_left A
  have hw := (s.cell W).rel_left A
  rw [(((x.cell U).meet (s.cell W)).rel_left A).unique (hx.meet hw (comm U W))]
  exact pol.closed.meet (hx.comm hw (comm U W)) (xx _) (ss _)

omit [TableKit] in
lemma coboundary_event (s : Label A.Cut Rot) {W V : Set Rot}
    (hW : MeasurableSet W) (hV : MeasurableSet V)
    (mul : ∀ g ∈ W, ∀ h ∈ W, g⁻¹ * h ∈ V) {p} (hp : p ≤ s.cell W) :
    square p ≤ s.coboundary.cell V := by
  have k := s.comm_left_right s
  have hs : square p ≤ ((s.left A).pair (s.right A)).cell (W ×ˢ W) := by
    rw [k.cell_prod hW hW, (k W W).le_meet, Label.cell_left, Label.cell_right]
    exact ⟨square_left hp, square_right hp⟩
  have hd : Measurable (fun p : Rot × Rot => p.1⁻¹ * p.2) := measurable_fst.inv.mul measurable_snd
  rw [Label.coboundary, Label.cell_map _ hd hV]
  exact hs.trans (Label.cell_mono _ fun _ hp => mul _ hp.1 _ hp.2)

lemma aligned_of [Frame.GoodCompact] (h : Pairing r x y)
    (s : Label A.Cut Rot) (hs : s.coboundary = cocycle y) :
    Aligned r x y := by
  let := TopologicalSpace.metrizableSpaceMetric (Frame.Good Unit)
  intro ok pol ε hε
  have mulRel : Label.MulRel (s.left A) (cocycle y) (s.right A) :=
    (s.comm_left_right s).solveRight_iff.mp hs
  have right : (s.right A).All ok := fun U => by rw [Label.cell_right]; exact pol.ok_right _
  have left := mulRel.all_left pol.closed (pol.ok_y.map md) right
  obtain ⟨comm,join⟩ := joint_ok h pol s left
  let w := x.pair s
  have pos : 0 < w.mass Set.univ := by rw [w.mass_univ, ENNReal.ofReal_pos]; exact h.pos
  have live : ∀ᵐ p ∂w.mass, p.1.Live r () :=
    w.of_ae_map measurable_fst.aemeasurable (P := fun F => F.Live r ()) (by
      rw [comm.fst]; exact h.live)
  obtain ⟨U,W,V,hU,hW,hV,pos',mul,loc⟩ :=
    rectangle (Frame.Good.measurableSet_live r ())
      (l := proj false) (r := proj true) (rot := d)
      (ok := fun F => F.Mixed r ε false true)
      (fun f hf => Frame.Good.mixed_nhds h.lt.le ε hε f hf _ _) pos live
  rw [← w.ofReal_len_ev, ENNReal.ofReal_pos, Label.ev, comm.cell_prod hU hW] at pos'
  refine ⟨_, join U W, pos', dominates h U V hU hV ε loc _ (comm U W).meet_le_left ?_⟩
  rw [← hs]
  exact coboundary_event s hW hV mul (comm U W).meet_le_right

end condition

public theorem Pairing.orient [TableKit] [Frame.GoodCompact]
    (h : Pairing r x y) (trio : Trio y)
    {P} (sp : S.SplitInto P) :
    ∃ T, P T ∧ ∃ f : S.Map T,
      Aligned r (f.F.label x) (((f.F.root A).tens (f.F.root A)).label y) := by
  obtain ⟨T,p,f,s,hs⟩ := sp Rot A h.pos _ (cocycle_ok h trio)
  rw [cocycle_transport] at hs
  exact ⟨T,p,f,aligned_of (h.transport f) s hs.symm⟩

end OAI.NumberTheory.BSD.C06.Orient.Path
