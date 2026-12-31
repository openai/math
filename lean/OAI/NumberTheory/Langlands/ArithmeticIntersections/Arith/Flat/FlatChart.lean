module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Flattening.Flatten
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TrimAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Lift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChartModel
public import OAI.NumberTheory.Langlands.Serre.AbelDefs
public import OAI.NumberTheory.Langlands.EquivDefs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Flat.FlatFrame
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PoleTail
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimTilt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UITail
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RecoveryUI

/-!
# Flattening strong map via charts
-/


noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Flat

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {J : I → Type} {U : UFrame I} {V : ∀ i, UFrame (J i)}
  {R : ∀ i, J i → Arith} {T Tw : I → Arith} {S Sw S' Sw' : Arith}
  {t : ∀ i, Map (T i) (Tw i)} {s : Map S Sw} {s' : Map S' Sw'}
  (l : ∀ i, ALim (V i) (R i) (t i))
  (k : ALim U T s)
  (w : ALim (U.bind V) (fun ij => R ij.1 ij.2) s')


section

variable {l} {A : ∀ i j, (R i j).Bundle} {B : ∀ i, (T i).Bundle}

public theorem ui_iff (b : ∀ i, Bridge (l i).pass (A i) (B i)) :
    UI (U.bind V) (fun ij => A ij.1 ij.2) ↔ UI U B := by
  have : ∀ ij : Sigma J, Coherent (R ij.1 ij.2) := fun ij =>
    (l ij.1).pass.coherent_src ij.2
  have : ∀ i, Coherent (T i) := fun i => (l i).coherent
  constructor
  · intro h
    obtain ⟨c,r⟩ := h.rank
    refine UI.of_escape ⟨c,(U.eventually_bind.mp r).mono
      fun i => le_of_tendsto (b i).tendsto_rank⟩ (fun ε hε => ?_)
    obtain ⟨x,hx⟩ := (h.eventually_escape ε hε).exists
    exact ⟨x,(U.eventually_bind.mp hx).mono
      fun i => le_of_tendsto ((b i).tendsto_escape' tendsto_const_nhds)⟩
  · intro h
    obtain ⟨c,r⟩ := h.rank
    obtain ⟨d,hd⟩ := exists_gt c
    refine UI.of_escape ⟨d,U.eventually_bind.mpr (r.mono fun i hi =>
      (b i).tendsto_rank.eventually_le_const (hi.trans_lt hd))⟩ (fun ε hε => ?_)
    obtain ⟨x,hx⟩ := (h.eventually_escape _ (half_pos hε)).exists
    exact ⟨x,U.eventually_bind.mpr (hx.mono fun i hi =>
      ((b i).tendsto_escape' tendsto_const_nhds).eventually_le_const
        (hi.trans_lt (half_lt_self hε)))⟩

end

public theorem exists_pair (C : S.Bundle) :
    ∃ (A : ∀ i j, (R i j).Bundle) (B : ∀ i, (T i).Bundle),
      Nonempty (∀ i, Bridge (l i).pass (A i) (B i)) ∧ Nonempty (Bridge k.pass B C) := by
  obtain ⟨B,c⟩ := k.exists_bridge C
  choose A b using fun i => (l i).exists_bridge (B i)
  exact ⟨A,B,⟨fun i => (b i).some⟩,c⟩

variable [Serre.Available.{0}]

inductive Mark : ∀ (C : S.Bundle) (X : ∀ ij : Sigma J, (R ij.1 ij.2).Bundle),
    Raw w (fun ij => (X ij).gen) (branch l k w C.gen) → Prop where
  | hit {A : ∀ i j, (R i j).Bundle} {B : ∀ i, (T i).Bundle} {C}
      (b : ∀ i, Bridge (l i).pass (A i) (B i)) (c : Bridge k.pass B C) :
      Mark C (fun ij => A ij.1 ij.2) (frame w b c)

@[instance_reducible]
def chart : Chart w (branch l k w) where
  exact := (branch_scales ..).exact
  rank := (branch_scales ..).len_eq
  calibrated := by have := k.coherent; exact .self S
  mark := Mark l k w
  cover C := by
    obtain ⟨_,_,⟨b⟩,⟨c⟩⟩ := exists_pair l k C
    exact ⟨_,_,.hit b c⟩

  ui := by
    rintro _ _ _ ⟨b,c⟩
    exact (ui_iff b).mpr c.ui
  test := by
    rintro _ _ _ ⟨b,c⟩
    choose q hq using c.exists_Cut
    choose p hp using fun z i => (b i).exists_Cut (q z i)
    refine ⟨fun z ij => p z ij.1 ij.2,fun z => frame_cut w b c (hp z) (hq z),?_⟩
    intro L x
    have h := c.tendsto_tiltSup L (fun k => hq k.2)
      (c := fun k _ => k.1) (d := Prod.fst) (fun _ => tendsto_const_nhds)
      (x := x) (t := fun _ => x) tendsto_const_nhds
    rw [show (L.map fun k => (k.1,k.2)) = L by simp] at h
    exact U.bind_tendsto_rows h (.of_forall fun i =>
      (b i).tendsto_tiltSup L (fun k => hp k.2 i)
        (c := fun k _ => k.1) (d := Prod.fst) (fun _ => tendsto_const_nhds) tendsto_const_nhds)

  unit := by
    apply Marks.fits_of_via
    rw [← frame_unit]
    exact .hit (fun i => (l i).pass.unit) k.pass.unit
  bip := by
    rintro _ _ _ _ _ _ ⟨b,c⟩ ⟨b',c'⟩
    apply Marks.fits_of_via
    rw [← frame_bip]
    exact .hit (fun i => (b i).bip (b' i)) (c.bip c')
  tensor := by
    rintro _ _ _ _ _ _ ⟨b,c⟩ ⟨b',c'⟩
    apply Marks.fits_of_via
    rw [← frame_tensor]
    exact .hit (fun i => (b i).tensor (b' i)) (c.tensor c')

variable {l k w}

def flattening (d : Chart.Signal (chart l k w) w.pass) :
    Flattening (fun i => (l i).pass) k.pass w.pass d.m where
  strong := d.strong
  bridge b c := d.bridge (Mark.hit b c)
  cut b c _ _ _ h e := d.cut (d.sends _) (frame_cut w b c h e)
  mor b c b' c' f := d.mor (d.sends _) (d.sends _) _ _ (frame_map w b c b' c' f)
  tensor b c b' c' := d.unique (d.sends _) (by
    erw [frame_tensor]
    exact d.tensorSent (d.sends _) (d.sends _))
  unit := d.unique (d.sends _) (by
    erw [frame_unit]
    exact d.unitSent)


variable (l k w)

public theorem exists_flattening [LiftAPI] (route : Routes S s') :
    ∃ m, Nonempty (Flattening (fun i => (l i).pass) k.pass w.pass m) ∧
      ((∀ i, (t i).g.IsEquiv) → s.g.IsEquiv → s'.g.IsEquiv → m.g.IsEquiv) := by
  obtain ⟨d⟩ := Chart.exists_model (chart l k w) route
  refine ⟨d.m,⟨flattening d.signal⟩, fun e h h' => ?_⟩
  have := branch_equiv l k w e h

  have pair : (d.m.g.seq s'.g).IsEquiv := this.of_iso d.iso.toAI.symm
  exact pair.of_seq_left h'

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Flat
