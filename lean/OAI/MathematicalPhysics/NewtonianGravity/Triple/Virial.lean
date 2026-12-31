module

public import OAI.MathematicalPhysics.NewtonianGravity.Triple.TripleSystem
public import OAI.MathematicalPhysics.NewtonianGravity.RegAlgebra
import OAI.MathematicalPhysics.NewtonianGravity.RegAnalytic

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Triple

open Split
open scoped RealInnerProductSpace

variable {d : ℕ} {m : M} {h : ℝ} {x : RPt d}

/-- Virial formula in a chart. -/
def virialChart (m : M) (c : Option Split) (z : Pt d) : ℝ :=
  match c with
  | none => pairing d z.1 z.2
  | some s =>
    let u := A.change s m z
    ⟪u.1.1, u.2.1⟫ - ⟪u.1.2, u.2.2⟫

/-- Regularized virial; continuous on the energy level even though
the velocities used in the formula are not continuous at contact. -/
def virial (m : M) (x : RPt d) : ℝ :=
  pairing d ((sys m d).phys x).1 ((sys m d).phys x).2

/-- Changing to a split after replacing its binary pair. -/
lemma change_put (hm : m.Pos) (s : Split) (z : Pt d) (p : V d × V d) :
    A.change s m ((sys m d).put s z p) =
      (((A.change s m z).1.1, p.1), ((A.change s m z).2.1, p.2)) := by
  have inj (u : V d × V d) :
      A.change s m ((sys m d).inj s u) = ((0, u.1), (0, u.2)) :=
    (s.change_change A s hm _).trans (s.change_self hm _)
  rw [RegSys.put, RegSys.rest, map_add, map_sub, inj, inj]
  change _ - ((0, (A.change s m z).1.2), (0, (A.change s m z).2.2)) + _ = _
  apply Prod.ext <;> apply Prod.ext <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, sub_zero,
      add_zero, sub_self, zero_add]

lemma virial_eq (hm : m.Pos) (hx : (sys m d).Good h x) {c} (hc : x.Has c) :
    virial m x = virialChart m c (x.read c) := by
  unfold virial
  cases c with
  | none =>
    rw [RegSys.phys_of_ordinary _ hc]
    rfl
  | some i =>
    rw [← Split.A.pairing_changeQ i hm]
    change pairing d (A.change i m ((sys m d).phys x)).1
      (A.change i m ((sys m d).phys x)).2 = _
    rw [hx.phys_of_has (A.valid hm d) hc, RegSys.invert, change_put hm, pairing_apply,
      Kepler.inner_invert, ← sub_eq_add_neg]
    rfl

lemma continuousOn_virial (hm : m.Pos) (h : ℝ) :
    ContinuousOn (virial m) {x | (sys m d).Good h x} := by
  intro x hx
  obtain ⟨c, hc⟩ := RegSys.Good.exists_has hx (A.valid hm d)
  have hs : Continuous (virialChart m c (d := d)) := by
    cases c with
    | none => exact ((pairing d).continuous.comp continuous_fst).clm_apply continuous_snd
    | some i =>
      have t := (A.change i m (d := d)).continuous
      exact (t.fst.fst.inner t.snd.fst).sub (t.fst.snd.inner t.snd.snd)
  apply ((hs.continuousAt.comp
    (RegPoint.analyticAt_read hc).continuousAt).continuousWithinAt).congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((RegPoint.isOpen_has c).mem_nhds hc)] with y hy hyc
    exact virial_eq hm hy hyc
  · exact virial_eq hm hx hc

lemma virial_ord (hm : m.Pos) {s : Split} {z : Pt d} (hz : z ∈ s.dom m) :
    virial m (s.ord m z) = pairing d z.1 z.2 := by
  have : s.change A m z ∈ (sys m d).ordinary := by
    rw [sys, A.reg_ordinary]
    exact (s.change_mem_dom A hm).mpr hz
  rw [ord, virial, RegSys.phys_ofOrd this, change_apply]
  exact s.pairing_changeQ A hm z.1 z.2

end OAI.MathematicalPhysics.NewtonianGravity.Triple
