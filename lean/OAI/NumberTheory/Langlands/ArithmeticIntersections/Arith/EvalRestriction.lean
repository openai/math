module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalDisp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalMPAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.GrowMap

/-!
# Restricting states and evaluation measure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac


open _root_.MeasureTheory

variable {R S : Arith} {A B : R.Bundle} {v : R.Place} {w : S.Place}

namespace Place

namespace IsState

variable {f : R.C → ℝ} (hf : v.IsState f) (x y : v.Lat A) (i : IsoA A.obj B.obj)

private theorem inf_via :
    (x ⊓ y).via B i = x.via B i ⊓ y.via B i := by
  have mono : ∀ {A B : R.Bundle} (i : IsoA A.obj B.obj),
      Monotone (fun z : v.Lat A => z.via B i) := fun _ _ _ h => Form.reframe_mono h _
  apply le_antisymm (le_inf (mono i inf_le_left) (mono i inf_le_right))
  have l := mono i.symm (inf_le_left (a := x.via B i) (b := y.via B i))
  have r := mono i.symm (inf_le_right (a := x.via B i) (b := y.via B i))
  simp [Lat.via_via] at l r
  simpa [Lat.via_via] using mono i (le_inf l r)

include hf in
theorem value_via :
    stateValue f (x.via B i) = stateValue f x := by
  have z : (0 : v.Lat A).via B i = 0 := Lat.ext (A.reframe_mapIso ..)
  calc
    _ = stateValue f ((0 : v.Lat A).via B i) + stateValue f x := hf.value_changeBase ..
    _ = _ := by simp [z]

theorem disp_via :
    hf.disp (x.via B i) (y.via B i) = hf.disp x y := by
  apply hf.disp_eq _ _ (hf.integrable_disp ..)
  intro t
  have e : BT.shift (x.via B i) t = (BT.shift x t).via B i :=
    Lat.ext (Form.shift_reframe ..).symm
  rw [hf.call_disp, call, call, e, ← inf_via, hf.value_via, hf.value_via]


end IsState
end Place

namespace Map

open Place

variable (m : Map R S) (h : m.place v = w)
  {f : S.C → ℝ} (hf : w.IsState f) (x y : v.Lat A)

include h hf in
theorem restrictState : v.IsState (f ∘ m.c) where
  nonneg X := hf.nonneg (m.c X)
  off := fun hx => hf.off ((m.isLocal_iff h _).not.mpr hx)
  exact := fun _ _ _ _ _ hy hs => hf.exact ((m.isLocal_iff h _).mpr hy) (m.exactC hs)
  tensor A X hx := by
    have k := hf.tensor (m.bundle A) ((m.isLocal_iff h _).mpr hx)
    have r : (m.bundle A).rank = A.rank := m.rank_eq _
    rw [r] at k
    exact (hf.iso (m.tc.mul A.obj X).symm).trans k
  window a b := (hf.iso (m.windowIso h a b)).trans (hf.window ..)

include hf in
theorem stateValue_lat :
    stateValue f (m.lat h x) = stateValue (f ∘ m.c) x := by
  obtain ⟨a,b,hb⟩ := x.exists_between
  have r : (m.bundle A).rank = A.rank := m.rank_eq _
  rw [← hb.grow_peek, m.lat_grow, hf.value_grow, (m.restrictState h hf).value_grow, r]
  obtain ⟨i,-⟩ := m.exactC.carries_incl (rfl :
    m.c.subVia (m.reduceIso h a b A.obj) (x.peek a b) = _)
  exact congrArg (_ + ·) (hf.iso i.symm)

theorem stateDisp_lat :
    hf.disp (m.lat h x) (m.lat h y) = (m.restrictState h hf).disp x y := by
  let hf' := m.restrictState h hf
  apply hf.disp_eq _ _ (hf'.integrable_disp ..)
  intro t

  rw [hf'.call_disp, IsState.call, IsState.call, ← lat_shift, ← lat_inf,
    m.stateValue_lat h hf, m.stateValue_lat h hf]

theorem restrictState_tensorizes (hT : hf.Tensorizes) :
    (m.restrictState h hf).Tensorizes := by
  intro A B x y z t
  simp_rw [← m.stateDisp_lat h hf, lat_tensor, hf.disp_via]
  exact hT ..

include h in
theorem eval_restrict [EvalSimplex] :
    MeasurePreserving (m.eval v w) w.law v.law ∧
    ∀ e, (m.eval v w e).len = e.len ∘ m.c := by
  obtain ⟨g,_,mp,eq⟩ := EvalSimplex.unique v w.law (fun e => e.len ∘ m.c)
    (continuous_pi fun X => Eval.continuous_len w (m.c X))
    (fun e => (EvalSimplex.extreme_iff _).mpr
      (m.restrictState_tensorizes h e.isState e.tensorizes))
    (fun X hx => (w.integral_len ((m.isLocal_iff h X).mpr hx)).trans (m.len_map h X))
  have same : m.eval v w = g := by
    funext e
    rw [eval]
    split
    · rename_i hr
      exact Eval.ext fun X hx => by rw [eq]; exact (hr e).choose_spec X hx
    · rename_i hr
      exact (hr fun e => ⟨g e,fun X _ => congrFun (eq e) X⟩).elim
  rw [same]
  exact ⟨mp,eq⟩

end Map
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
