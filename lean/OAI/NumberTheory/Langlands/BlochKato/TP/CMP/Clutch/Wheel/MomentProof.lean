module
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Moment
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Wheel
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Power
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Peak
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Radials
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.StarBed
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Switch

/-! # Square estimate on the monochromatic star -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch

open DC Function Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

variable {E : Point} {F : Fabric E.R (Paint K)}
    {P : Packets K} {b : ℕ → ℝ} {ν : ℝ}

theorem Wheel.moment (g : Wheel F P b ν) :
    Moment F b (fun k => ν * k) (fun w a => P.Allows (-(w.run K)) a a) := by
  intro d k hk w mass a ha ha' h
  have allow : P.Allows (w.run K) a a := by simpa using h.neg
  let T := 2 + |charge d|
  refine ⟨ν * T, ?_⟩
  intro γ g0 ga D count win root width
  let B := migrate K D D.leaves
  have pay : B.paid = ∅ := by simp [B, migrate]
  have xw (j) (hj : j ∈ B.leaves) : B.p j = w.run K := by
    change j ∈ D.leaves at hj
    simp [B, migrate, hj, win j hj]
  have t : B.Closed b := by
    refine ⟨Finset.notMem_erase _ _, by simp [pay], by simp [pay],
      fun j hj => by rw [xw j hj]; exact run_bud _, ?_⟩
    intro j h
    have hj := (Finset.mem_sdiff.mp h).1
    rw [xw j hj, width j hj, Win.run_mass, mass]
    linarith
  let x : Axle K := ⟨.nil, B.twist d⟩
  have s : Spoke P b B.i B.leaves x := spoke P t d trivial pay.symm (Finset.empty_subset _)
  have pair : PairCold P b B.i B.leaves a x.d.2 := by
    rw [show x.d.2 = _ from twist_snd B d]
    intro e ee cold j hj
    exact cold_pair P b t.root _ ee hj (by rw [xw j hj]; exact allow) cold
  have leaf : ∀ j ∈ B.leaves \ x.pay, (P.bed b).w x.d j = -γ := by
    intro j h
    have hj := (Finset.mem_sdiff.mp h).1
    change (P.bed b).w (B.twist d) j = _
    rw [spoke_leaf P t d hj, xw j hj, width j hj, Win.run_mass, mass]
    ring
  have root' : (P.bed b).w x.d B.i + a ≤ T := by
    change b B.i ≤ 1 at root
    change (P.bed b).w (B.twist d) B.i + _ ≤ _
    rw [Bunch.twist, star_root P b t.root]
    unfold T
    have z : 0 ≤ ∑ j ∈ B.leaves, (turn (B.p j)).mass :=
      Finset.sum_nonneg fun j hj => Seam.mass_nonneg (turn_nonneg.mpr (t.p j hj).1)
    linarith [neg_le_abs (charge d)]
  have rate : x.rate P b ν (insert B.i B.leaves) = scale b ν B.axes := by
    simp [Axle.rate, x, Bunch.axes, Route.fee]
  have den : ∏ j ∈ B.axes, b j = b D.root * (1-γ)^k := by
    rw [Bunch.axes, Finset.prod_insert t.root, ← count, ← Finset.prod_const]
    exact congrArg _ (Finset.prod_congr rfl width)
  have count' : (B.leaves \ x.pay).card = k := by
    rw [show x.pay = ∅ from rfl, Finset.sdiff_empty]
    exact count
  have slot : B.sx F d = x.slot F := by
    rw [Bunch.sx, Bunch.cut, pay, arcs_empty]
    rfl
  rw [slot]
  refine (peak g s rfl pair leaf count' hk rate (g.scale_nonneg _)
    (by unfold T; positivity) root' g0.le ga.le).trans_eq ?_
  rw [scale, den]
  congr 1
  ring

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
