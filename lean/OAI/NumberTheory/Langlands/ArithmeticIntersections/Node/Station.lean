module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Console

/-!
# Station

Console for each place, old embeddings via bounded spreads; associated
`World`, with `take` linked for eligible drafts. Also some console rules.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Node

open MeasureTheory ProbabilityTheory Filter Meters LMS
open scoped Topology SG

variable {I : Type} {C : Ac.{0}} [Tensor C] [Rows C]

open Raw
variable {P : Raw I C} {L : LabelCat C P.stack} [L.Law] {i : I}
variable {R : Printer P L}

/-- Spread a fixed old point throughout raw systems. -/
abbrev Raw.report (P : Raw I C) {A} (x : P.O i A) :
    P.Data i (fun n => (P.K n).inclR.row A) :=
  fun j => P.spread i j.n j.ω x

namespace Console
variable (D : Console R i)

def take (s) (x : P.Draft i s) : D.T (L.sensorRow s) :=
  Classical.epsilon (D.Link (R.sensor s) x)

theorem link_take {s} (x : P.Draft i s) (hx : P.Eligible x) :
    D.Link (R.sensor s) x (D.take s x) :=
  Classical.epsilon_spec (D.eligible x hx)

namespace Link

variable {D} {a : P.Table} {A : Row L.cat} {ha : R.Rep a A}
  {x y : P.Data i a} {z w : D.T A}

theorem congr (hx : D.Link ha x z) (h : ∀ᶠ j in P.big i, x j = y j) :
    D.Link ha y z := by
  rw [← D.T.act_refl z]
  apply D.act ha hx
  filter_upwards [(P.big_stage i).eventually (R.mark_refl ha), h] with j hm hj
  exact ⟨_, hm, by rw [LMS.act_refl, hj]⟩

theorem dist_sq_of_mean (hx : D.Link ha x z) (hy : D.Link ha y w) {c : ℝ}
    (h : Tendsto (avg (fun j => dist (x j) (y j) ^ 2)) P.V.f (𝓝 c)) :
    dist z w ^ 2 = c :=
  tendsto_nhds_unique (D.mean hx hy) h

theorem dist_sq (hx : D.Link ha x z) (hy : D.Link ha y w) {c : ℝ} {v : Tick → ℝ}
    (hv : Tendsto v P.V.f (𝓝 c))
    (h : ∀ᶠ j in P.big i, dist (x j) (y j) ^ 2 = v (j.m, j.n)) :
    dist z w ^ 2 = c := by
  refine hx.dist_sq_of_mean hy (hv.congr' ?_)
  filter_upwards [eventually_big.mp h] with r hr
  exact ((congrArg (P.μ' i r) (funext hr)).trans ((P.μ' i r).const (v r))).symm

theorem unique (hx : D.Link ha x z) (hy : D.Link ha x w) : z = w :=
  dist_eq_zero.mp (sq_eq_zero_iff.mp (hx.dist_sq hy tendsto_const_nhds (by simp)))

theorem gap (hx : D.Link ha x z) (hy : D.Link ha y w) :
    ∀ᵐ e ∂P.ν i, Tendsto (fun r => gap (x (seed e r)) (y (seed e r))) P.V.f
      (𝓝 (gap (D.d.rep z e) (D.d.rep w e))) := by
  filter_upwards [D.sample_rk hx, D.sample_rk (D.meet hx hy), D.d.rep_inf z w] with e h h' he
  rw [he] at h'
  exact h.sub h'

end Link

theorem sensor_mul {s t : P.stack} {x y z w}
    (hx : D.Link (R.sensor s) x z) (hy : D.Link (R.sensor t) y w) :
    D.Link (R.sensor (s ⋄₉ t))
      (fun j => j.src.act ((P.K j.n).sensorMul (s j.n) (t j.n))
        (j.src.mul (x j) (y j)))
      (D.T.act (L.sensorMul s t) (D.T.mul z w)) := by
  apply D.act _ (D.mul hx hy)
  filter_upwards [(P.big_stage i).eventually (R.sensor_mul s t)] with j hj
  exact ⟨_, hj, rfl⟩

end Console

structure Station (P : Raw I C) (L : LabelCat C P.stack) [L.Law] where
  sound : P.Sound
  reg : Printer P L
  D (i : I) : Console reg i
  tits (i : I) : (D i).T.TitsSystem
  old (i : I) : (P.O i).Embedding ((D i).T.pull L.inclR)
  report {i : I} {A} (x : P.O i A) (hx : IsScalarBound 0 x) :
    (D i).Link (reg.old A) (P.report x) (old i x)

namespace Station
variable (S : Station P L)

def world : World P L where
  T i := (S.D i).T
  tits := S.tits
  old := S.old
  take i := (S.D i).take

abbrev T i := (S.D i).T
abbrev M i := (S.tits i).space
abbrev solar i := (S.tits i).solar

end Station
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Node
