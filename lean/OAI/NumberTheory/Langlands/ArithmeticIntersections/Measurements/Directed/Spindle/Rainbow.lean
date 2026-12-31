module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Ink.Deck
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.SingularScroll
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Spring
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Day
import OAI.Probability.Langlands.Call
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.ScoreTensorGrid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Cap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleFull
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopesIn

/-! Scanning the vertical (flat) tests in the generic deck. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
open scoped Ac
open Arith Filter

variable {I : Type} {c : Clock I} {A S : Arith}

variable {J : Ribbon A.B} {p : Passage c.U (ebb A c) S} {F : Frame c S.B}

open scoped NNReal

@[expose] public def Twin (A : Arith) [Coherent A] : Prop :=
  ∀ (X Y : A.Bundle), (X.tensor Y).hn = X.hn.tensor Y.hn

private theorem silent [Coherent A] {X : A.Bundle} (h : X.Neutral) :
    X.hn = 0 := by
  have r := (X.slopesIn_iff_inRange).mp h.slopesIn
  exact le_antisymm r.2 r.1

variable [Full A] [BandAPI A] [Full S]

namespace Spring

open CategoryTheory.Langlands Probability.Langlands

variable (b : Spring J p F) (j : J.Valid)
include j

theorem cap_tip (v : Jug (flood c A)) :
    Cap (b.level v) (fun i => Bundle.hn (pool J (.vert v) i)) (Bundle.hn (b.leaf v)) := by
  obtain ⟨r, h⟩ := fits_tip j v
  exact ⟨(b.level v).hasScore_hn, -r, r,
    h.mono fun i e => Bundle.slopesIn_iff_inRange.mp e.2⟩

public theorem day (tw : Twin S) (g : ∀ x, Bundle.Neutral (F x)) : Day b.brook where
  l2 x := (b.cap_tip j x).bounded.l2
  unit := silent NeutralTensor.unit
  hor x := silent (g x)
  tensor := tw

omit j [BandAPI A] in
/-- Float a pair of scores, old and new, along a tree.
Dangle the old score against uncharged normalization; then rescale. -/
def Floats (X : Tree c A) (f : ∀ i, Score (Bundle.Cut (X.obj i)))
    (g : Score (Bundle.Cut (b.bed X))) : Prop :=
  Cap (b.over X) (fun i => ((X.tie J i).dangle (f i)).scale (speed c i)) g

omit j [BandAPI A] in
theorem floats_zero (X : Tree c A) : b.Floats X (fun _ => 0) 0 := by
  unfold Floats
  simp only [Ribbon.Tie.dangle_zero, Score.zero_scale]
  exact Cap.zero _

omit j [BandAPI A] in
private theorem paint_scale {X Y : A.G} (f : Score (Sb X)) (g : Score (Sb Y)) (r : ℝ) :
    (f.tensor g).scale r = (f.scale r).tensor (g.scale r) :=
  (IndepPair.tensor_scale _ _ _ _).symm

omit j [BandAPI A] in
theorem floats_pair {X Y : Tree c A} {f f' g g'}
    (h : b.Floats X f g) (k : b.Floats Y f' g') :
    b.Floats (X.pair Y) (fun i => (f i).tensor (f' i)) (g.tensor g') := by
  unfold Floats at *
  refine (congrArg (fun a => Cap (b.over (X.pair Y)) a (g.tensor g')) ?_).mpr
    (h.tensor k)
  funext i
  exact (congrArg (fun a => Score.scale a (speed c i))
    ((X.tie J i).dangle_pair (Y.tie J i) (f i) (f' i))).trans (paint_scale ..)

omit j [BandAPI A] in
private theorem extra {X Y : A.G} (f : Score (Sb X)) {r v : ℝ} (hr : 0 ≤ r) (hv : 0 ≤ v) :
    ((f.scale r).tensor (0 : Score (Sb Y))).scale v =
      ((f.tensor (0 : Score (Sb Y))).scale v).scale r := by
  rw [Score.scale_scale _ hv hr,
    mul_comm, ← Score.scale_scale _ hr hv,
    paint_scale _ _ r, Score.zero_scale]

set_option backward.isDefEq.respectTransparency.types false in
omit [BandAPI A] in
private theorem tip_flag (tw : Twin A) (X : A.Bundle) (r : ℝ≥0) (e : ℝ)
    (v : {x : ℝ // 0 < x}) :
    ((Ribbon.Tie.refl J X e).dangle (X.hn.scale r)).scale v =
      (Bundle.hn ((X.tensor (J.bun e)).scale v)).scale r := by
  rw [Ribbon.Tie.dangle_refl, Bundle.scale_hn, tw, silent (j.neutral e)]
  exact extra X.hn r.prop v.property.le

theorem floats_tip (tw : Twin A) (v : Jug (flood c A)) (r : ℝ≥0) :
    b.Floats (.vert v) (fun i => (Bundle.hn (v.val i)).scale r)
      ((Bundle.hn (b.leaf v)).scale r) := by
  exact (congrArg (fun a => Cap (b.level v) a ((Bundle.hn (b.leaf v)).scale r))
    (funext fun i => tip_flag j tw (v.val i) r (v.energy i) (speed c i))).mpr
      ((b.cap_tip j v).scale r)

variable {W : Set A.Place} (data : Day b.brook) {g : Gush W b.brook}
variable {H : Type} [Zero H]

theorem floats_paint (tw : Twin A)
    (d : Ink g.motor H) (dv : d.vert = data.sky g) (dh : d.hor 0 = 0)
    (x : Rack I (A.boundCat W) H) (hx : x.Valid c.timer (genKit W)) (hx' : x.Flat) :
    b.Floats (node x hx) (fun i => Dress.hn (R := A) (x.dress i)) (d.paint x hx).toScore := by
  induction x using Rack.ind with
  | one => exact b.floats_zero .one
  | vert X e r =>
    change b.Floats (.vert ⟨X, e, hx⟩) _ (d.vert ⟨X, e, hx⟩ r).toScore
    rw [dv]
    exact b.floats_tip j tw ⟨X, e, hx⟩ r
  | hor B e t =>
    change t = 0 at hx'
    subst t
    let a : Cable c := ⟨B, e, hx⟩
    change b.Floats (.hor a)
      (fun i => (Bundle.hn ((B i).obj A.B)).scale 0)
      ((d.hor 0).flag a.wire).toScore
    simp only [dh, Score.scale_zero]
    exact b.floats_zero _
  | pair x y ih ik =>
    have e := b.floats_pair (ih hx.1 hx'.1) (ik hx.2 hx'.2)
    exact e


variable {X Y : Tree c A}
  (f : ∀ i, Score (Bundle.Cut (X.obj i)))
  (k : ∀ i, Score (Bundle.Cut (Y.obj i)))
  (r : ∀ i, Mor (A.gen (X.obj i)) (A.gen (Y.obj i)))

omit [BandAPI A] in
private theorem old_call [SingAPI A.G] (e : X.energy = Y.energy) (i : I) (t : ℝ) :
    singCall (((X.tie J i).dangle (f i)).scale (speed c i))
      (((Y.tie J i).dangle (k i)).scale (speed c i))
      ((X.tie J i).wave (Y.tie J i) (r i)) t =
      Real.exp (-X.energy i) / c.timer.N i *
        singCall (f i) (k i) (r i) (c.timer.N i * t) := by
  have h : (speed c i : ℝ) * (c.timer.N i * t) = t := by
    exact inv_mul_cancel_left₀ (Nat.cast_pos.mpr (c.pos i)).ne' t
  unfold singCall
  nth_rw 1 [← h]
  rw [SingAPI.singLaw_scale _ _ _ (speed c i).property.le,
    callPayoff_map_mul _ (speed c i).property.le,
    Ribbon.Tie.wave_law _ _ _ _ (congrFun e i), callPayoff_smul_measure]
  rw [show Bundle.rank (J.obj _) = _ from j.rank _,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ← mul_assoc, div_eq_mul_inv,
    mul_comm (speed c i : ℝ)]
  rfl

open scoped _root_.Topology

variable [SingAPI A.G] [SingAPI S.G]

omit [BandAPI A] in
theorem tendsto_call {f k s u}
    (hf : b.Floats X f s) (hk : b.Floats Y k u)
    {z} (h : (b.over X).GenMor (b.over Y) (sea J X Y r) z)
    (e : X.energy = Y.energy) (t : ℝ) :
    Tendsto (fun i => Real.exp (-X.energy i) / c.timer.N i *
        singCall (f i) (k i) (r i) (c.timer.N i * t))
      c.U.f (𝓝 (singCall s u z t)) := by
  let inst (i) : SingAPI (ebb A c i).G := (inferInstance : SingAPI A.G)
  exact (Cap.tendsto_call hf hk h t).congr (fun i => old_call j _ _ _ e i _)

@[expose] public def obs (c : Clock I) (W : Set A.Place) : Observation I (A.boundCat W) :=
  ⟨I, id, c.timer.u, fun _ => genScroll W, genScroll W⟩

public theorem scan (tw : Twin A) (h : b.Sound g)
    (d : Ink g.motor H) (dv : d.vert = data.sky g) (dh : d.hor 0 = 0) :
    d.Scan (obs c W) := by
  intro x y r hs hx hy t
  rw [d.call hs.src hs.tgt]
  have cv := b.tendsto_call j _
    (b.floats_paint j data tw d dv dh _ hs.src hx)
    (b.floats_paint j data tw d dv dh _ hs.tgt hy)
    (h _ _ r ⟨hs.balance, hs.temp⟩) hs.balance t
  exact cv

end Spring

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
