module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks.Stereo
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Crate.CrateBound
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.Bills
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Connection
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.BlendBasic

/-! # Shortening the old wire -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks

open Arith Meters Measurements
open scoped Ac Measurements.PF.PrimeCentral

private lemma chain
    {D : Ac.{0}} [Tensor D] {good : D → Prop} {N L : Type} [Finite L]
    (s : Scene D (RayStar N) good)
    {U V W : D} (u : good U) (v : good V) (w : good W)
    (f : Mor U V) (g : L → Mor V W) (k : L → Mor U W)
    (hk : ∀ l, k l = f ≫ₐ g l)
    {a b c h : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hh : h = b-a)
    {cost : EReal} (hf : s.through h f ≤ cost) :
    s.arrow (.leaf U a 0) (.leaf W c 0) k ≤
      (s.arrow (.leaf V b 0) (.leaf W c 0) g).shift cost := by
  have hn : 0 ≤ h := hh ▸ sub_nonneg.mpr hab
  have e : s.arrow (.leaf U a 0) (.leaf V b 0) (fun _ : L => f) =
      Probe.scalar (s.through h f) := by
    have e := s.vert_arrow a (Scene.runs_leaf u v hn (fun _ : L => f))
    rw [s.arrow_through h hn u v, s.vert_scalar] at e
    change _ = s.arrow (.leaf U (0+a) 0) (.leaf V (h+a) 0) _ at e
    rwa [zero_add, show h+a=b by linarith, eq_comm] at e
  rw [funext hk]
  refine (s.arrow_seq (Scene.runs_leaf u v hab fun _ => f) (Scene.runs_leaf v w hbc g)).trans ?_
  rw [e, Probe.shift_eq, mul_comm]
  exact mul_le_mul' le_rfl (Probe.scalar_mono hf)

theorem Speakers.shorten {B : Base} [SlopeTensor B.R]
    [∀ v : B.ground, v.val.Central]
    {N L : Type} [Finite L] {X : PF.Roster B N}
    {A : B.R.Bundle} (d : Speakers A) (S : PF.Station X)
    (g : L → Mor A.inB A.inB)
    {H κ : ℝ} (hH : 0 ≤ H) (hk : 0 ≤ κ) (hk' : κ ≤ 1)
    {p : Nat.Primes} {cost : EReal}
    (hb : ∀ x : (B.prime p).Lat A, (Crate.canonical x).Good)
    (hc : ∀ i, (X.localD p i).through ((1-κ)*H)
      ((Crate.canonical (d.s.plain p 1)).connector (Crate.canonical (d.s.plain p κ))) ≤ cost) :
    d.plain S g H 1 p ≤ S.samples.shift (d.short S g H κ) cost p := by
  intro i
  refine chain _ (hb _) (hb _) (hb _) _ _ _ ?_ ?_ ?_ ?_ (hc i)
  · intro l; simp [Crate.connector, low, Mor.seq_assoc]
  · exact neg_le_neg (mul_le_mul_of_nonneg_right hk' hH)
  · exact neg_nonpos.mpr (mul_nonneg hk hH)
  · ring

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks
