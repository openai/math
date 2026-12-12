module

public import OAI.NumberTheory.EffectiveVojta.Obstruction.StackRemainderBound
public import OAI.NumberTheory.ABC.Cost.FocusSpec
import OAI.NumberTheory.ABC.Cost.RestoreTest

/-!
# Decoder as a test

Postcompose the stage decoder by the target probe; at the target
this restores the probe. This gives us the robust identities to
express the test errors by the tail (`Restore.test_error`). Then
the same restriction and price calculation as before gives the test
with cheap errors.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage.Residue

open OAI.NumberTheory.ABC Cost Restore OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ABC.Transport (red)

variable {P : ProbeParameters} {T : ℕ} {d : Stage P T}
  {p : ℕ} [Fact p.Prime] (r : d.Residue p)

local notation "down" => Int.castRingHom (ZMod p)

open scoped Kronecker in
private lemma restore (e : d.PlusN) :
    ∃ D : Matrix ((Fin P.σ.n → r.B) × d.Row) ((Fin P.σ.n → r.V) × d.Row) (ZMod p),
      (∀ i, Robust P.σ.beta D r.π (fun t => r.Fplus i t (e t)) (red p (d.diff i)) 0) ∧
      Robust P.σ.beta D r.π (fun t => r.Fplus P.star t (e t))
        (red p (d.probe P.star false)) (red p (d.probe P.star false)) := by
  obtain ⟨dec, hd⟩ := r.decode e
  refine ⟨(1 ⊗ₖ red p (d.probe P.star false)) * dec, ?_, ?_⟩
  · intro i g J hJ hg
    have : red p (d.diff i) = red p (d.probe i false) - red p (d.probe i true) :=
      Matrix.map_sub down (down).map_sub _ _
    rw [this, Matrix.mul_assoc, (hd i g J hJ hg).1, Matrix.mul_zero, Matrix.kronecker_zero]
  · intro g J hJ hg
    rw [Matrix.mul_assoc, (hd P.star g J hJ hg).2 rfl, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]

private lemma isStack (p : ℕ) [Fact p.Prime] (z : d.Blocks) :
    IsStack d.minus d.plus (fun i t => red p (d.R i t))
      (fun i _ => red p (z i)) (Int.castRingHom (ZMod p) ∘ d.stack z) := by
  intro a x i j y k e h
  rw [cast_stack_apply]
  split_ifs <;> rfl

/-- General error bound with input probes S decoding to probes Q. -/
private lemma cheap_error (R : UpperPrice (ZMod p))
    {w : ℝ} {n : ℕ} (mid : R.HasMid w n) (hw : 2 ≤ w)
    (hn : Nat.card (TailIdx P.σ.n (Fin P.σ.N) d.D r.B r.V) ≤ n)
    {S Q : Fin P.σ.N → Unit → Matrix d.Row d.Col (ZMod p)}
    {U U' : d.Index → ZMod p}
    (hU : IsStack d.minus d.plus (fun i t => red p (d.R i t)) S U)
    (hU' : IsStack d.minus d.plus (fun i t => red p (d.R i t)) Q U')
    (D : d.PlusN → Matrix ((Fin P.σ.n → r.B) × d.Row) ((Fin P.σ.n → r.V) × d.Row) (ZMod p))
    (hd : ∀ e i j, Robust P.σ.beta (D e) r.π (fun t => r.Fplus i t (e t)) (S i j) (Q i j)) :
    R.Cheap (d.layout.prod (.wire P.σ.scene.A P.σ.scene.T (Fin P.σ.n → r.B)))
      (act (feed r.Fminus) (readKernel D) U - tmul U' (wire (Fin P.σ.n → r.B) (ZMod p)))
      (d.referencePrice + dist P.σ.scene.A P.σ.scene.T * Real.log (Nat.card (Fin P.σ.n → r.B)) -
        P.σ.n * P.σ.S ^ 180) := by
  have hβ : 0 ≤ P.σ.beta := by unfold Scale.beta; positivity
  rw [test_error hU hU' hβ r.proj_minus r.proj_plus hd]
  have ht := r.tail_bound R mid hw hn
  have ht1 := R.tmul' ht (R.wire P.σ.scene.A P.σ.scene.L d.MinusN)
  have ht2 := R.tmul' ht1 (R.wire P.σ.scene.M P.σ.scene.T d.PlusN)
  have ht3 := R.tmul' ht2 (R.wire P.σ.scene.M P.σ.scene.T d.Row)
  refine R.mono' (R.res' ht3 (route_res ..)) ?_
  simp only [Nat.card_eq_fintype_card, referencePrice, StackBound.benchmark, StackBound.fee]
  exact le_of_eq (by abel)

/-- A two-site test with cheap errors. -/
public theorem test (R : UpperPrice (ZMod p))
    {w : ℝ} {n : ℕ} (mid : R.HasMid w n) (hw : 2 ≤ w)
    (hn : Nat.card (TailIdx P.σ.n (Fin P.σ.N) d.D r.B r.V) ≤ n) :
    HasTest R P.σ.scene.A P.σ.scene.T (Fin P.σ.n → r.B) (Fin P.σ.n → r.V) d.layout
      (down ∘ d.U) (down ∘ d.C)
      (d.referencePrice + dist P.σ.scene.A P.σ.scene.T * Real.log (Nat.card (Fin P.σ.n → r.B)) -
        P.σ.n * P.σ.S ^ 180) := by
  choose D hD using restore r
  refine ⟨feed r.Fminus, readKernel D, ?_, ?_, ?_, ?_⟩
  -- Locality of the test kernels
  · intro x y hxy
    funext p v
    unfold feed
    rw [hxy.1.1 rfl]
  · intro x y hxy
    funext q v u
    unfold readKernel
    rw [hxy.1.2.2.2 rfl, hxy.2 rfl]
  -- On the helper stack the ideal result is zero
  · have z : tmul (0 : d.Index → ZMod p) (wire (Fin P.σ.n → r.B) (ZMod p)) = 0 := by
      funext x
      simp
    rw [← sub_zero (act _ _ _), ← z]
    refine cheap_error r R mid hw hn (isStack p d.helpers)
      (IsStack.zero _ _ _) D ?_
    intro e i j
    unfold helpers
    split
    · rw [red, Matrix.map_zero (h := (down).map_zero)]
      exact Robust.zero _ _
    · exact (hD e).1 i
  -- On the singleton stack the ideal result is that same stack with a packet wire
  · have hc := isStack p (d.spike (d.probe P.star false))
    refine cheap_error r R mid hw hn hc hc D ?_
    intro e i j
    unfold spike
    split
    · next h => rw [h]; exact (hD e).2
    · rw [red, Matrix.map_zero (h := (down).map_zero)]
      exact Robust.zero _ _

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage.Residue
