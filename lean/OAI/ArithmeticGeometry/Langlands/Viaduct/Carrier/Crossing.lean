module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Voyage
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Yard
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Restriction

/-!
# Tape crossing incurs only fixed leakage
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands

open ArithmeticIntersections Arith Filter
open scoped Ac _root_.Topology

variable {R : Arith} {V T : R.Bundle}


def Reach {L : ℝ} (p : Nat.Primes) (r s : Box L) (d : ℝ) : Prop :=
  ∃ b ≤ r, Cross p 1 b s (-d) 0

private lemma down_ker {P : PrimePlaces R} (hp : P.Valid)
    (p : Nat.Primes) (d : ℝ) (f : Mor V.obj T.obj) :
    down P p d (V.map T f).ker ≤ ((P.reduce p (-d) 0).map f).ker := by
  have := hp.spec (Set.mem_univ p)
  have h : (V.map T f).push (V.map T f).ker ≤ ⊥ := Mor.push_le_iff.mpr (by simp)
  have g := Mor.push_le_iff.mp ((P.spec p).push_sp_le (-d) 0 V T f h)
  rw [(P.spec p).sp_bot, Mor.pull_bot] at g
  exact g

lemma Trip.sweep (tr : Trip) {f : Nat.Primes → ℝ} (hf : Summable f) :
    Tendsto (fun i => ∑ p ∈ (tr.w i).s, f p) tr.u.f (𝓝 0) := by
  intro e he
  obtain ⟨s, hs⟩ := summable_iff_vanishing.mp hf e he
  exact (tr.fresh s).mono (fun _ g => hs _ g.symm)

variable [R.Coherent] {S : Scalar R} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}

variable (h : Yard S t) (hp : P.Valid)
include h hp

private lemma reaches {w d : ℝ} (hw : 0 ≤ w) {p : Nat.Primes} {r s : Box L}
    (g : Reach p r s d) :
    down P p d (gate t w r) ≤ (t.evR p s w (-d) 0).ker := by
  obtain ⟨b, br, x⟩ := g
  rw [← ((h.valid.res_comparison p (-d) 0 br).seq
    (h.valid.cross_comparison (h.uses p) x)).ev hw, Mor.ker_seq]
  have a : down P p d (gate t w r) ≤ (t.evR p r w (-d) 0).ker :=
    down_ker hp _ _ _
  rw [← Mor.pull_bot] at a
  exact a.trans (Mor.pull_mono _ bot_le)

lemma Yard.leakage [Freight P] (tr : Trip) {w : ℝ} (hw : 0 ≤ w) (s : Box L) (r : ℕ → Box L)
    (g : ∀ i, ∀ p ∈ (tr.w i).s, Reach p (r i) s ((tr.w i).d p)) :
    Tendsto (fun i => leak P (tr.w i) (gate t w (r i)) (gate t w s)) tr.u.f (𝓝 0) := by
  obtain ⟨d, ed⟩ := tr.same
  have sweep := tr.sweep (Freight.bridge (P := P) (V := t.T w) (T := t.S s w)
    (t.ev s w) d (ed 0 ▸ (tr.w 0).pos))
  apply squeeze_zero (fun i => leak_nn ..) _ sweep
  intro i
  rw [← ed i]
  exact Finset.sum_le_sum (fun p gp => gap_mono_left (reaches h hp hw (g i p gp)) _)

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
