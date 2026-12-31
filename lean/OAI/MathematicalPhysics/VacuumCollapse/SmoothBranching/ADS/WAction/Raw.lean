module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.WaveWBaseActionLocal
public import Mathlib.Topology.Instances.Matrix

/-!
# Two more estimates for Einstein variations

Useful in probing the quartic with widely separated frequencies.

* In the mixed second variation, terms that would see three
  derivatives of the variations are zero.
* Continuity on jets, so that for example multilinear estimates
  needn't be proved by expanding expressions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.Raw

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ext
open scoped DualNumber Matrix

attribute [local instance] dualRing dualAlg

variable {ι R : Type} [CommRing R] [Algebra ℚ R]

section

-- ε has weight one, the outer parameter has weight two.
-- Fee p allows terms of weight ≤ p.

private def cutoff : EE.Rel R[ε][ε] R[ε][ε] where
  r p x _ := (p < 1 → x.fst.snd = 0) ∧ (p < 2 → x.snd.fst = 0) ∧
    (p < 3 → x.snd.snd = 0)
  mono h l := ⟨fun j => h.1 (l.trans_lt j), fun j => h.2.1 (l.trans_lt j),
    fun j => h.2.2 (l.trans_lt j)⟩
  zero := by simp
  one := by simp
  half := by simp [EE.half_duo]
  add h k := by
    refine ⟨fun l => ?_, fun l => ?_, fun l => ?_⟩
    · simp [h.1 l, k.1 l]
    · simp [h.2.1 l, k.2.1 l]
    · simp [h.2.2 l, k.2.2 l]
  neg h := by simpa using h
  mul {p q a b _ _} h k := by
    refine ⟨fun l => ?_, fun l => ?_, fun l => ?_⟩
    · simp [h.1 (by omega), k.1 (by omega)]
    · simp [h.2.1 (by omega), k.2.1 (by omega)]
    · have h₁ : a.fst.snd * b.snd.fst = 0 := by
        by_cases hp : p < 1
        · rw [h.1 hp, zero_mul]
        · rw [k.2.1 (by omega), mul_zero]
      have h₂ : a.snd.fst * b.fst.snd = 0 := by
        by_cases hq : q < 1
        · rw [k.1 hq, mul_zero]
        · rw [h.2.1 (by omega), zero_mul]
      simp [h.2.2 (by omega), k.2.2 (by omega), h₁, h₂]

open Ext.EE (duo)

private theorem cutoff_low (x : R) :
    cutoff.r 0 (duo (duo x 0) 0) (duo (duo x 0) 0) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

private theorem cutoff_state [Fintype ι] (s : State ι R) {h k : MJ ι R}
    (hh : h.1 = 0) (hk : k.1 = 0) (dk : k.2.1 = 0) :
    let p := tangent (tangent s h) (constJ k)
    cutoff.state 1 0 p p := by
  have h0 : (constJ k).1 = 0 := by simp [constJ, duoJ, EE.duoM_zero, hk]
  have h1 (i) : (constJ k).2.1 i = 0 := by simp [constJ, duoJ, EE.duoM_zero, dk]
  dsimp only [tangent]
  rw [h0, hh]
  simp only [EE.linInv, EE.raise, dvol, mul_zero, zero_mul, neg_zero, Matrix.trace_zero]
  refine ⟨⟨fun i j => ?_, fun i j l => ?_, fun i j l r => ?_⟩,
    fun i j => cutoff_low _, cutoff_low _⟩
  · dsimp only [duoJ]
    rw [h0, hh]
    exact cutoff_low _
  · dsimp only [duoJ]
    rw [h1 i]
    exact ⟨fun h => False.elim (by omega), fun _ => rfl, fun _ => rfl⟩
  · exact ⟨fun h => False.elim (by omega), fun h => False.elim (by omega), fun _ => rfl⟩

theorem d2T_overweight [Fintype ι] (o : Kind) (s : State ι R) {h k : MJ ι R}
    (hh : h.1 = 0) (hk : k.1 = 0) (dk : k.2.1 = 0) :
    d2T o s h k = 0 := by
  ext i j
  exact (cutoff.T o (cutoff_state s hh hk dk) i j).2.2 (by decide)

end

variable [TopologicalSpace R] [IsTopologicalRing R]
variable {X : Type} [TopologicalSpace X]

private def cont : EE.Rel (X → R) (X → R) where
  r _ f _ := Continuous f
  mono h _ := h
  add := Continuous.add
  mul := Continuous.mul
  neg := Continuous.neg
  zero := continuous_const
  one := continuous_const
  half := continuous_const

variable {s : X → State ι R} {h k l : X → MJ ι R}

private theorem cont_jet (hh : Continuous h) : cont.jet 0 0 (stackJet h) (stackJet h) :=
  ⟨hh.fst.matrix_elem,
   fun i => ((continuous_apply i).comp hh.snd.fst).matrix_elem,
   fun i j => ((continuous_apply j).comp ((continuous_apply i).comp hh.snd.snd)).matrix_elem⟩

private theorem cont_state (hs : Continuous s) : cont.state 0 0 (stackState s) (stackState s) :=
  ⟨cont_jet hs.fst, hs.snd.fst.matrix_elem, hs.snd.snd⟩

private theorem cont_mat {f : X → Matrix ι ι R} (hf : cont.mat 0 (stackM f) (stackM f)) :
    Continuous f :=
  continuous_matrix hf

variable [Fintype ι] (o : Kind)

theorem continuous_T (hs : Continuous s) :
    Continuous (fun x => T o (s x)) := by
  apply cont_mat
  rw [stack_T]
  exact cont.T o (cont_state hs)

theorem continuous_dT (hs : Continuous s) (hh : Continuous h) :
    Continuous (fun x => dT o (s x) (h x)) := by
  apply cont_mat
  rw [stack_dT]
  exact cont.dT o (cont_state hs) (cont_jet hh)

theorem continuous_d2T (hs : Continuous s) (hh : Continuous h) (hk : Continuous k) :
    Continuous (fun x => d2T o (s x) (h x) (k x)) := by
  apply cont_mat
  rw [stack_d2T]
  exact cont.d2T o (cont_state hs) (cont_jet hh) (cont_jet hk)

theorem continuous_d3T (hs : Continuous s)
    (hh : Continuous h) (hk : Continuous k) (hl : Continuous l) :
    Continuous (fun x => d3T o (s x) (h x) (k x) (l x)) := by
  apply cont_mat
  rw [stack_d3T]
  exact cont.d3T o (cont_state hs) (cont_jet hh) (cont_jet hk) (cont_jet hl)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.Raw
