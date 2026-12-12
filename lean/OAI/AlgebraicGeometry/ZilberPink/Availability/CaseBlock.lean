module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.CaseOps
public import OAI.AlgebraicGeometry.ZilberPink.Availability.SplitBlock
public import OAI.AlgebraicGeometry.ZilberPink.Availability.BlockGauge
public import OAI.AlgebraicGeometry.ZilberPink.Availability.InducedGauge

/-! Coordinate blocks. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker
open Nonstandard PeriodBounds MarkedSystems FormalFlags FlagInterpolation

variable [M : World] [Arith M]
variable {i j t : Type} [DecidableEq i] [Fintype i] [DecidableEq j] [Fintype j]
  [DecidableEq t] [Fintype t]
variable {k β : ★ℝ}
variable {X : Case i} {Y : Case j} {Z : Case t} {m n v : ℕ}

namespace Case

variable {H : Case (i ⊕ j)}

/-- A triangular presentation, with possible re-gauging. -/
structure Block (k β : ★ℝ) (X : Case i) (H : Case (i ⊕ j)) (Y : Case j)
    (D : GL (i ⊕ j) (★ℝ)) : Prop where
  left : X.Into k β H (matInl i j _)
  right : H.Onto k β Y (matSnd i j _)
  upper : Upper X.D Y.D D
  like : GaugeClose (Subpower k) H.D D

def cut (H : Case (i ⊕ j)) (D : GL i (★ℝ)) : Case i :=
  ⟨pull (matInl i j _) H.F,pull (matInl i j _) H.G,D⟩

def quotient (H : Case (i ⊕ j)) (D : GL j (★ℝ)) : Case j :=
  ⟨push (matSnd i j _) H.F,push (matSnd i j _) H.G,D⟩

variable [Giant k]

lemma block (a : X.Into k β H (matInl i j _)) (b : H.Onto k β Y (matSnd i j _)) :
    ∃ D, Block k β X H Y D := by
  obtain ⟨D,d,e⟩ := like_upper a.gauge b.gauge
  exact ⟨D,a,b,d,e⟩

section
variable {D : GL (i ⊕ j) (★ℝ)}

lemma Block.costs (s : Block k β X H Y D) (c : H.Costs k m) :
    X.Costs k m ∧ Y.Costs k m := by
  have d := (c.regauge s.like).gauge
  refine ⟨⟨?_,?_,s.upper.left d⟩,⟨?_,?_,s.upper.right d⟩⟩
  · rw [← s.left.active.pull_eq,map_matInl]; exact c.active.preimage minj_matInl
  · rw [← s.left.dormant.pull_eq,map_matInl]; exact c.dormant.preimage minj_matInl
  · rw [← s.right.active.push_eq,map_matSnd]; exact c.active.image msurj_matSnd
  · rw [← s.right.dormant.push_eq,map_matSnd]; exact c.dormant.image msurj_matSnd

end

variable [Giant (swell k β)]

lemma Into.block (a : X.Into k β H (matInl i j _)) :
    ∃ Y D, Block k β X H Y D := by
  obtain ⟨E,e⟩ := exists_descend (Subpower k) H.D msurj_matSnd
  refine ⟨H.quotient E, Case.block a ⟨max_snd,?_,?_,e⟩⟩
  · have l := a.active; rw [map_matInl] at l; rw [map_matSnd]; exact l.snd
  · have l := a.dormant; rw [map_matInl] at l; rw [map_matSnd]; exact l.snd

lemma Onto.block (a : H.Onto k β Y (matSnd i j _)) :
    ∃ X D, Block k β X H Y D := by
  obtain ⟨E,e⟩ := exists_inherit (Subpower k) H.D minj_matInl
  refine ⟨H.cut E, Case.block ⟨max_inl,?_,?_,e⟩ a⟩
  · have l := a.active; rw [map_matSnd] at l; rw [map_matInl]; exact l.inl
  · have l := a.dormant; rw [map_matSnd] at l; rw [map_matInl]; exact l.inl

lemma into_inr (X : Case i) (Y : Case j) :
    Y.Into k β (X.sum Y) (matInr i j _) := by
  refine ⟨max_inr,?_,?_, Inherit.mk' (msq_matInr X.D.val Y.D.val)
    max_inr matSnd_mul_matInr max_snd⟩ <;>
    rw [map_matInr] <;>
    exact ⟨_,⟨matSnd_mul_matInr,maps_rows Maps.zero Maps.one,
      maps_cols Maps.zero Maps.one⟩,max_snd⟩

lemma onto_fst (X : Case i) (Y : Case j) :
    (X.sum Y).Onto k β X (matFst i j _) := by
  refine ⟨max_fst,?_,?_, Descend.mk' (msq_matFst X.D.val Y.D.val)
    max_fst matFst_mul_matInl max_inl⟩ <;>
    rw [map_matFst] <;>
    exact ⟨_,⟨matFst_mul_matInl,maps_rows Maps.one Maps.zero,
      maps_cols Maps.one Maps.zero⟩,max_inl⟩

end Case
end OAI.AlgebraicGeometry.ZilberPink.Availability
