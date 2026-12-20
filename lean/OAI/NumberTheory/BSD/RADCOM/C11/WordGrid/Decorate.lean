module
public import OAI.NumberTheory.BSD.RADCOM.C11.WordGrid.Defs
import OAI.NumberTheory.BSD.RADCOM.Selector.Finite
import OAI.NumberTheory.BSD.RADCOM.Selector.Glue
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Additive
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Wt

/-!
# Decorating grids by a finite commuting selector

The new lane label records the selector piece, forgetting old labels.
Preserves reindexing, product compatibility and integrality.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Sheet.Arr Sheet.Ob
attribute [local wt] Hom.src_arr Hom.tgt_arr

variable {C : Sheet} {X Y Z : C.Ob} {Λ : Type} [Finite Λ]

public theorem Selector.arr_eq_of_left (P : Selector X.End Λ)
    {a b : C.Arr} (hs : a.src = b.src) (ha : a.tgt = X) (hb : b.tgt = X)
    (h : ∀ i, (P {i}).arr ⊚ a = (P {i}).arr ⊚ b) : a = b := by
  let := Fintype.ofFinite Λ
  rw [← Arr.id_comp ha, ← Arr.id_comp hb]
  exact Arr.ext hs rfl fun x => by
    simp only [comp_apply, ← P.sum_event_apply]
    exact Finset.sum_congr rfl fun i _ => congrArg (fun f : C.Arr => f x) (h i)

namespace C11.Grid

variable [C.Linear KB] {I L : Type}

public structure Decoration (g : Grid X I L) (Λ : Type) where
  P : Selector X.End Λ
  commute (i : Λ) : g.Commutes (P {i})

variable {g : Grid X I L} (d : g.Decoration Λ)

namespace Decoration

private theorem hB (f) : d.P.Commutes (g.B f) :=
  d.P.commutes_iff.mpr fun i => (d.commute i).B f

private def B : (GridBase I Λ → KB) →ₐ[KB] X.End :=
  (d.P.combine g.B d.hB).comp (AlgHom.pi fun i =>
    AlgHom.pi fun w => Pi.evalAlgHom _ _ (i, w.2))

private theorem left (f i) :
    d.P {i} * d.B f = d.P {i} * g.B (fun w => f (i,w.2)) :=
  d.P.left_mix _ i

public section

def grid : Grid X I Λ where
  B := d.B
  σ := g.σ
  σ_zero := g.σ_zero
  σ_add := g.σ_add
  σ_mul_B a f := d.P.eq_of_left fun i => by
    have hc := (d.commute i).σ a
    rw [hc.left_comm, d.left, ← hc.left_comm, g.σ_mul_B, ← mul_assoc,
      ← mul_assoc, d.left]

theorem left_B (i f) : d.P {i} * d.grid.B f = d.P {i} * g.B (fun w => f (i,w.2)) :=
  d.left _ _

theorem left_arr (i f) :
    (d.P {i}).arr ⊚ (d.grid.B f).arr =
      (d.P {i}).arr ⊚ (g.B (fun w => f (i,w.2))).arr :=
  congrArg Hom.arr (d.left_B ..)

theorem σ (a) : d.grid.σ a = g.σ a := by rfl

theorem zone (f) : d.grid.zone f = g.zone f :=
  d.P.eq_of_left fun i => d.left_B i (fun w => f w.2)

private theorem color : d.grid.color = d.P.eval KB := by
  apply AlgHom.ext
  intro f
  rw [color_apply]
  refine d.P.eq_of_left fun i => ?_
  rw [d.left_B,d.P.left_eval,← g.B.commutes]
  rfl

theorem lane : d.grid.lane = d.P := by rw [Grid.lane,d.color,d.P.ofPi_eval]

theorem integral {c : Chart X.columnShell ℝ} (hg : g.Integral c) (hc : c.Law)
    (h : ∀ i, c.Integral X.oneCol X.oneCol (d.P {i}).arr) :
    d.grid.Integral c where
  B f := by
    classical
    let := Fintype.ofFinite Λ
    let a (i : Λ) := g.B (fun w => f (i,w.2))
    change c.Integral _ _ (d.P.mix a).arr
    rw [d.P.mix_eq]
    induction Finset.univ (α := Λ) using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact hc.integral_zero trivial trivial
    | insert i s hi hs =>
      rw [Finset.sum_insert hi]
      exact ((h i).comp hc (hg.B _)).add hc hs
  σ a := hg.σ a

variable {J K M N Λ' Λ'' : Type} [Finite Λ'] [Finite Λ'']
variable {g' : Grid Y J M} (d' : g'.Decoration Λ') {u : C.Arr}

theorem reindex {e : J ≃ I} {b : L ≃ M} (p : g.Reindex g' e b u)
    (l : Λ ≃ Λ')
    (q : ∀ i, (d.P {i}).arr ⊚ u = u ⊚ (d'.P {l i}).arr) :
    d.grid.Reindex d'.grid e l u where
  on := p.on
  iso := p.iso
  σ := p.σ
  B f := by
    have := p.on
    refine d.P.arr_eq_of_left (by wt) (by wt) (by wt) fun i => ?_
    rw [← comp_assoc, d.left_arr, ← comp_assoc _ u, q, comp_assoc u,
      d'.left_arr, ← comp_assoc u, ← q, comp_assoc _ u, ← p.B, comp_assoc]

variable [C.Tensor] {g'' : Grid Z K N} (d'' : g''.Decoration Λ'')

theorem isProd {e : J ⊕ K ≃ I} {b : L ≃ M × N} (p : g.IsProd g' g'' e b u)
    (l : Λ ≃ Λ' × Λ'')
    (q : ∀ i, (d.P {i}).arr ⊚ u = u ⊚ (d'.P {(l i).1}).arr * (d''.P {(l i).2}).arr) :
    d.grid.IsProd d'.grid d''.grid e l u where
  on := p.on
  iso := p.iso
  σ := p.σ
  B f f' := by
    have := p.on
    refine d.P.arr_eq_of_left (by wt) (by wt) (by wt) fun i => ?_
    rwₒ [← comp_assoc, d.left_arr, ← comp_assoc _ u, q, comp_assoc u,
      ← comp_mul_comp, d'.left_arr, d''.left_arr, comp_mul_comp,
      ← comp_assoc u, ← q, comp_assoc _ u, ← p.B, comp_assoc]

end
end Decoration
end C11.Grid
end OAI.NumberTheory.BSD.RADCOM
