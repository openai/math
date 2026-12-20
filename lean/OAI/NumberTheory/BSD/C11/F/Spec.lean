module

public import OAI.NumberTheory.BSD.C11.F.Opt.Interface
public import OAI.NumberTheory.BSD.C11.TwoCol
public import OAI.NumberTheory.BSD.AG.Rel.Semi

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11
open ShaFiniteness AG AuxGeom MeasureTheory
open scoped Matrix

class SlopeLaw : Prop where
  surface {G : Stage} [G.Full] {ι : Type} [Fintype ι]
      {X : G.Obj} {D : QColumn (ι × Fin 2) X}
      {F : LexMod (powChart (ι × Fin 2)) G} {A : F.Rep D.domain}
      {α : Type} [MeasurableSpace α] [Nonempty α] {x : Label F.base.Cut α}
      {v : α → Score ι} {β : Set.Ioc (0:ℝ) 1}
      (h : FValid β D A) (k : FResolved D A x v)
      (ε : ι → ℤ) (V : VB surf.sp) (B : Matrix (Fin 2) (Fin 2) ℝ) (hV : Semi V B)
      (r : Fin 2 → ℝ) (z) :
    let U := V.pull (Map.lin (twoCol ε)ᵀ).hom
    ((D.wd (A.on U)).probe (colProbe r z)).Resolved (F.label x (.ofVB U))
      (fun o => (r ⬝ᵥ B *ᵥ r) * v o z (fun i => ε i))
  /-- Special case at multiples of the first-column theta. -/
  theta {G : Stage} [G.Full] {ι : Type} [Fintype ι]
      {X : G.Obj} {D : QColumn (ι × Fin 2) X}
      {F : LexMod (powChart (ι × Fin 2)) G} {A : F.Rep D.domain}
      {α : Type} [MeasurableSpace α] [Nonempty α] {x : Label F.base.Cut α}
      {v : α → Score ι} {β : Set.Ioc (0:ℝ) 1}
      (h : FValid β D A) (k : FResolved D A x v)
      (ε : ι → ℤ) (n : ℤ) (r : Fin 2 → ℝ) (z) :
    let U := (n • θ (Map.row ((twoCol ε)ᵀ 0))).vb
    ((D.wd (A.on U)).probe (colProbe r z)).Resolved (F.label x (.ofVB U))
      (fun o => (n:ℝ) * (r 0)^2 * v o z (fun i => ε i))
  rank {G : Stage} [G.Full] {ι : Type} [Fintype ι] [Nonempty ι]
      {X : G.Obj} {D : QColumn (ι × Fin 2) X}
      {F : LexMod (powChart (ι × Fin 2)) G} {A : F.Rep D.domain}
      {α : Type} [MeasurableSpace α] [Nonempty α] {x : Label F.base.Cut α}
      {v : α → Score ι} {β : Set.Ioc (0:ℝ) 1}
      (h : FValid β D A) (k : FResolved D A x v)
      (a : ℕ) (ha : 0 < a) (hb : β.val = (a:ℝ)⁻¹) :
    ∀ᵐ o ∂x.mass, Score.BoundedRank a (v o)

end OAI.NumberTheory.BSD.C11
