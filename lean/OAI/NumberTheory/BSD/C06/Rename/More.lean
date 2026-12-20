module

public import OAI.NumberTheory.BSD.C06.Rename.Lex
public import OAI.NumberTheory.BSD.C06.XP.Affine
public import OAI.NumberTheory.BSD.C06.Poly.EulerAPI
import OAI.NumberTheory.BSD.C06.Poly.Tail
import OAI.NumberTheory.BSD.C06.Poly.Change

/-!
# Renaming and external products

Block change and Euler formulas.
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD

namespace RenameEq

section binary

variable {s t u v w z : Scope} {f g h : Axis → Axis}

theorem parts₂ (r : RenameEq u z h) (d : FParts₂ s t u)
    (l : RenameEq s v h) (m : RenameEq t w h) : FParts₂ v w z :=
  l.image ▸ m.image ▸ r.image ▸ d.image r.inj

theorem isAdd (r : RenameEq u z h) (d : FParts₂ s t u)
    (l : RenameEq s v h) (m : RenameEq t w h) :
    WidthAffine.IsAdd l.affine m.affine r.affine :=
  ⟨r.parts₂ d l m, d,
    by simp only [affine_A, ← d.add_graph, FMat.adj_add],
    by rw [affine_T,affine_T,affine_T,add_zero]⟩

theorem isAdd_of_eqOn (r : RenameEq u z h) (d : FParts₂ s t u)
    (l : RenameEq s v f) (m : RenameEq t w g)
    (e : Set.EqOn h f s) (e' : Set.EqOn h g t) :
    WidthAffine.IsAdd l.affine m.affine r.affine := by
  rw [l.affine_congr (l.congr e.symm) e.symm, m.affine_congr (m.congr e'.symm) e'.symm]
  apply r.isAdd d

end binary


section many

variable {ι : Type} [Fintype ι]
variable {s t : ι → Scope} {u v : Scope} {f : ι → Axis → Axis} {h : Axis → Axis}

omit [Fintype ι] in
theorem parts (r : RenameEq u v h) (d : FParts s u)
    (l : ∀ i, RenameEq (s i) (t i) h) : FParts t v :=
  (show (fun i => (s i).image h) = t from funext fun i => (l i).image) ▸
    r.image ▸ d.image r.inj

theorem isSum (r : RenameEq u v h) (d : FParts s u)
    (l : ∀ i, RenameEq (s i) (t i) h) :
    WidthAffine.IsSum (fun i => (l i).affine) r.affine :=
  ⟨r.parts d l, d, by simp only [affine_A, ← d.sum_graph, ← FMat.star_eq_adj, star_sum], by simp⟩

theorem isSum_of_eqOn (r : RenameEq u v h) (d : FParts s u)
    (l : ∀ i, RenameEq (s i) (t i) (f i))
    (e : ∀ i, Set.EqOn h (f i) (s i)) :
    WidthAffine.IsSum (fun i => (l i).affine) r.affine := by
  let m (i : ι) := (l i).congr (e i).symm
  rw [funext (fun i => (l i).affine_congr (m i) (e i).symm)]
  exact r.isSum d m

end many
end RenameEq


/-! ## Euler polynomial -/

open ShaFiniteness EP Filter
open scoped ComplexOrder

variable {s t : Scope} {f : Axis → Axis}

namespace RenameEq

variable (r : RenameEq s t f)
include r

theorem tail_tendsto :
    Tendsto (pullW (graphW s f)) (tail s) (tail t) :=
  tendsto_tail_iff.mpr ⟨(eventually_goodWidthIn s).mono (fun _ => r.pull_valid),
    fun _ hw => (EP.eventually_ge (r.adj_valid hw)).mono fun _ e =>
      (r.pull_adj hw.2).ge.trans (FMat.conj_le_conj e _)⟩

theorem tail_adj_tendsto :
    Tendsto (pullW (graphW s f).adj) (tail t) (tail s) := by
  rw [r.adj_graph]; exact r.symm.tail_tendsto

theorem pre_adj (P : Poly) (W : Width) :
    pre (graphW s f).adj P W = P (pullW (graphW s f).adj W) := by
  apply pre_star r.goodSubst_adj.toRealSubst
  rw [FMat.star_eq_adj, FMat.adj_adj]
  exact r.goodSubst.toRealSubst

theorem pre_adj_pull {P : Poly} (h : P.On s) (W : Width) :
    pre (graphW s f).adj P (pullW (graphW s f) W) = P W := by
  rw [r.pre_adj, pullW_pullW, r.mul_adj, pullW_proj, h W]

end RenameEq

namespace LexMod.HasGood

variable [AG.stage.GradeAPI] [EulerAPI]
variable {E : RankCircuits.EC.Geo} {C : Stage}
variable {F : LexMod (widthChart E s) C} (h : F.HasGood) (r : RenameEq s t f)
variable {v : C.Obj → ℝ}

include h

theorem euler_rename (hv : AdditiveInvariant v) :
    (F.rename r).euler v = EP.pre (graphW s f).adj (F.euler v) := by
  refine interpolate_eq (pre_on r.goodSubst_adj.toRealSubst r.graph_on.adj.1 _) ?_
  filter_upwards [r.tail_adj_tendsto.eventually (h.eventually_euler hv)] with W hw
  rw [r.pre_adj, hw]
  rfl

theorem euler_rename_pull (hv : AdditiveInvariant v) (W : Width) :
    (F.rename r).euler v (pullW (graphW s f) W) = F.euler v W := by
  rw [h.euler_rename r hv, r.pre_adj_pull (F.euler_on _)]

theorem volEuler_rename :
    (F.rename r).volEuler = EP.pre (graphW s f).adj F.volEuler :=
  h.euler_rename r .vol

theorem volEuler_rename_pull (W : Width) :
    (F.rename r).volEuler (pullW (graphW s f) W) = F.volEuler W :=
  h.euler_rename_pull r .vol W

end LexMod.HasGood
end OAI.NumberTheory.BSD
