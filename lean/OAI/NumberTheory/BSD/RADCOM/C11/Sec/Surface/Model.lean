module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Surface.Plane
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.ThetaMat
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Curve.Move
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Code.Exists
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Code.Length

/-!
# The surface code and its curve restrictions
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.SitePlane
open C11EC Sheet SectCode OAI.NumberTheory.HeckeWeil.AR AG AG.Space
open Ob Hom
open scoped Matrix

variable {I J Λ : Type} [Fintype I] [Fintype J]
  {C : Sheet} [C.Linear KB] {V : C.Ob}
  (p : SitePlane I J) (g : Grid V I Λ) (A : Atlas I Λ)

abbrev Site := Fin 2 → Γ

def line (w : GridBase I Λ) : Line surf :=
  thetaMat p.fee + (A.L w.1).pull (aff w.2 p.matrix)

def scalar (w : GridBase I Λ) : Submodule KB (Site → KB) := codeP (p.line A w)

theorem shape (w) : IsMat (p.line A w) (p.total A w.1) :=
  (isMat_thetaMat p.fee_symm).add ((A.isMat _).pull_aff _ _)

def returnSite (z : Site) : V.End := g.σ (affT 0 p.matrix z)

def code : SectCode V Site :=
  SectCode.model g.B (p.returnSite g) (p.scalar A)

section

variable [Fintype Λ] [CodeFacts]

theorem separable_over (S : Finset Γ) (h : ∀ i, p.total A i 0 0 < S.card) :
    ∃ U : Set Site, U.Finite ∧ (∀ a ∈ U, a 0 ∈ S) ∧ Separates (p.scalar A) U := by
  obtain ⟨T,-,hT⟩ := exists_finset_large (α := Γ) Set.infinite_univ
    (fun i ↦ p.total A i 1 1)
  refine ⟨_, S.finite_toSet.image2 (fun x y ↦ ![x,y]) T.finite_toSet,
    by rintro _ ⟨x,hx,y,_,rfl⟩; exact hx, ?_⟩
  exact fun w _ hu hz ↦ CodeFacts.surf_detect (p.shape A w) hu (h _) (hT _)
    (fun x hx y hy ↦ hz _ ⟨x,hx,y,hy,rfl⟩)

theorem separable : ∃ U, U.Finite ∧ Separates (p.scalar A) U := by
  obtain ⟨S,-,hS⟩ := exists_finset_large (α := Γ) Set.infinite_univ
    (fun i ↦ p.total A i 0 0)
  exact (p.separable_over A S hS).imp fun _ h ↦ ⟨h.1,h.2.2⟩

variable [C.Reg]

theorem model : (p.code g A).IsModel g.B (p.returnSite g) (p.scalar A) := by
  obtain ⟨_,hu,hs⟩ := p.separable A
  exact isModel _ (fun _ ↦ g.σ_unit _) hu hs

theorem detects_over (S : Finset Γ) (h : ∀ i, p.total A i 0 0 < S.card) :
    (p.code g A).Detects {a | a 0 ∈ S} := by
  obtain ⟨_,hu,hsub,hs⟩ := p.separable_over A S h
  exact ((p.model g A).detects_of_finite hu hs).mono (fun _ ↦ hsub _)

theorem rk [C.Length] [C.Complete] (h : p.Positive A) :
    (p.code g A).obj.rk = ∑ i, (p.total A i).det * len (g.lane.cut {i}) := by
  obtain ⟨_,hu,hs⟩ := p.separable A
  refine (p.model g A).rk_obj hu hs _ _ Prod.fst_surjective g.lane_eq_mask (fun i ↦ _) ?_
  intro w
  rw [scalar, CodeFacts.surf_finrank (p.shape A w) (h.total _)]
  exact_mod_cast Int.toNat_of_nonneg (h.total w.1).det_pos.le

end

def twist (a : Site) (w : BVec) : Twist :=
  ⟨_, _, (isMat_thetaMat p.fee_symm).pull_path a w⟩

omit [Fintype I] in
theorem deg_twist (a w) : (p.twist a w).deg = qval p.fee w := rfl

theorem pull_line (a w b) :
    (p.line A b).pull (path a w) =
      A.curveLine (p.matrix *ᵥ w) (affT 0 p.matrix a) (p.twist a w).L b := by
  have e : affT b.2 p.matrix a = b.2 + affT 0 p.matrix a := by
    funext i
    simp [affT, rowT]
  rw [line, Line.pull_add, ← Line.pull_comp, path_aff, e]
  rfl

/-- Restriction on cut images. -/
def Restricts (x : I → ℤ) (H : Twist) (e : Γ → Site) : Prop :=
  ∃ f : (p.code g A).obj.Hom (g.sec A x H).obj, ∀ X t,
    (g.sec A x H).valAt (f.arr.map X) t = (p.code g A).valAt X (e t)

theorem restrict [Fintype Λ] [CodeFacts] [C.Reg] (a w) :
    p.Restricts g A (p.matrix *ᵥ w) (p.twist a w) (pathT a w) := by
  obtain ⟨j,hj⟩ := g.curve_offset A (p.matrix *ᵥ w) (affT 0 p.matrix a) (p.twist a w)
  suffices ∃ f, ∀ t,
      (g.sec A (p.matrix *ᵥ w) (p.twist a w)).eval t ⊚ₜ f =
        (p.code g A).eval (pathT a w t) from
    this.imp fun _ hf X t ↦ valAt_map _ _ _ (hf t) X
  apply (p.model g A).lift
  intro u hu k hk
  obtain ⟨l,hl⟩ := (g.curve_model A (p.matrix *ᵥ w) (affT 0 p.matrix a)
    (p.twist a w).isTwist).generate (fun b t ↦ u b (pathT a w t)) (fun b ↦ by
      rw [Atlas.curveCode, ← pull_line]
      exact codeP_path (hu b) a w)
  exact ⟨j ⊚ₜ l, fun t ↦ by
    rw [← comp_assoc, hj, hl t, hk _, Grid.curveReturn, returnSite, affT_pathT]⟩

def row (z : Γ) : Twist := p.twist ![0,z] hor
def column (s : Γ) : Twist := p.twist ![s,0] ver
def diagonal (b : J → Γ) (j : J) : Twist := p.twist ![b j,0] (p.dir j)

section
omit [Fintype I]

theorem deg_row (z) : (p.row z).deg = p.k + Fintype.card J := p.fee_hor

theorem deg_column (s) : (p.column s).deg = p.k + ∑ j, (p.r j)^2 := p.fee_ver

theorem deg_diagonal (b j) : (p.diagonal b j).deg = qval p.fee (p.dir j) := rfl

end

/-- Horizontal coordinate on a graph at height z -/
def atGraph (b : J → Γ) (j : J) (z : Γ) : Γ := b j + p.r j • z

variable [Fintype Λ] [CodeFacts] [C.Reg]

theorem restrict_row (z) : p.Restricts g A p.x (p.row z) (fun s ↦ ![s,z]) := by
  have eq : pathT ![0,z] hor = fun s ↦ ![s,z] := by
    funext s i
    fin_cases i <;> simp [pathT, hor]
  simpa only [matrix_hor, eq] using! p.restrict g A ![0,z] hor

theorem restrict_column (s) : p.Restricts g A p.y (p.column s) (fun z ↦ ![s,z]) := by
  have eq : pathT ![s,0] ver = fun z ↦ ![s,z] := by
    funext z i
    fin_cases i <;> simp [pathT, ver]
  simpa only [matrix_ver, eq] using! p.restrict g A ![s,0] ver

theorem restrict_diagonal (b j) :
    p.Restricts g A (p.slope j) (p.diagonal b j)
      (fun z ↦ ![p.atGraph b j z,z]) := by
  have eq : pathT ![b j,0] (p.dir j) = fun z ↦ ![p.atGraph b j z,z] := by
    funext z i
    fin_cases i <;> simp [pathT, dir, atGraph]
  simpa only [matrix_dir, eq] using! p.restrict g A ![b j,0] (p.dir j)

end OAI.NumberTheory.BSD.RADCOM.C11.SitePlane
