module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Basic
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Display

/-!
# Splitting probes between subwords
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Engine
open Sheet Diag OAI.NumberTheory.HeckeWeil.AR C11 Word Cfg
open scoped Quaternion

set_option linter.unusedSectionVars false

variable [UPTheory] [Pack.Theory.{1}] [Coh.ChartTheory]
namespace Letter
variable {E : Engine} (L : Letter E)
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable [Nonempty I] [Nonempty J] [Nonempty K]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K]
open scoped RealInnerProductSpace

variable (e : J ⊕ K ≃ I)

/-- Split equivalence on the slot sets. -/
abbrev split := splitCoord e L.C

def leftIdx : (J × L.σ) ↪ I × L.σ where
  toFun := splitCoord e L.σ ∘ Sum.inl
  inj' := (splitCoord e L.σ).injective.comp Sum.inl_injective

def left := QMat.select (L.leftIdx e)

def right := QMat.select (splitCoord e L.σ ∘ Sum.inr)

theorem in_left (x : QCol (J × L.σ)) : L.left e * ((L.left e).adj * x) = x := by
  rw [← QMat.mul_assoc, left, QMat.select_mul_adj (L.leftIdx e).injective, QMat.one_mul]

theorem in_right (x : QCol (J × L.σ)) : L.right e * ((L.left e).adj * x) = 0 := by
  have h : L.right e * (L.left e).adj = 0 := by
    refine QMat.ext fun i j => ?_
    rw [right,left,QMat.select_mul_apply,QMat.adj_apply,QMat.select_apply]
    have n : L.leftIdx e j ≠ splitCoord e L.σ (.inr i) :=
      fun h => Sum.inl_ne_inr ((splitCoord e L.σ).injective h)
    rw [Function.comp_apply,ite_eq_right n,star_zero]; rfl
  rw [← QMat.mul_assoc,h,QMat.zero_mul]

theorem ext_lr {x y : QCol (I × L.σ)}
    (hl : L.left e * x = L.left e * y) (hr : L.right e * x = L.right e * y) :
    x = y := by
  refine QMat.ext fun p u => ?_
  obtain ⟨j|k,rfl⟩ := (splitCoord e L.σ).surjective p
  · have h := congrArg (fun z => z j u) hl
    rw [left,QMat.select_mul_apply,QMat.select_mul_apply] at h
    exact h
  · have h := congrArg (fun z => z k u) hr
    rw [right,QMat.select_mul_apply,QMat.select_mul_apply] at h
    exact h

variable (x : QCol (I × L.σ))

theorem separate_left :
    separate (L.left e * x) = separate x ∘ e ∘ Sum.inl :=
  funext fun j => QMat.ext fun i k => QMat.select_mul_apply (L.leftIdx e) x (j,i) k

theorem separate_right :
    separate (L.right e * x) = separate x ∘ e ∘ Sum.inr :=
  funext fun k => QMat.ext fun i t =>
    QMat.select_mul_apply (splitCoord e L.σ ∘ Sum.inr) x (k,i) t

theorem hm_left : L.hm (L.left e * x) = L.hm x ∘ e ∘ Sum.inl := by
  unfold hm
  rw [separate_left]
  rfl

theorem hm_right : L.hm (L.right e * x) = L.hm x ∘ e ∘ Sum.inr := by
  unfold hm
  rw [separate_right]
  rfl

theorem center_quad : (L.center I).quad x =
    (L.center J).quad (L.left e * x) + (L.center K).quad (L.right e * x) := by
  have h := L.shifts_split e (L.hm x)
  rw [← hm_left, ← hm_right, shifts, shifts, shifts, coord_hm, coord_hm, coord_hm,
      ← neg_add] at h
  exact neg_inj.mp h

theorem center_push : (L.center I).push (L.left e) = L.center J := by
  refine HMat.eq_of_quad fun _ => ?_
  rw [HMat.push_quad, L.center_quad e, in_left, in_right, HMat.quad_zero, add_zero]

theorem center_pair (Y : HMat (J × L.σ)) :
    ⟪L.center I,Y.pull (L.left e)⟫ = ⟪L.center J,Y⟫ := by
  rw [real_inner_comm,HMat.inner_pull,center_push,real_inner_comm]

end Letter
end OAI.NumberTheory.BSD.RADCOM.C10.Engine
