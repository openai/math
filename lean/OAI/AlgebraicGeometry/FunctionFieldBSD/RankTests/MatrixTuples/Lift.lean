module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.MatrixTuples.Base

/-!
# The context of one variable

Given scalar coefficients with auxiliary register indices, we can evaluate on a tuple,
allowing the identity as an extra letter. This operation is additive-exact and compatible
with perturbations, so lifts template approximations.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
open Function
open Module (finrank)

variable {k : Type} [Field k]


variable {Λ I Ξ : Type} [Fintype Λ] [Fintype I]

def Tuple.unital (t : Tuple k Λ) : Option Λ → Module.End k t.V
| none => LinearMap.id
| some a => t.op a

variable (c : Ξ → I → I → Option Λ → k)

abbrev liftTuple (t : Tuple k Λ) : Tuple k Ξ where
  V := I → t.V
  op a := LinearMap.pi fun i => ∑ j, ∑ b,
    c a i j b • (t.unital b ∘ₗ LinearMap.proj j)

namespace Lift
variable {t u v : Tuple k Λ}

theorem op (a x i) :
    (liftTuple c t).op a x i = ∑ j, ∑ b, c a i j b • t.unital b (x j) := by
  simp [liftTuple]

theorem hom (f : t.V →ₗ[k] u.V) (a x)
    (h : ∀ i b, f (t.op b (x i)) = u.op b (f (x i))) (i) :
    f ((liftTuple c t).op a x i) =
      (liftTuple c u).op a (fun j => f (x j)) i := by
  have h' j b : f (t.unital b (x j)) = u.unital b (f (x j)) := by
    cases b with
    | none => rfl
    | some b => exact h j b
  rw [op, op]; simp [h']

theorem iso (h : t.Iso u) : (liftTuple c t).Iso (liftTuple c u) := by
  obtain ⟨f,h⟩ := h
  exact ⟨.piCongrRight (fun _ : I => f),
    fun a x => funext (hom c f.toLinearMap a x (fun _ _ => h ..))⟩

theorem near {δ} (h : t.Near u δ) : (liftTuple c t).Near (liftTuple c u) δ := by
  obtain ⟨f,S,p,b⟩ := h
  exact ⟨.piCongrRight (fun _ : I => f), Submodule.pi Set.univ (fun _ : I => S),
    fun a x h => funext (hom c f.toLinearMap a x (fun i _ => p _ _ (h i (Set.mem_univ _)))),
    Tuple.pi_bound (fun _ => b)⟩

theorem ses (h : t.SES u v) : (liftTuple c t).SES (liftTuple c u) (liftTuple c v) := by
  obtain ⟨f,g,p,q,i,s,e⟩ := h
  exact ⟨Tuple.copyMap I f, Tuple.copyMap I g,
    fun a x => funext (hom c f a x (fun _ _ => p ..)),
    fun a x => funext (hom c g a x (fun _ _ => q ..)),
    Tuple.piShort i s e⟩

omit [Fintype I] in
def swap {J : Type} (X : J → Type) [∀ j, AddCommGroup (X j)] [∀ j, Module k (X j)] :
    (I → (∀ j, X j)) ≃ₗ[k] (∀ j, I → X j) where
  toFun v j i := v i j
  invFun v i j := v j i
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype I] in
def dist (X Y : Type) [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] :
    (I → X × Y) ≃ₗ[k] ((I → X) × (I → Y)) where
  toFun v := (fun i => (v i).1, fun i => (v i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pi {J : Type} [Finite J] (t : J → Tuple k Λ) :
    (liftTuple c (Tuple.pi t)).Iso (Tuple.pi fun j => liftTuple c (t j)) :=
  ⟨swap (fun j => (t j).V), fun a x => funext fun j =>
    funext (hom c (t := Tuple.pi t) (u := t j) (LinearMap.proj j) a x (fun _ _ => rfl))⟩

theorem prod :
    (liftTuple c (t.prod u)).Iso ((liftTuple c t).prod (liftTuple c u)) :=
  ⟨dist t.V u.V, fun a x => Prod.ext
    (funext (hom c (t := t.prod u) (u := t) (LinearMap.fst k t.V u.V) a x (fun _ _ => rfl)))
    (funext (hom c (t := t.prod u) (u := u) (LinearMap.snd k t.V u.V) a x (fun _ _ => rfl)))⟩

theorem app {C : Catalog k Λ} {D : Catalog k Ξ} {e b : ℝ}
    (templates : ∀ j, App D b (liftTuple c (C.item j)))
    (h : App C e t) : App D (b+e) (liftTuple c t) := by
  induction h with
  | item j => rw [add_zero]; exact templates j
  | pi _ ih => exact (App.pi ih).iso (pi ..).symm
  | of_copies _ ih => exact App.of_copies (ih.iso (pi ..))
  | near _ n le ih => exact ih.near (near c n) (by rw [add_assoc]; gcongr)
  | split _ ex ih => exact (ih.split (ses c ex)).iso (prod ..).symm

end Lift

variable {M : Type} [DecidableEq M] (L : Λ → Matrix M M k)

/-- Matrix with an identity option. -/
def opt : Option Λ → Matrix M M k
| none => 1
| some a => L a

def signal (x y : M) (b) := opt L b x y

variable [Fintype M]

omit [Fintype Λ] in
theorem opt_op (b v) :
    (ofMatrices L).unital b v = (opt L b).mulVec v := by
  change (M → k) at v
  cases b
  · rw [opt, Matrix.one_mulVec]; rfl
  · rfl

theorem Lift.matrix
    (T : Ξ → Matrix (I × M) (I × M) k)
    (h : ∀ a i x j y, T a (i,x) (j,y) = ∑ b, c a i j b * signal L x y b) :
    (ofMatrices T).Iso (liftTuple c (ofMatrices L)) := by
  refine ⟨LinearEquiv.curry k k I M, fun a v => funext fun i => funext fun x => ?_⟩
  change (I × M → k) at v
  let w : (liftTuple c (ofMatrices L)).V := fun j y => v (j, y)
  change (T a).mulVec v (i, x) = (liftTuple c (ofMatrices L)).op a w i x
  have hop := congrArg (fun u : (ofMatrices L).V => u x) (Lift.op c a w i)
  have hw : (liftTuple c (ofMatrices L)).op a w i x =
      (∑ j, ∑ b, c a i j b • ((opt L b).mulVec (w j) : (ofMatrices L).V)) x := by
    simp only [opt_op] at hop
    exact hop
  refine Eq.trans ?_ hw.symm
  change _ = (∑ j, ∑ b, c a i j b • (opt L b).mulVec (fun y => v (j, y))) x
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, h, Finset.sum_mul,
    signal, mul_assoc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
