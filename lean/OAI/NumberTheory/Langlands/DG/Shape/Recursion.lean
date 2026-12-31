module

public import OAI.NumberTheory.Langlands.DG.Shape.Edge
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


/-!
Solving a linear recursion on edges of a shape. This is finite iteration
on each input, by conilpotence.
-/

namespace Shape

structure Recursion (K : Shape) (V : K.Obj → K.Obj → Gr) where
  base : ∀ i j, K.edge i j →ₗ[ℚ] V i j
  step : ∀ i j k, K.edge j k →ₗ[ℚ] V i j →ₗ[ℚ] V i k
  point : ∀ i j, step i j j (K.point j) = 0

abbrev EdgeMaps (K : Shape) (V : K.Obj → K.Obj → Gr) :=
  ∀ i j, K.edge i j →ₗ[ℚ] V i j

variable {K : Shape} {V : K.Obj → K.Obj → Gr} (R : K.Recursion V)
    {i j k : K.Obj}

namespace Recursion

def act (X : K.EdgeMaps V) (i k) : K.duo i k →ₗ[ℚ] V i k :=
  Gr.foldDuo fun j => (R.step i j k).compl₂ (X i j)

theorem act_join (X : K.EdgeMaps V) (a : K.edge j k) (b : K.edge i j) :
    R.act X i k (K.join a b) = R.step i j k a (X i j b) :=
  Gr.fold_joinDuo (fun j => (R.step i j k).compl₂ (X i j)) j a b

def next (X : K.EdgeMaps V) : K.EdgeMaps V :=
  fun i k => R.base i k + R.act X i k ∘ₗ K.delta.val

theorem next_eq (X : K.EdgeMaps V) (a : K.edge i k) :
    R.next X i k a = R.base i k a + R.act X i k (K.delta a) := rfl

theorem next_point (X : K.EdgeMaps V) (i) :
    R.next X i i (K.point i) = R.base i i (K.point i) := by
  rw [next_eq,K.delta_point,act_join,R.point,LinearMap.zero_apply,add_zero]

open Filter

private def good {A B : Type} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    (p : K.EdgeMaps V → (A →ₗ[ℚ] B)) : Submodule ℚ A where
  carrier := {a | ∀ᶠ n in atTop, ∀ X Y, p (R.next^[n] X) a = p (R.next^[n] Y) a}
  zero_mem' := .of_forall fun _ _ _ => by rw [map_zero,map_zero]
  add_mem' h k := (h.and k).mono fun _ ⟨h,k⟩ X Y => by rw [map_add,map_add,h X Y,k X Y]
  smul_mem' _ _ h := h.mono fun _ h X Y => by rw [map_smul,map_smul,h X Y]

private def S (i j) : Submodule ℚ (K.edge i j) :=
  R.good (fun X => X i j)
private def T (i j) : Submodule ℚ (K.duo i j) :=
  R.good (fun X => R.act X i j)


private theorem mem_of_delta {a : K.edge i j} (h : K.delta a ∈ R.T i j) :
    a ∈ R.S i j := by
  obtain ⟨n,w⟩ := eventually_atTop.mp h
  refine eventually_atTop.mpr ⟨n+1, ?_⟩
  rintro (_|m) l
  · omega
  intro X Y
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply',next_eq,next_eq,
    w m (by omega) X Y]

private theorem join_mem (a : K.edge j k) {b : K.edge i j} (h : b ∈ R.S i j) :
    K.join a b ∈ R.T i k :=
  Filter.Eventually.mono h fun _ w X Y => by rw [act_join,act_join,w X Y]

private theorem join_point (a : K.edge i j) : K.join (K.point j) a ∈ R.T i j :=
  Filter.Eventually.of_forall fun _ _ _ => by rw [act_join,act_join,R.point]; rfl

theorem eventual (a : K.edge i j) :
    ∀ᶠ n in atTop, ∀ X Y, R.next^[n] X i j a = R.next^[n] Y i j a := by
  have p (i) : K.point i ∈ R.S i i :=
    R.mem_of_delta (by rw [K.delta_point]; exact R.join_point _)
  refine K.edge_induction (fun i j a => a ∈ R.S i j) (fun _ _ _ _ => add_mem)
    (fun i _ => Submodule.smul_mem _ _ (p i)) ?_ a
  intro i j _ a _ e
  refine K.conil R.S ?_ i j a e
  intro x y _ b _ _ h
  have l : K.reducedSpan R.S x y ≤ R.T x y := by
    rw [PreShape.reducedSpan,Submodule.span_le]

    rintro _ ⟨_,_,_,_,m,_,_,_,_,_,_,rfl⟩
    exact R.join_mem _ m
  have t := l h
  change K.delta b - K.join (K.point y) b - K.join b (K.point x) ∈ _ at t
  have u := add_mem (add_mem t (R.join_mem b (p x))) (R.join_point b)
  rw [sub_add_cancel,sub_add_cancel] at u
  exact R.mem_of_delta u

theorem has_answer (a : K.edge i j) :
    ∃ b, ∀ᶠ n in atTop, ∀ X, R.next^[n] X i j a = b := by
  obtain ⟨n,h⟩ := (R.eventual a).exists
  refine ⟨R.next^[n] 0 i j a, eventually_atTop.mpr ⟨n,fun m le X => ?_⟩⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Function.iterate_add_apply]
  exact h _ _

def solve : K.EdgeMaps V := fun i j => {
  toFun a := (R.has_answer a).choose
  map_add' a b := by
    obtain ⟨_,c,s,t⟩ := ((R.has_answer (a+b)).choose_spec.and
      ((R.has_answer a).choose_spec.and (R.has_answer b).choose_spec)).exists
    rw [← c 0,map_add,s,t]
  map_smul' q a := by
    obtain ⟨_,c,s⟩ := ((R.has_answer (q • a)).choose_spec.and
      (R.has_answer a).choose_spec).exists
    rw [← c 0,map_smul,s]
    rfl
}

theorem eventually_solve (a : K.edge i j) :
    ∀ᶠ n in atTop, ∀ X, R.next^[n] X i j a = R.solve i j a :=
  (R.has_answer a).choose_spec

def Solution (X : K.EdgeMaps V) : Prop :=
  ∀ i j (a : K.edge i j), X i j a = R.base i j a + R.act X i j (K.delta a)

theorem solution : R.Solution R.solve := by
  intro i j a
  have l (u : K.duo i j) : ∀ᶠ n in atTop,
      R.act (R.next^[n] 0) i j u = R.act R.solve i j u := by
    induction u using Gr.duo_induction with
    | zero => exact .of_forall fun _ => by rw [map_zero,map_zero]
    | add _ _ h k => exact (h.and k).mono fun _ ⟨h,k⟩ => by rw [map_add,map_add,h,k]
    | join z _ b _ _ c =>
      refine (R.eventually_solve c).mono fun n h => ?_
      change R.act _ i j (K.join b c) = R.act _ i j (K.join b c)
      rw [act_join,act_join,h]
  obtain ⟨n,p,q⟩ := ((R.eventually_solve a).and (l (K.delta a))).exists
  rw [← p (R.next 0),← Function.iterate_succ_apply,Function.iterate_succ_apply',next_eq,q]

variable {R} {X Y : K.EdgeMaps V}

theorem Solution.solve (h : R.Solution X) : X = R.solve := by
  have e : R.next X = X := funext fun i => funext fun j => LinearMap.ext fun a => (h i j a).symm
  ext i j a
  obtain ⟨n,t⟩ := (R.eventually_solve a).exists
  have p := t X
  rwa [Function.iterate_fixed e] at p

theorem Solution.unique (h : R.Solution X) (k : R.Solution Y) : X = Y :=
  h.solve.trans k.solve.symm

variable (R)

theorem solve_deg (d : ℤ) (b : ∀ i j, OfDeg d (R.base i j))
    (s : ∀ i j k n a m c, Deg n a → Deg m c → Deg (n+m) (R.step i j k a c)) (i j) :
    OfDeg d (R.solve i j) := by
  have aux (n : ℕ) : ∀ i j, OfDeg d (R.next^[n] 0 i j) := by
    induction n with
    | zero => exact fun _ _ _ _ _ => Deg.zero ..
    | succ n ih =>
      intro i k p x hx
      rw [Function.iterate_succ_apply',next_eq]
      refine (b i k hx).add (Gr.foldDuo_ofDeg ?_ (K.delta.deg hx))
      intro j q a ha r c hc
      rw [show d+(q+r) = q+(d+r) by omega]
      exact s i j k _ _ _ _ ha (ih i j hc)
  intro m a ha
  obtain ⟨n,h⟩ := (R.eventually_solve a).exists
  rw [← h 0]
  exact aux n i j ha

end Recursion
end Shape
end OAI.NumberTheory.Langlands.DG
