module

public import OAI.NumberTheory.Langlands.DG.Cell.Move
public import OAI.NumberTheory.Langlands.DG.Quasi

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Cell

open Shape

variable {K : Shape}


variable {A B : Ch}

def Solvable (F : Chain A B) (U : Submodule ℚ A) (V : Submodule ℚ B)
    (n : ℤ) (r : A) (s : B) : Prop :=
  ∃ u v, Deg n u ∧ Deg (n-1) v ∧ u ∈ U ∧ v ∈ V ∧ A.d u = r ∧ F u + B.d v = s

structure Obstruction (F : Chain A B) (n : ℤ) (r : A) (s : B) : Prop where
  h₁ : Deg (1+n) r
  h₂ : Deg n s
  d₁ : A.d r = 0
  d₂ : B.d s = F r

variable {F : Chain A B} {U : Submodule ℚ A} {V : Submodule ℚ B}
  {n : ℤ} {r : A} {s : B}

theorem Obstruction.solve (e : Obstruction F n r s) (h : F.Fill n) :
    Solvable F ⊤ ⊤ n r s := by
  obtain ⟨u,v,hu,hv,p,q⟩ := h e.h₁ e.d₁ e.h₂ e.d₂
  exact ⟨u,v,hu,hv,trivial,trivial,p,q⟩

theorem solvable_zero : Solvable F U V n 0 0 :=
  ⟨0,0,.zero ..,.zero ..,zero_mem _,zero_mem _,map_zero _, by rw [map_zero,map_zero,add_zero]⟩

theorem homology_preimage (h : Function.Surjective (F.homology n))
    (hs : Deg n s) (d : B.d s = 0) : Solvable F ⊤ ⊤ n 0 s := by
  let y : B.cycles n := ⟨s,hs,d⟩

  obtain ⟨u,h⟩ := h (B.π n y)
  obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective _ u
  obtain ⟨v,hv,dv⟩ := (B.π_eq_zero_iff n (y - F.cycles n x)).mp
    (by rw [map_sub]; exact sub_eq_zero.mpr h.symm)
  refine ⟨x,v,x.2.1,hv,trivial,trivial,x.2.2,?_⟩
  change B.d v = s - F x at dv
  rw [dv,add_sub_cancel]

theorem Obstruction.solve_of (e : Obstruction F n r s) (h : Function.Surjective (F.homology n))
    {x : A} (hx : Deg n x) (d : A.d x = r) :
    Solvable F ⊤ ⊤ n r s := by
  obtain ⟨u,v,hu,hv,_,_,du,dv⟩ :=
    homology_preimage h (e.h₂.sub (F.deg hx)) (by rw [map_sub,e.d₂,F.d,d,sub_self])
  exact ⟨x+u,v,hx.add hu,hv,trivial,trivial,by rw [map_add,d,du,add_zero],
    by rw [map_add,add_assoc,dv,add_sub_cancel]⟩

def saddle (F : Chain A B) : Module.End ℚ (A × B) :=
  (A.d ∘ₗ LinearMap.fst _ _ _).prod
    (F.val ∘ₗ LinearMap.fst _ _ _ + B.d ∘ₗ LinearMap.snd _ _ _)

theorem saddle_mk (F : Chain A B) (u : A) (v : B) :
    saddle F (u,v) = (A.d u,F u + B.d v) := rfl

theorem Solvable.pair {m t k} (e : Solvable F U V (m+t) r s) (h : k = m-1) :

    ∃ u v, Deg (m+t) u ∧ Deg (k+t) v ∧ u ∈ U ∧ v ∈ V ∧ saddle F (u,v) = (r,s) := by
  obtain ⟨u,v,hu,hv,mu,mv,p,q⟩ := e
  rw [show k+t=m+t-1 by omega]
  exact ⟨u,v,hu,hv,mu,mv,by rw [saddle_mk,p,q]⟩

end Cell
end OAI.NumberTheory.Langlands.DG
