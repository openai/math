module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Active
public import OAI.NumberTheory.Langlands.Tensor.ScoresAPI
import OAI.NumberTheory.Langlands.Tensor.Price.ScoreProof.Rate

/-! Scored activation via powered local boxes. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peak

open Tensor

variable {D : Club} {X I U V A : Type} {p : Price X ℚ} {x y : X}
  [Finite I] [Fintype U] [Fintype V] [Ring A] [Algebra ℚ A]
  {b : U → A} {a : V → A} {r : I × U × V → ℚ} {q : I → ℚ}

public theorem active_score (hD : D.Stable) (hp : p.Law .trivial)
    (ha : Activates D p x y) (ok : D.ok A) (F : Format X I) (s : I → ℝ)
    (h : Plays b a r (fun i => q i • 1)) :
    p.score F q s ≤ p.score (slot x y F) r (fun z => s z.1) := by
  classical
  apply csSup_le'
  rintro c ⟨ι,_,_,P,t,hP,hs,hc⟩
  refine le_csSup (Price.ScoreProof.bdd hp) ?_
  refine ⟨ι, inferInstance, inferInstance, {j | (fun i => (j i).1) ∈ P}, t, ?_,
    fun j hj => hs _ hj, hc.trans (add_le_add ?_ le_rfl)⟩
  · intro j hj
    refine hP _ (fun x => ?_)
    obtain ⟨k,hk,he⟩ := hj x
    exact ⟨_,hk,fun i => (he i).1⟩
  let := Fintype.ofFinite ι
  simp only [finprod_eq_prod_of_fintype]
  obtain ⟨d⟩ := hD ok ι
  have play := (h.amp_rat d).mask (· ∈ P)
  rw [show (fun j : ι → I => if j ∈ P then (∏ i, q (j i)) • (1 : d.dst) else 0) =
    (fun j => P.indicator (fun j => ∏ i, q (j i)) j • 1) by
      funext j; by_cases hj : j ∈ P <;> simp [hj]] at play
  refine (ha d.ok _ _ _ play).trans_eq ?_
  let e : (ι → I) × (ι → U) × (ι → V) ≃ (ι → I × U × V) := {
    toFun j i := (j.1 i,j.2.1 i,j.2.2 i)
    invFun k := (fun i => (k i).1, (fun i => (k i).2.1), fun i => (k i).2.2)
    left_inv _ := rfl
    right_inv _ := rfl
  }
  refine p.eval_equiv e ?_ ?_
  · simp only [e,Equiv.coe_fn_mk,slot,Format.pi_eqAt,Format.prod_eqAt,Format.single_eqAt]
    intro z j k
    constructor
    · intro h
      exact ⟨fun i => (h i).1, fun hz => funext fun i => (h i).2.1 hz,
        fun hz => funext fun i => (h i).2.2 hz⟩
    · rintro ⟨a,b,c⟩ i
      exact ⟨a i,fun hz => congrFun (b hz) i,fun hz => congrFun (c hz) i⟩
  · simp [e,Set.indicator]

end OAI.NumberTheory.Langlands.BlochKato.TP.Peak
