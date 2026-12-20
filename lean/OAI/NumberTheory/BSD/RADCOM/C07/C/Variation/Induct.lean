module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Variation.Net
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic

/-!
# Label peeling induction on variation networks

This reduces variation to two tasks:

* unlabelled variation;
* lifting along peeling of a single label.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.RankVar

open Sheet
universe u v

variable {T : Tower} {C : Sheet} [C.Tensor] [C.Linear KB]
variable {I : Type u} {E : Type v} [Fintype I] [Fintype E]

/-- Induction hypotheses at fixed incidence relation. -/
structure Steps (ℓ : C.LocLen) (Y : Tests T C) (σ : I → Finset E) : Prop where
  /-- Unlabelled. -/
  base {N : Net T C I E} {x} {row : E → QRow ℕ} {b : ℚ} :
    N.Valid ℓ σ → x ∈ N.S → 0 < b →
    (∀ e, (row e).Cols N.S) → (∀ e, (row e).Ray .E) →
    (∀ i, HMat.diagId {x} ≤ b • (∑ e ∈ σ i, (row e).sq)) →
    N.Bound ℓ Y x row b
  /-- Extension enabling peel. -/
  lift {N : Net T C I E} {i} : N.Valid ℓ σ → i ∈ N.S → ∀ k,
    ∃ (M : Net T C I E) (j : ℕ), M.Valid ℓ σ ∧ N.S ⊆ M.S ∧ j ∈ M.S ∧
      ∀ x ∈ N.S, ∀ (row : E → QRow ℕ), (∀ e, (row e).Cols N.S) →
      ∀ b, M.Bound ℓ Y x (fun e => peel i k j (row e)) b →
        N.Bound ℓ Y x row b

variable {ℓ : C.LocLen} {Y : Tests T C} {σ : I → Finset E}
  {N : Net T C I E} {x : ℕ} {row : E → QRow ℕ} {b : ℚ}

theorem Steps.bound_aux (h : Steps ℓ Y σ) (hb : 0 < b)
    (hn : N.Valid ℓ σ) (hx : x ∈ N.S)
    (hr : ∀ e, Label N.S (row e)) (hp : ∀ i, Pays (QMat.unitRow x) row (σ i) b)
    {L} (hL : L ⊆ all N.S) (hu : ∀ e, Uses L (row e)) :
    N.Bound ℓ Y x row b := by
  induction L using Finset.induction_on generalizing N row with
  | empty =>
    exact h.base hn hx hb (fun e => (hr e).cols)
      (fun e => (hu e).ray (hr e) (fun _ => hn.color))
      (fun i => by rw [← QMat.sq_unitRow]; exact (hp i).le)
  | @insert p L hnot ih =>
    rcases p with ⟨i,k⟩
    have hmem := hL (Finset.mem_insert_self (i,k) _)
    simp [all] at hmem
    obtain ⟨M,j,hm,hsub,hj,hlift⟩ := h.lift hn hmem.1 k
    apply hlift _ hx _ (fun e => (hr e).cols)
    exact ih hm (hsub hx)
      (fun e => (hr e).peel hsub hmem.1 hj k)
      (fun i' => (hp i').peel_axis i hmem.2 j)
      (fun _ ha => Finset.product_subset_product hsub le_rfl (hL (Finset.mem_insert_of_mem ha)))
      (fun e => (hu e).peel j)

theorem hasVariation_of_steps
    (h : ∀ (I : Type u) (E : Type v) [Fintype I] [Fintype E] (σ : I → Finset E),
      Steps ℓ Y σ) :
    HasVariation.{u,v} ℓ Y where
  bound {I E} _ _ {N σ x row b} hn hx hb hr hp d hd t ht := by
    let M : Net T C I (E × Fin 4) :=
      { N with node := fun e => N.node e.1, q := fun e => N.q e.1 }
    let σ' i := σ i ×ˢ (Finset.univ : Finset (Fin 4))
    have hm : M.Valid ℓ σ' := {
      hn with
      node := fun e => hn.node e.1
      q := fun e => hn.q e.1
      epi_q := fun hd e => hn.epi_q hd e.1
      factor := fun h => hn.factor (Finset.mem_product.mp h).1
    }
    have hr' (e : E × Fin 4) : Label M.S (rot (row e.1) e.2) := (hr e.1).rot _
    have hm' := (h I _ σ').bound_aux hb hm hx hr' (fun i => (hp i).rot)
      le_rfl (fun e => (hr' e).uses)
    refine (hm' d hd t ht).trans ?_
    dsimp [M]
    rw [Fintype.sum_prod_type]
    simp only [quad_rot, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    push_cast
    exact le_of_eq (by ring)

end OAI.NumberTheory.BSD.RADCOM.RankVar
