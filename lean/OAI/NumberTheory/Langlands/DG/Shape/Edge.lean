module

public import OAI.NumberTheory.Langlands.DG.Shape

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


namespace Shape

variable (K : Shape)

/-- Linear identities can be tested on points and homogeneous counit kernel. -/
theorem edge_induction (P : ∀ i j, K.edge i j → Prop)
    (add : ∀ i j x y, P i j x → P i j y → P i j (x+y))
    (point : ∀ i (q : ℚ), P i i (q • K.point i))
    (ker : ∀ i j n x, Deg n x → K.eps x = 0 → P i j x)
    {i j} (x) : P i j x := by
  induction x using Gr.induction with
  | pure n x hx =>
    by_cases h : i = j
    · subst j
      by_cases hn : n = 0
      · subst n
        rw [← sub_add_cancel x (K.eps x • K.point i)]
        refine add _ _ _ _ ?_ (point _ _)
        exact ker _ _ 0 _ (hx.sub ((K.deg_point _).smul _)) (by simp)
      exact ker _ _ _ _ hx (K.eps_deg hn hx)
    exact ker _ _ _ _ hx (K.eps_off h x)
  | add => apply add <;> assumption

theorem reducedSpan_mono {S T} (h : ∀ i j, S i j ≤ T i j)
    (i k) : K.reducedSpan S i k ≤ K.reducedSpan T i k := by
  apply Submodule.span_mono
  rintro _ ⟨j,x,hx,y,hy,e⟩
  exact ⟨j,x,h _ _ hx,y,h _ _ hy,e⟩

theorem reduced_mem {i j} (x : K.edge i j) (hx : K.eps x = 0) :
    K.reduced x ∈ K.reducedSpan (fun _ _ => ⊤) i j :=
  K.conil (fun i j => (K.reducedSpan (fun _ _ => ⊤) i j).comap K.reduced)
    (fun _ _ _ _ _ _ h => K.reducedSpan_mono (fun _ _ => le_top) _ _ h)
    i j x hx

/-- Evaluate on primitive part if a test kills all homogeneous pairs in reduced tensor. -/
theorem eval_delta {i k} {V : Type*} [AddCommGroup V] [Module ℚ V]
    (u : K.duo i k →ₗ[ℚ] V)
    (h : ∀ j n (x : K.edge j k) m (y : K.edge i j), Deg n x → Deg m y →
      K.eps x = 0 → K.eps y = 0 → u (K.join x y) = 0)
    (a : K.edge i k) (ha : K.eps a = 0) :
    u (K.delta a) = u (K.join (K.point k) a) + u (K.join a (K.point i)) := by
  have sub : K.reducedSpan (fun _ _ => ⊤) i k ≤ u.ker := by
    rw [PreShape.reducedSpan, Submodule.span_le]
    rintro _ ⟨j,x,-,y,-,n,m,hx,hy,p,q,rfl⟩
    exact h j _ _ _ _ hx hy p q
  have t : u (K.delta a - K.join (K.point k) a - K.join a (K.point i)) = 0 :=
    sub (K.reduced_mem a ha)
  rwa [map_sub,map_sub,sub_sub,sub_eq_zero] at t

end Shape
end OAI.NumberTheory.Langlands.DG
