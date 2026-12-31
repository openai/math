module

public import OAI.NumberTheory.Langlands.AG.CycleAPI
import OAI.NumberTheory.Langlands.AG.Rep

/-!
# Spanning Chow by essential-support classes
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Set CategoryTheory AG Space

variable {k : Type} [Field k] [ChowBM k] [BMLaws (Space k)] [CycleAPI k]
  {X : Space k} [Good X] {s : Set X.Pt}

private lemma exists_rep (hs : IsClosed s) (w : CH (locus s)) :
    ∃ z ∈ Cy.supported s, Cy.rep s z = w := by
  have := locus.good hs
  refine (CycleAPI.split _).inductionOn w ?_ ?_
  · intro i a ha
    obtain ⟨z,hz,_,e⟩ := CycleAPI.rep_surj hs ha
    exact ⟨z,hz,e⟩
  · rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨_, add_mem hx hy, map_add _ _ _⟩

/-- Suppose for every nonempty closed subset there is a Chow class of
essentially this support (cannot come from any strictly smaller closed
subset), mapping into P. Then P is the whole group. -/
theorem essential_span (hs : IsClosed s) (P : Submodule ℚ (CH (locus s)))
    (h : ∀ {t : Set X.Pt}, IsClosed t → t.Nonempty → ∀ hts : t ⊆ s,
      ∃ w : CH (locus t), push (locus.sub hts) w ∈ P ∧
        ∀ {u : Set X.Pt}, IsClosed u → ∀ h : u ⊂ t,
          w ∉ LinearMap.range (push (locus.sub h.1)))
    (w : CH (locus s)) : w ∈ P := by
  classical
  have := CycleAPI.t0 X
  have eq (x y : X.Pt) (h₁ : x ≤ y) (h₂ : y ≤ x) : x = y :=
    (Specializes.antisymm h₁ h₂).eq
  obtain ⟨z₀,hz₀,rfl⟩ := exists_rep hs w
  refine Cy.maps_supported _ ?_ hz₀
  intro x
  induction x using (measure (fun x : X.Pt => (iDim x).toNat)).wf.induction with
  | h x ih =>
    intro hx
    have hxs := closure_minimal (singleton_subset_iff.mpr hx) hs
    have hx' : x ∈ closure ({x} : Set X.Pt) := subset_closure rfl
    obtain ⟨v,hp,he⟩ := h isClosed_closure ⟨_,hx'⟩ hxs
    obtain ⟨z,hz,rfl⟩ := exists_rep isClosed_closure v
    have hxy {y} (hy : y ∈ z.support) : x ≤ y :=
      specializes_iff_mem_closure.mpr ((Cy.mem_supported.mp hz) hy)
    have hxz : x ∈ z.support := by
      have hc := (Cy.carrier_subset isClosed_closure).mpr hz
      have hx'' : x ∈ Cy.carrier z := by
        by_contra hnx
        exact he (Cy.closed_carrier z) ⟨hc, fun he => hnx (he hx')⟩
          ⟨_, Cy.push_rep_sub (Cy.closed_carrier z) isClosed_closure hc
            (Cy.supported_carrier z)⟩
      obtain ⟨y,hy,hyx⟩ := mem_iUnion₂.mp hx''
      rwa [eq x y (hxy hy) (specializes_iff_mem_closure.mpr hyx)]
    rw [Cy.push_rep_sub isClosed_closure hs _ hz, Cy.as_sum z,
      ← Finset.add_sum_erase _ _ hxz, map_add, map_smul, map_sum] at hp
    refine (P.smul_mem_iff (Finsupp.mem_support_iff.mp hxz)).mp ?_
    refine (P.add_mem_iff_left ?_).mp hp
    apply P.sum_mem
    intro y hy
    rw [map_smul]
    obtain ⟨hne,hy⟩ := Finset.mem_erase.mp hy
    refine P.smul_mem _ (ih y ?_ (hxs ((Cy.mem_supported.mp hz) hy)))
    have hlt : x < y :=
      lt_of_le_not_ge (hxy hy) (fun hyx => hne (eq y x hyx (hxy hy)))
    have hi := iDim_lt (CycleAPI.dim_finite X) hlt
    exact (Int.toNat_lt_toNat ((iDim_nonneg _).trans_lt hi)).mpr hi

end OAI.NumberTheory.Langlands.AG
