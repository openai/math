module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Length
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone

/-!
# Decreasing limits commute with sums of compact subgroups
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Point.Stone

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]

theorem iInf_add_sup {ι : Type} [Nonempty ι] {A B : ι → AddSubgroup X}
    (h : E.Stone X)
    (hd : ∀ i j, ∃ k, A k ≤ A i ∧ B k ≤ B i ∧ A k ≤ A j ∧ B k ≤ B j)
    (ha : ∀ i, E.Compact (A i : Set X))
    (hb : ∀ i, E.Compact (B i : Set X)) :
    (⨅ i, A i ⊔ B i) = (⨅ i, A i) ⊔ (⨅ i, B i) := by
  apply le_antisymm _ (le_iInf fun i => sup_le_sup (iInf_le _ i) (iInf_le _ i))
  intro x hx
  let C := fun i => (A i : Set X) ×ˢ (B i : Set X)
  have hc : Directed (· ⊇ ·) C := by
    intro i j
    obtain ⟨k,a,b,c,d⟩ := hd i j
    exact ⟨k,Set.prod_mono a b,Set.prod_mono c d⟩
  let f : X × X → X := fun p => p.1 + p.2
  have hx' : x ∈ f '' (⋂ i, C i) := by
    rw [(h.prod h).image_iInter h (show E.Equivar f from Point.equivar_add) hc
      (fun i => h.compact_prod h (ha i) (hb i))]
    refine Set.mem_iInter.mpr fun i => ?_
    obtain ⟨a,ha,b,hb,hx⟩ := AddSubgroup.mem_sup.mp (AddSubgroup.mem_iInf.mp hx i)
    exact ⟨(a,b),⟨ha,hb⟩,hx⟩
  obtain ⟨p,hp,rfl⟩ := hx'
  rw [Set.mem_iInter] at hp
  exact AddSubgroup.mem_sup.mpr
    ⟨_,AddSubgroup.mem_iInf.mpr (fun i => (hp i).1),
     _,AddSubgroup.mem_iInf.mpr (fun i => (hp i).2),rfl⟩

/-- Membership in a sum by monotone relaxation of compact summands. -/
theorem sup_limit (h : E.Stone X) {U V : AddSubgroup X} {x : X}
    (A B : Set.Ioi (0:ℝ) → AddSubgroup X)
    (hma : Monotone A) (hmb : Monotone B)
    (ha : ∀ i, E.Compact (A i : Set X))
    (hb : ∀ i, E.Compact (B i : Set X))
    (hua : ∀ {y}, (∀ i, y ∈ A i) → y ∈ U)
    (hvb : ∀ {y}, (∀ i, y ∈ B i) → y ∈ V)
    (hx : ∀ i, x ∈ A i ⊔ B i) :
    x ∈ U ⊔ V := by
  have hs : (⨅ i, A i) ⊔ (⨅ i, B i) ≤ U ⊔ V :=
    sup_le_sup (fun _ hy => hua (AddSubgroup.mem_iInf.mp hy))
      (fun _ hy => hvb (AddSubgroup.mem_iInf.mp hy))
  apply hs
  rw [← h.iInf_add_sup (fun i j => ⟨min i j,hma (min_le_left ..),hmb (min_le_left ..),
    hma (min_le_right ..),hmb (min_le_right ..)⟩) ha hb]
  exact AddSubgroup.mem_iInf.mpr hx

end Point.Stone
end OAI.NumberTheory.Langlands.BlochKato.TP
