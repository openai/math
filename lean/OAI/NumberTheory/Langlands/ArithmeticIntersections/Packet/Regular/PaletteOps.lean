module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.Palette

/-!
# Some derived linear operations

Composition, image, kernels, sum of graphs. The grammar has coordinate
projections built in implicitly: on a pair array their graphs are
rotations of the product of an identity graph and a high endpoint.
Thus compositions also give arbitrary coordinate projections. Together
with finite products/intersections, lattice sum and graph sum, the
usual linear pp-operations are available.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular

open Cut Pt

variable {S : Space} {P : Palette S} {a b c : Shape} {I J : Ivl S} {X Y R : Cut S}

namespace Gen

theorem ran (h : Gen P (a ⋈ b) R) : Gen P b R.ran := by
  rw [← dom_rev]; exact h.rev.dom

theorem seq (x : Gen P (a ⋈ b) X) (y : Gen P (b ⋈ c) Y) :
    Gen P (a ⋈ c) (X ≫ₖ Y) := by
  have h := ((x.prod (.hi c)).rotate.rotate.inf
    (y.prod (.hi a)).rotate).dom.rev
  convert h using 1
  apply ext_pair
  intro u w
  simp only [pair_mem_seq, pair_mem_rev, mem_dom, mem_inf, mem_rot, pair_mem_prod]
  refine exists_congr fun v => ⟨?_, fun h => ⟨h.1.1,h.2.1⟩⟩
  rintro ⟨hu,hv⟩
  exact ⟨⟨hu,y.rel.ran_le (mem_ran_of hv)⟩, hv, x.rel.dom_le (mem_dom_of hu)⟩

theorem image (r : Gen P (a ⋈ b) R) (x : Gen P a X) :
    Gen P b (R.image X) := by
  have h := (((Gen.hi a).prod x).seq r).ran
  rwa [prod_seq, ran_prod] at h

theorem mulVal (r : Gen P (a ⋈ b) R) : Gen P b R.mulVal := by
  rw [← r.rel.image_lo]
  exact r.image (.lo a)

theorem ker (r : Gen P (a ⋈ b) R) : Gen P a R.ker := by
  rw [← mulVal_rev]
  exact r.rev.mulVal


/-- Augmented addition triple. Slot order is ((x,y),z). -/
private def fork (X Y L : Cut S) : Cut S :=
  X.prod L ⊔ rot (rot (Y.rev.prod L))

private theorem mem_fork (x : Gen P (a ⋈ b) X) (y : Gen P (a ⋈ b) Y) (u v w : Pt S) :
    pair (pair u v) w ∈ fork X Y (P.arr a).lo ↔
      ∃ v₁ v₂, pair u v₁ ∈ X ∧ pair w v₂ ∈ Y ∧ v₁ + v₂ = v := by
  rw [fork, mem_sup, Pt.exists_pair, Pt.exists_pair]
  constructor
  · rintro ⟨u₁,v₁,w₁,⟨hx,hw⟩,q,hq,h⟩
    cases q using pair_induction
    rename_i q w₂
    cases q using pair_induction
    rename_i u₂ v₂
    rw [mem_rot, mem_rot, pair_mem_prod, pair_mem_rev] at hq
    simp only [pair_add_pair, pair_inj] at h
    rcases h with ⟨⟨rfl,rfl⟩,rfl⟩
    refine ⟨v₁,v₂,of_sub_mem_ker hx ?_,of_sub_mem_ker hq.1 ?_,rfl⟩
    · simpa using x.rel.lo_le_ker hq.2
    · simpa using y.rel.lo_le_ker hw
  · rintro ⟨v₁,v₂,hx,hy,rfl⟩
    exact ⟨u,v₁,0,⟨hx,Cut.zero_mem _⟩, pair (pair 0 v₂) w,
      by rw [mem_rot, mem_rot]; exact ⟨hy,Cut.zero_mem _⟩, by simp⟩

theorem add (x : Gen P (a ⋈ b) X) (y : Gen P (a ⋈ b) Y) :
    Gen P (a ⋈ b) (X + Y) := by
  have h₀ : Gen P (a ⋈ b ⋈ a) (fork X Y (P.arr a).lo) :=
    (x.prod (.lo a)).sup (y.rev.prod (.lo a)).rotate.rotate
  convert (h₀.inf ((Gen.ident a).prod (.hi b)).rotate).dom using 1
  apply ext_pair
  intro u v
  simp only [pair_mem_add, mem_dom, mem_inf, mem_fork x y, mem_rot, pair_mem_prod,
    Ivl.pair_mem_ident]
  constructor
  · rintro ⟨v₁,v₂,hx,hy,rfl⟩
    exact ⟨u,⟨v₁,v₂,hx,hy,rfl⟩,⟨(x.rel.2 hx).1, by simp⟩,
      Cut.add_mem _ (x.rel.2 hx).2 (y.rel.2 hy).2⟩
  · rintro ⟨w,⟨v₁,v₂,hx,hy,rfl⟩,⟨-,h⟩,-⟩
    exact ⟨v₁,v₂,hx,of_sub_mem_ker hy (y.rel.lo_le_ker (by simpa using neg_mem h)),rfl⟩

end Gen

theorem Obj.zero (i : Obj P a I) (j : Obj P b J) :
    Gen P (a ⋈ b) (I.zero J) := i.hi.prod j.lo

theorem Obj.ident (i : Obj P a I) : Gen P (a ⋈ a) I.ident := by
  convert ((Gen.ident a).inf (i.hi.prod i.hi)).sup (i.lo.prod i.lo) using 1
  refine le_antisymm ?_ (sup_le ?_ I.rel_ident.1)
  · rw [I.ident_eq]
    refine sup_le (le_trans ?_ le_sup_left) le_sup_right
    rw [le_pair]
    intro x y
    rw [pair_mem_diag]
    rintro ⟨h,rfl⟩
    exact ⟨⟨i.hi.has.2 h, by simp⟩,h,h⟩
  · rw [le_pair]
    rintro x y ⟨⟨-,h⟩,hx,-⟩
    exact ⟨hx,i.lo.has.1 h⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular
