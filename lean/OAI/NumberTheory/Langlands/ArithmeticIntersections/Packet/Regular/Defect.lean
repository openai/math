module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.Bound

/-!
# Comparison defect

Numerical error for transporting a predicate through a common cut.
With two intervals on the same high endpoint (the second the twin
of the first), `defect` is how much transport along D from x can
miss the twin predicate; `shortfall` is how far D is from projecting
onto the first interval.

Here are estimates at the level of cuts, not yet tracking any tensor
factors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular

open Cut Pt

variable {S : Space} {I J : Ivl S} {D x y : Cut S}

def defect (g : Sym) (D x : Cut S) : ℝ :=
  (D ⊓ x).gap (g • x)

def shortfall (I : Ivl S) (D : Cut S) : ℝ :=
  I.hi.gap (D ⊔ I.lo)

theorem shortfall_prod (I J : Ivl S) (D E : Cut S) :
    shortfall (I.prod J) (D.prod E) = shortfall I D + shortfall J E := by
  simp only [shortfall,Ivl.prod_lo,Ivl.prod_hi,prod_sup_prod,gap_prod]

variable (g : Sym)

theorem defect_inf (D x y : Cut S) :
    defect g D (x ⊓ y) ≤ defect g D x + defect g D y := by
  rw [defect, Cut.smul_inf,
    show D ⊓ (x ⊓ y) = D ⊓ x ⊓ (D ⊓ y) by rw [inf_assoc, inf_left_comm x,
      ← inf_assoc D D,inf_idem]]
  exact Cut.gap_inf ..

theorem defect_lip (D x y : Cut S) :
    defect g D x ≤ defect g D y + dist x y := by
  unfold defect
  rw [dist_eq_gap]

  have a := Cut.gap_triangle (D ⊓ x) (D ⊓ y) (g • x)
  have b := Cut.gap_triangle (D ⊓ y) (g • y) (g • x)
  have c := Cut.gap_inf D D x y
  rw [gap_smul] at b
  rw [Cut.gap_self] at c
  linarith only [a,b,c]

theorem defect_sup (D : Cut S) (hx : I.Has x) (hy : I.Has y) :
    defect g D (x ⊔ y) ≤ shortfall I D + (defect g D x + defect g D y) := by
  rw [defect, Cut.smul_sup]
  refine (Cut.gap_triangle _ ((D ⊓ x) ⊔ (D ⊓ y)) _).trans
    (add_le_add ?_ (Cut.gap_sup ..))
  let z := x ⊓ (D ⊔ I.lo)
  have e : D ⊓ (z ⊔ y) = (D ⊓ x) ⊔ (D ⊓ y) := by
    unfold z
    rw [← inf_sup_assoc_of_le _ hx.1, sup_assoc, sup_of_le_right hy.1,
      inf_comm x D, inf_comm D (_ ⊔ y), sup_inf_assoc_of_le _ inf_le_left, inf_comm y D]
  rw [← e]
  calc
    _ ≤ (x ⊔ y).gap (z ⊔ y) := by simpa using Cut.gap_inf D D (x ⊔ y) (z ⊔ y)
    _ ≤ x.gap z := by simpa using Cut.gap_sup x z y y
    _ = x.gap (D ⊔ I.lo) := by simp [Cut.gap_def,z]
    _ ≤ _ := Cut.gap_mono_left hx.2 _

theorem defect_prod (D E x y : Cut S) :
    defect g (D.prod E) (x.prod y) = defect g D x + defect g E y := by
  simp only [defect,prod_inf_prod,Cut.smul_prod,gap_prod]

theorem defect_rev (D x : Cut S) :
    defect g D.rev x.rev = defect g D x := by
  simp only [defect,←rev_inf,Cut.smul_rev,gap_rev]

theorem defect_rot (D x : Cut S) :
    defect g (rot D) (rot x) = defect g D x := by
  simp only [defect,←rot_inf,smul_rot,gap_rot]

theorem defect_ident (h : D ≤ (g • I).hi) :
    defect g (D.prod D) I.ident ≤ defect g D I.lo := by
  rw [defect,Cut.smul_ident,Ivl.ident_eq (g • I)]
  let z := (D ⊓ I.lo).prod ⊥
  have le : D.prod D ⊓ I.ident ≤ (g • I).hi.diag ⊔ z := by
    rw [le_pair]
    rintro u v ⟨⟨hu,hv⟩,-,e⟩
    exact ⟨pair v v,⟨h hv,rfl⟩,pair (u-v) 0,⟨⟨D.sub_mem hu hv,e⟩,rfl⟩,by simp⟩
  refine (Cut.gap_mono_left le _).trans ((Cut.gap_sup ..).trans ?_)
  unfold z
  rw [Cut.gap_self,zero_add,gap_prod,Cut.gap_of_le bot_le,add_zero]
  exact le_rfl

private theorem dom_sup (r : x.Rel I J) : x ⊔ I.lo.prod J.hi = x.dom.prod J.hi := by
  refine le_antisymm (sup_le (le_prod.mpr ⟨le_rfl,r.ran_le⟩)
    (prod_mono r.has_dom.1 le_rfl)) ?_
  rw [le_pair]
  rintro u v ⟨⟨w,hw⟩,hv⟩
  exact ⟨_,hw,pair 0 (v-w),⟨Cut.zero_mem _, J.hi.sub_mem hv (r.2 hw).2⟩, by simp⟩

theorem defect_dom (D E : Cut S) (r : x.Rel I J) :
    defect g D x.dom ≤ shortfall I D + shortfall J E +
      (defect g (D.prod E) x + defect g D I.lo) := by
  have h := defect_sup g (D.prod E) r (I.has_lo.prod J.has_hi)
  rw [dom_sup r, defect_prod, shortfall_prod, defect_prod] at h
  linarith only [h]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular
