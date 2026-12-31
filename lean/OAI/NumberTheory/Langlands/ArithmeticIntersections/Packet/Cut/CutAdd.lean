module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutHom

/-!
# Additive relation algebra
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Pt
variable {S : PP Mat} {I J K : Ivl S} {R T X Y : Cut S}

namespace Cut

@[gcongr] theorem neg_mono (h : R ≤ T) : -R ≤ -T := fun _ p => h p

instance : InvolutiveNeg (Cut S) where
  neg_neg _ := by
    apply ext_pair
    simp

theorem pair_mem_neg' {x y} : pair x y ∈ -R ↔ pair (-x) y ∈ R := by
  rw [pair_mem_neg]
  constructor
  · intro h
    simpa only [neg_neg] using pair_neg_mem h
  · intro h
    simpa only [neg_neg] using pair_neg_mem h

@[simp] theorem rev_neg (R : Cut S) : (-R).rev = -R.rev :=
  ext_pair fun _ _ => pair_mem_neg'

@[simp] theorem dom_neg (R : Cut S) : (-R).dom = R.dom := by
  refine ext fun x => ⟨?_, ?_⟩
  · rintro ⟨y, h⟩; exact ⟨-y, h⟩
  · rintro ⟨y, h⟩; exact ⟨-y, by simpa⟩

@[simp] theorem ker_neg (R : Cut S) : (-R).ker = R.ker := by ext; simp

@[simp] theorem ran_neg (R : Cut S) : (-R).ran = R.ran := by
  rw [← dom_rev, rev_neg, dom_neg, dom_rev]

@[simp] theorem mulVal_neg (R : Cut S) : (-R).mulVal = R.mulVal := by
  rw [← ker_rev, rev_neg, ker_neg, ker_rev]

@[simp] theorem image_neg (R X : Cut S) : (-R).image X = R.image X := by
  refine ext fun y => ?_
  simp only [mem_image, pair_mem_neg']
  constructor
  · rintro ⟨x, hx, hy⟩; exact ⟨-x, neg_mem hx, hy⟩
  · rintro ⟨x, hx, hy⟩; exact ⟨-x, neg_mem hx, by rwa [neg_neg]⟩

@[simp] theorem seq_neg (R T : Cut S) : R ≫ₖ (-T) = -(R ≫ₖ T) :=
  ext_pair fun _ _ => Iff.rfl

@[simp] theorem neg_seq (R T : Cut S) : (-R) ≫ₖ T = -(R ≫ₖ T) := by
  rw [← rev_inj, rev_neg, rev_seq, rev_seq, rev_neg, seq_neg]

theorem Rel.neg (h : R.Rel I J) : (-R).Rel I J :=
  mk (by rw [dom_neg]; exact h.dom_le) (by rw [ran_neg]; exact h.ran_le)
    (by rw [ker_neg]; exact h.lo_le_ker) (by rw [mulVal_neg]; exact h.lo_le_mulVal)

theorem Hom.neg (h : R.Hom I J) : (-R).Hom I J :=
  ⟨h.rel.neg, (dom_neg R).trans h.dom, (mulVal_neg R).trans h.mulVal⟩

theorem Iso.neg (h : R.Iso I J) : (-R).Iso I J :=
  ⟨h.hom.neg, by rw [rev_neg]; exact h.rev_hom.neg⟩

@[gcongr] theorem add_mono (h : R ≤ X) (k : T ≤ Y) : R + T ≤ X + Y := by
  rintro _ ⟨u, v, hu, hv, he⟩; exact ⟨u, v, h hu, k hv, he⟩

instance : AddCommSemigroup (Cut S) where
  add_assoc R T X := by
    refine ext_pair fun x y => ?_
    simp only [pair_mem_add]
    constructor
    · rintro ⟨_, v, ⟨t, u, ht, hu, rfl⟩, hv, rfl⟩
      exact ⟨t, _, ht, ⟨u, v, hu, hv, rfl⟩, (add_assoc ..).symm⟩
    · rintro ⟨t, _, ht, ⟨u, v, hu, hv, rfl⟩, rfl⟩
      exact ⟨_, v, ⟨t, u, ht, hu, rfl⟩, hv, add_assoc ..⟩
  add_comm R T := by
    refine ext_pair fun x y => ?_
    rw [pair_mem_add, pair_mem_add, exists_comm]
    exact exists_congr fun _ => exists_congr fun _ => by rw [and_left_comm, add_comm]

protected theorem neg_add (R T : Cut S) : -(R + T) = -R + -T := by
  refine ext_pair fun _ _ => ?_
  simp only [pair_mem_neg', pair_mem_add]

theorem pair_mem_sub {x y} : pair x y ∈ R - T ↔
    ∃ u v, pair x u ∈ R ∧ pair x v ∈ T ∧ u - v = y := by
  simp only [sub_def, pair_mem_add, pair_mem_neg]
  constructor
  · rintro ⟨u, v, hu, hv, rfl⟩
    exact ⟨u, -v, hu, hv, sub_neg_eq_add ..⟩
  · rintro ⟨u, v, hu, hv, rfl⟩
    exact ⟨u, -v, hu, by rwa [neg_neg], (sub_eq_add_neg ..).symm⟩

@[simp] theorem dom_add (R T : Cut S) : (R + T).dom = R.dom ⊓ T.dom := by
  refine ext fun x => ?_
  simp only [mem_dom, pair_mem_add, mem_inf]
  constructor
  · rintro ⟨_, u, v, hu, hv, _⟩; exact ⟨⟨u, hu⟩, v, hv⟩
  · rintro ⟨⟨u, hu⟩, v, hv⟩; exact ⟨_, u, v, hu, hv, rfl⟩

@[simp] theorem mulVal_add (R T : Cut S) : (R + T).mulVal = R.mulVal ⊔ T.mulVal := by
  refine ext fun y => ?_
  rw [mem_mulVal, pair_mem_add, mem_sup]
  constructor
  · rintro ⟨u, v, hu, hv, e⟩; exact ⟨u, hu, v, hv, e⟩
  · rintro ⟨u, hu, v, hv, e⟩; exact ⟨u, v, hu, hv, e⟩

theorem image_add_le (R T X : Cut S) : (R + T).image X ≤ R.image X ⊔ T.image X := by
  intro y
  rw [mem_image]
  rintro ⟨x, hx, hy⟩
  obtain ⟨u, v, hu, hv, e⟩ := pair_mem_add.mp hy
  exact ⟨u, ⟨x, hx, hu⟩, v, ⟨x, hx, hv⟩, e⟩

theorem ran_add_le (R T : Cut S) : (R + T).ran ≤ R.ran ⊔ T.ran := by
  rw [← image_dom (R + T)]
  exact (image_add_le ..).trans (sup_le_sup (image_le_ran ..) (image_le_ran ..))

theorem inf_le_ker_add (R T : Cut S) : R.ker ⊓ T.ker ≤ (R + T).ker :=
  fun _ h => pair_mem_add.mpr ⟨0, 0, h.1, h.2, zero_add _⟩

@[simp] theorem ker_sub (R T : Cut S) : (R - T).ker = (R ⊓ T).dom := by
  refine ext fun _ => ?_
  simp [pair_mem_sub, mem_dom, sub_eq_zero]

theorem add_prod (h : R.dom ≤ X) (k : Y ≤ R.mulVal) : R + X.prod Y = R := by
  apply Eq.symm
  apply eq_of_dom_mulVal
  · rw [le_pair]
    intro x y hy
    exact pair_mem_add.mpr ⟨y, 0, hy, ⟨h (mem_dom_of hy), zero_mem Y⟩, add_zero y⟩
  · rw [dom_add]; exact inf_le_left
  · rw [mulVal_add, mulVal_prod]; exact sup_le le_rfl k

protected theorem sub_self (R : Cut S) : R - R = R.dom.prod R.mulVal := by
  apply Eq.symm
  apply eq_of_dom_mulVal
  · rw [prod_le, ker_sub, inf_idem, sub_def, mulVal_add]
    exact ⟨le_rfl, le_sup_left⟩
  · rw [dom_prod, sub_def, dom_add]; exact inf_le_left
  · rw [mulVal_prod, sub_def, mulVal_add, mulVal_neg, sup_idem]

theorem add_neg (R : Cut S) : R + -R = R.dom.prod R.mulVal := Cut.sub_self R

theorem Rel.add (h : R.Rel I J) (g : T.Rel I J) : (R + T).Rel I J := by
  apply mk
  · rw [dom_add]; exact inf_le_left.trans h.dom_le
  · exact (ran_add_le ..).trans (sup_le h.ran_le g.ran_le)
  · exact (le_inf h.lo_le_ker g.lo_le_ker).trans (inf_le_ker_add ..)

  · rw [mulVal_add]; exact h.lo_le_mulVal.trans le_sup_left

theorem Hom.add (h : R.Hom I J) (g : T.Hom I J) : (R + T).Hom I J :=
  ⟨h.rel.add g.rel,
    by rw [dom_add, h.dom, g.dom, inf_idem],
    by rw [mulVal_add, h.mulVal, g.mulVal, sup_idem]⟩

theorem Rel.sub (h : R.Rel I J) (g : T.Rel I J) : (R - T).Rel I J := h.add g.neg

theorem Hom.sub (h : R.Hom I J) (g : T.Hom I J) : (R - T).Hom I J := h.add g.neg

theorem Rel.add_zero (h : R.Rel I J) : R + I.zero J = R := add_prod h.dom_le h.lo_le_mulVal

theorem Rel.zero_add (h : R.Rel I J) : I.zero J + R = R := (add_comm ..).trans h.add_zero

theorem Hom.sub_self (h : R.Hom I J) : R - R = I.zero J := by
  rw [Cut.sub_self, h.dom, h.mulVal]; rfl

theorem Hom.add_neg (h : R.Hom I J) : R + -R = I.zero J := h.sub_self

theorem add_seq (h : R.ran ≤ X.dom) (T : Cut S) :
    (R + T) ≫ₖ X = (R ≫ₖ X) + (T ≫ₖ X) := by
  refine ext_pair fun x z => ?_
  simp only [pair_mem_seq, pair_mem_add]
  constructor
  · rintro ⟨_, ⟨u, v, hu, hv, rfl⟩, hz⟩
    obtain ⟨w, hw⟩ := h (mem_ran_of hu)
    have h' := pair_sub_mem hz hw
    rw [add_sub_cancel_left] at h'
    exact ⟨w, _, ⟨u, hu, hw⟩, ⟨v, hv, h'⟩, add_sub_cancel ..⟩
  · rintro ⟨_, _, ⟨u, hu, hw⟩, ⟨v, hv, h'⟩, rfl⟩
    exact ⟨_, ⟨u, v, hu, hv, rfl⟩, pair_add_mem hw h'⟩

theorem seq_add (h : R.mulVal ≤ T.ker) (X : Cut S) :
    R ≫ₖ (T + X) = (R ≫ₖ T) + (R ≫ₖ X) := by
  refine ext_pair fun x z => ?_
  simp only [pair_mem_seq, pair_mem_add]
  constructor
  · rintro ⟨y, hy, u, v, hu, hv, e⟩
    exact ⟨u, v, ⟨y, hy, hu⟩, ⟨y, hy, hv⟩, e⟩
  · rintro ⟨u, v, ⟨y, hy, hu⟩, ⟨y', hy', hv⟩, e⟩
    exact ⟨y', hy', u, v, of_sub_mem_ker hu (h (sub_mem_mulVal hy' hy)), hv, e⟩

theorem Hom.add_seq (h : X.Hom J K) (g : R.Rel I J) (T : Cut S) :
    (R + T) ≫ₖ X = (R ≫ₖ X) + (T ≫ₖ X) :=
  Cut.add_seq (g.ran_le.trans h.dom.ge) T

theorem Hom.seq_add (h : R.Hom I J) (g : T.Rel J K) (X : Cut S) :
    R ≫ₖ (T + X) = (R ≫ₖ T) + (R ≫ₖ X) :=
  Cut.seq_add (h.mulVal.le.trans g.lo_le_ker) X

end Cut

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
