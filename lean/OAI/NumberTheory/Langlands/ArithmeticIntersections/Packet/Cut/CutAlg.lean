module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutRel
public import Mathlib.Order.ModularLattice

/-!
# Cut lattice and linear relations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Pt
namespace Cut

variable {S : PP Mat} {R T X Y : Cut S} {x x' y y' : Pt S}


theorem mem_sup_left (h : x ∈ X) : x ∈ X ⊔ Y :=
  ⟨x, h, 0, zero_mem Y, add_zero _⟩

theorem mem_sup_right (h : y ∈ Y) : y ∈ X ⊔ Y :=
  ⟨0, zero_mem X, y, h, zero_add _⟩

instance : IsModularLattice (Cut S) where
  sup_inf_le_assoc_of_le := by
    rintro X Y Z h _ ⟨⟨x, hx, y, hy, rfl⟩, hxy⟩
    exact ⟨x, hx, y, ⟨hy, (add_mem_cancel_left (h hx)).mp hxy⟩, rfl⟩

theorem pair_zero_mem (R : Cut S) : pair 0 0 ∈ R := by
  rw [pair_zero]; exact zero_mem R

theorem pair_add_mem (h : pair x y ∈ R) (h' : pair x' y' ∈ R) :
    pair (x + x') (y + y') ∈ R := by rw [← pair_add_pair]; exact add_mem h h'

theorem pair_sub_mem (h : pair x y ∈ R) (h' : pair x' y' ∈ R) :
    pair (x - x') (y - y') ∈ R := by rw [← pair_sub_pair]; exact sub_mem h h'

theorem pair_neg_mem (h : pair x y ∈ R) : pair (-x) (-y) ∈ R := by
  rw [← neg_pair]; exact neg_mem h

/-! ## Converse -/

@[simp] theorem rev_rev (R : Cut S) : R.rev.rev = R :=
  ext_pair fun _ _ => Iff.rfl

@[gcongr] theorem rev_mono (h : R ≤ T) : R.rev ≤ T.rev := fun _ hp => h hp

@[simp] theorem rev_le_rev : R.rev ≤ T.rev ↔ R ≤ T :=
  ⟨fun h => le_pair.mpr (fun _ _ hp => le_pair.mp h hp), rev_mono⟩

@[simp] theorem rev_inj : R.rev = T.rev ↔ R = T := by
  rw [le_antisymm_iff, rev_le_rev, rev_le_rev, ← le_antisymm_iff]

/-- Converse order isomorphism. -/
def revIso : Cut S ≃o Cut S where
  toFun := rev
  invFun := rev
  left_inv := rev_rev
  right_inv := rev_rev
  map_rel_iff' := rev_le_rev

theorem rev_sup (R T : Cut S) : (R ⊔ T).rev = R.rev ⊔ T.rev := revIso.map_sup _ _

theorem rev_inf (R T : Cut S) : (R ⊓ T).rev = R.rev ⊓ T.rev := revIso.map_inf _ _

@[simp] theorem rev_bot : (⊥ : Cut S).rev = ⊥ := revIso.map_bot

@[simp] theorem dom_rev (R : Cut S) : R.rev.dom = R.ran := ext fun _ => Iff.rfl
@[simp] theorem ran_rev (R : Cut S) : R.rev.ran = R.dom := ext fun _ => Iff.rfl
@[simp] theorem ker_rev (R : Cut S) : R.rev.ker = R.mulVal := ext fun _ => Iff.rfl
@[simp] theorem mulVal_rev (R : Cut S) : R.rev.mulVal = R.ker := ext fun _ => Iff.rfl

/-! ## Domain, range, kernel, multivalued part -/

theorem mem_dom_of (h : pair x y ∈ R) : x ∈ R.dom := ⟨_, h⟩
theorem mem_ran_of (h : pair x y ∈ R) : y ∈ R.ran := ⟨_, h⟩

@[gcongr] theorem dom_mono (h : R ≤ T) : R.dom ≤ T.dom := by
  rintro _ ⟨_, hp⟩; exact ⟨_, h hp⟩

@[gcongr] theorem ran_mono (h : R ≤ T) : R.ran ≤ T.ran := by
  rintro _ ⟨_, hp⟩; exact ⟨_, h hp⟩

@[gcongr] theorem ker_mono (h : R ≤ T) : R.ker ≤ T.ker := fun _ hp => h hp

@[gcongr] theorem mulVal_mono (h : R ≤ T) : R.mulVal ≤ T.mulVal := fun _ hp => h hp

theorem ker_le_dom (R : Cut S) : R.ker ≤ R.dom := fun _ hp => ⟨_, hp⟩

theorem mulVal_le_ran (R : Cut S) : R.mulVal ≤ R.ran := fun _ hp => ⟨_, hp⟩

theorem sub_mem_ker (h : pair x y ∈ R) (h' : pair x' y ∈ R) : x - x' ∈ R.ker := by
  rw [mem_ker, ← sub_self y]; exact pair_sub_mem h h'

theorem sub_mem_mulVal (h : pair x y ∈ R) (h' : pair x y' ∈ R) : y - y' ∈ R.mulVal := by
  rw [mem_mulVal, ← sub_self x]; exact pair_sub_mem h h'

theorem of_sub_mem_ker (h : pair x' y ∈ R) (hk : x - x' ∈ R.ker) : pair x y ∈ R := by
  simpa only [sub_add_cancel, zero_add] using pair_add_mem (mem_ker.mp hk) h

theorem of_sub_mem_mulVal (h : pair x y' ∈ R) (hk : y - y' ∈ R.mulVal) : pair x y ∈ R := by
  simpa only [zero_add, sub_add_cancel] using pair_add_mem (mem_mulVal.mp hk) h

theorem ker_inf (R T : Cut S) : (R ⊓ T).ker = R.ker ⊓ T.ker := ext fun _ => Iff.rfl

theorem mulVal_inf (R T : Cut S) : (R ⊓ T).mulVal = R.mulVal ⊓ T.mulVal :=
  ext fun _ => Iff.rfl

theorem dom_sup (R T : Cut S) : (R ⊔ T).dom = R.dom ⊔ T.dom := by
  refine le_antisymm ?_ (sup_le (dom_mono le_sup_left) (dom_mono le_sup_right))
  rintro x ⟨y, p, hp, q, hq, e⟩
  exact ⟨p.fst, ⟨p.snd, by simpa only [pair_eta]⟩, q.fst, ⟨q.snd, by simpa only [pair_eta]⟩, congrArg fst e⟩

theorem ran_sup (R T : Cut S) : (R ⊔ T).ran = R.ran ⊔ T.ran := by
  rw [← dom_rev, rev_sup, dom_sup, dom_rev, dom_rev]

theorem eq_of_dom_mulVal (h : R ≤ T) (h₁ : T.dom ≤ R.dom) (h₂ : T.mulVal ≤ R.mulVal) :
    R = T := by
  refine le_antisymm h (le_pair.mpr ?_)
  intro x y hy
  obtain ⟨y', hy'⟩ := h₁ (mem_dom_of hy)
  exact of_sub_mem_mulVal hy' (h₂ (sub_mem_mulVal hy (h hy')))

theorem eq_of_ran_ker (h : R ≤ T) (h₁ : T.ran ≤ R.ran) (h₂ : T.ker ≤ R.ker) :
    R = T :=
  rev_inj.mp (eq_of_dom_mulVal (rev_mono h) (by simpa only [dom_rev]) (by simpa only [mulVal_rev]))

/-! ## Product -/

attribute [gcongr] prod_mono

theorem le_prod : R ≤ X.prod Y ↔ R.dom ≤ X ∧ R.ran ≤ Y := by
  constructor
  · refine fun h => ⟨?_, ?_⟩
    · rintro x ⟨y, hp⟩; exact (h hp).1
    · rintro y ⟨x, hp⟩; exact (h hp).2
  · rintro ⟨h, k⟩
    exact le_pair.mpr fun _ _ hp => ⟨h (mem_dom_of hp), k (mem_ran_of hp)⟩

theorem prod_le : X.prod Y ≤ R ↔ X ≤ R.ker ∧ Y ≤ R.mulVal := by
  constructor
  · intro h
    exact ⟨fun x hx => le_pair.mp h ⟨hx, zero_mem Y⟩, fun y hy => le_pair.mp h ⟨zero_mem X, hy⟩⟩
  · rintro ⟨h, k⟩
    rw [le_pair]
    rintro x y ⟨hx, hy⟩
    simpa only [add_zero, zero_add, pair_eta] using pair_add_mem (mem_ker.mp (h hx)) (mem_mulVal.mp (k hy))

@[simp] theorem ker_prod (X Y : Cut S) : (X.prod Y).ker = X := by ext; simp

@[simp] theorem mulVal_prod (X Y : Cut S) : (X.prod Y).mulVal = Y := by ext; simp

@[simp] theorem dom_prod (X Y : Cut S) : (X.prod Y).dom = X := by
  refine le_antisymm (le_prod.mp le_rfl).1 ?_
  exact (ker_prod X Y).ge.trans (ker_le_dom _)

@[simp] theorem ran_prod (X Y : Cut S) : (X.prod Y).ran = Y := by
  refine le_antisymm (le_prod.mp le_rfl).2 ?_
  exact (mulVal_prod X Y).ge.trans (mulVal_le_ran _)

@[simp] theorem prod_le_prod : X.prod Y ≤ R.prod T ↔ X ≤ R ∧ Y ≤ T := by
  rw [prod_le, ker_prod, mulVal_prod]

@[simp] theorem prod_inj : X.prod Y = R.prod T ↔ X = R ∧ Y = T := by
  rw [le_antisymm_iff, prod_le_prod, prod_le_prod, and_and_and_comm,
    ← le_antisymm_iff, ← le_antisymm_iff]

@[simp] theorem rev_prod (X Y : Cut S) : (X.prod Y).rev = Y.prod X :=
  ext_pair fun _ _ => and_comm

@[simp] theorem prod_bot_bot : (⊥ : Cut S).prod ⊥ = ⊥ :=
  le_bot_iff.mp (prod_le.mpr ⟨bot_le, bot_le⟩)

theorem prod_inf_prod (X Y R T : Cut S) : X.prod Y ⊓ R.prod T = (X ⊓ R).prod (Y ⊓ T) :=
  ext fun _ => and_and_and_comm

theorem prod_sup_prod (X Y R T : Cut S) : X.prod Y ⊔ R.prod T = (X ⊔ R).prod (Y ⊔ T) := by
  apply eq_of_forall_ge_iff
  intro Z
  rw [sup_le_iff, prod_le, prod_le, prod_le, sup_le_iff, sup_le_iff]
  exact and_and_and_comm

@[simp] theorem dom_bot : (⊥ : Cut S).dom = ⊥ := by rw [← prod_bot_bot, dom_prod, prod_bot_bot]
@[simp] theorem ran_bot : (⊥ : Cut S).ran = ⊥ := by rw [← prod_bot_bot, ran_prod, prod_bot_bot]
@[simp] theorem ker_bot : (⊥ : Cut S).ker = ⊥ := by rw [← prod_bot_bot, ker_prod, prod_bot_bot]
@[simp] theorem mulVal_bot : (⊥ : Cut S).mulVal = ⊥ := by rw [← prod_bot_bot, mulVal_prod, prod_bot_bot]

/-! ## Image and preimage -/

@[gcongr] theorem image_mono (h : R ≤ T) (k : X ≤ Y) : R.image X ≤ T.image Y := by
  rintro y ⟨x, hx, hy⟩; exact ⟨x, k hx, h hy⟩

theorem image_mono_left (h : R ≤ T) : R.image X ≤ T.image X := image_mono h le_rfl

theorem image_mono_right (h : X ≤ Y) : R.image X ≤ R.image Y := image_mono le_rfl h

theorem image_le_ran (R X : Cut S) : R.image X ≤ R.ran := by
  rintro y ⟨_, _, hy⟩; exact ⟨_, hy⟩

theorem mulVal_le_image (R X : Cut S) : R.mulVal ≤ R.image X :=
  fun _ hy => ⟨_, zero_mem X, hy⟩

theorem image_eq_mulVal (h : X ≤ R.ker) : R.image X = R.mulVal := by
  refine le_antisymm ?_ (mulVal_le_image R X)
  rintro y ⟨x, hx, hy⟩
  simpa only [sub_zero] using sub_mem_mulVal hy (mem_ker.mp (h hx))

theorem image_eq_ran (h : R.dom ≤ X) : R.image X = R.ran := by
  refine le_antisymm (image_le_ran _ _) ?_
  rintro y ⟨x, hy⟩
  exact ⟨x, h (mem_dom_of hy), hy⟩

@[simp] theorem image_bot (R : Cut S) : R.image ⊥ = R.mulVal := image_eq_mulVal bot_le

@[simp] theorem image_ker (R : Cut S) : R.image R.ker = R.mulVal := image_eq_mulVal le_rfl

@[simp] theorem image_dom (R : Cut S) : R.image R.dom = R.ran := image_eq_ran le_rfl

@[simp] theorem image_inf_dom (R X : Cut S) : R.image (X ⊓ R.dom) = R.image X := by
  refine le_antisymm (image_mono_right inf_le_left) ?_
  rintro y ⟨x, hx, hy⟩
  exact ⟨x, ⟨hx, mem_dom_of hy⟩, hy⟩

@[simp] theorem image_sup_ker (R X : Cut S) : R.image (X ⊔ R.ker) = R.image X := by
  refine le_antisymm ?_ (image_mono_right le_sup_left)
  rintro y ⟨_, ⟨x, hx, z, hz, rfl⟩, hy⟩
  refine ⟨x, hx, ?_⟩
  simpa only [add_sub_cancel_right, sub_zero] using pair_sub_mem hy (mem_ker.mp hz)

/-- Image distributes over sum when one summand lies in the domain. -/
theorem image_sup (h : X ≤ R.dom) (Y : Cut S) :
    R.image (X ⊔ Y) = R.image X ⊔ R.image Y := by
  refine le_antisymm ?_ (sup_le (image_mono_right le_sup_left) (image_mono_right le_sup_right))
  rintro z ⟨_, ⟨x, hx, y, hy, rfl⟩, hz⟩
  obtain ⟨t, ht⟩ := h hx
  refine ⟨t, ⟨x, hx, ht⟩, z - t, ⟨y, hy, ?_⟩, add_sub_cancel ..⟩
  simpa only [add_sub_cancel_left] using pair_sub_mem hz ht

theorem rev_image_image (R X : Cut S) :
    R.rev.image (R.image X) = (X ⊓ R.dom) ⊔ R.ker := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro x ⟨y, ⟨x', hx', hy⟩, hxy⟩

    exact ⟨x', ⟨hx', mem_dom_of hy⟩, x - x', sub_mem_ker (pair_mem_rev.mp hxy) hy, add_sub_cancel ..⟩
  · rintro x ⟨hx, y, hy⟩
    exact ⟨y, ⟨x, hx, hy⟩, hy⟩
  · rw [← mulVal_rev]; exact mulVal_le_image _ _

theorem image_rev_image (R Y : Cut S) :
    R.image (R.rev.image Y) = (Y ⊓ R.ran) ⊔ R.mulVal := by
  simpa only [rev_rev, dom_rev, ker_rev] using rev_image_image R.rev Y

theorem image_le_iff (hx : X ≤ R.dom) (hy : R.mulVal ≤ Y) :
    R.image X ≤ Y ↔ X ≤ R.rev.image Y := by
  constructor
  · intro h
    refine le_trans ?_ (image_mono_right h)
    rw [rev_image_image, inf_of_le_left hx]
    exact le_sup_left
  · intro h
    refine (image_mono_right h).trans ?_
    rw [image_rev_image]
    exact sup_le inf_le_left hy

theorem image_inf_rev_image (X : Cut S) (hy : R.mulVal ≤ Y) :
    R.image (X ⊓ R.rev.image Y) = R.image X ⊓ Y := by
  refine le_antisymm (le_inf (image_mono_right inf_le_left) ?_) ?_
  · calc
      _ ≤ R.image (R.rev.image Y) := image_mono_right inf_le_right
      _ ≤ Y := by rw [image_rev_image]; exact sup_le inf_le_left hy
  · rintro y ⟨⟨x, hx, hxy⟩, hy⟩
    exact ⟨x, ⟨hx, y, hy, hxy⟩, hxy⟩

/-- Image distributes over intersection when one operand contains the kernel. -/
theorem image_inf (h : R.ker ≤ X) (Y : Cut S) :
    R.image (X ⊓ Y) = R.image X ⊓ R.image Y := by
  refine le_antisymm (le_inf (image_mono_right inf_le_left) (image_mono_right inf_le_right)) ?_
  rintro y ⟨⟨x, hx, hxy⟩, x', hx', hxy'⟩
  refine ⟨x', ⟨?_, hx'⟩, hxy'⟩
  simpa only [sub_add_cancel] using add_mem (h (sub_mem_ker hxy' hxy)) hx

/-! ## Composition -/

@[gcongr] theorem seq_mono (h : R ≤ T) (k : X ≤ Y) : R ≫ₖ X ≤ T ≫ₖ Y := by
  rintro _ ⟨_, hx, hy⟩
  exact ⟨_, h hx, k hy⟩

theorem seq_assoc (R T X : Cut S) : (R ≫ₖ T) ≫ₖ X = R ≫ₖ T ≫ₖ X := by
  refine ext_pair fun _ _ => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨_, h, k⟩, l⟩
    exact ⟨_, h, _, k, l⟩
  · rintro ⟨_, h, y, k, l⟩
    exact ⟨y, ⟨_, h, k⟩, l⟩

theorem rev_seq (R T : Cut S) : (R ≫ₖ T).rev = T.rev ≫ₖ R.rev :=
  ext_pair fun _ _ => exists_congr fun _ => and_comm

theorem image_seq (R T X : Cut S) : (R ≫ₖ T).image X = T.image (R.image X) := by
  refine ext fun _ => ⟨?_, ?_⟩

  · rintro ⟨_, h, _, k, l⟩; exact ⟨_, ⟨_, h, k⟩, l⟩
  · rintro ⟨_, ⟨_, h, k⟩, l⟩; exact ⟨_, h, _, k, l⟩

theorem ran_seq (R T : Cut S) : (R ≫ₖ T).ran = T.image R.ran := by
  refine ext fun _ => ⟨?_, ?_⟩
  · rintro ⟨_, _, h, k⟩; exact ⟨_, ⟨_, h⟩, k⟩
  · rintro ⟨_, ⟨_, h⟩, k⟩; exact ⟨_, _, h, k⟩

theorem mulVal_seq (R T : Cut S) : (R ≫ₖ T).mulVal = T.image R.mulVal :=
  ext fun _ => Iff.rfl

theorem dom_seq (R T : Cut S) : (R ≫ₖ T).dom = R.rev.image T.dom := by
  rw [← ran_rev, rev_seq, ran_seq, ran_rev]

theorem ker_seq (R T : Cut S) : (R ≫ₖ T).ker = R.rev.image T.ker := by
  rw [← mulVal_rev, rev_seq, mulVal_seq, mulVal_rev]

@[simp] theorem image_prod (X Y Z : Cut S) : (X.prod Y).image Z = Y :=
  le_antisymm ((image_le_ran ..).trans (ran_prod ..).le)
    ((mulVal_prod X Y).ge.trans (mulVal_le_image ..))

theorem prod_seq (X Y R : Cut S) : X.prod Y ≫ₖ R = X.prod (R.image Y) := by
  refine ext_pair fun _ _ => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨h, k⟩, l⟩; exact ⟨h, _, k, l⟩
  · rintro ⟨h, y, k, l⟩; exact ⟨y, ⟨h, k⟩, l⟩

theorem seq_prod (R X Y : Cut S) : R ≫ₖ X.prod Y = (R.rev.image X).prod Y := by
  rw [← rev_inj, rev_seq, rev_prod, prod_seq, rev_prod]

theorem sup_seq (h : R.ran ≤ X.dom) (T : Cut S) :
    (R ⊔ T) ≫ₖ X = (R ≫ₖ X) ⊔ (T ≫ₖ X) := by
  refine le_antisymm ?_ (sup_le (seq_mono le_sup_left le_rfl) (seq_mono le_sup_right le_rfl))
  rw [le_pair]
  intro x z
  rw [pair_mem_seq]
  rintro ⟨y, ⟨p, hp, q, hq, e⟩, hz⟩
  cases p using pair_induction
  cases q using pair_induction
  rw [pair_add_pair, pair_inj] at e
  rcases e with ⟨rfl, rfl⟩
  obtain ⟨u, hu⟩ := h (mem_ran_of hp)
  have v := pair_sub_mem hz hu
  rw [add_sub_cancel_left] at v
  exact ⟨_, pair_mem_seq.mpr ⟨_, hp, hu⟩, _, pair_mem_seq.mpr ⟨_, hq, v⟩,
    by rw [pair_add_pair, add_sub_cancel]⟩

theorem seq_sup (h : X.dom ≤ R.ran) (Y : Cut S) :
    R ≫ₖ (X ⊔ Y) = (R ≫ₖ X) ⊔ (R ≫ₖ Y) := by
  rw [← rev_inj, rev_seq, rev_sup, rev_sup, rev_seq, rev_seq]
  exact sup_seq (by rwa [ran_rev, dom_rev]) _

theorem inf_seq (h : X.ker ≤ R.mulVal) (T : Cut S) :
    (R ⊓ T) ≫ₖ X = (R ≫ₖ X) ⊓ (T ≫ₖ X) := by
  refine le_antisymm (le_inf (seq_mono inf_le_left le_rfl) (seq_mono inf_le_right le_rfl)) ?_
  rintro _ ⟨⟨u, hu, huz⟩, v, hv, hvz⟩
  exact ⟨v, ⟨of_sub_mem_mulVal hu (h (sub_mem_ker hvz huz)), hv⟩, hvz⟩

theorem seq_inf (h : R.mulVal ≤ X.ker) (Y : Cut S) :
    R ≫ₖ (X ⊓ Y) = (R ≫ₖ X) ⊓ (R ≫ₖ Y) := by
  rw [← rev_inj, rev_seq, rev_inf, rev_inf, rev_seq, rev_seq]
  exact inf_seq (by rwa [ker_rev, mulVal_rev]) _

end Cut
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
