module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RapidCut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
open BSD.Bound

/-- Prefix shapes and levels at indices. -/
structure Spot (X : RList) where
  sh : ℕ → Log.Shape
  ι : ∀ n, sh n → X
  inj : ∀ n, Function.Injective (ι n)
  range : ∀ n, Set.range (ι n) = {i | X.d i ≤ n}
  lvl : X → ℝ
  bound : ∃ C, ∀ i, |lvl i| ≤ C * X.r i

namespace Spot

variable {X Y : RList} (S : Spot X) (T : Spot Y)

lemma bound_pos : ∃ C > 0, ∀ i, |S.lvl i| ≤ C * X.r i := by
  obtain ⟨C, h⟩ := S.bound
  refine ⟨max C 1, lt_max_of_lt_right zero_lt_one, fun i =>
    (h i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩

lemma mem_range {n : ℕ} (i : X) :
    i ∈ Set.range (S.ι n) ↔ X.d i ≤ n := by rw [S.range]; rfl

lemma d_le (n : ℕ) (i : S.sh n) : X.d (S.ι n i) ≤ n :=
  (S.mem_range _).mp ⟨i, rfl⟩

lemma r_le (n : ℕ) (i : S.sh n) : X.r (S.ι n i) ≤ Nat.sqrt n :=
  Nat.sqrt_le_sqrt (S.d_le ..)

/-- Local inverse. -/
def atCut {n : ℕ} (i : X) (h : X.d i ≤ n) : S.sh n :=
  Classical.choose ((S.mem_range i).mpr h)

@[simp] lemma ι_atCut {n : ℕ} (i : X) (h : X.d i ≤ n) :
    S.ι n (S.atCut i h) = i :=
  Classical.choose_spec ((S.mem_range i).mpr h)

@[simp] lemma atCut_ι (n : ℕ) (i : S.sh n) :
    S.atCut (S.ι n i) (S.d_le n i) = i :=
  S.inj n (S.ι_atCut ..)

def equivCut (n : ℕ) : S.sh n ≃ X.cut n where
  toFun i := ⟨S.ι n i, S.d_le n i⟩
  invFun i := S.atCut i.val i.prop
  left_inv i := S.atCut_ι n i
  right_inv _ := Subtype.ext (S.ι_atCut ..)

@[simp] lemma equivCut_val (n : ℕ) (i : S.sh n) :
    (S.equivCut n i).val = S.ι n i := rfl

@[simp] lemma ι_equivCut_symm (n : ℕ) (i : X.cut n) :
    S.ι n ((S.equivCut n).symm i) = i.val :=
  S.ι_atCut _ i.prop

lemma poly_card : Poly (fun n : ℕ => n) (fun n => Fintype.card (S.sh n)) :=
  X.poly_card_cut.congr fun n => congrArg _ (Fintype.card_congr (S.equivCut n).symm)

lemma moderate_card : Moderate (fun n : ℕ => ell n) (fun n => Fintype.card (S.sh n)) := by
  have h := S.poly_card
  growth_bound

variable {n m l : ℕ}

def incl (h : n ≤ m) : S.sh n ↪ S.sh m :=
  ((S.equivCut n).toEmbedding.trans (X.cutMap h)).trans (S.equivCut m).symm.toEmbedding

@[simp] lemma ι_incl (h : n ≤ m) (i : S.sh n) :
    S.ι m (S.incl h i) = S.ι n i :=
  S.ι_atCut _ ((S.d_le n i).trans h)

@[simp] lemma incl_refl (i : S.sh n) : S.incl le_rfl i = i :=
  S.inj n (S.ι_incl ..)

lemma incl_trans (h : n ≤ m) (k : m ≤ l) (i : S.sh n) :
    S.incl (h.trans k) i = S.incl k (S.incl h i) :=
  S.inj l (by simp)

lemma incl_atCut (h : n ≤ m) (i : X) (hi : X.d i ≤ n) :
    S.incl h (S.atCut i hi) = S.atCut i (hi.trans h) :=
  S.inj m (by simp)

lemma mem_range_incl (h : n ≤ m) (i : S.sh m) :
    i ∈ Set.range (S.incl h) ↔ X.d (S.ι m i) ≤ n := by
  constructor
  · rintro ⟨j, rfl⟩
    rw [ι_incl]
    exact S.d_le ..
  · intro hi
    exact ⟨S.atCut _ hi, S.inj m (by simp)⟩

@[instance_reducible] def unit : Spot 1 where
  sh _ := 1
  ι _ := id
  inj _ := Function.injective_id
  range _ := by simp
  lvl _ := 0
  bound := ⟨0, by simp⟩

@[simp] lemma ι_unit (i : unit.sh n) : unit.ι n i = i := rfl
@[simp] lemma lvl_unit (i : (1 : RList)) : unit.lvl i = 0 := rfl

/-- Negate levels. -/
@[instance_reducible] def flip : Spot X :=
  { S with lvl := fun i => -S.lvl i, bound := by simpa using S.bound }

@[simp] lemma ι_flip (i : S.sh n) : S.flip.ι n i = S.ι n i := rfl
@[simp] lemma lvl_flip (i : X) : S.flip.lvl i = -S.lvl i := rfl

@[simp] lemma incl_flip (h : n ≤ m) : S.flip.incl h = S.incl h := rfl

@[simp] lemma flip_flip : S.flip.flip = S := by
  simp [flip]

@[instance_reducible] def sum : Spot (X + Y) where
  sh n := S.sh n + T.sh n
  ι n := Sum.map (S.ι n) (T.ι n)
  inj n := Sum.map_injective.mpr ⟨S.inj n, T.inj n⟩
  range n := by
    apply Set.Subset.antisymm
    · rintro _ ⟨(i | i), rfl⟩
      · exact S.d_le n i
      · exact T.d_le n i
    · rintro (i | i) h
      · exact ⟨.inl (S.atCut i h), congrArg Sum.inl (S.ι_atCut ..)⟩
      · exact ⟨.inr (T.atCut i h), congrArg Sum.inr (T.ι_atCut ..)⟩
  lvl := Sum.elim S.lvl T.lvl
  bound := by
    obtain ⟨C, h⟩ := S.bound
    obtain ⟨D, k⟩ := T.bound
    refine ⟨max C D, ?_⟩
    rintro (i | i)
    · exact (h i).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
    · exact (k i).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

@[simp] lemma ι_sum_inl (i : S.sh n) :
    (S.sum T).ι n (.inl i) = .inl (S.ι n i) := rfl

@[simp] lemma lvl_sum_inl (i : X) :
    (S.sum T).lvl (.inl i) = S.lvl i := rfl

lemma incl_sum_inl (h : n ≤ m) (i : S.sh n) :
    (S.sum T).incl h (.inl i) = .inl (S.incl h i) :=
  (S.sum T).inj m (by simp)

@[simp] lemma ι_sum_inr (i : T.sh n) :
    (S.sum T).ι n (.inr i) = .inr (T.ι n i) := rfl

@[simp] lemma lvl_sum_inr (i : Y) :
    (S.sum T).lvl (.inr i) = T.lvl i := rfl

lemma incl_sum_inr (h : n ≤ m) (i : T.sh n) :
    (S.sum T).incl h (.inr i) = .inr (T.incl h i) :=
  (S.sum T).inj m (by simp)

@[instance_reducible] def prod : Spot (X * Y) where
  sh n := S.sh n * T.sh n
  ι n := Prod.map (S.ι n) (T.ι n)
  inj n := (S.inj n).prodMap (T.inj n)
  range n := by
    apply Set.Subset.antisymm
    · rintro _ ⟨i, rfl⟩
      exact max_le (S.d_le n i.1) (T.d_le n i.2)
    · rintro ⟨i, j⟩ (h : max (X.d _) (Y.d _) ≤ n)
      obtain ⟨hi, hj⟩ := max_le_iff.mp h
      exact ⟨(S.atCut i hi, T.atCut j hj), Prod.ext (S.ι_atCut ..) (T.ι_atCut ..)⟩
  lvl i := S.lvl i.1 + T.lvl i.2
  bound := by
    obtain ⟨C, hC, h⟩ := S.bound_pos
    obtain ⟨D, hD, k⟩ := T.bound_pos
    refine ⟨C + D, fun i => (abs_add_le ..).trans ((add_le_add (h i.1) (k i.2)).trans ?_)⟩
    rw [add_mul, RList.r_mul]
    gcongr <;> simp

@[simp] lemma ι_prod (i : (S.prod T).sh n) :
    (S.prod T).ι n i = (S.ι n i.1, T.ι n i.2) := rfl

@[simp] lemma lvl_prod (i : (X * Y : RList)) :
    (S.prod T).lvl i = S.lvl i.1 + T.lvl i.2 := rfl

lemma incl_prod (h : n ≤ m) (i : (S.prod T).sh n) :
    (S.prod T).incl h i = (S.incl h i.1, T.incl h i.2) := by
  apply (S.prod T).inj m
  rw [ι_incl, ι_prod, ι_prod]
  simp

variable {J : Type} [Fintype J] [DecidableEq J] {U : J → RList} (F : ∀ j, Spot (U j))

@[instance_reducible] def sigma : Spot (RList.sigma U) where
  sh n := Log.Shape.sigma fun j => (F j).sh n
  ι n i := ⟨i.1, (F i.1).ι n i.2⟩
  inj n := by
    rintro ⟨j, i⟩ ⟨j', i'⟩ h
    have : j = j' := congrArg Sigma.fst h
    subst j'
    have : (F j).ι n i = (F j).ι n i' := eq_of_heq (Sigma.mk.inj h).2
    rw [(F j).inj n this]
  range n := by
    apply Set.Subset.antisymm
    · rintro _ ⟨i, rfl⟩
      exact (F i.1).d_le n i.2
    · rintro ⟨j, i⟩ h
      exact ⟨⟨j, (F j).atCut i h⟩, congrArg (Sigma.mk j) ((F j).ι_atCut i h)⟩
  lvl i := (F i.1).lvl i.2
  bound := by
    choose C h using (fun j => (F j).bound)
    obtain ⟨M, hM⟩ := (Set.finite_range C).bddAbove
    exact ⟨M, fun i => (h i.1 i.2).trans
      (mul_le_mul_of_nonneg_right (hM ⟨_, rfl⟩) (by positivity))⟩

@[simp] lemma ι_sigma (i : (sigma F).sh n) :
    (sigma F).ι n i = ⟨i.1, (F i.1).ι n i.2⟩ := rfl

@[simp] lemma lvl_sigma (i : RList.sigma U) :
    (sigma F).lvl i = (F i.1).lvl i.2 := rfl

lemma incl_sigma (h : n ≤ m) (i : (sigma F).sh n) :
    (sigma F).incl h i = ⟨i.1, (F i.1).incl h i.2⟩ := by
  apply (sigma F).inj m
  rw [ι_incl, ι_sigma, ι_sigma]
  simp

end Spot
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
