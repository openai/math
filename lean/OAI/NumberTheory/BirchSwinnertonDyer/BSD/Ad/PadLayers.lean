module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Bands

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

/-!
# Position sets and layers of bits

The set of active positions counts layers (one position per layer), not
bits (many wires). This matters for estimates uniform in wire count.
-/

namespace Labels
variable {α : Type*}

section
variable [Finite α] {b c d : α → Band}

def positions (b : α → Band) : Finset ℤ :=
  letI := Fintype.ofFinite α
  Finset.univ.biUnion fun i ↦ Finset.Ico (lo b i) (hi b i)

lemma mem_positions {j : ℤ} :
    j ∈ positions b ↔ ∃ i, Band.single j ≤ b i := by
  let := Fintype.ofFinite α
  simp [positions,Band.single_le_iff,lo,hi]

lemma positions_mono (h : c ≤ b) : positions c ⊆ positions b := by
  intro j hj
  obtain ⟨i,hi⟩ := mem_positions.mp hj
  exact mem_positions.mpr ⟨i,hi.trans (h i)⟩

lemma positions_empty : positions b = ∅ ↔ lo b = hi b := by
  constructor
  · intro h
    funext i
    by_contra! ne
    have : lo b i ∈ positions b :=
      mem_positions.mpr ⟨i,Band.single_le_iff.mpr ⟨le_rfl,(order b i).lt_of_ne ne⟩⟩
    simp [h] at this
  · intro h
    ext
    simp [positions]
    rw [h]; simp

end

def below (b : α → Band) (j : ℤ) : α → Band := fun i ↦ (b i).lower j
def above (b : α → Band) (j : ℤ) : α → Band := fun i ↦ (b i).upper j

lemma split_below (b : α → Band) (j : ℤ) :
    Split b (below b j) (above b j) :=
  fun i ↦ (b i).split j

lemma active_below {b : α → Band} {j k} {i} :
    Band.single j ≤ below b k i ↔ Band.single j ≤ b i ∧ j < k := by
  have := (b i).le
  simp [below,Band.single_le_iff]
  omega

lemma active_above {b : α → Band} {j k} {i} :
    Band.single j ≤ above b k i ↔ Band.single j ≤ b i ∧ k ≤ j := by
  have := (b i).le
  simp [above,Band.single_le_iff]
  omega

lemma positions_below [Finite α] (b : α → Band) (k : ℤ) :
    positions (below b k) = (positions b).filter (· < k) := by
  ext
  simp [mem_positions,active_below,exists_and_right]

lemma positions_above [Finite α] (b : α → Band) (k : ℤ) :
    positions (above b k) = (positions b).filter (k ≤ ·) := by
  ext
  simp [mem_positions,active_above,exists_and_right]

variable [Finite α]

/-- Induction adding a layer (at bottom or top). -/
theorem layer_induction (bottom : Prop) {P : (α → Band) → Prop}
    (base : ∀ b, lo b = hi b → P b)
    (step : ∀ b c d j, (bottom → Split b d c) → (¬bottom → Split b c d) →
      positions d = {j} → j ∉ positions c → positions b = insert j (positions c) →
      P c → P b) (b : α → Band) : P b := by
  induction hs : positions b using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    subst s
    rcases (positions b).eq_empty_or_nonempty with h|h
    · exact base _ (positions_empty.mp h)
    by_cases hb : bottom
    · obtain ⟨j,hj,hj'⟩ := (positions b).exists_min_image id h
      have he : positions (above b (j+1)) = (positions b).erase j := by
        ext k
        simp only [positions_above,Finset.mem_filter,Finset.mem_erase]
        by_cases hk : k ∈ positions b
        · simp only [hk, true_and,and_true]
          have : j ≤ k := hj' k hk
          omega
        · simp [hk]
      refine step _ _ _ j (fun _ => split_below b (j+1)) (by intro; contradiction)
        ?_ (by rw [he]; simp) (by rw [he,Finset.insert_erase hj])
        (ih _ (Finset.erase_ssubset hj) _ he)
      ext k
      rw [positions_below, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hk,hk'⟩ => le_antisymm (by omega) (hj' k hk),by rintro rfl; exact ⟨hj,by omega⟩⟩
    · obtain ⟨j,hj,hj'⟩ := (positions b).exists_max_image id h
      have he : positions (below b j) = (positions b).erase j := by
        ext k
        simp only [positions_below,Finset.mem_filter,Finset.mem_erase]
        by_cases hk : k ∈ positions b
        · simp only [hk, true_and,and_true]
          have : k ≤ j := hj' k hk
          omega
        · simp [hk]
      refine step _ _ _ j (by intro; contradiction) (fun _ => split_below b j)
        ?_ (by rw [he]; simp) (by rw [he,Finset.insert_erase hj])
        (ih _ (Finset.erase_ssubset hj) _ he)
      ext k
      rw [positions_above, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hk,hk'⟩ => le_antisymm (hj' k hk) hk',by rintro rfl; exact ⟨hj,le_rfl⟩⟩

theorem layer_induction_low {P : (α → Band) → Prop}
    (base : ∀ b, lo b = hi b → P b)
    (step : ∀ b c d j, Split b d c →
      positions d = {j} → j ∉ positions c → positions b = insert j (positions c) →
      P c → P b) (b : α → Band) : P b :=
  layer_induction True base (fun _ _ _ _ h _ => step _ _ _ _ (h trivial)) b

theorem layer_induction_high {P : (α → Band) → Prop}
    (base : ∀ b, lo b = hi b → P b)
    (step : ∀ b c d j, Split b c d →
      positions d = {j} → j ∉ positions c → positions b = insert j (positions c) →
      P c → P b) (b : α → Band) : P b :=
  layer_induction False base (fun _ _ _ _ _ h => step _ _ _ _ (h not_false)) b

def Layer (b : α → Band) (j : ℤ) : Prop := positions b = {j}

namespace Layer
variable {b : α → Band} {j : ℤ} (h : Layer b j)
include h

lemma cases (i : α) :
    (b i).lo = (b i).hi ∨ b i = Band.single j := by
  rcases (b i).le.eq_or_lt with hlt|hlt
  · exact .inl hlt
  right
  have hl : (b i).lo ∈ positions b :=
    mem_positions.mpr ⟨i,Band.single_le_iff.mpr ⟨le_rfl,hlt⟩⟩
  have hu : (b i).hi - 1 ∈ positions b :=
    mem_positions.mpr ⟨i,Band.single_le_iff.mpr ⟨by omega, by omega⟩⟩
  rw [h, Finset.mem_singleton] at hl hu
  exact Band.ext hl (by rw [Band.single_hi]; omega)

lemma right_inv : Function.RightInverse (toggle b j 1) (stride b j 1) := by
  intro x
  funext i
  simp only [stride_apply,toggle_apply,Pi.one_apply,one_mul]
  generalize x i = y
  rcases h.cases i with hi|hi
  · exact ((b i).label_subsingleton hi).allEq ..
  · revert y
    rw [hi]
    intro y
    rw [Band.bit_extract_single,Band.extract_self,Band.stride_single,
      RingEquiv.symm_apply_apply,Band.extract_self]

def take : (α → ZMod 2) →+ Labels b where
  toFun := stride b j 1
  map_zero' := stride_zero ..
  map_add' x y := by
    funext i
    simp only [stride_apply,Pi.add_apply,Pi.one_apply,one_mul]
    rcases h.cases i with hi|hi
    · exact ((b i).label_subsingleton hi).allEq ..
    · beta_reduce; rw [hi]
      simp [Band.stride_single]

def showBits : Labels b →+ (α → ZMod 2) where
  toFun := toggle b j 1
  map_zero' := toggle_zero ..
  map_add' x y := by
    funext i
    simp only [toggle_apply,Pi.add_apply,Pi.one_apply,one_mul]
    generalize x i = u; generalize y i = v
    rcases h.cases i with hi|hi
    · have := (b i).label_subsingleton hi
      rw [Subsingleton.elim u 0, Subsingleton.elim v 0]
      simp
    · revert u v; beta_reduce; rw [hi]; simp [Band.bit_extract_single]

lemma take_show (x : Labels b) : h.take (h.showBits x) = x :=
  h.right_inv x

lemma send (c : α → Band) (r : α → ZMod 2) :
    extract c b (h.take r) = stride c j (trim b j 1) r :=
  stride_extract ..

lemma read (c : α → Band) (x : Labels c) :
    h.showBits (extract b c x) = toggle c j (trim b j 1) x :=
  toggle_extract ..

lemma log_card_le : Real.log (Nat.card (Labels b)) ≤ Nat.card α := by
  have hm : Nat.card (Labels b) ≤ Nat.card (α → ZMod 2) :=
    Nat.card_le_card_of_injective _ h.right_inv.injective
  rw [Nat.card_fun, Nat.card_zmod] at hm
  have : 0 < Nat.card (Labels b) := Nat.card_pos
  refine (Real.log_le_log (by positivity) (show (Nat.card (Labels b) : ℝ) ≤ (2 : ℝ)^Nat.card α by exact_mod_cast hm)).trans ?_
  rw [Real.log_pow]
  exact mul_le_of_le_one_right (by positivity) (by
    linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)])

end Layer

lemma log_card (b : α → Band) :
    Real.log (Nat.card (Labels b)) =
      (∑ᶠ i, ((hi b i : ℝ) - lo b i)) * Real.log 2 := by
  let := Fintype.ofFinite α
  simp only [Labels,Band.Label,Band.size,Nat.card_pi,Nat.card_zmod,Nat.cast_prod,Nat.cast_pow,
    Nat.cast_ofNat,finsum_eq_sum_of_fintype]
  rw [Real.log_prod (fun _ _ ↦ by positivity),Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.log_pow]
  congr 1
  exact_mod_cast (b i).width_cast

namespace Split
variable {b c d : α → Band} (h : Split b c d) (I : Span)
include h

lemma cold :
    I.lo * Real.log (Nat.card (Labels c)) + I.baseLen d = I.baseLen b := by
  let := Fintype.ofFinite α
  rw [log_card]
  unfold Span.baseLen
  rw [← mul_assoc, ← add_mul]
  congr 1
  simp only [finsum_eq_sum_of_fintype]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold hi lo
  rw [(h i).lo,(h i).hi,(h i).seam]
  ring

lemma hot :
    I.hi * Real.log (Nat.card (Labels d)) + I.baseLen c = I.baseLen b := by
  let := Fintype.ofFinite α
  rw [log_card]
  unfold Span.baseLen
  rw [← mul_assoc, ← add_mul]
  congr 1
  simp only [finsum_eq_sum_of_fintype]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold hi lo
  rw [(h i).lo,(h i).hi,(h i).seam]
  ring

end Split
end Labels

namespace Span
variable {α β : Type*} (I : Span)

lemma baseLen_nil [Finite α] (k : ℤ) :
    I.baseLen (Labels.nil (fun _ : α ↦ k)) = I.width * (Nat.card α * k) * Real.log 2 := by
  let := Fintype.ofFinite α
  simp only [baseLen,Labels.nil,Labels.make,width,Nat.card_eq_fintype_card,
    finsum_eq_sum_of_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

lemma baseLen_relabel (e : α ≃ β) (b : β → Band) :
    I.baseLen (b ∘ e) = I.baseLen b := by
  unfold baseLen
  exact congrArg (· * Real.log 2) (finsum_comp_equiv e (f := fun i => I.hi * (b i).hi - I.lo * (b i).lo))

lemma baseLen_sum [Finite α] [Finite β] (b : α ⊕ β → Band) :
    I.baseLen b = I.baseLen (b ∘ Sum.inl) + I.baseLen (b ∘ Sum.inr) := by
  let := Fintype.ofFinite α; let := Fintype.ofFinite β
  simp only [Function.comp_apply,baseLen,finsum_eq_sum_of_fintype,Fintype.sum_sum_type,add_mul]

end Span

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
