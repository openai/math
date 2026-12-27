module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Volume
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Fast
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {A : Type} {P : Type*} [AddCommGroup P] [Lattice P] [Mass P ℝ]
variable {r : P} {I J : Type}

/-- Volume at the max with the reference. -/
def capacity (D : Box A r) : ℝ := (D ⊔ base).volume

/-- The mass/arity bound. -/
structure Slim (u : I → ℝ) (D : I → Box A r) : Prop where
  size : Lin u (fun i => (D i).live.ncard)
  capacity : ExpLin u (fun i => (D i).capacity)

variable [Positive r]

lemma volume_le_capacity (D : Box A r) : D.volume ≤ D.capacity :=
  volume_mono le_sup_left

lemma capacity_mono : Monotone (capacity (A:=A) (r:=r)) :=
  fun _ _ h => volume_mono (sup_le_sup h le_rfl)

lemma one_le_capacity (D : Box A r) : 1 ≤ D.capacity :=
  volume_base (I:=A) (r:=r) ▸ volume_mono le_sup_right

lemma capacity_nonneg (D : Box A r) : 0 ≤ D.capacity :=
  zero_le_one.trans D.one_le_capacity

@[simp] lemma capacity_base : (base : Box A r).capacity = 1 := by simp [capacity]

lemma ratio_sup_one (p : P) : 1 ≤ ratio r (p ⊔ r) :=
  ratio_ref (r:=r) ▸ ratio_mono le_sup_right

lemma ratio_sup_mass (p : P) : ratio r (p ⊔ r) = mass (p ⊔ r) / mass r := by
  rw [ratio,max_eq_left ((ref_pos r).le.trans (OrderHomClass.monotone mass le_sup_right))]

lemma count_le_ratio (p : P) : count r p ≤ (2 : ℝ) * ratio r (p ⊔ r) := by
  rw [count,two_mul]
  have h : mass p / mass r ≤ ratio r (p ⊔ r) := by
    rw [ratio_sup_mass]
    exact div_le_div_of_nonneg_right (OrderHomClass.monotone mass le_sup_left) (ref_pos r).le
  exact (Nat.cast_le.mpr (Nat.ceil_mono h)).trans
    ((Nat.ceil_lt_add_one (ratio_nonneg ..)).le.trans (add_le_add_right (ratio_sup_one p) _))

omit [AddCommGroup P] [Mass P ℝ] [Positive r] in
lemma live_sup_subset (D E : Box A r) : (D ⊔ E).live ⊆ D.live ∪ E.live := by
  intro j hj
  by_contra h
  simp only [Set.mem_union,mem_live,ne_eq,not_or,not_not] at h
  exact hj (by simp [h])

lemma capacity_eq (D : Box A r) (s : Finset A) (h : D.live ⊆ (s : Set A)) :
    D.capacity = ∏ j ∈ s, ratio r (D j ⊔ r) :=
  volume_eq _ _ ((live_sup_subset D base).trans (by simpa))

lemma card_capacity (D : Box A r) :
    Fintype.card D.Index ≤ (2 : ℝ) ^ D.live.ncard * D.capacity := by
  rw [capacity_eq _ D.finite_live.toFinset (by simp),Set.ncard_eq_toFinset_card _ D.finite_live,
      ←Finset.prod_const,←Finset.prod_mul_distrib,
      Index.card _ D.finite_live.toFinset (by simp),Nat.cast_prod]
  exact Finset.prod_le_prod₀ (by intros; positivity) (by intros; exact count_le_ratio _)

lemma capacity_le (D : Box A r) {M : ℝ} (h : ∀ j, mass (D j ⊔ r) ≤ M) :
    D.capacity ≤ (M / mass r) ^ D.live.ncard := by
  rw [capacity_eq _ D.finite_live.toFinset (by simp),Set.ncard_eq_toFinset_card _ D.finite_live,
      ←Finset.prod_const]
  refine Finset.prod_le_prod₀ (by intros; exact ratio_nonneg ..) (fun j _ => ?_)
  rw [ratio_sup_mass]
  exact div_le_div_of_nonneg_right (h j) (ref_pos r).le

lemma capacity_update (D : Box A r) (j : A) (p : P) :
    (D.update j p).capacity = ratio r (p ⊔ r) * (D.update j r).capacity := by
  have eq q : D.update j q ⊔ base = (D ⊔ base).update j (q ⊔ r) := by
    ext i
    by_cases h : i = j <;> simp [h]
  rw [capacity,capacity,eq,eq,sup_idem,volume_update]

lemma capacity_axis (D : Box A r) (j : A) :
    D.capacity = ratio r (D j ⊔ r) * (D.update j r).capacity := by
  simpa using capacity_update D j (D j)

lemma capacity_update_le (D : Box A r) (j : A) (p : P) :
    (D.update j p).capacity ≤ ratio r (p ⊔ r) * D.capacity := by
  rw [capacity_update,capacity_axis D j]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (capacity_nonneg _) (ratio_sup_one _))
    (ratio_nonneg ..)

lemma mass_le_capacity (D : Box A r) (j : A) :
    mass (D j ⊔ r) ≤ D.capacity * mass r := by
  rw [←div_le_iff₀ (ref_pos r),←ratio_sup_mass, capacity_axis D j]
  exact le_mul_of_one_le_right (ratio_nonneg ..) (one_le_capacity _)

section
variable [IsOrderedAddMonoid P]

lemma ratio_sup_le (p q : P) :
    ratio r (p ⊔ q ⊔ r) ≤ ratio r (p ⊔ r) * ratio r (q ⊔ r) := by
  have le := mul_nonneg (sub_nonneg.mpr (ratio_sup_one (r:=r) p))
    (sub_nonneg.mpr (ratio_sup_one (r:=r) q))
  suffices ratio r (p ⊔ q ⊔ r) + 1 ≤ ratio r (p ⊔ r) + ratio r (q ⊔ r) by linarith
  rw [ratio_sup_mass,ratio_sup_mass,ratio_sup_mass,←div_self (ref_pos r).ne',←add_div,←add_div]
  refine div_le_div_of_nonneg_right ?_ (ref_pos r).le
  rw [←map_add,←map_add, ←inf_add_sup (p ⊔ r) (q ⊔ r), add_comm _ r]
  exact OrderHomClass.monotone mass (add_le_add (le_inf le_sup_right le_sup_right)
    (sup_le (sup_le (le_sup_of_le_left le_sup_left) (le_sup_of_le_right le_sup_left))
      (le_sup_of_le_left le_sup_right)))

lemma capacity_sup (D E : Box A r) :
    (D ⊔ E).capacity ≤ D.capacity * E.capacity := by
  let s := (D.finite_live.union E.finite_live).toFinset
  have h : D.live ∪ E.live ⊆ (s : Set A) := by simp [s]
  rw [capacity_eq _ s ((live_sup_subset D E).trans h),
      capacity_eq _ s (Set.subset_union_left.trans h),
      capacity_eq _ s (Set.subset_union_right.trans h),←Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ => ratio_nonneg ..) (fun _ _ => ratio_sup_le ..)

end

namespace Slim
variable {u : I → ℝ} {D E : I → Box A r}

section
omit [Positive r]

lemma comp (h : Slim u D) (f : J → I) : Slim (u ∘ f) (D ∘ f) :=
  ⟨h.size.comp _,h.capacity.comp _⟩

lemma mono (h : Slim u D) {v} (e : Lin v u) : Slim v D :=
  ⟨h.size.mono e,h.capacity.mono e⟩

lemma congr (h : Slim u D) (eq : ∀ i, D i = E i) : Slim u E :=
  funext eq ▸ h

lemma const (u : I → ℝ) (D : Box A r) : Slim u (fun _ => D) :=
  ⟨.const ..,.const ..⟩

lemma base : Slim u (fun _ => (Box.base : Box A r)) := .const ..

end

lemma volume (h : Slim u D) : ExpLin u (fun i => (D i).volume) :=
  h.capacity.of_le' fun i => by
    rw [abs_of_nonneg (volume_nonneg _)]
    exact volume_le_capacity _

lemma pow {n : I → ℕ} (h : Lin u (fun i => n i)) (K : ℝ) :
    ExpLin u (fun i => K ^ n i) :=
  ((h.const_mul |K|).exp).of_le' fun i => by
    rw [mul_comm,Real.exp_nat_mul,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [Real.add_one_le_exp |K|]) _

lemma card (h : Slim u D) : ExpLin u (fun i => Fintype.card (D i).Index) :=
  ((pow h.size 2).mul h.capacity).of_le' fun i => by
    rw [Nat.abs_cast]
    exact card_capacity _

lemma bounded (size : Lin u (fun i => (D i).live.ncard))
    {M : ℝ} (mass : ∀ i j, mass (D i j ⊔ r) ≤ M) : Slim u D :=
  ⟨size,(pow size _).of_le' fun i => by
    rw [abs_of_nonneg (capacity_nonneg _)]
    exact capacity_le _ (mass i)⟩

lemma fast (h : Slim u D) : Fast (.basic u) D :=
  ⟨h.size.poly, _, (h.capacity.mul (.const _ (mass r))).moderate.scaled _,
    fun i j => (OrderHomClass.monotone mass le_sup_left).trans (mass_le_capacity (D i) j)⟩

lemma smaller (h : Slim u D) (size : Lin u (fun i => (E i).live.ncard))
    (le : ∀ i, E i ≤ D i) : Slim u E :=
  ⟨size,h.capacity.of_le' fun i => by
    rw [abs_of_nonneg (capacity_nonneg _)]
    exact capacity_mono (le i)⟩

lemma sup [IsOrderedAddMonoid P] (h : Slim u D) (k : Slim u E) :
    Slim u (fun i => D i ⊔ E i) where
  size := (h.size.add k.size).of_le' fun i => by
    rw [Nat.abs_cast]
    exact_mod_cast (Set.ncard_le_ncard (live_sup_subset (D i) (E i))
      ((D i).finite_live.union (E i).finite_live)).trans (Set.ncard_union_le _ _)
  capacity := (h.capacity.mul k.capacity).of_le' fun i => by
    rw [abs_of_nonneg (capacity_nonneg _)]
    exact capacity_sup ..

lemma mass_bound (h : Slim u D) (j : I → A) :
    ExpLin u (fun i => mass (D i (j i) ⊔ r)) :=
  (h.capacity.mul (.const _ (mass r))).of_le' fun i => by
    rw [abs_of_nonneg ((ref_pos r).le.trans (OrderHomClass.monotone mass le_sup_right))]
    exact mass_le_capacity _ _

lemma update (h : Slim u D) (j : I → A) {p : I → P}
    (m : ExpLin u (fun i => mass (p i ⊔ r))) :
    Slim u (fun i => (D i).update (j i) (p i)) where
  size := (h.size.add (.const _ 1)).of_le' fun i => by
    have sub : ((D i).update (j i) (p i)).live ⊆ insert (j i) (D i).live := by
      intro k hk
      by_cases e : k = j i
      · exact .inl e
      · right; simpa [e] using hk
    rw [Nat.abs_cast]
    exact_mod_cast (Set.ncard_le_ncard sub ((D i).finite_live.insert _)).trans
      (Set.ncard_insert_le _ _)
  capacity := ((m.mul (.const _ (mass r)⁻¹)).mul h.capacity).of_le' fun i => by
    rw [abs_of_nonneg (capacity_nonneg _), ←div_eq_mul_inv,←ratio_sup_mass]
    exact capacity_update_le ..

end Slim

section
variable [IsOrderedAddMonoid P]

lemma mass_sup_le_abs (p q : P) :
    mass (p ⊔ q) ≤ mass |p| + (mass |q| : ℝ) := by
  rw [←map_add]
  exact OrderHomClass.monotone mass (sup_le
    ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
    ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))))

variable {u : I → ℝ} {D : I → Box A r}

lemma Slim.of_abs (size : Lin u (fun i => (D i).live.ncard))
    (b : ∃ M, ∀ i j, mass |D i j| ≤ (M : ℝ)) : Slim u D := by
  obtain ⟨M,b⟩ := b
  exact .bounded size fun i j => (mass_sup_le_abs ..).trans (add_le_add (b i j) le_rfl)

lemma Slim.update_abs (h : Slim u D) (j : I → A) {p : I → P}
    (m : ExpLin u (fun i => mass |p i|)) :
    Slim u (fun i => (D i).update (j i) (p i)) :=
  h.update j ((m.add (.const _ (mass |r|))).of_le' fun i => by
    rw [abs_of_nonneg ((ref_pos r).le.trans (OrderHomClass.monotone mass le_sup_right))]
    exact mass_sup_le_abs ..)

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box
