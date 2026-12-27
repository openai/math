module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Dipole.Potential

/-! # Moving depths to a point -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Dipole
open Ad.RS Set Metric Filter Topology

variable {X : Type} [TopologicalSpace X] [Surface X] {ι : Type}

/-! ## Two-hole dipole -/

variable {H : Config X ι} {K : ℝ} {i j : ι}

/-- Edge estimate also works for the subconfiguration of the two holes
(including same-hole estimates). -/
lemma Edge.pair (he : Edge H K i j) {α : Type} (f : α ↪ ι)
    (hf : ∀ t, f t = i ∨ f t = j) (b c : α) :
    Edge (H.reindex f) K b c := by
  intro h hh hp
  have hs : exterior H (1/2) ⊆ exterior (H.reindex f) (1/2) :=
    fun _ hx t ↦ hx (f t)
  have he' := he h (hh.mono hs) (fun _ hx ↦ hp _ (hs hx))
  have hs' (t) : ((H.reindex f).hole t).edge ⊆ (H.hole i).edge ∪ (H.hole j).edge := by
    change (H.hole (f t)).edge ⊆ _
    rcases hf t with h|h <;> simp [h]
  exact fun _ hx _ hy ↦ he' _ ((union_subset (hs' b) (hs' c)) hx)
    _ ((union_subset (hs' b) (hs' c)) hy)

open Classical in
def dot (i : ι) : ι → ℝ := fun t ↦ if i = t then 1 else 0

variable [T2Space X] [CompactSpace X] [ConnectedSpace X]

/-- Moving a unit from j to i across an edge costs ≤K. -/
lemma Edge.dipole (he : Edge H K i j) (hne : i ≠ j) (hk : 0 ≤ K) :
    Pay H (dot j - dot i) K := by
  classical
  let f : Bool ↪ ι := ⟨fun b ↦ if b then i else j, by
    intro b c; cases b <;> cases c <;> simp [hne, hne.symm]⟩
  have hf : ∀ b, f b = i ∨ f b = j := by rintro (_|_) <;> simp [f]
  refine Pay.enlarge f (degree_zero ?_ (he.pair f hf) hk ?_) ?_
  · simp [f, dot, hne, hne.symm]
  · rintro (_|_) <;> simp [f, dot, hne, hne.symm]
  · intro t ht
    have hi : i ≠ t := fun e ↦ ht ⟨true,e⟩
    have hj : j ≠ t := fun e ↦ ht ⟨false,e⟩
    simp [dot, hi, hj]

/-! ## A connected cluster -/

namespace ConnectedHarnack
variable [Fintype ι]

omit [T2Space X] [CompactSpace X] [ConnectedSpace X] in
lemma step (h : ConnectedHarnack H K) {s : Finset ι} {o : ι} (ho : o ∈ s)
    (hs : s.card < Fintype.card ι) : ∃ i ∈ s, ∃ j, j ∉ s ∧ Edge H K i j := by
  by_contra! hn
  apply hs.ne
  rw [Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
  intro i
  induction h o i with
  | refl => exact ho
  | tail _ he ih => exact of_not_not fun h' ↦ hn _ ih _ h' he

/-- Grow one point at a time. Keep track of the potential for
moving one unit along tree edges back to the root. -/
lemma cluster (h : ConnectedHarnack H K) (hk : 0 ≤ K) (o : ι)
    {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ Fintype.card ι) :
    ∃ s : Finset ι, o ∈ s ∧ s.card = n ∧
      ∀ j ∈ s, Pay H (dot j - dot o) (n*K) := by
  classical
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨{o}, by simp, by simp, ?_⟩
    simpa using (Pay.zero H).mono hk
  | succ n hn ih =>
    obtain ⟨s,ho,hs,p⟩ := ih (by omega)
    obtain ⟨i,hi,j,hj,he⟩ := h.step ho (by omega)
    refine ⟨insert j s, Finset.mem_insert_of_mem ho, by rw [Finset.card_insert_of_notMem hj, hs],
      ?_⟩
    intro k hk'
    rw [Nat.cast_succ, add_mul, one_mul]
    rcases Finset.mem_insert.mp hk' with e|h'
    · rw [e, ← sub_add_sub_cancel (dot j) (dot i) (dot o), add_comm ((n:ℝ)*K)]
      exact (he.dipole (ne_of_mem_of_not_mem hi hj) hk).add (p i hi)
    · exact (p k h').mono (le_add_of_nonneg_right hk)

/-! ## Redistributing depths -/

omit [T2Space X] [CompactSpace X] [ConnectedSpace X] in
lemma redistribute (d : ι → ℕ) {s : Finset ι} {o : ι} (ho : o ∈ s)
    {L : ℝ} (p : ∀ j ∈ s, Pay H (dot j - dot o) L) :
    ∃ w : ι → ℕ, ∑ i, w i = ∑ i, d i ∧ w o = ∑ i ∈ s, d i ∧
      (∀ i, i ≠ o → w i ≤ d i) ∧
      Pay H (fun i ↦ d i - (w i : ℝ)) ((∑ i ∈ s, (d i : ℝ)) * L) := by
  classical
  let w i := (if i = o then ∑ j ∈ s, d j else 0) + (if i ∈ sᶜ then d i else 0)
  refine ⟨w, ?_, by simp [w, ho], ?_, ?_⟩
  · unfold w
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
    simpa using s.sum_add_sum_compl d
  · intro i hi
    unfold w
    rw [_root_.ite_eq_right hi, zero_add]
    split <;> simp
  have e : (fun i ↦ d i - (w i : ℝ)) = ∑ j ∈ s, (d j : ℝ) • (dot j - dot o) := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, dot, mul_ite, mul_one, mul_zero, w]
    by_cases hi : i = o
    · simp [hi, ho]
    · by_cases h : i ∈ s <;> simp [hi, Ne.symm hi, h]
  rw [e, Finset.sum_mul]
  exact Pay.sum s fun i hi ↦ (p i hi).smul (by positivity)

/-- Move depths to o, producing a potential whose logarithmic
coefficients are the depth changes (before minus after).
Here a is the typical starting depth, M a bound factor, F the desired
gain factor. -/
theorem move (h : ConnectedHarnack H K) (hK : 1 ≤ K)
    {M F a : ℝ} (hM : 1 ≤ M) (hF : 1 ≤ F) (ha : 1 ≤ a) {d : ι → ℕ}
    (hd : ∀ i, a ≤ d i) (hd' : ∀ i, (d i : ℝ) ≤ M*a)
    (o : ι) (k : ℕ) (hk : (k : ℝ) ≤ F*M*a) :
    ∃ w : ι → ℕ, ∑ i, w i = ∑ i, d i ∧ (k ≤ w o ∨ w o = ∑ i, d i) ∧
      (∀ i, (d i : ℝ) ≤ 2*M^2*F*a) ∧ (∀ i, (w i : ℝ) ≤ 2*M^2*F*a) ∧
      Pay H (fun i ↦ d i - (w i : ℝ)) (4*K*M^3*F^2*a) := by
  have Mpos := one_pos.trans_le hM
  have Fpos := one_pos.trans_le hF
  have apos := one_pos.trans_le ha
  have Kpos := one_pos.trans_le hK
  have fm : 1 ≤ F*M := one_le_mul_of_one_le_of_one_le hF hM
  have : Nonempty ι := ⟨o⟩
  let n := min ⌈F*M⌉₊ (Fintype.card ι)
  have hn : 1 ≤ n := le_min (Nat.ceil_pos.mpr (by positivity)) (Fintype.card_pos)
  obtain ⟨s,ho,hs,p⟩ := h.cluster Kpos.le o hn (min_le_right ..)
  obtain ⟨w,w_sum,w_o,w_else,w_pay⟩ := redistribute d ho p
  have nb : (n : ℝ) ≤ 2*(F*M) := by
    calc
      _ ≤ (⌈F*M⌉₊ : ℝ) := by exact_mod_cast min_le_left _ _
      _ ≤ _ := by linarith [Nat.ceil_lt_add_one (mul_nonneg Fpos.le Mpos.le)]
  have db (i) : (d i : ℝ) ≤ 2*M^2*F*a := calc
    _ ≤ M*a := hd' i
    _ ≤ 2*(F*M) * (M*a) := le_mul_of_one_le_left (by positivity) (by linarith)
    _ = _ := by ring
  have sb : (∑ i ∈ s, (d i : ℝ)) ≤ 2*M^2*F*a := calc
    _ ≤ ∑ _ ∈ s, M*a := Finset.sum_le_sum fun i _ ↦ hd' i
    _ = n*(M*a) := by simp [hs]
    _ ≤ 2*(F*M)*(M*a) := by gcongr
    _ = _ := by ring
  refine ⟨w,w_sum,?_,db,?_,w_pay.mono ?_⟩
  · rcases le_total ⌈F*M⌉₊ (Fintype.card ι) with h|h
    · left
      rw [w_o]
      have : F*M ≤ n := by rw [show n = _ from min_eq_left h]; exact Nat.le_ceil _
      have : (k : ℝ) ≤ ∑ i ∈ s, (d i : ℝ) := calc
        _ ≤ F*M*a := hk
        _ ≤ n*a := by gcongr
        _ = ∑ _ ∈ s, a := by simp [hs]
        _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hd i
      exact_mod_cast this
    · right
      rw [w_o, (s.card_eq_iff_eq_univ).mp (hs.trans (min_eq_right h))]
  · intro i
    by_cases h : i = o
    · rw [h, w_o, Nat.cast_sum]
      exact sb
    · exact (Nat.cast_le.mpr (w_else i h)).trans (db i)
  · calc
      _ ≤ (2*M^2*F*a) * (2*(F*M)*K) := by gcongr
      _ = _ := by ring

end ConnectedHarnack

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Dipole
