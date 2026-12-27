module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Stretched
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Grading

/-!
# Decay summed over a grading

For a family decaying (in the stretched exponential sense of
`Stretched`) relative to degree, a moderate grading allows summing
over all degrees including multiplicities. We also allow a
nonnegative control parameter for making terms small:
`Grading.decay_sum`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Grading

open Filter
open scoped ENNReal Topology

variable {I : Type*} {u : I → ℝ} {J : I → Type*} (G : Grading u J)

abbrev cost (x : Sigma J) : ℝ := |u x.1| + G.deg x.1 x.2

abbrev Decays (f : Sigma J → ℝ≥0∞) : Prop :=
  Stretched (fun x ↦ u x.1) (fun x ↦ G.deg x.1 x.2) f

include G in
theorem countable (i : I) : Countable (J i) := by
  obtain ⟨c, inj, _⟩ := G.exists_code
  exact (inj i).countable

theorem finite_below (i : I) (n : ℕ) : {j | G.deg i j ≤ n}.Finite := by
  exact Set.finite_coe_iff.mp (G.finite i n)

/-- A finite prefix, with upper endpoint excluded. -/
def cut (i : I) (n : ℕ) : Finset (J i) :=
  ((G.finite_below i n).subset (t := {j | G.deg i j < n}) (fun _ h ↦ Nat.le_of_lt h)).toFinset

def layer (i : I) (n : ℕ) : Finset (J i) :=
  ((G.finite_below i n).subset (t := {j | G.deg i j = n}) (fun _ h ↦ h.le)).toFinset

@[simp] theorem mem_cut {i : I} {n : ℕ} {j : J i} :
    j ∈ G.cut i n ↔ G.deg i j < n := by simp [cut]

@[simp] theorem mem_layer {i : I} {n : ℕ} {j : J i} :
    j ∈ G.layer i n ↔ G.deg i j = n := by simp [layer]

theorem cut_mono (i : I) : Monotone (G.cut i) := by
  intro m n h j hj
  exact (mem_cut _).mpr (((mem_cut _).mp hj).trans_le h)

theorem disjoint (i : I) (n : ℕ) : Disjoint (G.cut i n) (G.layer i n) := by
  rw [Finset.disjoint_left]
  intro j hj hj'
  rw [mem_cut] at hj
  rw [mem_layer] at hj'
  exact hj.ne hj'

theorem cut_succ (i : I) (n : ℕ) [DecidableEq (J i)] :
    G.cut i (n+1) = G.cut i n ∪ G.layer i n := by
  ext; simp; omega

theorem sum_cut_succ (i : I) {M : Type*} [AddCommMonoid M] (f : J i → M) (n : ℕ) :
    ∑ j ∈ G.cut i (n+1), f j = ∑ j ∈ G.cut i n, f j + ∑ j ∈ G.layer i n, f j := by
  classical
  rw [cut_succ, Finset.sum_union (G.disjoint ..)]

@[simp] theorem cut_zero (i : I) : G.cut i 0 = ∅ := by ext; simp

theorem tendsto_cut (i : I) : Tendsto (G.cut i) atTop atTop := by
  refine tendsto_atTop.2 (fun s ↦ ?_)
  filter_upwards [eventually_gt_atTop (s.sup (G.deg i))] with n hn j hj
  exact (mem_cut _).mpr ((Finset.le_sup hj (f := G.deg i)).trans_lt hn)

private theorem moderate_card (s : ∀ i, ℕ → Finset (J i))
    (h : ∀ i n j, j ∈ s i n → G.deg i j ≤ n) :
    Moderate (fun p : I × ℕ ↦ |u p.1| + ell p.2) (fun p ↦ (s p.1 p.2).card) := by
  refine G.moderate.of_le' ?_
  rintro ⟨i,n⟩
  rw [Nat.abs_cast, Nat.cast_le]
  have k := Nat.card_mono (s := (s i n : Set (J i))) (G.finite_below i n) (fun j hj ↦ h i n j hj)
  exact le_trans (by simp) k

theorem moderate_cut :
    Moderate (fun p : I × ℕ ↦ |u p.1| + ell p.2) (fun p ↦ (G.cut p.1 p.2).card) :=
  G.moderate_card _ (fun _ _ _ hj ↦ ((mem_cut _).mp hj).le)

theorem moderate_layer :
    Moderate (fun p : I × ℕ ↦ |u p.1| + ell p.2) (fun p ↦ (G.layer p.1 p.2).card) :=
  G.moderate_card _ (fun _ _ _ hj ↦ ((mem_layer _).mp hj).le)

theorem moderate_cut' :
    Moderate (fun p : I × ℕ ↦ |u p.1| + p.2) (fun p ↦ (G.cut p.1 p.2).card) := by
  refine G.moderate_cut.mono ((Poly.refl _).of_le' (fun p ↦ ?_))
  rw [abs_of_nonneg (by positivity)]
  exact add_le_add le_rfl ((ell_le _).trans (Nat.abs_cast _).le)

variable {G} {f : Sigma J → ℝ≥0∞}

theorem Decays.layer (hf : G.Decays f) :
    StretchedSeq u (fun p ↦ ∑ j ∈ G.layer p.1 p.2, f ⟨p.1,j⟩) := by
  let g (p : I × ℕ) := (G.layer p.1 p.2).sup fun j ↦ f ⟨p.1,j⟩
  have hg : StretchedSeq u g := by
    obtain ⟨Q, hQ⟩ := hf
    refine ⟨Q, fun p t ht hu hw ↦ Finset.sup_le (fun j hj ↦ hQ _ t ht hu ?_)⟩
    simpa [(mem_layer _).mp hj]
  refine (hg.mul_moderate G.moderate_layer).of_le fun p ↦ ?_
  rw [ENNReal.ofReal_natCast, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum (fun j hj ↦ Finset.le_sup (f := fun j ↦ f ⟨p.1,j⟩) hj)

theorem tsum_split (G : Grading u J) (i : I) (f : J i → ℝ≥0∞) (n : ℕ) :
    ∑' j, f j = ∑ j ∈ G.cut i n, f j + ∑' k, ∑ j ∈ G.layer i (n+k), f j := by
  have h : Tendsto (fun k ↦ G.cut i (n+k)) atTop atTop :=
    (G.tendsto_cut i).comp (tendsto_atTop_mono (fun _ ↦ Nat.le_add_left ..) tendsto_id)
  refine tendsto_nhds_unique (ENNReal.summable.hasSum.comp h)
    ((tendsto_const_nhds.add ENNReal.summable.hasSum.tendsto_sum_nat).congr ?_)
  intro k
  simp only [Function.comp_apply]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, G.sum_cut_succ, Finset.sum_range_succ, ← add_assoc, ih]

theorem tsum_layer (G : Grading u J) (i : I) (f : J i → ℝ≥0∞) :
    (∑' n, ∑ j ∈ G.layer i n, f j) = ∑' j, f j := by
  simpa using (G.tsum_split i f 0).symm

theorem Decays.tsum_ne_top (hf : G.Decays f) (i : I) (h : ∀ j, f ⟨i,j⟩ ≠ ⊤) :
    ∑' j, f ⟨i,j⟩ ≠ ⊤ := by
  rw [← G.tsum_layer]
  exact hf.layer.tsum_ne_top i (fun _ ↦ ENNReal.sum_ne_top.mpr fun _ _ ↦ h _)

theorem Decays.tail
    (hf : G.Decays f) :
    StretchedSeq u (fun p ↦ ∑' k, ∑ j ∈ G.layer p.1 (p.2+k), f ⟨p.1,j⟩) :=
  hf.layer.tail

/-- Summation for a cost decreasing in a control parameter: the
polynomial bound passes from the terms (with base cost `|u| + degree`)
to the sum (base `|u|`) if the terms exhibit stretched exponential
decay at parameter zero. -/
theorem decay_sum {F : Sigma J → ℝ → ℝ≥0∞}
    (anti : ∀ x, Antitone (F x))
    (dec : G.Decays (fun x ↦ F x 0))
    (bound : ∃ Q : Growth, ∀ t : ℝ, 1 ≤ t → ∀ x, G.cost x ≤ t →
      F x (Q t) ≤ ENNReal.ofReal (Real.exp (-t))) :
    ∃ R : Growth, ∀ t : ℝ, 1 ≤ t → ∀ i, |u i| ≤ t →
      (∑' j, F ⟨i,j⟩ (R t)) ≤ ENNReal.ofReal (Real.exp (-t)) := by
  obtain ⟨Q, hQ⟩ := bound
  obtain ⟨S, hS⟩ := dec.tail
  obtain ⟨C, hC⟩ := G.moderate_cut'.bound
  let B : Growth := Growth.id + S.comp (Growth.id + 1) + 1
  let R := Q.comp (B + C.comp B)
  refine ⟨R, fun t ht i hi ↦ ?_⟩
  have t0 := zero_le_one.trans ht
  let N := ⌈S (t+1)⌉₊
  have hN : (N : ℝ) ≤ S (t+1) + 1 := (Nat.ceil_lt_add_one (S.nonneg _)).le
  have eq : B t = t + S (t+1) + 1 := by simp [B, t0]
  have bt : t + 1 ≤ B t := by rw [eq]; linarith [S.nonneg (t+1)]
  have bn : |u i| + (N : ℝ) ≤ B t := by linarith
  let ε := ENNReal.ofReal (Real.exp (-(t+1)))
  have pref (j) (hj : j ∈ G.cut i N) :
      F ⟨i,j⟩ (R t) ≤ ENNReal.ofReal (Real.exp (-(B t + C (B t)))) := by
    have ge : B t ≤ B t + C (B t) := le_add_of_nonneg_right (by positivity)
    apply hQ (B t + C (B t)) (by linarith)
    exact (add_le_add le_rfl (Nat.cast_le.mpr ((mem_cut _).mp hj).le)).trans (bn.trans ge)
  have card : ((G.cut i N).card : ℝ) ≤ Real.exp (C (B t)) := by
    refine (le_abs_self _).trans ((hC (i,N)).trans (Real.exp_le_exp.mpr (C.mono ?_)))
    rwa [abs_of_nonneg (by positivity)]
  rw [G.tsum_split i _ N]
  refine le_trans (b := ε + ε) (add_le_add ?_ ?_) ?_
  · refine (Finset.sum_le_sum pref).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_right card (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  · refine le_trans ?_ (hS (i,N) (t+1) (by linarith) (hi.trans (by linarith)) (Nat.le_ceil _))
    exact ENNReal.tsum_le_tsum fun _ ↦ Finset.sum_le_sum fun _ _ ↦ anti _ (R.nonneg _)
  · dsimp [ε]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← two_mul]
    have e : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    refine (mul_le_mul_of_nonneg_right e (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Grading
