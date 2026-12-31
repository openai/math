module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpecSky.Dilute

/-!
# Amplifying at the center of three trains
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open _root_.MeasureTheory Function Filter TimeGroup
open scoped ENNReal NNReal ComplexConjugate

namespace SpecSky

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable [SecondCountableTopology G]
variable {d : ℝ}

private lemma fuse_right_sum (x : Virtual G) (s : Finset ℕ) (y : ℕ → Virtual G) :
    fuse x (∑ i ∈ s, y i) = ∑ i ∈ s, fuse x (y i) :=
  map_sum _ _ _

private lemma center (hd : 0 < d) (n : ℕ) (f g h : Profile G) (t : ℝ) (ht : |t| < d) :
    fuse (fuse (train n (d * ·) f) (train n (d * ·) g))
        (train (2*n) (-d * ·) h) t =
      slot 0 ((n^2) • stir (stir f g) h) t := by
  unfold train
  rw [fuse_sum_left, fuse_sum_left, Finsupp.finsetSum_apply]
  let v := stir (stir f g) h
  refine Eq.trans (b := ∑ _i ∈ Finset.range n, ∑ _j ∈ Finset.range n, slot 0 v t)
    (Finset.sum_congr rfl fun i hi ↦ ?_) ?_
  · rw [fuse_right_sum (slot _ f), fuse_sum_left, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [fuse_slot, fuse_right_sum, Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single_of_mem (i+j) (by simp at hi hj ⊢; omega)]
    · rw [show d*i + d*j + -d*((i+j:ℕ):ℝ) = 0 by push_cast; ring]
    · intro k _ hne
      rw [slot_apply, ite_eq_right]
      rw [abs_lt] at ht
      rcases lt_or_gt_of_ne hne with h|h
      · have : (k:ℝ)+1 ≤ (i:ℝ)+j := by exact_mod_cast h
        nlinarith
      · have : (i:ℝ)+j+1 ≤ (k:ℝ) := by exact_mod_cast h
        nlinarith
  · simp [sq, mul_smul, v]

private lemma stable {x y z x' y' z' : Virtual G} {p : ℝ} (hp : 0 ≤ p) (hd : 0 < d)
    (hx : High x 0) (hy : High y 0) (hz : High z (-p))
    (hx' : High x' (d+p)) (hy' : High y' (d+p)) (hz' : High z' (d+p))
    {t} (ht : t < d) :
    fuse (fuse (x+x') (y+y')) (z+z') t = fuse (fuse x y) z t := by
  have zero {x : Virtual G} {a} (h : High x a) (ha : d ≤ a) : x t = 0 :=
    by_contra fun ne ↦ ht.not_ge (ha.trans (h _ (Finsupp.mem_support_iff.mpr ne)))
  have h₁ := hx.add (hx'.mono (by linarith))
  have h₂ := hy.add (hy'.mono (by linarith))
  rw [map_add (fuse _ ) z, Finsupp.add_apply, zero ((h₁.fused h₂).fused hz') (by linarith),
    add_zero, fuse_add_left x, fuse_add_left, Finsupp.add_apply,
    zero ((hx'.fused h₂).fused hz) (by linarith), add_zero,
    map_add (fuse x), fuse_add_left, Finsupp.add_apply,
    zero ((hx.fused hy').fused hz) (by linarith), add_zero]

variable [T2Space G]
variable {E : (TimeGroup G → ℝ) → ℝ≥0∞} {S : Set Nat.Primes} {h : Nat.Primes → Measure G}
variable {s : SpecSky E S h}

variable {f g k : Profile G}

private lemma amplify_train (hc : s.Cancels)
    (hf : Bright f) (hg : Bright g) (hk : Bright k)
    (he : E f ≠ ⊤) (he' : E g ≠ ⊤) (he'' : E k ≠ ⊤)
    {n : ℕ} (hn : 0 < n) (hd : 0 < d) :
    ∃ w, s.Budget w
      (n^3 * (((E f).toReal+1) * ((E g).toReal+1) * (2*(E k).toReal+1))) ∧
      ∀ t : ℝ, |t| < d → w t = slot 0 ((n^2) • stir (stir f g) k) t := by
  have hd' : Injective (fun i : ℕ ↦ d*i) := by intro; simp [hd.ne']
  have hd'' : Injective (fun i : ℕ ↦ -d*i) := by intro; simp [hd.ne']
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let p := d * (2*n)
  obtain ⟨x,hx,bx,cx⟩ := hc.erase (s.budget_train n hd' hf he) (d+p) hn'
  obtain ⟨y,hy,by',cy⟩ := hc.erase (s.budget_train n hd' hg he') (d+p) hn'
  obtain ⟨z,hz,bz,cz⟩ := hc.erase (s.budget_train (2*n) hd'' hk he'') (d+p) hn'
  have h := ((cx.product cy).product cz).budget ((bx.fuse_right _).fuse_right _)
  refine ⟨_,h.mono (le_of_eq (by push_cast; ring)),fun t ht ↦ ?_⟩
  refine (stable (by positivity) hd ?_ ?_ ?_ hx hy hz (abs_lt.mp ht).2).trans
    (center hd n f g k t ht)

  all_goals
    intro d' h
    obtain ⟨i,hi,rfl⟩ := mem_train h
  · positivity
  · positivity
  · dsimp [p]
    rw [neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hi.le) hd.le

private lemma isolate (hl : s.Lower) {a : ℝ}
    (ha : ∀ d : ℝ, 0 < d →
      ∃ w, s.Budget w a ∧ ∀ t : ℝ, |t| < d → w t = slot 0 f t) :
    s.Budget (slot 0 f) (a+a) := by
  obtain ⟨x,hx,ex⟩ := ha 1 one_pos
  obtain ⟨b,hb⟩ := (x.support.image abs).exists_le
  let d := max b 0 + 1
  have hd : 0 < d := by positivity
  obtain ⟨y,hy,ey⟩ := ha d hd
  have he : x 0 = f := by simpa [slot_apply] using ex 0 (by simp)
  have he' : y 0 = f := by simpa [slot_apply] using ey 0 (by simpa using hd)
  have eq {x : Virtual G} (h : x 0 = f) : slot 0 f + x.erase 0 = x := by
    rw [← h]
    exact Finsupp.single_add_erase _ _
  have hf : Bright f := he ▸ hx.shiny 0
  refine hl.overlap (hf.slot_shiny _) (hy.shiny.erase 0)
    (x := x.erase 0) (by rw [eq he]; exact hx) (by rw [eq he']; exact hy) ?_
  rw [Finsupp.support_erase, Finsupp.support_erase]
  apply Finset.disjoint_left.mpr
  intro t ht ht'
  obtain ⟨hne,hx⟩ := Finset.mem_erase.mp ht
  have htd : |t| < d := lt_of_le_of_lt (hb _ (Finset.mem_image_of_mem _ hx))
    (lt_of_le_of_lt (le_max_left _ _) (lt_add_one _))
  apply Finsupp.mem_support_iff.mp (Finset.mem_of_mem_erase ht')
  rw [ey t htd, slot_apply, ite_eq_right (Ne.symm hne)]

omit [SecondCountableTopology G] [T2Space G] in
private lemma scale_slot {a} (hx : s.Budget (slot 0 f) a) (c : ℝ≥0) :
    (E (c • f : Profile G) : EReal) ≤
      ↑((c:ℝ)^2 * a + s.q (spec (c • f))) := by
  have h := hx.paid
  rw [paid_slot, total_slot] at h
  rw [spec_smul, q_smul, ← mul_add, EReal.coe_mul, Profile.coe_smul,
    s.input.smul f.isSignal f.nonneg, EReal.coe_ennreal_mul, ← ENNReal.coe_pow,
    EReal.coe_nnreal_eq_coe_real, NNReal.coe_pow]
  exact mul_le_mul_of_nonneg_left h (by exact_mod_cast sq_nonneg (c:ℝ))

lemma amplify_triple (hl : s.Lower) (hc : s.Cancels)
    (hf : Bright f) (hg : Bright g) (hk : Bright k)
    (he : E f ≠ ⊤) (he' : E g ≠ ⊤) (he'' : E k ≠ ⊤) :
    E (stir (stir f g) k) ≤ s.Q (spec (stir (stir f g) k)) := by
  let v := stir (stir f g) k
  let C := ((E f).toReal+1) * ((E g).toReal+1) * (2*(E k).toReal+1)
  change E v ≤ _
  have hv := ((hf.stir_left g).stir_left k).fast s
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, hv.coe_Q]
  have ht : Tendsto (fun n : ℕ ↦ (n:ℝ)⁻¹ * (C+C) + s.q (spec v))
      atTop (nhds (s.q (spec v))) := by
    have h := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (C+C)
    simpa using h.add_const (s.q (spec v))
  refine ge_of_tendsto (EReal.tendsto_coe.mpr ht) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hx : s.Budget (slot 0 (n^2 • v)) (n^3 * C + n^3 * C) :=
    isolate hl (fun _ ↦ amplify_train hc hf hg hk he he' he'' hn)
  have h := scale_slot hx (((n^2:ℕ) : ℝ≥0)⁻¹)
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0, inv_smul_smul₀ (by positivity)] at h
  refine h.trans (le_of_eq ?_)
  congr 2
  push_cast
  field_simp

end SpecSky
end OAI.NumberTheory.Langlands.ArithmeticIntersections
