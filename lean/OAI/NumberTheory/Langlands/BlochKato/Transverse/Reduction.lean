module

public import OAI.NumberTheory.Langlands.BlochKato.Monomial

/-!
# Triangle cokernel and axial reductions

Given a step x → y, its triangle cokernel has size bounded by either
of the two one-axis reductions (at corresponding depths).
Under transversality the reductions scale linearly.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Section Filter Topology
open scoped ENNReal

local notation "e+" => ENNReal.ofReal

lemma compare_slope {a b c : ℝ≥0∞} (hc : c < ⊤) (h : ∀ n : ℕ, n * a ≤ n * b + c) :
    a ≤ b := by
  have t : Tendsto (fun n : ℕ => b + c / n) atTop (𝓝 b) := by
    simpa using tendsto_const_nhds (x := b) |>.add
      (ENNReal.Tendsto.const_div ENNReal.tendsto_nat_nhds_top (.inr hc.ne))
  refine ge_of_tendsto t ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← ENNReal.mul_le_mul_iff_right (show (n : ℝ≥0∞) ≠ 0 by positivity) (by simp),
    mul_add, ENNReal.mul_div_cancel (by positivity) (by simp)]
  exact h n

lemma enn_linear {f : ℝ → ℝ≥0∞} (z : f 0 = 0)
    (add : ∀ a b, 0 ≤ a → 0 ≤ b → f (a+b) = f a + f b)
    {x} (hx : 0 ≤ x) : f x = e+ x * f 1 := by
  have mono {a b} (ha : 0 ≤ a) (h : a ≤ b) : f a ≤ f b := by
    rw [← sub_add_cancel b a, add _ _ (sub_nonneg.mpr h) ha]
    exact le_add_self
  have mul {a} (ha : 0 ≤ a) (n : ℕ) : f (n * a) = n * f a := by
    induction n with
    | zero => simp [z]
    | succ n ih => rw [Nat.cast_succ,Nat.cast_succ,add_one_mul,add _ _ (by positivity) ha,ih,add_one_mul]
  have nat (n : ℕ) : f n = n * f 1 := by simpa using mul zero_le_one n
  rcases hx.eq_or_lt with rfl|xp
  · simp [z]
  by_cases h : f 1 = ⊤
  · rw [h, ENNReal.mul_top (by positivity)]
    by_contra ne
    obtain ⟨n,hn⟩ := exists_nat_gt (1/x)
    exact ((mono zero_le_one ((div_lt_iff₀ xp).mp hn).le).trans_lt
      (by rw [mul hx]; exact ENNReal.mul_lt_top (by simp) (lt_top_iff_ne_top.mpr ne))).ne h
  have h' := lt_top_iff_ne_top.mpr h
  apply le_antisymm
  · refine compare_slope h' fun n => ?_
    rw [← mul hx, ← mul_assoc, ← add_one_mul]
    refine (mono (by positivity) (Nat.le_ceil _)).trans ?_
    rw [nat]
    apply mul_le_mul_left
    simpa [ENNReal.ofReal_add (show 0 ≤ n * x by positivity) zero_le_one,
      ENNReal.ofReal_mul (show (0:ℝ) ≤ n by positivity)] using
      ENNReal.ofReal_le_ofReal (Nat.ceil_lt_add_one (show 0 ≤ n * x by positivity)).le
  refine compare_slope h' fun n => ?_
  rw [← mul_assoc,← mul hx]
  refine le_trans ?_ (add_le_add (mono (by positivity) (Nat.floor_le (by positivity))) le_rfl)
  rw [nat, ← add_one_mul]
  apply mul_le_mul_left
  simpa [ENNReal.ofReal_add (show 0 ≤ (⌊n*x⌋₊ : ℝ) by positivity) zero_le_one,
    ENNReal.ofReal_mul (show (0:ℝ) ≤ n by positivity)] using
    ENNReal.ofReal_le_ofReal (Nat.lt_floor_add_one (n*x)).le

section
variable {D : DivSys} {F : Fam D} (j : Gap F)

/-- Cokernel of a change, modulo B. -/
def loss (x y b : F) := j y (x ⊔ b)

variable {x y z a b : F}

/-- Split interval at y. -/
lemma loss_add (h : x ≤ y) (k : y ≤ z) (b) :
    loss j x y b + loss j y z b = loss j x z b := by
  unfold loss
  rw [j.split' k (x ⊔ b), ← sup_assoc, sup_eq_left.mpr h, add_comm]

lemma loss_anti (x y) (h : a ≤ b) : loss j x y b ≤ loss j x y a :=
  j.anti_right (sup_le_sup le_rfl h)

lemma loss_compare (x y a b) : loss j x y b ≤ loss j x y a + j a b := by
  refine (j.triangle y (x ⊔ a) _).trans (add_le_add le_rfl ?_)
  rw [sup_comm x a, sup_comm x b]
  exact j.sup_diag_le ..

lemma loss_anti_gap (x y) (h : j a b = 0) : loss j x y b ≤ loss j x y a := by
  simpa [h] using loss_compare j x y a b

lemma loss_trans (h : x ≤ y) (k : y ≤ z) (e : a ≤ b) :
    loss j x z b ≤ loss j x y a + loss j y z b := by
  rw [← loss_add j h k]
  exact add_le_add (loss_anti j x y e) le_rfl

def reduction (q : D.pr) (x y) := loss j x y (F.cut q y)

def Stable : Prop := ∀ q x y, j (F.cut q x) (F.cut q y) = j x y

variable {j}
lemma reduction_compare (hj : Stable j) (q x y u v) :
    reduction j q x y ≤ reduction j q u v + (j y v + (j u x + j v y)) := by
  rw [add_left_comm]
  refine (j.triangle y v _).trans (add_le_add le_rfl ?_)
  refine (j.triangle v (u ⊔ F.cut q v) _).trans (add_le_add le_rfl ?_)
  exact (j.sup_cross ..).trans_eq (congrArg _ (hj ..))

/-- Transposition of the step. -/
lemma reduction_shift (j : Gap F) {q} (hq : 0 ≤ q) (u y) :
    reduction j q (u ⊓ y) y = reduction j q u (u ⊔ y) := by
  unfold reduction loss
  rw [OrderIso.map_sup,← sup_assoc,sup_eq_left.mpr (F.cut_le hq _),
    sup_comm u y,j.trim_sup y le_sup_left,
    sup_comm (u ⊓ y), ← sup_inf_assoc_of_le _ (F.cut_le hq _),
    j.trim_inf le_rfl, sup_comm]

lemma reduction_add (hj : Stable j) {q r} (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : F.cut q y ⊓ x = F.cut q x) :
    reduction j (q+r) x y = reduction j q x y + reduction j r x y := by
  unfold reduction loss
  rw [F.cut_add, j.split' (F.cut_le hq y)]
  have e := (F.cut q).monotone (F.cut_le hr y)
  congr 1
  · rw [sup_left_comm, sup_eq_left.mpr e]
  rw [← j.inf, sup_comm, inf_comm, sup_inf_assoc_of_le _ e,
    inf_comm x, h, ← OrderIso.map_sup, hj, sup_comm]

end

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}

variable (j : Gap F) (i : Bool) (p : Nat.Primes)

/-- Transverse rate in direction i, using unit depth on opposite axis. -/
def rate (x y) := reduction j (B.pole (!i) p 1) x y

def RegularRed (x y : F) : Prop := ∀ a, 0 ≤ a →
  reduction j (B.pole (!i) p a) x y = e+ a * rate j i p x y

variable {x y u v : F}

lemma rate_trans (h : x ≤ u) (k : u ≤ y) :
    rate j i p x y ≤ rate j i p x u + rate j i p u y :=
  loss_trans j h k ((F.cut _).monotone k)

lemma rate_left (h : x ≤ u) : rate j i p u y ≤ rate j i p x y :=
  j.anti_right (sup_le_sup h le_rfl)

/-- Triangle cokernel. -/
def cok (s : ℝ) (x y) (t) := loss j x y (F.triangle p s t y)

lemma cok_trans (h : x ≤ u) (k : u ≤ y) (s t) :
    cok j p s x y t ≤ cok j p s x u t + cok j p s u y t :=
  loss_trans j h k (F.triangle_mono p s t k)

def factor (s : ℝ) := if i then s else (1:ℝ)

lemma factor_nonneg {s} (hs : 0 ≤ s) : 0 ≤ factor i s := by cases i <;> simp [factor,hs]

variable {j i p}

lemma regularRed (hj : Stable j)
    (h : ∀ a, 0 ≤ a → F.cut (B.pole (!i) p a) y ⊓ x = F.cut (B.pole (!i) p a) x) :
    RegularRed j i p x y := by
  refine fun a ha => enn_linear (f := fun b => reduction j (B.pole (!i) p b) x y) ?_ ?_ ha
  · simp only [map_zero,reduction, loss,F.cut_zero]; exact j.zero le_sup_right
  intro a b ha hb
  rw [map_add]
  exact reduction_add hj (B.pole_nonneg _ _ ha) (B.pole_nonneg _ _ hb) (h a ha)

namespace RegularRed

lemma ext (hj : Stable j) (h : RegularRed j i p x y) (g : RegularRed j i p u v)
    (hx : x ≤ u) (hy : y ≤ v) (hu : j u x < ⊤) (hv : j v y < ⊤) :
    rate j i p x y = rate j i p u v := by
  apply le_antisymm
  · refine compare_slope (ENNReal.add_lt_top.mpr ⟨hu,hv⟩) fun n => ?_
    simpa [h n (by positivity),g n (by positivity), j.zero hy] using
      reduction_compare hj (B.pole (!i) p n) x y u v
  · refine compare_slope hv fun n => ?_
    simpa [h n (by positivity),g n (by positivity), j.zero hx,j.zero hy] using
      reduction_compare hj (B.pole (!i) p n) u v x y

lemma congr (h : RegularRed j i p x y)
    (e : ∀ a, 0 ≤ a → reduction j (B.pole (!i) p a) u v = reduction j (B.pole (!i) p a) x y) :
    RegularRed j i p u v :=
  fun a ha => by rw [e a ha, h a ha, rate,rate,e _ zero_le_one]

lemma cok_le (h : RegularRed j i p x y) {s t} (hs : 0 < s) (ht : 0 ≤ t) :
    cok j p s x y t ≤ e+ (t/s) * (e+ (factor i s) * rate j i p x y) := by
  have hn : 0 ≤ t/s := by positivity
  rw [← mul_assoc, ← ENNReal.ofReal_mul hn,
    ← h _ (mul_nonneg hn (factor_nonneg i hs.le))]
  have e := F.rect_le_triangle p s ht hn le_rfl (mul_div_cancel₀ _ hs.ne').ge y
  apply loss_anti
  simp only [Fam.rect,Fam.monoCut,map_zero,add_zero,zero_add,sup_le_iff] at e
  cases i
  · simpa [factor] using e.2
  · simpa [factor, div_mul_cancel₀ _ hs.ne'] using e.1

end RegularRed

end OAI.NumberTheory.Langlands.BlochKato.Transverse
