module

public import OAI.Analysis.AsymptoticField.ISum

/-!
# Arithmetic of step counts

Prefix sums over half-open ranges of steps; products (blocking and
unflattening).
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section

namespace AsymptoticField

open Set Function
open scoped FastCol

variable [Scale]

/-! ## Half-open initial segments -/

theorem shift_irange {a b i : 𝓡} (ha : a ∈ cInt) (hi : i ∈ irange 0 b) :
    a + i ∈ irange a (a + b) :=
  ⟨add_mem ha hi.1, le_add_of_nonneg_right hi.2.1, add_le_add le_rfl hi.2.2⟩

/-- Positive hyperinteger in the Col field.

View a count `c` as a number of steps; `c.idx` indexes the steps,
`c.times` the states (including both endpoints). -/
structure StepCount where
  n : 𝓡
  int : n ∈ cInt
  one : 1 ≤ n

namespace StepCount

instance : Coe StepCount 𝓡 := ⟨n⟩

variable (c : StepCount) {i : 𝓡}

abbrev idx := irange 0 (c.n - 1)

abbrev times := irange 0 c.n

theorem pos : 0 < c.n := zero_lt_one.trans_le c.one

theorem cost : 1 ≤ ‖c.n‖ := by simpa using norm_mono zero_le_one c.one

theorem zero : 0 ∈ c.times := ⟨zero_mem _, le_rfl, c.pos.le⟩

theorem top : c.n ∈ c.times := ⟨c.int, c.pos.le, le_rfl⟩

theorem zero_idx : 0 ∈ c.idx := ⟨zero_mem _, le_rfl, sub_nonneg.mpr c.one⟩

theorem size : isize 0 (c.n - 1) = c.n := isize_zero c.int c.pos.le

theorem lt (h : i ∈ c.idx) : i < c.n := h.2.2.trans_lt (sub_lt_self _ zero_lt_one)

theorem sub : c.idx ⊆ c.times := fun _ => irange_here

theorem succ (h : i ∈ c.idx) : i + 1 ∈ c.times := irange_succ h

theorem init (h : i ∈ c.times) : irange 0 i ⊆ c.times := irange_mono le_rfl h.2.2

theorem init' (h : i ∈ c.times) : irange 0 (i - 1) ⊆ c.idx :=
  irange_mono le_rfl (sub_le_sub h.2.2 le_rfl)

theorem shift {a} (ha : a ∈ cInt) {i} (hi : i ∈ c.idx) :
    a + i ∈ irange a (a + c.n - 1) := by
  rw [add_sub_assoc]
  exact shift_irange ha hi

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]

/-- Hyperfinite sum over `[0,i)`. -/
def total (f : 𝓡 → E) (i : 𝓡) := isum 0 (i - 1) f

variable {f : 𝓡 → E}

theorem total_zero (f : 𝓡 → E) : total f 0 = 0 :=
  isum_empty (eq_empty_iff_forall_notMem.mpr fun _ hj =>
    (sub_lt_self _ zero_lt_one).not_ge (hj.2.1.trans hj.2.2))

theorem total_step (hf : NearlyInternalOn f c.idx) (hi : i ∈ c.idx) :
    total f (i + 1) = total f i + f i := by
  unfold total
  rw [add_sub_cancel_right]
  exact isum_last hi.1 hi.2.1 (hf.mono (irange_mono le_rfl hi.2.2))

theorem total_diff {g : 𝓡 → E} (hg : NearlyInternalOn g c.times)
    (h : ∀ i ∈ c.idx, g (i + 1) - g i = f i) (hi : i ∈ c.times) :
    total f i = g i - g 0 :=
  isum_half_open_of_primitive (zero_mem _) hi.1 hi.2.1 (hg.mono (c.init hi))
    fun j hj => h j (c.init' hi hj)

theorem total_shift {a} (ha : a ∈ cInt) {f : 𝓡 → E}
    (h : NearlyInternalOn f (irange a (a + c.n - 1))) :
    total (fun i => f (a + i)) c.n = isum a (a + c.n - 1) f := by
  obtain ⟨g, n, s, v⟩ := (niOn_and_isum_half_open ha (add_mem ha c.int)
    (le_add_of_nonneg_right c.pos.le)).mp ⟨h, rfl⟩
  have k : NearlyInternalOn (fun i => g (a + i)) c.times :=
    n.comp ((NearlyInternalOn.const _).add .id) fun _ => shift_irange ha
  refine (c.total_diff k (fun i hi => ?_) c.top).trans (by rw [add_zero]; exact v)
  rw [← add_assoc]
  exact s _ (c.shift ha hi)

theorem telescope {g : 𝓡 → E} (hg : NearlyInternalOn g c.times)
    (h : ∀ i ∈ c.idx, g (i + 1) = g i) (hi : i ∈ c.times) :
    g i = g 0 := by
  rw [← sub_eq_zero, ← c.total_diff hg (fun j hj => sub_eq_zero.mpr (h j hj)) hi]
  exact isum_zero ..

theorem ni_total {P : Type} {P₀ : ℕ → Type} [Model P P₀] {S : Set P}
    {f : P → 𝓡 → E} {t : P → 𝓡}
    (hf : NearlyInternalOn (uncurry f) (S ×ˢ c.idx))
      (ht : NearlyInternalOn t S) (mt : MapsTo t S c.times) :
    NearlyInternalOn (fun p => total (f p) (t p)) S :=
  NearlyInternalOn.isum_var (hf.mono (fun _ h => ⟨h.1, c.init' (mt h.1) h.2⟩))
    (NearlyInternalOn.const _)
    ((ht.sub (NearlyInternalOn.const 1)).congr fun _ hp =>
      cfloor_eq_self (sub_mem (mt hp).1 (one_mem _)))

theorem norm_total (hf : NearlyInternalOn f c.idx) {A : ℝ} (h : ∀ j ∈ c.idx, ‖f j‖ ≤ A)
    (hi : i ∈ c.times) :
    ‖total f i‖ ≤ ‖c.n‖ * A := by
  refine (norm_isum_bound (hf.mono (c.init' hi)) (fun j hj => h _ (c.init' hi hj))).trans ?_
  rw [isize_zero hi.1 hi.2.1]
  exact mul_le_mul_of_nonneg_right (norm_mono hi.2.1 hi.2.2)
    ((norm_nonneg _).trans (h _ c.zero_idx))

end StepCount

/-!
## Blocking

Use `iquot` and `irem` to unflatten an index in `irange 0 (m*n-1)` to a pair
in `irange 0 (m-1) ×ˢ irange 0 (n-1)`. This bijection and its inverse are
nearly internal and respect hyperfinite summation.
-/

section
variable {k n : 𝓡}
section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {S : Set X} {f g : X → 𝓡}

theorem NearlyInternalOn.iquot (hf : NearlyInternalOn f S)
    (hg : NearlyInternalOn g S) (hfi : ∀ x ∈ S, f x ∈ cInt)
    (hgi : ∀ x ∈ S, g x ∈ cInt) (hgp : ∀ x ∈ S, 0 < g x) :
    NearlyInternalOn (fun x => iquot (f x) (g x)) S := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  exact ⟨fun i x => ((⌊F i x + 1 / 2⌋ / ⌊G i x + 1 / 2⌋ : ℤ) : ℝ), fun _ _ hx h =>
    (repInt_round (hF hx h) (hfi _ hx)).iquot (repInt_round (hG hx h) (hgi _ hx)) (hgp _ hx)⟩

theorem NearlyInternalOn.irem (hf : NearlyInternalOn f S)
    (hg : NearlyInternalOn g S) (hfi : ∀ x ∈ S, f x ∈ cInt)
    (hgi : ∀ x ∈ S, g x ∈ cInt) (hgp : ∀ x ∈ S, 0 < g x) :
    NearlyInternalOn (fun x => irem (f x) (g x)) S :=
  hf.sub ((hf.iquot hg hfi hgi hgp).mul hg)

end

variable {i j m : 𝓡}

theorem iquot_irem_mul_add (n : 𝓡) (hi : i ∈ cInt) (hj : j ∈ irange 0 (n - 1)) :
    iquot (i * n + j) n = i ∧ irem (i * n + j) n = j := by
  have hnj : j < n := hj.2.2.trans_lt (sub_lt_self _ zero_lt_one)
  have h : iquot (i * n + j) n = i :=
    (iquot_eq hi (hj.2.1.trans_lt hnj)).mpr ⟨le_add_of_nonneg_right hj.2.1,
      by rw [add_one_mul]; exact add_lt_add_right hnj _⟩
  exact ⟨h, by rw [irem, h, add_sub_cancel_left]⟩

theorem mem_irange_mul_add (hn : n ∈ cInt) (hi : i ∈ irange 0 (m - 1))
    (hj : j ∈ irange 0 (n - 1)) :
    i * n + j ∈ irange 0 (m * n - 1) := by
  have hn0 := hj.2.1.trans (hj.2.2.trans (sub_le_self _ zero_le_one))
  exact ⟨add_mem (mul_mem hi.1 hn) hj.1, add_nonneg (mul_nonneg hi.2.1 hn0) hj.2.1,
    (add_le_add (mul_le_mul_of_nonneg_right hi.2.2 hn0) hj.2.2).trans_eq (by ring)⟩

theorem mem_irange_iquot_irem (hm : m ∈ cInt) (hn : n ∈ cInt) (hn0 : 0 < n)
    (hk : k ∈ irange 0 (m * n - 1)) :
    iquot k n ∈ irange 0 (m - 1) ∧ irem k n ∈ irange 0 (n - 1) :=
  ⟨(mem_irange_sub_one hm).mpr ⟨iquot_mem _ _,
      (le_iquot (zero_mem _) hn0).mpr (by simpa using hk.2.1),
      (iquot_lt hm hn0).mpr (((mem_irange_sub_one (mul_mem hm hn)).mp hk).2.2)⟩,
    (mem_irange_sub_one hn).mpr ⟨irem_mem hk.1 hn, irem_nonneg _ hn0, irem_lt _ hn0⟩⟩

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
variable [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]

/-- Hyperfinite rectangular blocking. -/
theorem isum_blocks (hm : m ∈ cInt) (hn : n ∈ cInt) (hm0 : 0 ≤ m) (hn0 : 0 ≤ n)
    {f : 𝓡 → E} (hf : NearlyInternalOn f (irange 0 (m * n - 1))) :
    isum 0 (m * n - 1) f = isum 0 (m - 1) (fun i => isum 0 (n - 1) (fun j => f (i * n + j))) := by
  obtain ⟨g, hg, hd, hfin⟩ := (niOn_and_isum_half_open (zero_mem _) (mul_mem hm hn)
    (mul_nonneg hm0 hn0)).mp ⟨hf, rfl⟩
  have h1 : NearlyInternalOn (fun i => g (i * n)) (irange 0 m) :=
    hg.comp (NearlyInternalOn.id.mul (NearlyInternalOn.const n)) fun _ hi =>
      ⟨mul_mem hi.1 hn, mul_nonneg hi.2.1 hn0, mul_le_mul_of_nonneg_right hi.2.2 hn0⟩
  rw [← hfin, isum_half_open_of_primitive (zero_mem _) hm hm0 h1, zero_mul]
  intro i hi
  have h2 : NearlyInternalOn (fun j => g (i * n + j)) (irange 0 n) :=
    hg.comp ((NearlyInternalOn.const _).add NearlyInternalOn.id) fun _ hj =>
      ⟨add_mem (mul_mem hi.1 hn) hj.1, add_nonneg (mul_nonneg hi.2.1 hn0) hj.2.1,
        (add_le_add (mul_le_mul_of_nonneg_right hi.2.2 hn0) hj.2.2).trans_eq
          (by rw [sub_one_mul, sub_add_cancel])⟩
  rw [isum_half_open_of_primitive (zero_mem _) hn hn0 h2, add_zero, add_one_mul]
  intro j hj
  rw [← add_assoc, hd _ (mem_irange_mul_add hn hi hj)]

omit [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] in
theorem NearlyInternalOn.blocks (hm : m ∈ cInt) (hn : n ∈ cInt) (hn0 : 0 < n)
    {f : 𝓡 × 𝓡 → E} (hf : NearlyInternalOn f (irange 0 (m - 1) ×ˢ irange 0 (n - 1))) :
    NearlyInternalOn (fun k => f (AsymptoticField.iquot k n, AsymptoticField.irem k n))
      (irange 0 (m * n - 1)) :=
  hf.comp ((NearlyInternalOn.id.iquot (const n)
    (fun _ hk => hk.1) (fun _ _ => hn) (fun _ _ => hn0)).prod
    (NearlyInternalOn.id.irem (const n) (fun _ hk => hk.1) (fun _ _ => hn) (fun _ _ => hn0)))
    (fun _ => mem_irange_iquot_irem hm hn hn0)

theorem isum_blocks_pair (hm : m ∈ cInt) (hn : n ∈ cInt) (hm0 : 0 ≤ m) (hn0 : 0 < n)
    {f : 𝓡 → 𝓡 → E} (hf : NearlyInternalOn (Function.uncurry f)
      (irange 0 (m - 1) ×ˢ irange 0 (n - 1))) :
    isum 0 (m * n - 1) (fun k => f (iquot k n) (irem k n)) =
      isum 0 (m - 1) (fun i => isum 0 (n - 1) (f i)) := by
  refine (isum_blocks hm hn hm0 hn0.le (hf.blocks hm hn hn0)).trans ?_
  refine isum_congr fun i hi => isum_congr fun j hj => ?_
  obtain ⟨h1, h2⟩ := iquot_irem_mul_add n hi.1 hj
  dsimp
  rw [h1, h2]

end

/-! ## Products of step counts -/

namespace StepCount

variable (a b : StepCount)

/-- Last valid index. -/
abbrev last := a.n - 1

theorem last_mem : a.last ∈ a.idx :=
  ⟨sub_mem a.int (one_mem _), a.zero_idx.2.2, le_rfl⟩

/-- Cartesian product enumeration (lexicographic). -/
def prod : StepCount :=
  ⟨a.n * b.n, mul_mem a.int b.int, one_le_mul_of_one_le_of_one_le a.one b.one⟩

theorem prod_n : (a.prod b).n = a.n * b.n := rfl

def left (k : 𝓡) := iquot k b.n
def right (k : 𝓡) := irem k b.n

theorem decode {k : 𝓡} (hk : k ∈ (a.prod b).idx) :
    b.left k ∈ a.idx ∧ b.right k ∈ b.idx :=
  mem_irange_iquot_irem a.int b.int b.pos hk

theorem ni_left : NearlyInternalOn b.left (a.prod b).idx :=
  NearlyInternalOn.id.iquot (NearlyInternalOn.const _) (fun _ hk => hk.1)
    (fun _ _ => b.int) (fun _ _ => b.pos)

theorem ni_right : NearlyInternalOn b.right (a.prod b).idx :=
  NearlyInternalOn.id.irem (NearlyInternalOn.const _) (fun _ hk => hk.1)
    (fun _ _ => b.int) (fun _ _ => b.pos)

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]

/-- Full range sum. -/
abbrev sum (f : 𝓡 → E) := isum 0 a.last f

theorem sum_prod {f : 𝓡 → 𝓡 → E}
    (hf : NearlyInternalOn (Function.uncurry f) (a.idx ×ˢ b.idx)) :
    (a.prod b).sum (fun k => f (b.left k) (b.right k)) =
      a.sum (fun i => b.sum (f i)) :=
  isum_blocks_pair a.int b.int a.pos.le b.pos hf

theorem sum_of_primitive {f g : 𝓡 → E} (hg : NearlyInternalOn g a.times)
    (h : ∀ k ∈ a.idx, g (k + 1) - g k = f k) :
    a.sum f = g a.n - g 0 :=
  a.total_diff hg h a.top

end StepCount

end AsymptoticField

end

end OAI.Analysis
