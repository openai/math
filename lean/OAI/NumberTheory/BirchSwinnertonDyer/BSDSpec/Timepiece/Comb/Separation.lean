module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Phase

/-!
# Probe separation of any two phases
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open Set

theorem Probe.isOpen_region (Z : Probe) (p : Nat.Primes) (b) : IsOpen (Z.region p b) := by
  rw [show Z.region p b =
    phase p '' (Ioi Z.r ∩ ⋃ k : ℤ, (fun x ↦ (k:ℝ)*x) ⁻¹' Z.offset b) from ?_]
  · exact isOpen_phase p
      (isOpen_Ioi.inter <| isOpen_iUnion fun k ↦
        (Z.open_offset b).preimage (continuous_const.mul continuous_id))
      (fun _ h ↦ Z.pos.trans h.1)
  · ext q
    simp only [region, _root_.Set.mem_ofPred, mem_image, mem_inter_iff, mem_Ioi,
      mem_iUnion, mem_preimage]
    exact exists_congr fun h ↦ by tauto

variable {p : Nat.Primes} {q q' : Phase p}

private lemma straddle (h : q ≠ q') :
    ∃ (a b : ℝ) (i j : ℤ), phase p a = q ∧ phase p b = q' ∧
      (0 < j*b - i*a) ∧ j*b - i*a < min a b := by
  obtain ⟨a,⟨ha,_⟩,ea⟩ := q.exists_between one_pos
  have ha' : 0 < a := one_pos.trans_le ha
  obtain ⟨b,⟨hab,hb⟩,eb⟩ := q'.exists_between ha'
  have hb' : 0 < b := ha'.trans_le hab
  let c := p*a
  let i := ⌊b / a⌋₊
  have hi : i*a ≤ b := by
    rw [← le_div_iff₀ ha']
    exact Nat.floor_le (by positivity)
  rcases hi.lt_or_eq with hi | hi
  · refine ⟨a,b,i,1,ea,eb,?_⟩
    have hi' : b < (i+1)*a := (div_lt_iff₀ ha').mp (Nat.lt_floor_add_one _)
    push_cast
    rw [one_mul, min_eq_left hab]
    exact ⟨sub_pos.mpr hi, by linarith⟩
  let j := ⌊c / b⌋₊
  have hc : b < c := hb
  have hc' : 0 < c := hb'.trans hc
  have hj : j*b ≤ c := by
    rw [← le_div_iff₀ hb']
    exact Nat.floor_le (by positivity)
  rcases hj.lt_or_eq with hj | hj
  · refine ⟨c,b,-1,-j,(phase_prime_mul p ha').trans ea,eb,?_⟩
    have hj' : c < (j+1)*b := (div_lt_iff₀ hb').mp (Nat.lt_floor_add_one _)
    push_cast
    rw [min_eq_right hc.le]
    constructor <;> linarith
  have eq : (p:ℝ) = j*i :=
    mul_right_cancel₀ ha'.ne' (by rw [mul_assoc, hi, hj])
  have eq' : p.val = j*i := by exact_mod_cast eq
  rcases (Nat.dvd_prime p.property).mp (show i ∣ p.val by rw [eq']; simp) with he|he
  · rw [he, Nat.cast_one, one_mul] at hi
    exact (h (by rw [← ea, ← eb, hi])).elim
  · rw [he] at hi
    exact (hb.ne hi.symm).elim

private lemma straddle_large (h : q ≠ q') :
    ∃ (a b : ℝ) (i j : ℤ), phase p a = q ∧ phase p b = q' ∧
      (4 < j*b - i*a) ∧ j*b - i*a + 4 < min a b := by
  obtain ⟨a,b,i,j,ea,eb,lo,hi⟩ := straddle h
  let d := j*b - i*a
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (max (4/d) (4/(min a b - d))) (prime_gt_one p)
  let w := (p:ℝ) ^ n
  have hw : 0 < w := pow_pos (prime_pos p) _
  have ⟨ha,hb⟩ := lt_min_iff.mp (lo.trans hi)
  refine ⟨w*a,w*b,i,j,?_,?_,?_⟩
  · exact (by simpa [w] using (phase_zpow_mul p n ha).trans ea)
  · exact (by simpa [w] using (phase_zpow_mul p n hb).trans eb)
  · rw [show j*(w*b)-i*(w*a) = w*d by unfold d; ring, ← mul_min_of_nonneg _ _ hw.le]
    have ⟨hl,hh⟩ := max_lt_iff.mp hn
    have hh' : 4 < w * (min a b - d) := (div_lt_iff₀ (sub_pos.mpr hi)).mp hh
    exact ⟨(div_lt_iff₀ lo).mp hl, by linarith⟩

theorem Probe.exists_separating (h : q ≠ q') :
    ∃ Z : Probe, q ∈ Z.region p false ∧ q' ∈ Z.region p true := by
  obtain ⟨a,b,i,j,ea,eb,lo,hi⟩ := straddle_large h
  let x := i*a
  let y := j*b
  change 4 < y - x at lo
  change y - x + 4 < min a b at hi
  let Z : Probe := {
    cell := 0
    r := y - x + 4
    pos := by linarith
    n := 1
    lo := fun _ => 0
    hi := fun _ => 1
    cover := by simp [iUnion_const]
    disjoint := fun h => (h (Subsingleton.elim _ _)).elim
    go := fun _ => x-1
    back := fun _ => 0
    left := fun _ => y-1
    right := fun _ => y+2
    fits := fun _ => Ico_subset_Ico_right (by linarith)
    offset := fun b => cond b (Ioo (y-1) (y+1)) (Ioo (x-1) (x+1))
    open_offset := by rintro (_|_) <;> exact isOpen_Ioo
    hit := by
      rintro (_|_) _ z ⟨hz,hz'⟩ d ⟨hd,hd'⟩
      · exact ⟨⟨by linarith, by linarith⟩, iff_of_false (fun H => by linarith [H.1]) (by decide)⟩
      · exact ⟨⟨by linarith, by linarith⟩, iff_of_true ⟨by linarith, by linarith⟩ rfl⟩
    textbook := by
      refine ⟨fun b ↦ cond b (y-1) (x-1), fun b ↦ cond b (y+1) (x+1), ?_, ?_, ?_⟩
      · rintro (_|_) <;> simp <;> linarith
      · rintro _ (_|_) (_|_) <;> simp <;> linarith
      · intro _
        simp
        ring
  }
  have ⟨ha,hb⟩ := lt_min_iff.mp hi
  have hz (z : ℝ) : z ∈ Ioo (z-1) (z+1) := ⟨by linarith, by linarith⟩
  exact ⟨Z, ⟨a,ha,ea,i,hz x⟩, ⟨b,hb,eb,j,hz y⟩⟩

variable {A : Type*} [Ring A] {G : Grid A}

theorem Probe.isOpen_predict (Z : Probe) (p : Nat.Primes) (P : G.Pair) (b) :
    IsOpen (Z.predict p P b) :=
  (Z.isOpen_region p b).preimage (continuous_id.sub continuous_const)

theorem Probe.separates (P : G.Pair) (h : q ≠ q') :
    ∃ Z : Probe, q ∈ Z.predict p P false ∧ q' ∈ Z.predict p P true :=
  exists_separating (sub_left_injective.ne h)

private lemma phase_nearest {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (e : phase p x = phase p y) (a b : ℤ)
    (h : |a*x - b*y| < min x y) : a*x = b*y := by
  wlog hxy : x ≤ y generalizing x y a b
  · exact (this hy hx e.symm b a
      (by rw [abs_sub_comm, min_comm]; exact h) (le_of_not_ge hxy)).symm
  obtain ⟨k,hk⟩ := (phase_eq_iff p hy hx).mp e.symm
  have hk' : 0 ≤ k := by
    have : (p:ℝ)^(0:ℤ) ≤ (p:ℝ)^k :=
      (mul_le_mul_iff_left₀ hx).mp (by rw [← hk, zpow_zero, one_mul]; exact hxy)
    exact (zpow_right_strictMono₀ (prime_gt_one p)).le_iff_le.mp this
  lift k to ℕ using hk'
  let c := a - b*p.val^k
  have eq : a*x - b*y = c*x := by
    rw [hk, zpow_natCast]
    dsimp [c]; push_cast; ring
  rw [eq, abs_mul, abs_of_pos hx, min_eq_left hxy] at h
  have hc : |(c:ℝ)| < 1 := (mul_lt_mul_iff_left₀ hx).mp (by rwa [one_mul])
  have hc' : |c| < 1 := by exact_mod_cast hc
  rw [abs_lt] at hc'
  rw [← sub_eq_zero, eq, show c = 0 by omega, Int.cast_zero, zero_mul]

theorem Probe.region_disjoint (Z : Probe) (p : Nat.Primes) :
    Disjoint (Z.region p false) (Z.region p true) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x,hx,rfl,a,ha⟩ ⟨y,hy,e,b,hb⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (Z.cover.ge (left_mem_Ico.mpr (by linarith)))
  obtain ⟨⟨ha₁,ha₂⟩,ha₃⟩ := Z.hit _ _ _ hi _ ha
  obtain ⟨⟨hb₁,hb₂⟩,hb₃⟩ := Z.hit _ _ _ hi _ hb
  have h : |a*x - b*y| < Z.r := abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [phase_nearest (Z.pos.trans hx) (Z.pos.trans hy) e.symm _ _
      (h.trans (lt_min hx hy))] at ha₃
  exact Bool.false_ne_true (ha₃.mp (hb₃.mpr rfl))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
