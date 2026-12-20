module
public import OAI.NumberTheory.BSD.C02.Sync.Tune
public import OAI.NumberTheory.HeckeWeil.G.Match
public import OAI.NumberTheory.HeckeWeil.G.Expand

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Sync
open HeckeWeil.AR HeckeWeil.G Web Filter
open Finset hiding prod
open scoped Topology BigOperators

variable {F : Frame} {A B : F}

section Couple

variable {W : Web F} [Lat W]

/-! Match calculus adapted from HeckeWeil/G/Match to avoid
requiring `TrivialCenter`. -/

/-- A coupling cost which can be added on to arbitrary other couplings. -/
structure Couple (p q : Packet W) (r : ℝ) : Prop where
  apply : ∀ {u v s}, Match u v s → Match (p + u) (q + v) (r + s)

namespace Couple
variable {p q u v : Packet W} {r s : ℝ}

lemma extract (h : Couple p q r) : Match p q r := by simpa using h.apply (.refl 0)

lemma symm (h : Couple p q r) : Couple q p r :=
  ⟨fun t => (h.apply t.symm).symm⟩

lemma add (h : Couple p q r) (k : Couple u v s) : Couple (p + u) (q + v) (r + s) :=
  ⟨fun t => by simpa only [add_assoc] using h.apply (k.apply t)⟩

lemma refl (p : Packet W) : Couple p p 0 where
  apply := by
    rintro _ _ _ ⟨_, z, w, rfl, rfl, d⟩
    cases p with
    | packet _ x => exact ⟨_, x ⊗ᵍ z, x ⊗ᵍ w, rfl, rfl, by simpa⟩

lemma base (x : W A) (h : Center (dev x)) :
    Couple (packet x) (packet (W.o A)) (size (dev x)^2) where
  apply := by
    rintro _ _ _ ⟨_, z, w, rfl, rfl, d⟩
    refine ⟨_, x ⊗ᵍ z, W.o A ⊗ᵍ w, rfl, rfl, ?_⟩
    rw [dev_ten, dev_ten, dev_zero, h.dist_sq_ten center_zero]
    exact add_le_add le_rfl d

lemma nsmul (h : Couple p q r) (n : ℕ) : Couple (n • p) (n • q) (n * r) := by
  induction n with
  | zero => rw [zero_smul, zero_smul, Nat.cast_zero, zero_mul]; exact .refl _
  | succ n ih => rw [succ_nsmul, succ_nsmul, Nat.cast_succ, add_mul, one_mul]; exact ih.add h

lemma cross (h : Couple p q r) (n k : ℕ) :
    Couple (n • p + k • q) (k • p + n • q) (|↑n - (k : ℝ)| * r) := by
  wlog e : k ≤ n generalizing k n
  · rw [abs_sub_comm]
    exact (this k n (le_of_not_ge e)).symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le e
  rw [Nat.cast_add, add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg d), add_smul, add_smul,
    add_right_comm, ← add_assoc (k • p) (k • q)]
  simpa using (Couple.refl (k • p + k • q)).add (h.nsmul d)

lemma sum {ι : Type*} (s : Finset ι) {a b : ι → Packet W} {e : ι → ℝ}
    (h : ∀ i, Couple (a i) (b i) (e i)) :
    Couple (∑ i ∈ s, a i) (∑ i ∈ s, b i) (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (Couple.refl (0 : Packet W))
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, sum_insert hi]
    exact (h i).add ih

/-- Coupling two multisets, padded crosswise. -/
lemma counts {ι : Type*} [Fintype ι] (x : ι → W A) (h : ∀ i, Center (dev (x i)))
    (k l : ι → ℕ) :
    Match ((∑ i, k i • packet (x i)) + (∑ i, l i) • packet (W.o A))
      ((∑ i, l i • packet (x i)) + (∑ i, k i) • packet (W.o A))
      (∑ i, |↑(k i) - (l i : ℝ)| * size (dev (x i)) ^ 2) := by
  rw [sum_smul, sum_smul, ← sum_add_distrib, ← sum_add_distrib]
  exact extract (sum _ fun i => cross (base _ (h i)) _ _)

end Couple

end Couple

variable [Copies F]

section

variable {W : Web F} [Lat W] [Blocks W]

/-- Stack tracking, adapted from `tracks_stack` in HeckeWeil/G/Equip.
The tensor pad here is zero, but it needn't be on the unit register. -/
lemma balancing (S : AddSubmonoid (Packet W))
    (test : ∀ {A : F} (m : Test A), packet (m.eval W) ∈ S)
    (I : Slots) (x : I → W A) (mem : ∀ i, packet (x i) ∈ S)
    (cen : ∀ i, Center (dev (x i))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (_ : 0 < N) (D : F) (a : W (powReg (F.copy I ▣ A) N ▣ D)),
      packet a ∈ S ∧ dist (powPt (stack I x) N ⊗ᵍ 0) a ≤ √N * ε := by
  let K := ∑ i, size (dev (x i)) ^ 2
  obtain ⟨n,hn⟩ := exists_nat_gt ((K / ε^2)^2)
  have hn0 : (0:ℝ) < n := lt_of_le_of_lt (sq_nonneg _) hn
  let N := n * Fintype.card I
  have hN : n ≤ N := Nat.le_mul_of_pos_right n Fintype.card_pos
  have k_le : K ≤ √N * ε^2 := by
    apply (div_le_iff₀ (by positivity)).mp
    apply Real.le_sqrt_of_sq_le
    exact hn.le.trans (by exact_mod_cast hN)
  obtain ⟨J, B, C, y, k, e, ey, tot, var⟩ := expand_packet I x N
  let z := powPt (W.o A) N
  have ez : z = 0 := zero_powPt N
  have hz : packet z ∈ S := by simpa [ez] using test (.anchor (powReg A N) 0)
  -- Match across deterministic and empirical counts, with extra zero copies z.
  have m (j : J) :
      Match (packet (y j ⊗ᵍ z)) (n • (∑ i, packet (x i)) + packet z)
        (∑ i, |↑(k j i) - (n : ℝ)| * size (dev (x i)) ^ 2) := by
    have sumN : (∑ _ : I, n) = N := by simp [N, Nat.mul_comm]
    rw [packet_ten, ey, packet_powPt, smul_sum]
    simpa only [sumN, tot] using Couple.counts x cen (k j) (fun _ => n)
  choose w t ew dw using fun j => (m j).realize
  -- The per-path scalar correction itself makes a test.
  let b := stack J (fun j => shift (w j) (t j))
  have hb : packet b ∈ S := by
    rw [packet_shift_stack _ w ew]
    apply S.add_mem
    · simpa using test (.stack J fun j => .anchor F.unit (t j))
    · exact S.add_mem (S.nsmul_mem (S.sum_mem fun i _ => mem i) _) hz
  let D := C ▣ powReg A N
  have e' : packet (powPt (stack I x) N ⊗ᵍ W.o D) =
      packet (stack J fun j => y j ⊗ᵍ z) := by
    rw [packet_stack_ten, e, add_assoc, ← packet_ten, packet_ten (powPt ..),
      packet_powPt, ez, ten_zero]
  obtain ⟨g,hg⟩ := packet_eq.mp e'
  refine ⟨N, lt_of_lt_of_le (by exact_mod_cast hn0) hN, D, g⁻¹ᵍ ▷ᵍ b,
    by simpa only [packet_act], ?_⟩
  rw [← W.dist_act g, hg, act_inv]
  apply le_of_sq_le_sq _ (by positivity)
  rw [dist_sq_stack]
  refine (expect_le_expect (fun j _ => dw j)).trans ?_
  refine le_trans (b := √N * K) ?_ ?_
  · rw [expect_sum_comm, mul_sum]
    have rat : (N : ℝ) / Fintype.card I = n := by
      unfold N
      rw [Nat.cast_mul, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]
    rw [rat] at var
    refine sum_le_sum fun i _ => ?_
    rw [← expect_mul]
    exact mul_le_mul_of_nonneg_right (expect_abs_le_sqrt (var i)) (sq_nonneg _)
  · rw [mul_pow, sq (√N), mul_assoc]
    exact mul_le_mul_of_nonneg_left k_le (Real.sqrt_nonneg _)

end

/-! ### Centered tests -/

section
variable (W : Web F) [Lat W] [Blocks W]

lemma Test.center_dev_eval (m : Test A) : Center (dev (m.eval W)) := by
  induction m with
  | anchor => simp [HeckeWeil.AR.anchor]
  | act _ _ ih => rw [eval, ← gate_dev]; exact ih.act _
  | ten _ _ ih j => rw [eval, dev_ten]; exact ih.ten j
  | stack I _ ih => rw [eval]; exact center_dev_stack I ih
  | mix _ _ _ ih => simpa

lemma Test.eval_len (m : Test A) (X : Web F) [Lat X] [Blocks X] :
    len (m.eval W) = len (m.eval X) := by
  induction m <;> simp [len_stack, Lat.rate_one, *]

def Test.power (m : Test A) : (n : ℕ) → Test (powReg A n)
  | 0 => .anchor _ 0
  | n+1 => .ten m (m.power n)

lemma Test.eval_power (m : Test A) (n : ℕ) :
    (m.power n).eval W = powPt (m.eval W) n := by
  induction n with
  | zero => simp [power]
  | succ n ih => rw [power, eval, ih]; rfl

end

omit [Copies F] in
lemma pair_pow {X : Web F} [CompleteCat X] (x y : X A) (h : Center y) (n : ℕ) :
    pair (powPt x n) (powPt y n) = n * pair x y := by
  rw [HeckeWeil.AR.pair_comm, HeckeWeil.AR.pair_comm x]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [powPt_succ, powPt_succ, h.pair_ten_left (h.pow n), ih, Nat.cast_succ]
    ring

variable {J : Type} [Fintype J] [Nonempty J] {W : J → Web F}
open Emp

omit [Copies F] [Nonempty J] in
lemma pr_pow (x : prod W A) (n : ℕ) (i : J) :
    pr i (powPt x n) = powPt (pr i x) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change pr i (x ⊗ᵍ powPt x n) = _
    rw [pr_ten, ih]; rfl

variable [∀ i, Lat (W i)] [∀ i, Blocks (W i)]

def Tracked (x : prod W A) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (N : ℕ) (_ : 0 < N) (D : F) (a : prod W (powReg A N ▣ D)),
      Attuned a ∧ dist (powPt x N ⊗ᵍ 0) a ≤ √N * ε

lemma Tracked.agrees {x : prod W A} (h : Tracked x) (m : Test A)
    (cen : ∀ i, Center (m.eval (W i))) (i j : J) :
    pair (pr i x) (m.eval (W i)) = pair (pr j x) (m.eval (W j)) := by
  let L : ℝ := √(Fintype.card J)
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  let K (i) := L * size (m.eval (W i))
  let a (i) := pair (pr i x) (m.eval (W i))
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  have t : Tendsto (fun ε => ε * (K i + K j)) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id'.mpr nhdsWithin_le_nhds
    simpa using ht.mul_const (K i + K j)
  apply ge_of_tendsto t
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨N,hN,D,b,hb,d⟩ := h ε hε
  let q : prod W (powReg A N ▣ D) := powPt x N ⊗ᵍ 0
  let T := Test.ten (m.power N) (.anchor D 0)
  have e (k) : |N * a k - pair (pr k b) (T.eval (W k))| ≤ N * (ε * K k) := by
    have p : N * a k = pair (pr k q) (T.eval (W k)) := by
      unfold a q T
      rw [← pair_pow _ _ (cen k)]
      simp [pair, Test.eval_power, pr_pow]
    have d' : dist (pr k q) (pr k b) ≤ L * (√N * ε) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left d hL)
      simpa [L] using (lipschitz_pr k).dist_le_mul q b
    rw [p]
    refine (abs_pair_sub_left ..).trans ?_
    refine (mul_le_mul_of_nonneg_right d' (size_nonneg _)).trans ?_
    simp only [T, Test.eval, Test.eval_power, anchor_zero, size_ten_zero, (cen k).size_pow]
    conv_rhs => rw [show (N : ℝ) = (√N)^2 from (Real.sq_sqrt (by positivity)).symm]
    exact le_of_eq (by dsimp [K]; ring)
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ) by positivity)
  conv_lhs => rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N), ← abs_mul, mul_sub]
  rw [mul_add ε, mul_add]
  refine (abs_sub_le ..).trans (add_le_add (e i) ?_)
  rw [hb.agrees T i j, abs_sub_comm]
  exact e j

lemma Tracked.attuned {x : prod W A} (h : Tracked x) (t : Tight x)
    (lng : ∀ i, len (pr i x) = len x) : Attuned x where
  tight := t
  agrees m i j := by
    let a := m.slide (-len (m.eval (prod W)))
    have e (k : J) : a.eval (W k) = dev (m.eval (W k)) := by
      unfold a
      rw [Test.eval_slide, Test.eval_len (prod W) m (W k)]
      rfl
    have g := h.agrees a (fun k => by rw [e]; exact m.center_dev_eval _) i j
    simpa only [a, Test.eval_slide, pair_shift_right, lng, add_left_inj] using g

variable [∀ i, Conic (W i)] {s : SetsOf (prod W)}

def BaseTune.packets (h : BaseTune s) : AddSubmonoid (Packet (prod W)) where
  carrier := {p | ∃ (A : F) (x : prod W A), x ∈ s A ∧ p = packet x}
  zero_mem' := ⟨_, _, h.zero F.unit, rfl⟩
  add_mem' := by
    rintro _ _ ⟨_,_,hx,rfl⟩ ⟨_,_,hy,rfl⟩
    exact ⟨_,_,h.tensor hx hy,rfl⟩

lemma BaseTune.packet_attuned (h : BaseTune s) {x : prod W A}
    (hx : packet x ∈ h.packets) : Attuned x := by
  obtain ⟨B,y,hy,e⟩ := hx
  obtain ⟨g,rfl⟩ := packet_eq.mp e.symm
  exact (h.attuned hy).gate g

lemma Strong.stack_tracked (h : Strong s) (I : Slots)
    {x : I → prod W A} (hx : ∀ i, x i ∈ s A) : Tracked (stack I x) := by
  intro ε hε
  obtain ⟨N,hN,D,a,p,d⟩ := balancing h.packets (fun m => ⟨_,_,h.test m,rfl⟩)
    I x (fun i => ⟨_,_,hx i,rfl⟩) (fun i => h.centered (hx i)) hε
  exact ⟨N,hN,D,a,h.packet_attuned p,d⟩

lemma Strong.stack_attuned (h : Strong s) (I : Slots)
    {x : I → prod W A} (hx : ∀ i, x i ∈ s A) : Attuned (stack I x) := by
  have a (i) := h.attuned (hx i)
  apply (h.stack_tracked I hx).attuned (tight_stack I fun i => (a i).tight)
  intro j
  simp [len_stack, fun i => (a i).longitude j]

/-! ### Adjoining stacks -/

inductive Once {X : Web F} [Lat X] [Blocks X] (s : SetsOf X) :
    ∀ {A : F}, X A → Prop
  | start {A : F} {x} (hx : x ∈ s A) : Once s x
  | row {A : F} (I : Slots) {x : I → X A} (hx : ∀ i, x i ∈ s A) : Once s (stack I x)

def rows {X : Web F} [Lat X] [Blocks X] (s : SetsOf X) : SetsOf X :=
  fun _ => {x | Once s x}

namespace Once

omit [∀ i, Conic (W i)] in
lemma orbit {x : prod W A} {y : prod W B} (hx : Once s x) (e : packet x = packet y) :
    Orbit (rows s) y := by
  obtain ⟨g,rfl⟩ := packet_eq.mp e
  exact .gate _ (.start hx)

lemma tensor_right (h : Strong s) {x : prod W A} {y}
    (hx : Once s x) (hy : y ∈ s B) : Orbit (rows s) (x ⊗ᵍ y) := by
  cases hx with
  | start hx => exact .start (start (h.tensor hx hy))
  | row I hx => exact orbit (row I fun i => h.tensor (hx i) hy) (packet_stack_ten ..)

lemma tensor (h : Strong s) {x : prod W A} {y : prod W B}
    (hx : Once s x) (hy : Once s y) : Orbit (rows s) (x ⊗ᵍ y) := by
  cases hx with
  | start hx => exact (hy.tensor_right h hx).swap
  | row I hx =>
    cases hy with
    | start hy => exact tensor_right h (row I hx) hy
    | row K hy =>
      apply orbit (row (I.prod K) fun ik => h.tensor (hx ik.1) (hy ik.2))
      exact packet_cross ..

end Once

lemma Strong.extend (h : Strong s) : Strong (orbits (rows s)) := by
  apply strong_orbits (fun m => Once.start (h.test m))
  · intro _ _ hx
    cases hx with
    | start hx => exact h.attuned hx
    | row I hx => exact h.stack_attuned I hx
  · intro _ _ hx
    cases hx with
    | start hx => exact h.centered hx
    | row I hx => exact center_dev_stack I fun i => h.centered (hx i)
  · intro _ _ hx t
    cases hx with
    | start hx => exact Once.start (h.dilation hx t)
    | row I hx => rw [← stack_dil]; exact Once.row I fun i => h.dilation (hx i) t
  · exact Once.tensor h

lemma strong_book (h : Maximal Strong s) : Book s where
  toBaseTune := h.1.toBaseTune
  toRotClosed := strong_rotation h
  array I _ hx := h.2 h.1.extend (fun _ _ hz => Orbit.start (Once.start hz)) _
    (Orbit.start (Once.row I hx))

lemma Strong.exists_max_book (h : Strong s) : ∃ t, s ≤ t ∧ Maximal Book t := by
  obtain ⟨u,hs,hu⟩ := h.maximal
  obtain ⟨t,ht,b⟩ := (strong_book hu).maximal
  exact ⟨t,hs.trans ht,b⟩

end OAI.NumberTheory.BSD.C02.Sync
