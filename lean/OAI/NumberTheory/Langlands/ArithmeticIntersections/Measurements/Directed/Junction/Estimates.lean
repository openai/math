module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction.Booth

/-!
# Rank estimates for synchronized junctions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction

open scoped Ac
open Real

variable {C : Ac.{0}} [SemTensor C] {m : Caps C}

namespace Caps

/-- Accounting rules. -/
structure Law (m : Caps C) : Prop where
  tensor (X Y : C) : m.rank (X ⊗ₒ Y) = m.rank X * m.rank Y
  total {I : Type} [Fintype I] (X : I → C) : m.rank (bipro X) = ∑ i, m.rank (X i)
  mono {X r s} : m.tight X r → r ≤ s → m.tight X s
  tight_copies {X r} (I : Type) [Fintype I] :
    m.tight X r → m.tight (copies I X).obj r
  good {b : Bath C} (I : Type) [Fintype I] :
    m.good b.q → m.good (b.repeat I).q

lemma Law.rank_copies (h : m.Law) (I : Type) [Fintype I] (X : C) :
    m.rank (copies I X).obj = (Fintype.card I : ℝ) * m.rank X := by
  simpa [copies,bipro] using h.total (fun _ : I => X)

variable {X Y : C} {f g : Mor X Y} {r s : ℝ}

omit [SemTensor C] in
lemma Through.mono (h : m.Through f r) (le : r ≤ s) : m.Through f s := by
  obtain ⟨Z,hZ,t⟩ := h
  exact ⟨Z,hZ.trans le,t⟩

omit [SemTensor C] in
lemma Through.zero (h : m.Through f r) : m.Through (0 : Mor X Y) r := by
  obtain ⟨Z,hZ,_⟩ := h
  exact ⟨Z,hZ,0,0,by simp⟩

omit [SemTensor C] in
lemma Through.neg (h : m.Through f r) : m.Through (-f) r := by
  obtain ⟨Z,hZ,i,j,rfl⟩ := h
  exact ⟨Z,hZ,-i,j,(Mor.neg_seq ..).symm⟩

omit [SemTensor C] in
lemma Through.wrap (h : m.Through f r) {X' Y' : C} (a : Mor X' X) (b : Mor Y Y') :
    m.Through (a ≫ₐ f ≫ₐ b) r := by
  obtain ⟨Z,hZ,i,j,rfl⟩ := h
  exact ⟨Z,hZ,a ≫ₐ i,j ≫ₐ b,by simp⟩

lemma Law.through_sum (h : m.Law) {I : Type} [Fintype I] {f : I → Mor X Y} {r : I → ℝ}
    (hf : ∀ i, m.Through (f i) (r i)) :
    m.Through (∑ i, f i) (∑ i, r i) := by
  choose Z hz d using hf
  choose a b hab using d
  refine ⟨bipro Z, (h.total _).le.trans (Finset.sum_le_sum fun i _ => hz i),
    bipro.lift a, bipro.desc b, ?_⟩
  symm
  rw [← Mor.aid_seq (bipro.desc b), ← bipro.total, Mor.sum_seq, Mor.seq_sum]
  simp only [Mor.seq_assoc, bipro.incl_desc, hab]
  simp only [← Mor.seq_assoc, bipro.lift_proj]

lemma Law.through_sub (h : m.Law) (hf : m.Through f r) (hg : m.Through g s) :
    m.Through (f-g) (r+s) := by
  simpa [Fintype.sum_bool, sub_eq_add_neg] using
    h.through_sum (I := Bool) (f := fun o => cond o f (-g)) (r := fun o => cond o r s)
      (fun o => by cases o; exact hg.neg; exact hf)

variable {W M : C}

lemma through_forward (m : Caps C) (a : Step W false X M) (b : Step W (!false) M Y) :
    m.Through (pair false a b) (m.rank M) :=
  ⟨M, le_rfl, a, b, rfl⟩

lemma Law.through_reverse (h : m.Law) (a : Step W true X M) (b : Step W (!true) M Y) :
    m.Through (pair true a b) (m.rank M * m.rank W * m.rank W) :=
  ⟨(M ⊗ₒ W) ⊗ₒ W, by rw [h.tensor, h.tensor], _, _, pair_true a b⟩

end Caps

lemma Bath.Valid.repeat {b : Bath C} {u : ℝ} (hb : b.Valid m u) (h : m.Law)
    (I : Type) [Fintype I] (hi : (0:ℝ) < Fintype.card I) :
    (b.repeat I).Valid m u := by
  refine ⟨?_, ?_, h.tight_copies I hb.tightU, h.tight_copies I hb.tightV,
    h.good (b := b) I hb.good⟩
  · simp only [h.rank_copies]
    exact mul_pos hi hb.pos
  · simp only [h.rank_copies, hb.rank]

lemma Micro.card_pos (x : Micro) (k) {w} (hw : -(x.R:ℤ) ≤ w) :
    (0:ℝ) < Fintype.card (x.State k w) := by
  rw [x.card_state k hw]
  exact mul_pos (zpow_pos (by norm_num) _) (x.coeff_pos k)

lemma Micro.log_volume (x : Micro) (k) {w} (hw : -(x.R:ℤ) ≤ w)
    (h : m.Law) (U : C) (hu : 0 < m.rank U) :
    log (m.rank (copies (x.State k w) U).obj) =
      ((x.bank:ℝ) + w) * log 2 + log (x.coeff k) + log (m.rank U) := by
  rw [h.rank_copies, log_mul (x.card_pos k hw).ne' hu.ne', x.card_state k hw,
    log_mul (zpow_pos (by norm_num) _).ne' (x.coeff_pos k).ne', log_zpow, Int.cast_add]

namespace Booth

open Axis

variable {s : Axis} {W : C}

/-- The only input estimates for the occupancy template. -/
structure Valid (p : Booth s W) (m : Caps C) (u : ℝ) : Prop where
  b : p.t.b.Valid m u
  pos o : 0 < m.rank (p.t.M o)
  tight o : m.tight (p.t.M o) u
  balance o :
    |(log (p.m.coeff (some o)) + log (m.rank (p.t.M o))) -
      (log (p.m.coeff none) + log (m.rank p.t.b.U))| ≤ 2

variable {p : Booth s W} {u : ℝ}

lemma Valid.mono (hp : p.Valid m u) (h : m.Law) {v} (hv : u ≤ v) :
    p.Valid m v where
  b := { hp.b with
    tightU := h.mono hp.b.tightU hv
    tightV := h.mono hp.b.tightV hv }
  pos := hp.pos
  tight o := h.mono (hp.tight o) hv
  balance := hp.balance

lemma Valid.bath (hp : p.Valid m u) (h : m.Law) (l) :
    (p.bath l).Valid m u :=
  hp.b.repeat h _ (p.m.card_pos none (p.foot_bound l))

abbrev interior (p : Booth s W) (o c) := (copies (p.m.Mid o c) (p.t.M o)).obj

lemma Valid.interior_pos (hp : p.Valid m u) (h : m.Law) (o)
    {c} (hc : -(p.m.R:ℤ) ≤ c) : 0 < m.rank (p.interior o c) := by
  rw [h.rank_copies]
  exact mul_pos (p.m.card_pos (some o) hc) (hp.pos o)

lemma Valid.volume (hp : p.Valid m u) (h : m.Law) (l o)
    {c} (hc : -(p.m.R:ℤ) ≤ c) :
    |(log (m.rank (p.interior o c)) - log (m.rank (p.bath l).U)) -
      ((c:ℝ) - s.foot l) * log 2| ≤ 2 := by
  erw [p.m.log_volume (some o) hc h _ (hp.pos o),
    p.m.log_volume none (p.foot_bound l) h _ hp.b.pos]
  convert hp.balance o using 2
  ring

end Booth

namespace Axis

/-- Axis large enough for endpoint discard; Kcap chosen to cover all bins. -/
structure Ready (s : Axis) (n : ℕ) (L ε T Kcap : ℝ) : Prop where
  card : (Fintype.card s.Label : ℝ) ≤ exp (ε*n)
  bound : (s.reach:ℝ) + 3 ≤ Kcap * n
  fixed : 5 ≤ Kcap
  slack :
    ((s.K:ℝ) - s.reach) * log 2 + 2 + 2 * |L * n| + log 2 ≤ -T * n

def gain (s : Axis) (l o : Bool) (b : Bin s.H) : ℝ :=
  ((s.floor l o b:ℝ) - s.foot l) * log 2

private lemma log_pos_two : 0 < log 2 := log_pos (by norm_num)

lemma log_le_one : log 2 ≤ 1 := by
  convert log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  norm_num

lemma gain_bound (s : Axis) (l o b) : |s.gain l o b| ≤ (s.reach:ℝ) + 1 := by
  have hw : |(s.floor l o b:ℝ) - s.foot l| ≤ (s.reach:ℝ) + 1 := by
    exact_mod_cast show |s.floor l o b - s.foot l| ≤ s.reach + 1 from by
      have := s.base_bound b.2
      have := shift_bound o b.1
      rw [abs_le]
      cases l <;> simp only [floor,foot,Bool.cond_true,Bool.cond_false] <;> omega
  rw [gain, abs_mul, abs_of_pos log_pos_two]
  exact (mul_le_of_le_one_right (abs_nonneg _) log_le_one).trans hw

lemma gain_add (s : Axis) (o b) : |s.gain false o b + s.gain true o b| ≤ 1 := by
  have e : s.gain false o b + s.gain true o b = (shift o b.1:ℝ) * log 2 := by
    simp only [gain, floor, foot, Bool.cond_true, Bool.cond_false]
    push_cast
    ring
  have hw : |(shift o b.1:ℝ)| ≤ 1 := by exact_mod_cast abs_le.mpr (shift_bound o b.1)
  rw [e, abs_mul, abs_of_pos log_pos_two]
  exact (mul_le_of_le_one_right (abs_nonneg _) log_le_one).trans hw

variable {s : Axis} {n : ℕ} {L ε T K x y : ℝ}

lemma Ready.delta (r : s.Ready n L ε T K) {l o b} (h : |x - s.gain l o b| ≤ 2) :
    |x| ≤ K * n := by
  rw [abs_le]
  constructor <;> linarith [r.bound, abs_le.mp h, abs_le.mp (s.gain_bound l o b)]

lemma Ready.balance (r : s.Ready n L ε T K) {o b}
    (h : |x - s.gain false o b| ≤ 2) (k : |y - s.gain true o b| ≤ 2) :
    |x+y| ≤ K := by
  rw [abs_le]
  constructor <;> linarith [r.fixed, abs_le.mp h, abs_le.mp k, abs_le.mp (s.gain_add o b)]

lemma Ready.small (r : s.Ready n L ε T K) (hx : 0 < x) (hy : 0 < y)
    (h : log x - log y ≤ ((s.K:ℝ) - s.reach) * log 2 + 2 + 2 * |L * n|) :
    x ≤ y * exp (-T * n) / 2 := by
  have hu := mul_pos hy (exp_pos (-T * n))
  apply (log_le_log_iff hx (div_pos hu (by norm_num))).mp
  rw [log_div hu.ne' (by norm_num), log_mul hy.ne' (exp_pos _).ne', log_exp]
  linarith [r.slack]

lemma low_bound {c : ℤ} (hc : c ≤ -s.reach)
    (h : |(x-y) - ((c:ℝ) - s.foot true) * log 2| ≤ 2) :
    x-y ≤ ((s.K:ℝ) - s.reach) * log 2 + 2 := by
  have hh : (c:ℝ) - s.foot true ≤ (s.K:ℝ) - s.reach := by
    exact_mod_cast show c - s.foot true ≤ (s.K:ℤ) - s.reach from by
      simp only [foot,Bool.cond_true]; omega
  linarith [(abs_le.mp h).2, mul_le_mul_of_nonneg_right hh log_pos_two.le]

end Axis

namespace Booth

open Axis

variable {s : Axis} {W : C} {p : Booth s W}
variable {n : ℕ} {L ε T K : ℝ}

lemma Valid.gain {u} (hp : p.Valid m u) (h : m.Law) (l o b) :
    |(p.raw l o b).delta m - s.gain l o b| ≤ 2 :=
  hp.volume h l (way l o) (p.floor_bound l o b)

lemma Valid.raw (hp : p.Valid m (K*n)) (h : m.Law) (r : s.Ready n L ε T K)
    (l o b) : (p.raw l o b).Valid m (K*n) where
  pos := hp.interior_pos h _ (p.floor_bound l o b)
  delta_le := r.delta (hp.gain h l o b)
  tight := h.tight_copies _ (hp.tight _)

lemma Valid.tiny_kernel {u} (hp : p.Valid m u) (h : m.Law) (r : s.Ready n L ε T K)
    (hw : m.Wire W (L*n)) (d a o) {c : ℤ} (lo : -s.radius ≤ c) (hi : c ≤ -s.reach) :
    m.Through (p.kernel true d a o c) (m.rank (p.bath true).U * exp (-T * n) / 2) := by
  have hc := (neg_le_neg p.fit).trans lo
  have g := low_bound hi (hp.volume h true o hc)
  have x := hp.interior_pos h o hc
  have y := (hp.bath h true).pos
  rw [kernel, Template.kernel_whole, Template.piece]
  cases o
  · refine (Caps.through_forward m _ _).mono (r.small x y ?_)
    exact g.trans (le_add_of_nonneg_right (by positivity))
  · have z := mul_pos x hw.pos
    refine (h.through_reverse _ _).mono (r.small (mul_pos z hw.pos) y ?_)
    rw [log_mul z.ne' hw.pos.ne', log_mul x.ne' hw.pos.ne']
    linarith only [g, ((abs_le.mp hw.log_le).2.trans (le_abs_self _))]

lemma Valid.error {u} (hp : p.Valid m u) (h : m.Law) (r : s.Ready n L ε T K)
    (hw : m.Wire W (L*n)) (d a) :
    m.Through (p.error d a) (m.rank (p.bath true).U * exp (-T * n)) := by
  have e : m.Through (s.edge d.1 a.1 (p.kernel true d a))
      (m.rank (p.bath true).U * exp (-T * n)) := by
    apply (h.through_sub
      (hp.tiny_kernel h r hw d a false (by unfold radius; omega) (by omega))
      (hp.tiny_kernel h r hw d a true (by unfold radius; omega) (by omega))).mono
    exact (add_halves _).le
  unfold Booth.error
  split
  · exact e
  · exact e.zero

theorem Valid.plan {W' : C} {q : Booth s W'} (hp : p.Valid m (K*n)) (hq : q.Valid m (K*n))
    (h : m.Law) (r : s.Ready n L ε T K) (hw : m.Wire W' (L*n)) :
    (p.plan q).Valid m n ε T K where
  card := r.card
  b₁ := hp.bath h false
  b₂ := hq.bath h true
  r₁ o b := by
    have h' := hp.raw h r false o b
    exact ⟨h'.pos, h'.delta_le, h'.tight⟩
  r₂ o b := hq.raw h r true o b
  balanced o b := r.balance (hp.gain h false o b) (hq.gain h true o b)
  through := hq.error h r hw
  identity T d a := @Booth.identity _ _ _ _ _ p q _ _ T d a (Classical.propDecidable _)

end Booth

open Filter

namespace Axis

private def atSize (H : ℕ) (ε : ℝ) (n : ℕ) : Axis :=
  ⟨⌈(ε/4)*n⌉₊ + 1, H, Nat.succ_pos _⟩

lemma exists_ready (L ε T D : ℝ) (hε : 0 < ε) :
    ∃ (K : ℝ) (s : ℕ → Axis) (H : ℕ), D ≤ K ∧ 0 < K ∧ (∀ n, (s n).H = H) ∧
      ∀ᶠ n : ℕ in atTop, (s n).Ready n L ε T K := by
  let δ := ε/4
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨j,hj⟩ := exists_nat_gt ((T + 2 * |L| + 3) / (δ * log 2))
  have hL := log_pos_two
  have h1 := log_le_one
  have cost : T + 2 * |L| + 3 ≤ (j:ℝ) * (δ * log 2) :=
    ((div_lt_iff₀ (mul_pos hδ hL)).mp hj).le
  let H := j+1
  let K := max D (max 5 ((H:ℝ)*(2*δ)+3))
  have hK₁ : 5 ≤ K := le_trans (le_max_left ..) (le_max_right _ _)
  have hK₂ : (H:ℝ)*(2*δ)+3 ≤ K := le_trans (le_max_right ..) (le_max_right _ _)
  refine ⟨K, atSize H ε, H, le_max_left .., by linarith, fun _ => rfl, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/δ))] with n hn hdn
  let s := atSize H ε n
  change s.Ready n L ε T K
  have hsk : (s.K:ℝ) = ↑⌈δ*n⌉₊ + 1 := Nat.cast_succ _
  have hk : (0:ℝ) < s.K := by exact_mod_cast s.pos
  have lo : δ*n ≤ (s.K:ℝ) := by rw [hsk]; exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
  have hi : (s.K:ℝ) ≤ 2*δ*n := by
    rw [hsk]
    linarith only [(div_le_iff₀ hδ).mp hdn, Nat.ceil_lt_add_one (mul_nonneg hδ.le (Nat.cast_nonneg n))]
  have hr : (s.reach:ℝ) = (H:ℝ) * s.K := by unfold reach; push_cast; rfl
  refine ⟨?_, ?_, hK₁, ?_⟩
  · rw [card_Label, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      ← log_le_iff_le_exp (mul_pos hk (by positivity)), log_mul hk.ne' (by positivity), log_pow]
    dsimp only [δ] at hi
    linarith only [hi, log_le_sub_one_of_pos hk, mul_le_of_le_one_right hk.le h1]
  · rw [hr]
    linarith only [hn, mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg H),
      mul_le_mul_of_nonneg_right hK₂ (Nat.cast_nonneg n)]
  · rw [hr, show (H:ℝ) = j+1 from Nat.cast_succ _, abs_mul, abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    linarith only [hn, h1, mul_le_mul_of_nonneg_right cost (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg j)) hL.le]

end Axis

/-- Templates with uniform slope control. Axis can be arbitrarily large. -/
def HasBooths (m : Caps C) : Prop :=
  ∀ L : ℝ, 0 < L → ∃ D : ℝ, ∀ᶠ n : ℕ in atTop,
    ∀ (s : Axis) (W : C), m.Wire W (L*n) → ∃ p : Booth s W, p.Valid m (D*n)

theorem HasBooths.plans (hB : HasBooths m) (h : m.Law) : HasPlans m := by
  intro L ε T hL hε _
  obtain ⟨D,hD⟩ := hB L hL
  obtain ⟨K,s,H,hDK,hK,hs,r⟩ := Axis.exists_ready L ε T D hε
  refine ⟨Axis.Bin H, inferInstance, K, hK, ?_⟩
  filter_upwards [hD,r] with n hB r
  rw [← hs n]
  intro W₁ W₂ h₁ h₂
  obtain ⟨p,hp⟩ := hB (s n) W₁ h₁
  obtain ⟨q,hq⟩ := hB (s n) W₂ h₂
  have hv := mul_le_mul_of_nonneg_right hDK (Nat.cast_nonneg n)
  exact ⟨_, (hp.mono h hv).plan (hq.mono h hv) h r h₂⟩

private theorem choose_bath (s : Axis) {r : ℝ} (hr : 0 < r) :
    ∃ x : Micro, s.radius ≤ x.R ∧
      |log ((x.n:ℝ)+1) - (log x.Z + log r)| ≤ 2 ∧
      |log ((x.n:ℝ)+2) - (log x.Z + log r)| ≤ 2 := by
  obtain ⟨R,hR⟩ := pow_unbounded_of_one_lt (1/r) (by norm_num : (1:ℝ) < 2)
  let y : Micro := ⟨0, max s.radius.toNat R⟩
  let x : Micro := ⟨⌊y.Z*r⌋₊, y.R⟩
  refine ⟨x, ?_, ?_⟩
  · exact (Int.self_le_toNat _).trans (Int.ofNat_le.mpr (le_max_left ..))
  have hb : 1 ≤ x.Z*r := (div_le_iff₀ hr).mp (calc
    _ ≤ (2:ℝ)^R := hR.le
    _ ≤ (2:ℝ)^x.R := pow_le_pow_right₀ (by norm_num) (le_max_right ..)
    _ ≤ _ := x.two_pow_le_Z)
  have h0 := mul_pos x.Z_pos hr
  have h1 : x.Z*r < (x.n:ℝ)+1 := Nat.lt_floor_add_one _
  have h2 : (x.n:ℝ) ≤ x.Z*r := Nat.floor_le h0.le
  rw [← log_mul x.Z_pos.ne' hr.ne']
  have aux (z : ℝ) (lo : x.Z*r ≤ z) (hi : z ≤ 3*(x.Z*r)) :
      |log z - log (x.Z*r)| ≤ 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log h0 lo))]
    have h := log_le_log (h0.trans_le lo) hi
    rw [log_mul (by norm_num) h0.ne'] at h
    linarith only [h, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  constructor <;> apply aux <;> linarith only [hb,h1,h2]

/-- Expected doubled ranks after overlapping slices. -/
structure Template.Valid {W : C} {x : Micro} (t : Template W x)
    (m : Caps C) (u : ℝ) : Prop where
  b : t.b.Valid m u
  tight o : m.tight (t.M o) u
  rank : m.rank t.b.U = 2 * m.rank W ^ (x.n+1)
  plus : m.rank (t.M false) = 2 * m.rank W ^ (x.n+2)
  minus : m.rank (t.M true) = 2 * m.rank W ^ x.n

lemma Template.Valid.balance {W : C} {x : Micro} {t : Template W x} {u}
    (h : t.Valid m u) (hw : 0 < m.rank W)
    (h₁ : |log ((x.n:ℝ)+1) - (log x.Z + log (m.rank W))| ≤ 2)
    (h₂ : |log ((x.n:ℝ)+2) - (log x.Z + log (m.rank W))| ≤ 2)
    (o : Bool) :
    |(log (x.coeff (some o)) + log (m.rank (t.M o))) -
      (log (x.coeff none) + log (m.rank t.b.U))| ≤ 2 := by
  have hz := x.Z_pos
  cases o <;> simp only [h.plus, h.minus, h.rank, Micro.coeff]
  all_goals
    repeat' rw [log_mul (by positivity) (by positivity)]
    simp only [log_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  · rw [← abs_neg]
    convert h₂ using 2
    ring
  · convert h₁ using 2
    ring

/-- Availability of single-square templates at every occupancy. -/
def HasTemplates (m : Caps C) : Prop :=
  ∀ L : ℝ, 0 < L → ∃ D : ℝ, ∀ᶠ n : ℕ in atTop,
    ∀ W : C, m.Wire W (L*n) → ∀ x : Micro, ∃ t : Template W x, t.Valid m (D*n)

theorem HasTemplates.booths (h : HasTemplates m) : HasBooths m := by
  intro L hL
  obtain ⟨D,hd⟩ := h L hL
  refine ⟨D, hd.mono ?_⟩
  intro n hn s W hw
  obtain ⟨x,hx,h₁,h₂⟩ := choose_bath s hw.pos
  obtain ⟨t,ht⟩ := hn W hw x
  refine ⟨⟨x,hx,t⟩, ht.b, ?_, ht.tight, ht.balance hw.pos h₁ h₂⟩
  have := hw.pos
  intro o
  change 0 < m.rank (t.M o)
  cases o <;> simp only [ht.plus,ht.minus] <;> positivity


end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction
