module

public import OAI.NumberTheory.Beal.Cyclic.LocalRoot
public import OAI.NumberTheory.Beal.Cyclic.Score
public import OAI.NumberTheory.Beal.Cyclic.PrimeSum
public import OAI.NumberTheory.Beal.Numerics

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.DegreeTwelve

open Real Shape

/-! ## Packet -/

variable {K : Type*} [Field K]

def A (i u v : K) := i * (u + v)
def B (u v : K) := u - v

def rot (i u : K) : Fin 4 → K := ![u, i*u, -u, -(i*u)]

theorem rot_pow (i u : K) (hi : square.Root i) (j : Fin 4) : rot i u j ^ 4 = u ^ 4 := by
  simp [Root, e] at hi
  have h : i^4 = 1 := by linear_combination (i^2 - 1)*hi
  fin_cases j <;> simp [rot, mul_pow, h, (show Even (4:ℕ) from ⟨2, rfl⟩).neg_pow]

def q : ℝ := 31/8
def e₂ (p : Nat.Primes) : ℝ := if p.val = 2 then 1 else 0
def e₃ (p : Nat.Primes) : ℝ := if p.val = 3 then 1 else 0

def rate : ℝ := 0.2001
def fee (p : Nat.Primes) := e₂ p + e₃ p / 2
def cap (p : Nat.Primes) := (2/3) * e₂ p

theorem es (p : Nat.Primes) : 0 ≤ e₂ p ∧ 0 ≤ e₃ p ∧ e₂ p + e₃ p ≤ 1 := by
  unfold e₂ e₃
  split_ifs <;> try norm_num
  omega

theorem vd_hex (p : Nat.Primes) : hex.vd p.val = e₃ p / 2 := rfl
theorem wild_hex (p : Nat.Primes) : hex.wild p.val = e₃ p := rfl
theorem vd_square (p : Nat.Primes) : square.vd p.val = e₂ p := rfl

variable {p : Nat.Primes}

/-- A lower bound on local gain including common-factor correction. -/
def Good (p : Nat.Primes) (a b : PadicAlgCl p.val) (g : ℝ) : Prop :=
  hex.Local p q (a / b) (g - hex.padMin a b) ∧ hex.padMin a b ≤ cap p

def Point (p : Nat.Primes) (i u v : PadicAlgCl p.val) := Good p (A i u v) (B u v)

def Packet (p : Nat.Primes) (i u v : PadicAlgCl p.val) (m : ℝ) : Prop :=
  ∃ g₀ g₁ g₂ g₃,
    Point p i u v g₀ ∧ Point p i (i*u) v g₁ ∧ Point p i (-u) v g₂ ∧ Point p i (-(i*u)) v g₃ ∧
    4 * (rate * m - fee p) ≤ g₀ + g₁ + g₂ + g₃

variable {i u v : PadicAlgCl p.val} {m : ℝ}

theorem Packet.to_fin (h : Packet p i u v m) :
    ∃ g : Fin 4 → ℝ, (∀ j, Point p i (rot i u j) v (g j)) ∧
      4 * (rate * m - fee p) ≤ ∑ j, g j := by
  obtain ⟨g₀, g₁, g₂, g₃, h₀, h₁, h₂, h₃, h⟩ := h
  refine ⟨![g₀,g₁,g₂,g₃], fun j ↦ ?_, ?_⟩
  · fin_cases j <;> assumption
  · simpa [Fin.sum_univ_succ, add_assoc] using h

theorem Packet.of_rot (hi : square.Root i) (h : Packet p i (i*u) v m) :
    Packet p i u v m := by
  obtain ⟨_, _, _, _, h₀, h₁, h₂, h₃, h⟩ := h
  have he : i*(i*u) = -u := by
    simp [Root, e] at hi
    linear_combination u*hi
  rw [he] at h₁
  rw [he, neg_neg] at h₃
  exact ⟨_, _, _, _, h₃, h₀, h₁, h₂, by linarith⟩

theorem Packet.of_neg (h : Packet p i (-u) v m) :
    Packet p i u v m := by
  obtain ⟨_, _, _, _, h₀, h₁, h₂, h₃, h⟩ := h
  rw [mul_neg] at h₁ h₃
  rw [neg_neg] at h₂ h₃
  exact ⟨_, _, _, _, h₂, h₃, h₀, h₁, by linarith⟩

theorem Point.scale {g : ℝ} (h : Point p i u 1 g) (hv : VExact p.val v 0) :
    Point p i (u*v) v g := by
  have hnv : ‖v‖ = 1 := by simpa [VExact] using hv
  rw [Point, show A i (u*v) v = A i u 1 * v by unfold A; ring,
    show B (u*v) v = B u 1 * v by unfold B; ring, Good,
    mul_div_mul_right _ _ hv.ne]
  simpa only [Point, Good, padMin, padVal, norm_mul, hnv, mul_one] using h

theorem Packet.scale (h : Packet p i (u/v) 1 m) (hv : VExact p.val v 0) :
    Packet p i u v m := by
  obtain ⟨_, _, _, _, h₀, h₁, h₂, h₃, h⟩ := h
  rw [← div_mul_cancel₀ u hv.ne]
  refine ⟨_, _, _, _, h₀.scale hv, ?_, ?_, ?_, h⟩
  · rw [← mul_assoc]; exact h₁.scale hv
  · rw [← neg_mul]; exact h₂.scale hv
  · rw [← mul_assoc, ← neg_mul]; exact h₃.scale hv

/-- Inactive estimate. -/
theorem Good.inactive {a b : PadicAlgCl p.val} {r D c : ℝ}
    (h : JExact (a/b) r (r - D)) (hD : 0 ≤ D) (hD' : D ≤ e₂ p + |r|/3)
    (hc : min (padVal a) (padVal b) = c) (hc' : c ≤ e₂ p) :
    Good p a b (-fee p + 2/3 * c) := by
  rw [Good, padMin, hc, show (hex.n : ℝ) = 3 by norm_num [n], add_sub_cancel_right]
  refine ⟨.inactive h hD ?_, by unfold cap; gcongr⟩
  rw [vd_hex, wild_hex, show (hex.n : ℝ) = 3 by norm_num [n], fee]
  exact le_min (by linarith [(es p).1]) (by linarith)

/-! ## The marked shell -/

theorem val_two (p : Nat.Primes) : VExact p.val (2 : PadicAlgCl p.val) (e₂ p) :=
  VExact.two

private theorem near {j : PadicAlgCl p.val} (b : Bool)
    (hi : square.Root i) (hj : square.Root j) (hij : i = ε b * j)
    {r : ℝ} (hr : 1 ≤ r) (hu : JExact (u - 1) r (r - 1)) :
    JBound (A i (j*u) 1 / B (j*u) 1 - ε b) r (r - 1) ∧
    min (padVal (A i (j*u) 1)) (padVal (B (j*u) 1)) = e₂ p / 2 := by
  have es := es p
  have hjs := hj
  simp [Root, e] at hjs
  have hv : VExact p.val (1 - j) (e₂ p / 2) := by
    have h := ((val_two p).mul hj.padicUnit).neg
    rw [show -(2*j) = (1-j)^2 by linear_combination -hjs, add_zero] at h
    exact_mod_cast h.of_pow (by decide)
  have hdiv := hu.div_loss (JExact.two_of (val_two p))
  let D := 1 + (1-j) * ((u-1)/2)
  have h₁ : JExact (1 : PadicAlgCl p.val) 0 (0 - 1) := JExact.one.mono (by norm_num)
  have hD : JExact D 0 (0 - 1) := by
    have h := ((h₁.bound.sub hj.loss.bound).exact hv).mul hdiv
    exact (h₁.add_of_lt h.bound (by linarith)).mono
      (le_min le_rfl (le_min (by linarith) (by linarith)))
  have hb : B (j*u) 1 = (j-1) * D := by
    unfold D B
    linear_combination (u-1)/2 * hjs
  have vb : VExact p.val (B (j*u) 1) (e₂ p / 2) := by
    rw [hb]; simpa using hv.neg.mul hD.val
  have eq : A i (j*u) 1 / B (j*u) 1 - ε b = i * (u-1) / D := by
    rw [sub_eq_iff_eq_add, div_eq_iff vb.ne, add_mul]
    have he : i * (u-1) / D * B (j*u) 1 = i * (u-1) * (j-1) := by
      rw [hb, mul_comm _ D, ← mul_assoc, div_mul_cancel₀ _ hD.val.ne]
    rw [he, hij]
    unfold A B
    linear_combination (ε b : PadicAlgCl p.val)*hjs
  have hjt : JExact (A i (j*u) 1 / B (j*u) 1 - ε b) r (r - 1) := by
    rw [eq]
    simpa only [zero_add, sub_zero] using (hi.loss.mul_loss hu).div_loss hD
  have va := (exact_eps p.val b).val.add_of_lt hjt.val.bound (by linarith)
  rw [add_sub_cancel] at va
  have va' := va.mul vb
  rw [div_mul_cancel₀ _ vb.ne, zero_add] at va'
  exact ⟨hjt.bound, by rw [va'.padVal, vb.padVal, min_self]⟩

def truncation (p : Nat.Primes) (m : ℝ) :=
  m - 3 * e₂ p - 9/4 * e₃ p

def coef (b : Bool) := score q (hex.weightLog b) 1 (2/3)

def activeGain (p : Nat.Primes) (m : ℝ) (b : Bool) :=
  2 * hex.vf p.val b + truncation p m * coef b + e₂ p / 3

private theorem trunc_nonneg (p : Nat.Primes) (hm : 3 ≤ m) : 0 ≤ truncation p m := by
  unfold truncation
  linarith [es p]

private theorem active {j : PadicAlgCl p.val} (b : Bool)
    (hi : square.Root i) (hj : square.Root j) (hij : i = ε b * j) (hm : 3 ≤ m)
    (hu : JExact (u - 1) (m - 2*e₂ p) (m - 2*e₂ p - 1)) :
    Point p i (j*u) 1 (activeGain p m b) := by
  have hes := es p
  obtain ⟨hn, hv⟩ := near b hi hj hij (by linarith) hu
  have hdepth : m - 2*e₂ p - 3/2 * e₃ p ≤ hex.depth p.val b (m - 2*e₂ p) := by
    have h := hex.vf_le p.val b
    rw [vd_hex] at h
    rw [depth, vd_hex, wild_hex]
    linarith
  rw [Point, Good, padMin, hv, show (hex.n : ℝ) = 3 by norm_num [n]]
  constructor
  · refine Local.scaled b (truncation p m) (2/3) (coef b) hn
      (by rw [vd_hex, wild_hex]; linarith)
      (trunc_nonneg p hm) (by norm_num) (by norm_num)
      (by unfold truncation; linarith) (by unfold truncation; linarith)
      le_rfl ?_
    unfold activeGain
    linarith
  · unfold cap
    linarith

def inactiveGain (p : Nat.Primes) := -fee p + 2/3 * e₂ p

private theorem avg (p : Nat.Primes) (hm : 3 ≤ m) :
    4 * (rate * m - fee p) ≤
      inactiveGain p + activeGain p m true + inactiveGain p + activeGain p m false := by
  have hc : 4 * rate ≤ coef true + coef false := by
    simp only [rate, coef, score, q, weightLog]; beal_num
  have hh := mul_le_mul_of_nonneg_left hc (trunc_nonneg p hm)
  unfold activeGain inactiveGain fee
  rw [show hex.vf p.val false = 0 from rfl, show hex.vf p.val true = e₃ p / 2 from rfl]
  unfold truncation rate at hh ⊢
  linarith [es p]

private theorem inactive (hi : square.Root i) {a b : ℝ}
    (ha : JExact (u + 1) a (a - 1)) (hb : JExact (u - 1) b (b - 1))
    (hle : 1 ≤ e₂ p + |a - b| / 3) (he : min a b = e₂ p) :
    Point p i u 1 (inactiveGain p) := by
  have ha' : JExact (A i u 1) a (a - 1) := by
    simpa only [A, zero_add] using hi.loss.mul_loss ha
  exact Good.inactive (ha'.div_loss hb) (by norm_num) hle
    (by rw [ha'.padVal, B, hb.padVal, he]) le_rfl

private theorem packet_near (hi : square.Root i) (hm : 3 ≤ m)
    (hu : JExact (u - 1) (m - 2*e₂ p) (m - 2*e₂ p - 1))
    (hv : JExact (u + 1) (e₂ p) (e₂ p - 1)) :
    Packet p i u 1 m := by
  have h : e₂ p ≤ m - 2*e₂ p := by linarith [es p]
  refine ⟨_, _, _, _, ?_, active true hi hi (by simp [ε]) hm hu, ?_, ?_, avg p hm⟩
  · exact inactive hi hv hu (by rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith)
      (min_eq_left h)
  · refine inactive hi (a := m - 2*e₂ p) (b := e₂ p) ?_ ?_
      (by rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith) (min_eq_right h)
    · rw [show -u+1 = -(u-1) by ring]; exact hu.neg
    · rw [show -u-1 = -(u+1) by ring]; exact hv.neg
  · rw [← neg_mul]
    exact active false hi (by simpa [Root, e] using hi) (by simp [ε]) hm hu

private theorem packet_sq (hi : square.Root i) (hm : 3 ≤ m)
    (hu : JExact (u^2 - 1) (m - e₂ p) (m - e₂ p - 1)) :
    Packet p i u 1 m := by
  have hes := es p
  have h := hu.peel_sq_one (val_two p) (by linarith) (by linarith)
  rw [show m - e₂ p - e₂ p = m - 2*e₂ p by ring] at h
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact packet_near hi hm ha hb
  · refine Packet.of_neg (packet_near hi hm ?_ ?_)
    · rw [show -u-1 = -(u+1) by ring]; exact ha.neg
    · rw [show -u+1 = -(u-1) by ring]; exact hb.neg

theorem packet_marked (hi : square.Root i) (hm : 3 ≤ m)
    (h : JExact (u^4 - v^4) m (m - 1)) (hv : JExact (v^4) 0 (0 - 1)) :
    Packet p i u v m := by
  apply Packet.scale _ (by simpa using hv.val.of_pow (by decide))
  have hu := h.div_loss hv
  rw [sub_zero, sub_div, div_self hv.val.ne, ← div_pow,
    show (u/v)^4 = ((u/v)^2)^2 by ring] at hu
  have hes := es p
  rcases hu.peel_sq_one (val_two p) (by linarith) (by linarith) with h₁|h₁
  · exact packet_sq hi hm h₁.1
  · refine Packet.of_rot hi (packet_sq hi hm ?_)
    rw [mul_pow, show i^2 = -1 by simp [Root,e] at hi; linear_combination hi,
      neg_one_mul, show -(u/v)^2 - 1 = -((u/v)^2+1) by ring]
    exact h₁.1.neg

/-! ## The unmarked shell -/

private theorem unit_factors {a b : PadicAlgCl p.val}
    (h : VExact p.val (a*b) 0) (ha : VBound p.val a 0) (hb : VBound p.val b 0) :
    VExact p.val a 0 ∧ VExact p.val b 0 := by
  simp [VExact, VBound] at *
  exact ⟨ha.antisymm (h ▸ mul_le_of_le_one_right (norm_nonneg _) hb),
    hb.antisymm (h ▸ mul_le_of_le_one_left (norm_nonneg _) ha)⟩

private theorem unmarked (hi : square.Root i)
    (h : VExact p.val (u^4 - v^4) 0)
    (hu : JBound u 0 (-2*e₂ p))
    (hv : JBound v 0 (-2*e₂ p)) :
    Point p i u v (-fee p) := by
  have hes := es p
  rw [show u^4 - v^4 = (u+v)*(u-v)*(u^2+v^2) by ring] at h
  have hplus := (hu.add hv).val
  have hminus := (hu.sub hv).val
  have hprod := (unit_factors h (by simpa only [add_zero] using hplus.mul hminus)
    (by simpa only [mul_zero] using (hu.val.pow 2).add (hv.val.pow 2))).1
  obtain ⟨ha, hb⟩ := unit_factors hprod hplus hminus
  have hj : JExact ((u+v)/(u-v)) 0 (0 - e₂ p) := by
    have hx := hv.div ((hu.sub hv).exact hb)
    simp only [neg_zero, mul_zero, sub_zero, zero_add, min_self] at hx
    have htwo : JBound (2 : PadicAlgCl p.val) (e₂ p) 0 :=
      (show JBound (2 : PadicAlgCl p.val) 0 0 by simpa using JBound.natCast (p:=p.val) 2).tighten
        (val_two p).bound
    have hh := JExact.one.bound.add_min (htwo.mul hx)
    rw [show 1 + 2 * (v/(u-v)) = (u+v)/(u-v) by field_simp [hb.ne]; ring] at hh
    exact (hh.exact (by simpa using ha.div hb : VExact p.val _ 0)).mono
      (le_min (by linarith) (le_min (by linarith) (by linarith)))
  have hi' : JExact i 0 (0 - e₂ p) := by
    simpa only [zero_sub, vd_square] using hi.jet
  rw [Point, A, B, show -fee p = -fee p + 2/3*0 by ring]
  refine Good.inactive (r:=0) (D:=e₂ p) ?_ hes.1 (by simp) ?_ hes.1
  · rw [mul_div_assoc]
    simpa only [add_zero] using hi'.mul_loss hj
  · rw [(hi.padicUnit.mul ha).padVal, hb.padVal, add_zero, min_self]

theorem packet_unmarked (hi : square.Root i)
    (h : VExact p.val (u^4 - v^4) 0)
    (hu : JBound u 0 (-2*e₂ p))
    (hv : JBound v 0 (-2*e₂ p)) :
    Packet p i u v 0 := by
  have hiu : JBound (i*u) 0 (-2*e₂ p) :=
    (hi.jet.bound.mul hu).mono (by simp)
      (le_min (by linarith) (by rw [vd_square]; linarith [es p]))
  have h' : VExact p.val ((i*u)^4 - v^4) 0 := by
    have eq : (i*u)^4 = u^4 := rot_pow i u hi 1
    rwa [eq]
  have even : Even (4:ℕ) := ⟨2,rfl⟩
  exact ⟨_, _, _, _, unmarked hi h hu hv, unmarked hi h' hiu hv,
    unmarked hi (by rwa [even.neg_pow]) hu.neg hv,
    unmarked hi (by rwa [even.neg_pow]) hiu.neg hv, by linarith⟩

end OAI.NumberTheory.Beal.Cyclic.DegreeTwelve
