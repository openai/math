module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Sea.Local

/-!
# Local obstructions for the Sea triples
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Sea

local notation "v" => padicValRat

variable (p : ℕ) [Fact p.Prime]

lemma support_lemma {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (par : Even (v p a + v p b + v p c)) (nb : b-a ≠ 0) (nc : c-a ≠ 0)
    (ab : v p (b-a) = 0) (ac : v p (c-a) = 0) :
    Even (v p a) := by
  by_cases za : v p a = 0
  · simp [za]
  have aux (x : ℚ) (hx : x ≠ 0) (nx : x-a ≠ 0) (ax : v p (x-a) = 0) :
      v p x = min (v p a) 0 := by
    have h := padicValRat.add_eq_min (p := p) (by rwa [add_sub_cancel]) ha nx (by rwa [ax])
    rwa [ax, add_sub_cancel] at h
  rw [aux _ hb nb ab, aux _ hc nc ac, add_assoc, Int.even_add] at par
  exact par.mpr ⟨_,rfl⟩

def dye (μ : Bool) {K : Type*} [Field K] : K := if μ then 5 else 1
lemma dye_ne (μ : Bool) {K : Type*} [Field K] [CharZero K] : (dye μ : K) ≠ 0 := by
  cases μ <;> simp [dye]

variable (μ : Bool)

lemma dye_pos : 0 < (dye μ : ℚ) := by cases μ <;> norm_num [dye]

lemma v_dye : v p (dye μ) = if μ ∧ p=5 then 1 else 0 := by
  cases μ
  · simp [dye]
  · simpa [dye] using v_prime p 5

lemma val16 : v p (16 * dye μ) =
    4*(if p = 2 then 1 else 0) + (if μ ∧ p=5 then 1 else 0) := by
  rw [padicValRat.mul (by norm_num) (dye_ne μ), v_dye,
    show (16:ℚ) = (↑(2:ℕ):ℚ)^4 by norm_num,
    padicValRat.pow, v_prime]
  rfl

lemma val25 : v p (25 * dye μ) =
    2*(if p = 5 then 1 else 0) + (if μ ∧ p=5 then 1 else 0) := by
  rw [padicValRat.mul (by norm_num) (dye_ne μ), v_dye,
    show (25:ℚ) = (↑(5:ℕ):ℚ)^2 by norm_num,
    padicValRat.pow, v_prime]
  rfl

lemma val9 : v p (9 * dye μ) =
    2*(if p = 3 then 1 else 0) + (if μ ∧ p=5 then 1 else 0) := by
  rw [padicValRat.mul (by norm_num) (dye_ne μ), v_dye,
    show (9:ℚ) = (↑(3:ℕ):ℚ)^2 by norm_num,
    padicValRat.pow, v_prime]
  rfl

lemma sq16 : IsSquare (16:ℚ) := ⟨4, by norm_num⟩
lemma sq25 : IsSquare (25:ℚ) := ⟨5, by norm_num⟩

def focus (a b : ℚ) := if μ then b else a

structure Triple (a b c : ℚ) : Prop where
  pa : 0 < a
  pb : 0 < b
  pc : 0 < c
  ab : b-a = 16 * dye μ
  ac : c-a = 25 * dye μ
  sq : IsSquare (a*b*c)
  norm : Even (v 5 (focus μ a b))

namespace Triple

variable {μ} {a b c : ℚ}
variable (t : Triple μ a b c)
include t

lemma bc : c-b = 9 * dye μ := by
  linarith [t.ab,t.ac]
lemma AB : b-a ≠ 0 := by linarith [t.ab,dye_pos μ]
lemma AC : c-a ≠ 0 := by linarith [t.ac,dye_pos μ]
lemma BC : c-b ≠ 0 := by linarith [t.bc,dye_pos μ]

lemma par : Even (v p a + v p b + v p c) := by
  have h := even_v p t.sq
  rwa [padicValRat.mul (mul_ne_zero t.pa.ne' t.pb.ne') t.pc.ne',
    padicValRat.mul t.pa.ne' t.pb.ne'] at h

lemma sa (n : p ≠ 2) (e : p ≠ 5) : Even (v p a) := by
  apply support_lemma p t.pa.ne' t.pb.ne' t.pc.ne' (t.par p) t.AB t.AC
  · simp [t.ab,val16,n,e]
  · simp [t.ac,val25,e]

lemma sb (n : p ≠ 2) (m : p ≠ 3) : Even (v p b) := by
  by_cases z : μ ∧ p=5
  · obtain ⟨rfl, rfl⟩ := z
    exact t.norm
  apply support_lemma p t.pb.ne' t.pa.ne' t.pc.ne'
    (by rw [add_comm (v p b)]; exact t.par p) (by rw [← neg_sub, neg_ne_zero]; exact t.AB) t.BC
  · rw [v_swap,t.ab,val16,_root_.ite_eq_right n,_root_.ite_eq_right z]; rfl
  · rw [t.bc,val9,_root_.ite_eq_right m,_root_.ite_eq_right z]; rfl

lemma sc (m : p ≠ 3) (e : p ≠ 5) : Even (v p c) := by
  apply support_lemma p t.pc.ne' t.pa.ne' t.pb.ne'
  · rw [add_assoc, add_comm]; exact t.par p
  · rw [← neg_sub, neg_ne_zero]; exact t.AC
  · rw [← neg_sub, neg_ne_zero]; exact t.BC
  · rw [v_swap,t.ac,val25]; simp [e]
  · rw [v_swap,t.bc,val9]; simp [e,m]

lemma ηc : η 2 2 c := by
  apply η.two_close t.pa.ne' t.pb.ne' t.pc.ne' t.sq t.AC (by decide)
  · rw [t.ac,t.ab,val25,val16]
    cases μ <;> decide
  · rw [t.ac]
    refine η.mul (.of_square sq25) ?_
    cases μ
    · apply η.of_square; simp [dye]
    · exact η₂_good

lemma ηb : η 5 1 b := by
  apply η.two_close t.pa.ne' t.pc.ne' t.pb.ne'
    (by rw [mul_right_comm]; exact t.sq) t.AB (by decide)
  · rw [t.ab,t.ac,val16,val25]
    cases μ <;> decide
  · rw [t.ab]
    refine η.mul (.of_square sq16) ?_
    cases μ
    · apply η.of_square; simp [dye]
    · exact η_self 5 1

lemma ηa (h : μ) : η 3 1 a := by
  subst μ
  apply η.two_close t.pb.ne' t.pc.ne' t.pa.ne'
    (by rw [mul_comm, ← mul_assoc]; exact t.sq)
    (by rw [← neg_sub,neg_ne_zero]; exact t.AB) (by decide)
  · rw [v_swap,t.ab,t.bc,val16,val9]; decide
  · rw [← neg_sub,t.ab, ← mul_neg]
    exact η.mul (.of_square sq16) η₃_good

lemma sc' (e : p ≠ 5) : Even (v p c) := by
  by_cases h : p = 3
  · subst p
    exact t.ηc.rule t.pc 3 5 η₂_bad η₂_good (fun q _ => t.sc q)
  exact t.sc p h e

lemma sqb : IsSquare b := by
  apply t.ηb.square t.pb 2 η₅_bad
  intro q hq n
  by_cases e : q = 5
  · subst q
    exact t.sb 5 n (by decide)
  have eq := Int.even_add.mp (t.par q)
  exact (Int.even_add.mp (eq.mpr (t.sc' q e))).mp (t.sa q n e)

lemma sa' (e : p ≠ 5) : Even (v p a) := by
  have eq := Int.even_add.mp (t.par p)
  exact (Int.even_add.mp (eq.mpr (t.sc' p e))).mpr (even_v p t.sqb)

lemma sqa : IsSquare a := by
  cases μ
  · apply square_global t.pa
    intro q hq
    by_cases e : q = 5
    · subst q
      exact t.norm
    exact t.sa' q e
  · exact (t.ηa rfl).square t.pa 5 η₃_bad (fun q _ => t.sa' q)

lemma sqc : IsSquare c := by
  apply square_global t.pc
  intro q hq
  exact (Int.even_add.mp (t.par q)).mp ((even_v q t.sqa).add (even_v q t.sqb))

end Triple

/-- Potential used in 2-adic descent. -/
def potential (k : ℤ) : ℕ :=
  if k < 0 then (2-k).toNat else if k=0 ∨ 4 ≤ k then 1 else 0

def Fan (u w t : ℤ) : Prop :=
  u < w ∧ t = u ∨ w < u ∧ t = w ∨ u = w ∧ u < t

lemma fan_sub {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x-y ≠ 0) :
    Fan (v 2 x) (v 2 y) (v 2 (x-y)) := by
  by_cases eq : v 2 x = v 2 y
  · exact .inr (.inr ⟨eq, eq.symm ▸ v2_tie hy hx h eq⟩)
  rw [sub_eq_add_neg] at *
  rw [padicValRat.add_eq_min h hx (neg_ne_zero.mpr hy) (by rwa [padicValRat.neg]),
    padicValRat.neg]
  unfold Fan
  omega

lemma fan_add {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x+y ≠ 0) :
    Fan (v 2 x) (v 2 y) (v 2 (x+y)) := by
  simpa only [padicValRat.neg, sub_neg_eq_add] using
    fan_sub hx (neg_ne_zero.mpr hy) (by rwa [sub_neg_eq_add])

lemma potential_lt {a b c f k : ℤ} (hb : Fan a 4 b) (hc : Fan a 0 c)
    (hf : Fan (2*a) 4 f) (eq : k = 2*f - (2 + (a+b+c))) :
    potential a < potential k := by
  unfold Fan at *
  have shape : (a < 0 → k < a) ∧ (a=0 ∨ 4 ≤ a → k < 0) ∧ (k ≤ 0 ∨ 4 ≤ k) := by omega
  clear hb hc hf eq
  unfold potential
  split_ifs <;> omega

lemma potential_step {a x : ℚ} (ha : a * (a+16*dye μ) * (a+25*dye μ) ≠ 0) (hx : x ≠ 0)
    (eq : x * (4 * (a * (a+16*dye μ) * (a+25*dye μ))) =
      (a^2 - ((16*dye μ)*(25*dye μ)))^2) :
    potential (v 2 a) < potential (v 2 x) := by
  set u : ℚ := 16*dye μ
  set w : ℚ := 25*dye μ
  have nu : u ≠ 0 := mul_ne_zero (by decide) (dye_ne μ)
  have nw : w ≠ 0 := mul_ne_zero (by decide) (dye_ne μ)
  have den := mul_ne_zero (show (4:ℚ) ≠ 0 from by decide) ha
  have nf : a^2-u*w ≠ 0 := by
    intro h
    apply mul_ne_zero hx den
    rw [eq,h]
    norm_num
  have ⟨ab,c⟩ := mul_ne_zero_iff.mp ha
  have ⟨na,b⟩ := mul_ne_zero_iff.mp ab
  have vu : v 2 u = 4 := (val16 2 μ).trans (by cases μ <;> decide)
  have vw : v 2 w = 0 := (val25 2 μ).trans (by cases μ <;> decide)
  have hb := fan_add na nu b
  have hc := fan_add na nw c
  have hf := fan_sub (pow_ne_zero _ na) (mul_ne_zero nu nw) nf
  rw [vu] at hb
  rw [vw] at hc
  rw [v_sq,padicValRat.mul nu nw,vu,vw,add_zero] at hf
  apply potential_lt hb hc hf
  have v4 : v 2 4 = 2 := by
    have v2 : v 2 2 = 1 := v_self 2
    rw [show (4:ℚ) = 2^2 by norm_num,v_sq,v2,mul_one]
  rw [← v_sq, ← eq, padicValRat.mul hx den, padicValRat.mul (by decide) ha,
    padicValRat.mul ab c, padicValRat.mul na b, v4, add_sub_cancel_right]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Sea
