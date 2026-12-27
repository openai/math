module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Tuning.Beacon


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip

open P2 P4 Real _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound


namespace Tuning

structure TunePulse (T : Primary) (w C D : ℝ) where
  b : Beacon
  P : Seam
  replica : Replica b.S P 0
  low : P.mu ≤ 1/2
  toll : Backdrop
  toll_nn : 0 ≤ toll.pole
  pays (a : ℝ) : 0 ≤ a → Pays T (a • b.S) true (a • toll.pole)
  back : Rate (rev b.S) B
  arch : Rate b.S Pole.H
  w_pos : 0 < w
  c_nn : 0 ≤ C
  d_nn : 0 ≤ D

lemma hasTunePulse (T : Primary) {w C D : ℝ} (hw : 0 < w) (hc : 0 ≤ C) (hd : 0 ≤ D) :
    Nonempty (TunePulse T w C D) := by
  obtain ⟨b⟩ := beacon
  obtain ⟨P,r,m⟩ := pulseReplica b
  obtain ⟨f,nn,pays⟩ := b.fee T
  exact ⟨b,P,r,m,f,nn,pays,b.rev_cap.rateB,b.cap.rateH,hw,hc,hd⟩

namespace TunePulse

variable {T : Primary} {w C D : ℝ} (k : TunePulse T w C D) (j : Pulse.Job)

def n := k.back.c * (1 + k.P.nu)

-- Rate sufficient for funding F, forward transport, prefix cost
def r := max 1 (max (1+k.toll.mass+k.n) (max k.b.S.nu (1+3*k.b.S.mu)))

def κ := k.r⁻¹
def t := k.κ * j.a
def h := k.t j * k.b.S.nu
def bg := bPin 0 (k.h j)
def tollHere := scale k.toll (k.t j)
def available := j.b.mass - j.p - k.t j * (1 + k.toll.mass)
def F := bPin (k.tollHere j) (k.available j)

def excessFactor := 1+2*k.b.S.mu

def errorRate := (w+k.t j) * (k.t j / w + 1) * C * (k.t j * k.excessFactor) / w^2
def bill := max 4 (max (escrow D j.v) (k.errorRate j * j.ε⁻¹))
def δ := (k.bill j)⁻¹
def d := k.t j * k.δ j ^ 2

def excess := k.t j * k.δ j * k.excessFactor
def L := k.t j * k.b.S.mu + k.excess j

def u := max (k.t j) (k.arch.c * (k.t j + (j.z-j.p+2*k.t j)))
def i₂ := max (k.back.c * k.u j) (j.z-j.p)

lemma bounds :
    1 ≤ k.r ∧ 1+k.toll.mass+k.n ≤ k.r ∧ k.b.S.nu ≤ k.r ∧ 1+3*k.b.S.mu ≤ k.r := by
  simpa using (show max 1 (max (1+k.toll.mass+k.n) (max k.b.S.nu (1+3*k.b.S.mu))) ≤ k.r from le_rfl)

lemma r_pos : 0 < k.r := zero_lt_one.trans_le k.bounds.1
lemma κ_pos : 0 < k.κ := inv_pos.mpr k.r_pos
lemma κ_small : k.κ ≤ 1 := inv_le_one_of_one_le₀ k.bounds.1
lemma t_pos : 0 < k.t j := mul_pos k.κ_pos j.pos

lemma fits {x} (hx : x ≤ k.r) : k.t j * x ≤ j.a :=
  (mul_le_mul_of_nonneg_left hx (k.t_pos j).le).trans (by
    unfold t κ
    have := k.r_pos
    field_simp
    exact le_rfl)

lemma funded : k.t j * k.n ≤ k.available j := by
  unfold available
  linarith only [k.fits j k.bounds.2.1, j.width]

lemma h_hi : k.h j ≤ j.a := k.fits j k.bounds.2.2.1
lemma h_lo : k.t j ≤ k.h j := by
  apply le_mul_of_one_le_right (k.t_pos j).le
  linarith [k.b.mu_le, k.b.mu_large]
lemma h_pos : 0 < k.h j := (k.t_pos j).trans_le (k.h_lo j)
lemma bg_mass : (k.bg j).mass = k.h j := by rw [bg, b_mass, zero_mass, zero_add]
lemma t_hi : k.t j ≤ j.a := (k.h_lo j).trans (k.h_hi j)

lemma n_nn : 0 ≤ k.n :=
  mul_nonneg k.back.nn (add_nonneg zero_le_one (nu_nn k.replica.nn))

lemma u_large : k.t j ≤ k.u j := le_max_left ..
lemma u_pos : 0 < k.u j := (k.t_pos j).trans_le (k.u_large j)
lemma reach : 0 ≤ j.z-j.p := by linarith [j.long, j.pos]

lemma bill_lo : 4 ≤ k.bill j := le_max_left ..
lemma bill_pos : 0 < k.bill j := (by norm_num : (0:ℝ) < 4).trans_le (k.bill_lo j)

lemma δ_pos : 0 < k.δ j := inv_pos.mpr (k.bill_pos j)

lemma paid {x} (hx : x ≤ k.bill j) : x * k.δ j ≤ 1 := by
  rw [δ, ← div_eq_mul_inv]
  exact (div_le_one (k.bill_pos j)).mpr hx

lemma δ_small : k.δ j ≤ 1/4 := by linarith [k.paid j (k.bill_lo j)]
lemma δ_half : k.δ j ≤ 1/2 := by linarith [k.δ_small j]
lemma δ_one : k.δ j ≤ 1 := by linarith [k.δ_small j]

lemma d_pos : 0 < k.d j := mul_pos (k.t_pos j) (pow_pos (k.δ_pos j) _)

lemma d_thin : k.d j ≤ k.t j * k.δ j :=
  mul_le_mul_of_nonneg_left (pow_le_of_le_one (k.δ_pos j).le (k.δ_one j) (by norm_num))
    (k.t_pos j).le

lemma d_small : k.d j ≤ k.t j :=
  (k.d_thin j).trans (mul_le_of_le_one_right (k.t_pos j).le (k.δ_one j))

lemma deposit : k.d j * escrow D j.v ≤ (k.bg j).mass := by
  rw [k.bg_mass]
  calc
    _ ≤ k.t j * k.δ j * escrow D j.v :=
      mul_le_mul_of_nonneg_right (k.d_thin j) (escrow_nonneg k.d_nn _)
    _ ≤ k.t j := by
      rw [mul_assoc, mul_comm (k.δ j)]
      exact mul_le_of_le_one_right (k.t_pos j).le
        (k.paid j (le_max_of_le_right (le_max_left ..)))
    _ ≤ _ := k.h_lo j

lemma excess_nn : 0 ≤ k.excess j := mul_nonneg (mul_pos (k.t_pos j) (k.δ_pos j)).le
  (by unfold excessFactor; linarith [k.b.mu_large])

lemma length_lo : 3*k.t j ≤ k.L j := by
  have big : 3 ≤ k.b.S.mu := by linarith [k.b.mu_large]
  unfold L
  linarith only [mul_le_mul_of_nonneg_left big (k.t_pos j).le, k.excess_nn j]

lemma length_hi : k.L j ≤ j.a := by
  unfold L excess
  have he : 0 ≤ k.excessFactor := by unfold excessFactor; linarith [k.b.mu_large]
  have h := mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (k.t_pos j).le (k.δ_one j)) he
  unfold excessFactor at *
  linarith only [h, k.fits j k.bounds.2.2.2]

lemma close_fee :
    k.t j * k.P.mu + k.t j * k.δ j * (1 + 2*k.P.mu) ≤ k.t j := by
  have h := mul_le_mul_of_nonneg_left k.low (k.t_pos j).le
  have h' : k.t j * k.δ j * (1 + 2*k.P.mu) ≤ k.t j * (1/4) * 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left (k.δ_small j) (k.t_pos j).le)
      (by linarith [k.low]) (by linarith [mu_nn k.replica.nn])
      (mul_nonneg (k.t_pos j).le (by norm_num))
  linarith

lemma error :
    (⌈w / k.d j⌉₊ : ℝ) * ⌈k.t j / w⌉₊ * C * (k.excess j * k.d j / w^2) ≤ j.ε := by
  have hw := k.w_pos
  have hc := k.c_nn
  have hd := k.d_pos j
  have he := k.excess_nn j
  have ht := k.t_pos j
  have count : (⌈w / k.d j⌉₊ : ℝ) * k.d j ≤ w + k.t j :=
    (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le hd.le).trans (by
      rw [add_mul, div_mul_cancel₀ _ hd.ne', one_mul]
      gcongr
      exact k.d_small j)
  calc
    _ = ((⌈w / k.d j⌉₊ : ℝ) * k.d j) * ⌈k.t j / w⌉₊ * C * (k.excess j / w^2) := by ring
    _ ≤ (w + k.t j) * (k.t j / w + 1) * C * (k.excess j / w^2) := by
      gcongr
      exact (Nat.ceil_lt_add_one (by positivity)).le
    _ = k.errorRate j * k.δ j := by unfold excess errorRate; ring
    _ ≤ _ := by
      rw [← div_le_one j.ε_pos, div_eq_mul_inv, mul_right_comm]
      exact k.paid j (le_max_of_le_right (le_max_right ..))

def extra (Z : Pole) (N : ℕ) : Pulse.Extra where
  bg := k.bg j
  F := k.F j
  V := k.tollHere j
  u := k.u j
  h := k.h j
  n := k.t j * k.n
  d := k.d j
  L := k.L j
  i₁ := k.u j
  i₂ := k.i₂ j
  S := k.t j • k.b.S
  P := k.t j • k.P
  Z := Z
  N := N

lemma width : j.b.mass - j.p - (k.F j).mass = k.t j := by
  rw [F, b_mass, available, tollHere, scale_mass]
  ring

lemma back_fee :
    k.back.c * (k.t j + k.t j * k.P.nu) ≤ k.t j * k.n :=
  le_of_eq (by rw [n]; ring)

lemma back_fee' :
    k.back.c * (k.t j + (k.t j * k.P.nu + k.u j)) ≤ k.t j * k.n + k.i₂ j := by
  rw [← add_assoc, mul_add]
  exact add_le_add (k.back_fee j) (le_max_left ..)

lemma proper (Z : Pole) (N : ℕ) : Pulse.Proper T (Pulse.pack k.κ j (k.extra j Z N)) := by
  have ht := (k.t_pos j).le
  have hm := mul_nonneg ht (nu_nn k.replica.nn)
  constructor <;> dsimp only [Pulse.pack, extra]
  · exact more_lit k.b.lit ht
  · exact k.b.forward (k.t_pos j) (k.t_hi j) (k.h_pos j) (k.h_hi j)
  · rw [tollHere, scale_pole]
    exact k.pays _ ht
  · exact k.replica.scale _
  · exact (nu_scale _ _).symm
  · exact k.width j
  · rw [F, b_pin]
    exact add_le_add le_rfl (smul_le_smul_of_nonneg_right (k.funded j) B_nonneg)
  · rw [bg, b_pin, zero_pole, zero_add]
  · exact j.pos
  · exact k.d_pos j
  · exact smul_nonneg ht k.b.cap.nn
  · exact smul_nonneg ht k.replica.nn
  · exact ht
  · exact mul_nonneg ht k.n_nn
  · exact (k.u_pos j).le
  · exact (reach j).trans (le_max_right ..)
  · exact (k.d_small j).trans (k.h_lo j)
  · exact (k.d_small j).trans (k.u_large j)
  · exact k.length_lo j
  · exact (k.length_hi j).trans (by rw [← t]; linarith only [ht, j.long])
  · rw [mu_scale]
    exact le_add_of_nonneg_right (k.excess_nn j)
  · rw [reverse_scale, nu_scale]
    exact k.back.use ht hm (k.back_fee j)
  · rw [reverse_scale, nu_scale]
    exact k.back.use ht (add_nonneg hm (k.u_pos j).le) (k.back_fee' j)
  · exact k.replica.cap.sharp ht (k.δ_pos j) (k.δ_half j) (k.d_pos j).le le_rfl (k.close_fee j)
  · exact k.b.rev_cap.sharp ht (k.δ_pos j) (k.δ_half j) (k.d_pos j).le le_rfl le_rfl
  · rw [← t]
    exact k.arch.use ht (add_nonneg (reach j) (mul_nonneg (by norm_num) ht)) (le_max_right ..)
  · exact le_add_of_nonneg_left (k.h_pos j).le
  · have : _ ≤ k.i₂ j := le_max_right ..
    linarith only [this, j.width, j.pos]

lemma valid : ∃ Z N, Pulse.Extra.Valid T w C D k.κ j (k.extra j Z N) := by
  obtain ⟨Z,N,h,h'⟩ := finance (realAxis j.y) j.v (k.bg j) k.d_nn (k.d_pos j) (k.deposit j)
  refine ⟨Z,N,k.proper j Z N,h,h', ?_⟩
  dsimp only [extra]
  rw [mu_scale, L, add_sub_cancel_left]
  exact k.error j

lemma moves {I : Type} {v : I → ℝ} {s : I → Pulse.Job} (hs : Pulse.Job.Speed v s)
    (Z : I → Pole) (N : I → ℕ) :
    Pulse.Moves v (fun i => Pulse.pack k.κ (s i) (k.extra (s i) (Z i) (N i))) ∧
    ExpLin v (fun i => (k.d (s i))⁻¹) := by
  have con := ExpLin.const v
  have ht : ExpLin v (fun i => k.t (s i)) := (con _).mul hs.a
  have hh : ExpLin v (fun i => k.h (s i)) := ht.mul (con _)
  have hδ : ExpLin v (fun i => k.δ (s i)) :=
    (con 1).of_le' fun i =>
      ((abs_of_pos (k.δ_pos _)).le.trans (k.δ_one (s i)))
  have hu : ExpLin v (fun i => k.u (s i)) :=
    ht.max ((con _).mul (ht.add ((hs.z.sub hs.p).add ((con _).mul ht))))
  have hb := (Backdrop.controlled_iff _ _).mpr hs.b
  have hav : ExpLin v (fun i => k.available (s i)) :=
    (hb.pole_mass.sub hs.p).sub (ht.mul (con _))
  have hv := scale_control k.toll ht
  constructor
  · constructor <;> dsimp only [Pulse.pack, extra]
    · exact hb
    · exact b_control (b := fun _ => 0) (.const ..) hh
    · exact b_control hv hav
    · exact hv
    · exact hs.p
    · exact ht
    · exact hs.z
    · exact hs.a
    · exact hu
    · exact hh
    · exact ht.mul (con _)
    · exact ht.mul (hδ.pow _)
    · exact (ht.mul (con _)).add ((ht.mul hδ).mul (con _))
    · exact hu
    · exact ((con _).mul hu).max (hs.z.sub hs.p)
    · exact (Controlled.const _ _).seam_smul ht
    · exact (Controlled.const _ _).seam_smul ht
  have er : ExpLin v (fun i => k.errorRate (s i)) :=
    ((((con _ |>.add ht).mul ((ht.div_const _).add (con _))).mul (con _)).mul
      (ht.mul (con _))).div_const _
  have hbill : ExpLin v (fun i => k.bill (s i)) :=
    (con _).max ((escrow_speed D hs.v).max (er.mul hs.ε))
  refine (((con k.κ⁻¹).mul hs.inv).mul (hbill.pow 2)).congr (fun i => ?_)
  rw [d, t, δ, mul_inv, mul_inv, ← inv_pow, inv_inv]

end TunePulse
end Tuning

theorem Pulse.tuned (T : Primary) {w C D : ℝ} (hw : 0 < w) (hc : 0 ≤ C) (hd : 1 ≤ D) :
    Pulse.Tuned T w C D := by
  obtain ⟨k⟩ := Tuning.hasTunePulse T hw hc (zero_le_one.trans hd)
  refine ⟨k.κ, k.κ_pos, k.κ_small, ?_⟩
  intro I u j h
  choose Z N e using fun i => k.valid (j i)
  exact ⟨_, e, k.moves h Z N⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip
