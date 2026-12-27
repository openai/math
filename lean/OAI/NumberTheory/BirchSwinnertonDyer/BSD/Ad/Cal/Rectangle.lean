module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal.Calibrate

/-!
# The CAT rectangle measurement

Suppose the external-marker coordinate extends along a ray with point `y`
at unit parameter. A point `u` has small squared-distance defects as
in `Hit`, for main point `x`. Then compare its squared distance to a
remote point with another main coordinate `z` and external coordinate
at parameter `n+1`. The estimate centers that measurement at

    (n+1)² A + D,

where A is the squared speed of the external ray and D is the main
squared distance between `x` and `z`. For D of order n and sufficiently
accurate calibration, error is bounded. This gives the required
accuracy on a probe term in D of order √n.

For the upper bound break through (x,y). For the lower bound the
point Q with main x, external parameter 2 plays the key role:
(x,y) must nearly equal mid(u,Q), and CN gives the estimate.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open CAT

namespace Rectangle

variable {X : Type*} [MetricSpace X]

private lemma young_upper (x y z : X) {n : ℝ} (hn : 0 ≤ n) :
    n * dist x z ^ 2 ≤ n*(n+1)*dist x y ^ 2 + (n+1)*dist y z ^ 2 := by
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (dist_triangle x y z) 2)
    hn).trans ?_
  linarith only [sq_nonneg (n*dist x y - dist y z)]

private lemma young_lower (x y z : X) {n r : ℝ} (hn : 1 ≤ n)
    (hr : dist z x ^ 2 ≤ n*r) :
    dist z x ^ 2 ≤ dist z y ^ 2 + n*dist x y ^ 2 + r := by
  have h0 := (one_pos.trans_le hn)
  have h := young_upper x y z (sub_nonneg.mpr hn)
  rw [dist_comm x z, dist_comm y z] at h
  exact le_of_mul_le_mul_left
    (by linarith only [hr,h,mul_nonneg h0.le (sq_nonneg (dist x y))]) h0

variable {O u P Q F Z : X} {n A D R δ : ℝ}

lemma upper
    (hP : dist u P ^ 2 ≤ A + δ)
    (hn : 1 ≤ n)
    (dzp : dist Z P ^ 2 = D + n^2*A)
    (hd : D ≤ n*R) :
    dist u Z ^ 2 ≤ D + (n+1)^2*A + R + (n+1)*δ := by
  have h0 := one_pos.trans_le hn
  have h := young_upper u P Z h0.le
  rw [dist_comm P, dzp] at h
  refine le_of_mul_le_mul_left ?_ h0
  linarith only [hd,h,mul_le_mul_of_nonneg_left hP (show 0 ≤ n*(n+1) by positivity)]

variable [CAT0 X]

lemma span
    (hO : dist u O ^ 2 ≤ A + δ)
    (hE : 2*A ≤ dist u (mid O F) ^ 2 + δ)
    (dof : dist O F ^ 2 = 4*A)
    (doq : dist O Q ^ 2 = dist Q F ^ 2 + 4*A) :
    4*A - 4*δ ≤ dist u Q ^ 2 := by
  have h := quad_strong O u Q F
  rw [dist_comm O u,dist_comm F O] at h
  linarith only [h, sq_nonneg (dist (mid O Q) (mid u F)),
    dist_mid_sq_le u O F, hO,hE,dof,doq]

lemma lower
    (hP : dist u P ^ 2 ≤ A + δ)
    (hl : 4*A - 4*δ ≤ dist u Q ^ 2)
    (dpq : dist P Q ^ 2 = A)
    (hn : 1 ≤ n)
    (dzp : dist Z P ^ 2 = D + n^2*A)
    (dzq : dist Z Q ^ 2 = D + (n-1)^2*A)
    (hd : D ≤ n*R) (hr : 0 ≤ R) :
    D + (n+1)^2*A ≤ dist u Z ^ 2 + 2*(A+R) + (2+3*n^2)*δ := by
  have hp : dist P (mid u Q) ^ 2 ≤ 3/2*δ := by
    rw [dist_comm u P] at hP
    linarith only [dist_mid_sq_le P u Q,hP,hl,dpq]
  have hn' : n ≤ n^2 := by simpa [pow_two] using mul_le_mul_of_nonneg_left hn (zero_le_one.trans hn)
  have hzr : dist Z P ^ 2 ≤ n^2*(A+R) := by
    rw [dzp, mul_add,add_comm]
    exact add_le_add le_rfl (hd.trans (mul_le_mul_of_nonneg_right hn' hr))
  rw [dist_comm u Z]
  linarith only [hl,dzp,dzq,dist_mid_sq_le Z u Q,
    young_lower P (mid u Q) Z (hn.trans hn') hzr,
    mul_le_mul_of_nonneg_left hp (sq_nonneg n)]

lemma measure
    (hO : dist u O ^ 2 ≤ A + δ)
    (hE : 2*A ≤ dist u (mid O F) ^ 2 + δ)
    (hP : dist u P ^ 2 ≤ A + δ)
    (dof : dist O F ^ 2 = 4*A)
    (doq : dist O Q ^ 2 = dist Q F ^ 2 + 4*A)
    (dpq : dist P Q ^ 2 = A)
    (hn : 1 ≤ n)
    (dzp : dist Z P ^ 2 = D + n^2*A)
    (dzq : dist Z Q ^ 2 = D + (n-1)^2*A)
    (hd : D ≤ n*R) (ha : A ≤ R)
    (hδ : 0 ≤ δ) (hm : n^2*δ ≤ R) :
    |dist u Z ^ 2 - (n+1)^2*A - D| ≤ 9*R := by
  have hn' : n ≤ n^2 := by
    simpa [pow_two] using mul_le_mul_of_nonneg_left hn (zero_le_one.trans hn)
  have hr : δ ≤ R :=
    (le_mul_of_one_le_left hδ (hn.trans hn')).trans hm
  rw [abs_le]
  constructor
  · linarith only [hr,hm,ha,lower hP (span hO hE dof doq) dpq hn dzp dzq hd (hδ.trans hr)]
  · linarith only [hr,hδ,hm,mul_le_mul_of_nonneg_right hn' hδ,upper hP hn dzp hd]

end Rectangle

/-! ## Marker rays -/

open World Sample Door Common.TruncPath

variable {L : Latch} {t : Tip L.U} {a : Arc t.base L.one}
  {b : Batch L t a} {T : Tile} {ω : Draw spine}

structure Marker (y : ℝ → Note b T ω) (A : ℝ) : Prop where
  zero : y 0 = 0
  law {s t : ℝ} : 0 ≤ s → 0 ≤ t → dist (y s) (y t)^2 = (s-t)^2*A

variable {y : ℝ → Note b T ω} {A : ℝ}

namespace Marker

lemma size (h : Marker y A) : dist (y 1) 0 ^ 2 = A := by
  simpa [h.zero] using h.law zero_le_one le_rfl

lemma nonneg (h : Marker y A) : 0 ≤ A := h.size ▸ sq_nonneg _

lemma seat0 (h : Marker y A) (j : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    dist (seat j 0 (y s)) 0 ^ 2 = s^2*A := by
  rw [←seat_zero,seat_left,←h.zero, h.law hs le_rfl,sub_zero]

lemma seat_mix (h : Marker y A) (j : ℕ) {s t : ℝ}
    (hs : 0 ≤ s) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    seat j 0 (y (t*s)) = mix t 0 (seat j 0 (y s)) := by
  refine IsMix.eq_mix ⟨?_,?_⟩ ht
  · apply le_of_sq_le_sq _ (mul_nonneg ht.1 dist_nonneg)
    rw [mul_pow,dist_comm,h.seat0 _ (mul_nonneg ht.1 hs),dist_comm,h.seat0 _ hs]
    exact (by ring : _ = _).le
  · apply le_of_sq_le_sq _ (mul_nonneg (sub_nonneg.mpr ht.2) dist_nonneg)
    rw [seat_left, h.law (mul_nonneg ht.1 hs) hs,mul_pow,dist_comm,h.seat0 _ hs]
    exact (by ring : _ = _).le

lemma seat_mid (h : Marker y A) (j : ℕ) :
    seat j 0 (y 1) = mid 0 (seat j 0 (y 2)) := by
  have e := h.seat_mix j (by norm_num : (0:ℝ) ≤ 2) in_half
  rwa [show 1/2 * (2:ℝ) = 1 by norm_num] at e

end Marker

variable {j : ℕ} {x : Note b T ω} {u : Desk b T ω j} {ε n R : ℝ}

/-- Measurement bound in terms of main distance. -/
theorem Hit.measure (hu : Hit ε u x (y 1))
    (h : Marker y A) (hn : 1 ≤ n) (z : Note b T ω)
    (hd : dist z x ^ 2 ≤ n*R) (ha : A ≤ R)
    (hε : 0 ≤ ε) (hm : n^2*(ε*T.r) ≤ R) :
    |dist u (seat j z (y (n+1))) ^ 2 - (n+1)^2*A - dist z x ^ 2| ≤ 9*R := by
  have h₂ : (0:ℝ) ≤ 2 := by norm_num
  have hn' : 0 ≤ n+1 := by linarith
  obtain ⟨o,e,p⟩ := hu
  rw [h.size] at o e p
  rw [h.seat_mid j] at e
  refine Rectangle.measure (Q:=seat j x (y 2)) o e p ?_ ?_ ?_ hn ?_ ?_ hd ha
    (mul_nonneg hε T.r_pos.le) hm
  · rw [dist_comm,h.seat0 _ h₂]; ring
  · rw [seat_right,dist_comm,← seat_zero,seat_dist,←h.zero,h.law h₂ le_rfl]
    ring
  · rw [seat_left,h.law zero_le_one h₂]; ring
  · rw [seat_dist,h.law hn' zero_le_one]; ring
  · rw [seat_dist,h.law hn' h₂]; ring

/-! ## Loop swap criterion

At zero a near-permutation has the same tangent action on a marker
ray with controlled tails (no uniform accuracy needed!). Thus if
all possible loop-shear permutations give orthogonality of the ray
and its image, every loop gives at least that much displacement by
metric convexity.
-/

namespace Marker

lemma act_shrink (h : Marker y A) {F : DeskGate b T ω j} (hf : F.Modest 0)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    dist ((seat j 0 (y s)).act F) (seat j 0 (y s)) ≤
      s * dist ((seat j 0 (y 1)).act F) (seat j 0 (y 1)) := by
  have e := h.seat_mix j zero_le_one hs
  rw [mul_one] at e
  rw [e,(Air.isometry_act F).catMix]
  have g := hf.dist_air
  rw [mul_zero] at g
  rw [dist_eq_zero.mp (le_antisymm g dist_nonneg)]
  exact (dist_mix_mix_le hs ..).trans_eq (by simp)

open _root_.Filter Filter Topology

/-- Transfer an exact lower bound at infinitesimal scale. -/
lemma transfer (h : Marker y A) {F G : DeskGate b T ω j}
    (hf : F.Modest 0) (hg : G.Modest 0)
    {p : ℝ} (hp : p < 0) (hd : (T.world ω).e.Cost (F.mat - G.mat) p)
    {K : ℝ} (ht : ∀ s : ℝ, 0 ≤ s → (seat j 0 (y s)).Controlled 0 (K*s^2))
    (hw : ∀ s : ℝ, 0 ≤ s →
      s^2*(2*A) ≤ dist ((seat j 0 (y s)).act G) (seat j 0 (y s)) ^ 2) :
    2*A ≤ dist ((seat j 0 (y 1)).act F) (seat j 0 (y 1)) ^ 2 := by
  let r := (-p/2)*(T.world ω).μ
  have hr : 0 < r := mul_pos (by linarith) (T.world ω).μ_pos
  have hd' : (T.world ω).e.Cost (F.mat - G.mat)
      (-(2 * (r / (T.world ω).μ)) - 0) := by
    rw [show r / (T.world ω).μ = -p/2 from
      mul_div_cancel_right₀ _ (T.world ω).μ_pos.ne']
    convert hd using 1
    ring
  let E s := seat j 0 (y s)
  let D := dist ((E 1).act F) (E 1)
  suffices Real.sqrt (2*A) ≤ D from (Real.sqrt_le_iff.mp this).2
  have l : Tendsto (fun s : ℝ => r*D + 4*K*s) (𝓝[>] 0) (𝓝 (r*D)) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0))).const_mul (4*K)).const_add (r*D)
  refine le_of_mul_le_mul_left (ge_of_tendsto l ?_) hr
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one)] with s hs hs'
  change 0 < s at hs
  have e := Air.perturb hr hd' hg.back (E s)
  rw [dist_comm] at e
  have u : s * Real.sqrt (2*A) ≤ 4*Air.tail r 0 (E s) + s*D := calc
    _ ≤ dist ((E s).act G) (E s) := by
      apply le_of_sq_le_sq _ dist_nonneg
      rw [mul_pow,Real.sq_sqrt (mul_nonneg (by norm_num) h.nonneg)]
      exact hw s hs.le
    _ ≤ _ := (dist_triangle ..).trans (add_le_add e (h.act_shrink hf ⟨hs.le,hs'⟩))
  have v : r * Air.tail r 0 (E s) ≤ K*s^2 := (ht _ hs.le).symm hr
  exact le_of_mul_le_mul_left (by linarith only [v,mul_le_mul_of_nonneg_left u hr.le]) hs

lemma swap (h : Marker y A)
    {σ C : ℝ} {F : DeskGate b T ω j} (hg : LoopGate b T j σ C F.mat)
    (hf : F.Modest 0)
    {K : ℝ} (ht : ∀ s : ℝ, 0 ≤ s → (seat j 0 (y s)).Controlled 0 (K*s^2))
    (hw : ∀ f : T.mail b.I →+ T.mail b.I,
      (∀ x, (2^(T.l*T.m) : ℕ) • x ∈ f.range) →
      ∀ s : ℝ, 0 ≤ s →
        dist (shear f ◂ₛ ((0 : Note b T ω) ⊗ₛ y s))
          ((0 : Note b T ω) ⊗ₛ y s) ^ 2 = 2 * dist (y s) 0 ^ 2) :
    2 * dist (y 1) 0 ^ 2 ≤ dist ((seat j 0 (y 1)).act F) (seat j 0 (y 1)) ^ 2 := by
  rw [h.size]
  obtain ⟨f,hs,p,hp,hcost⟩ := hg.approx
  refine h.transfer hf (.perm (T.pin j (shear f))) hp hcost ht ?_
  intro s h₀
  change _ ≤ dist (T.pin j (shear f) ◂ₛ seat j 0 (y s)) (seat j 0 (y s)) ^ 2
  rw [seat,pin_mount,dist_mount,hw f hs s h₀,←h.zero,h.law h₀ le_rfl]
  exact (by ring : _ = _).le

end Marker
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal
