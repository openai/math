module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Spring
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Chord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsCove
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Frame

/-!
# Pitch measurement attached to a short chord and extra clock
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Read

set_option autoImplicit false

@[expose] public section
noncomputable section

open Geo Geo.Meridian E.Place ZoomCalc
open scoped Matrix

variable [Zoom]

variable {g : Geo.Mat K}

/-- Triangular meridian frame. -/
theorem triad (b : IsOrtho g) : Lamp.Triad g (ortho g) where
  gram := b.basis.trans Cove.mink_eq
  axial := b.ez _ (by decide)
  fiber₀ := ⟨b.et_x, b.et_y⟩
  fiber₁ := ⟨b.ez _ (by decide), b.ez _ (by decide)⟩
  tangent := b.ey
  positive i := by
    have a := (abs_le.mp (b.bound i i)).1
    rw [Matrix.one_apply_eq] at a
    linarith only [a]

theorem forward_eq (b : IsOrtho g) :
    forward g false 0 = ortho g 0 0 • ((ortho g).col 0 + (ortho g).col 3) := by
  have e : time g 0 = ortho g 0 0 := by
    change _ = et g 0
    simp [time, et, stripZ, ez]
  rw [forward, yaw, e]
  change _ - _ + (1 * K.sqrt _) • _ = _ • (et g + ey g)
  rw [zero_smul, sub_zero, one_mul, zero_pow (by decide), sub_zero,
    K.sqrt_sq ((triad b).positive _).le, smul_add]

theorem price_ortho (b : IsOrtho g) : Price 0 (ortho g) := by
  have t : Price 0 (ortho g - 1) := price_matrix_iff.mpr fun i j =>
    Price.one.of_abs_le ((b.bound i j).trans (by norm_num))
  simpa only [sub_add_cancel] using t.add Price.one

private theorem dual (b : IsOrtho g) :
    g * ortho g * keta 4 * (ortho g)ᵀ = 1 := by
  rw [mul_eq_one_comm, ← mul_assoc, ← mul_assoc, (triad b).gram]
  rw [keta, Matrix.diagonal_mul_diagonal]
  apply Eq.trans _ Matrix.diagonal_one
  congr 1
  funext i
  split <;> simp

/-- Forward meridian pitch reading in terms of ray velocity
in the triangular frame. -/
theorem read_velocity (b : IsOrtho g) {J R : Geo.Mat K} (h : R * J = 1)
    (ros : ∀ i, (Jᵀ * g * J) 3 i = if i = 0 then -1 else 0)
    (p : Price 0 R) :
    ∃ v : Fin 4 → K, Price 0 v ∧ ortho g *ᵥ v = J.col 3 ∧
      ortho g 0 0 * (v 0 - v 3) = (R * frame g false) 0 0 := by
  let A := Jᵀ * g * ortho g
  let v := (A * keta 4) 3
  have row i : A 3 i = -(R * ortho g) 0 i := by
    have : A = (Jᵀ * g * J) * (R * ortho g) := by
      rw [← mul_assoc, mul_assoc _ J, mul_eq_one_comm.mp h, mul_one]
    rw [this, Matrix.mul_apply]
    simp [ros]
  have vi i : v i = -(R * ortho g) 0 i * (if i = 0 then -1 else 1) := by
    simp [v, keta, row]
  refine ⟨v, price_pi_iff.mpr ?_, ?_, ?_⟩
  · intro i
    have u : Price 0 ((R * ortho g) 0 i) :=
      by simpa using (p.matMul (price_ortho b)).entry 0 i
    rw [vi]
    split
    · simpa using u
    · simpa using u.neg
  · have m : A * keta 4 * (ortho g)ᵀ = Jᵀ := by
      simpa only [A, mul_assoc] using congrArg (Jᵀ * ·) (dual b) |>.trans (mul_one _)
    funext i
    change ortho g i ⬝ᵥ v = _
    rw [dotProduct_comm]
    exact congrArg (fun a => a 3 i) m
  · change _ = R 0 ⬝ᵥ (frame g false).col 0
    rw [frame_plus, forward_eq b, dotProduct_smul, dotProduct_add, vi, vi]
    change _ = _ * ((R * ortho g) 0 0 + (R * ortho g) 0 3)
    simp

variable {q : Chord K} {p : Geo.Pattern} {y k : K} {l : Lamp} {w d : ℝ}

/-- Extra - clock derivative matches the hue pitch to relative price
half the meridian pitch fee, detecting the angle by duality. -/
theorem clock_yaw [OrthoTheory] (b : p.Valid)
    (s : q.Safe p y k) (c : l.Clear p.b w d) (small : 100 * w ≤ p.pitch)
    (gap : 10 * p.pitch ≤ d) (hl : Price (0.8 * d) (l.k⁻¹ - 1))
    {a} (ha : p.wavy y a) :
    Price (2.5 * p.pitch) (difZ l.C (q.pos a) (difZ q.pos a (Wing.unit 3)) -
      (k * p.d.pi) ^ 2 / 2) := by
  let u := q.pos a
  let g := p.b.gPocket u
  let R := q.readJac u
  have hw := b.window ha
  have hs := s.short ha
  have hr := s.region hw
  have h : IsOrtho g :=
    OrthoTheory.isOrtho (Cove.close b.regular (b.band_region hr))
  obtain ⟨v, vp, fv, ang⟩ := read_velocity h (s.inverse hw) (s.rosen hw) (s.readJac hr)
  have slope₀ := c.slope (hs.1.high (by linarith only [small, b.fee_ge, b.pitch_pos]))
    hs.1 (triad h) vp
  rw [fv] at slope₀
  have slope : Price (2.5 * p.pitch)
      (difZ l.C u ((q.jac a).col 3) - (R * frame g false) 0 0) := by
    have err := ((price_ortho h).entry 0 0).mul ((vp.apply 3).mul hl)
    rw [show (R * frame g false) 0 0 = _ from ang.symm]
    rw [show ∀ x a b c : K, x - a * (b - c) =
        x - a * (b - c / l.k) - a * (c * (l.k⁻¹ - 1)) by intros; ring]
    exact (slope₀.mono (le_min (by linarith only [small, b.fee_ge, b.pitch_pos])
      (by linarith only [gap, b.pitch_pos]))).sub (err.mono (by linarith only [gap, b.pitch_pos]))
  have ang₀ : Price (0.5 * p.pitch)
      ((p.d.pi ^2)⁻¹ * (R * frame g false) 0 0 - k ^ 2 / 2) := by
    have e := (s.yaw hs).entry 0 0
    rw [Matrix.sub_apply, Chord.yaw, Matrix.mul_diagonal, Matrix.diagonal_mul,
      show ![1, p.d.pi ^ 2, p.d.pi, p.d.pi] 0 = 1 from rfl, mul_one] at e
    exact e
  have e := (b.pi.price.pow 2).mul ang₀
  rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ b.pi_pos.ne'), one_mul,
      show p.d.pi ^2 * (k ^ 2 / 2) = (k * p.d.pi) ^ 2 / 2 by ring] at e
  have t := slope.add (e.mono (by norm_num; linarith only))
  rw [sub_add_sub_cancel] at t
  exact t

section
variable {b : T.Glide.Ann K}
variable (c : l.Clear b w d)
include c

theorem d_pos : 0 < d := by linarith only [c.small, c.nonneg]

theorem freq : Price (-2.41 * d) l.M := by
  have h := c.high.div (c.price.pow 12).low
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ c.pos.ne')] at h
  exact h.mono (by norm_num; exact le_of_eq (by ring))

theorem freq_low : Low (-2.4 * d) l.M := by
  have h := c.low.div (c.price.pow 12).price (pow_ne_zero _ c.pos.ne')
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ c.pos.ne')] at h
  exact h.mono (by norm_num; exact le_of_eq (by ring))

theorem k_price : Price (0.8 * d) (l.k - 1) := by
  have h : Price (0.8 * d) (l.h ^ 2) :=
    ((c.price.pow 2).pow 2).price.mono (by norm_num; exact le_of_eq (by ring))
  have j := (h.high (by linarith only [d_pos c])).abs_lt ExactPrice.one.low
  rw [abs_one, abs_lt] at j
  have nn : 0 ≤ l.k := K.sqrt_nonneg (1 - l.h ^ 2)
  apply h.of_abs_le
  rw [abs_of_nonneg (sq_nonneg l.h)]
  calc
    _ ≤ |l.k - 1| * (l.k + 1) := le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_left nn)
    _ = l.h ^ 2 := by
      rw [← abs_of_nonneg (add_nonneg nn zero_le_one), ← abs_mul,
        show (l.k - 1) * (l.k + 1) = l.k ^ 2 - 1 ^ 2 by ring, Lamp.k,
        K.sq_sqrt (sub_nonneg.mpr j.2.le), one_pow, sub_right_comm, sub_self, zero_sub, abs_neg,
        abs_of_nonneg (sq_nonneg _)]

theorem inv_k_price : Price (0.8 * d) (l.k⁻¹ - 1) := by
  have h : ExactPrice 0 l.k := by
    simpa using ExactPrice.one.add ((k_price c).high (by linarith only [d_pos c]))
  convert (k_price c).neg.div h.low using 1
  · simp
  · field_simp [h.low.ne_zero]; ring

variable [ArcTheory]

theorem high_C {p : ℝ} {u v : KV 4} (hu : High (100 * w) (u 2)) (hp : 100 * w ≤ p)
    (hv : v ∈ disc p u) : High (p - 100 * w) (l.C v - l.C u) := by
  simpa only [zero_add, sub_self, sub_zero] using
    ((c.hol u).sub (.const (l.C u))).high_sub_disc (fun _ h => (c.shift hu _ h).price)
      (High.mono hv hp) (mem_disc_self ..) hv

theorem hol_wave [ElemTheory] {η : K} (h : Price (-d / 10) η)
    {u : KV 4} (hu : High (100 * w) (u 2)) :
    Hol (fun p => KC.wave (η * l.χ p)) (disc (3 * d) u) := by
  have e : 100 * w ≤ 3 * d := by linarith only [c.small, c.nonneg]
  apply (ZoomCalc.hol_wave (η * l.χ u)).comp ((Hol.const η).mul
    ((Hol.const _).mul ((c.hol _).mono (fun _ h => High.mono h e))))
  intro v hv
  rw [mem_disc, Lamp.χ, ← mul_sub, ← mul_sub]
  exact (h.mul_high ((freq c).mul_high (high_C c hu e hv))).mono
    (by linarith only [c.small, c.nonneg])

theorem hol_cart_wave [ElemTheory] {η : K} (h : Price (-d / 10) η)
    {n} (r : b.Regular n) (tiny : 100 * n ≤ d)
    {u : KV 4} (hu : High (100 * w) (u 2)) (un : High n (u 2))
    {f : KV 4 → KC} (agrees : ∀ v ∈ b.pocketBand,
      b.pocketChart v ∈ disc (3.1 * d) (b.pocketChart u) →
      f (b.pocketChart v) = KC.wave (η * l.χ v)) :
    Hol f (disc (3.1 * d) (b.pocketChart u)) := by
  let x := b.pocketChart u
  let i := fun y => Spring.patch b (u, y - x)
  have patch {y} (hy : y ∈ disc (3.1 * d) x) :
      i y ∈ b.pocketBand ∧ b.pocketChart (i y) = y ∧ i y ∈ disc (3 * d) u := by
    have a := Spring.patch_lifts r un hy (by linarith only [tiny, r.width])
    exact ⟨a.1, a.2.1.trans (add_sub_cancel x y), a.2.2.mono (by linarith only [tiny, r.width])⟩
  have t : Hol i (disc (3.1 * d) x) := by
    refine ((Spring.patch_rate r).hol (u, 0) ⟨Cove.band r un, rfl⟩).comp
      ((Hol.const u).pair (Hol.id.sub (.const x))) (fun _ hy => ?_)
    apply High.pair
    · rw [sub_self]; exact .zero
    · rw [sub_zero]; exact High.mono hy (by linarith only [tiny, r.width])
  refine ((hol_wave c h hu).comp t (fun _ hy => (patch hy).2.2)).congr fun y hy => ?_
  obtain ⟨a, e, _⟩ := patch hy
  exact ((congrArg f e.symm).trans (agrees _ a (by rwa [e]))).symm

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Read
