module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Ladder.DetLiftSplit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldWindow

/-!
# Local estimates on ideal legs

Smaller charges are allowed here and we assume no interior-region
or turn-resolution conditions. Window regularity or direct estimates
on the oscillator formulas suffice. For differences, keep track
of the wavelet weight: in a comparison the level indices do not
change, and the charge dependence is simple scaling.

Also assemble `LiftTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Ladder

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped DPrice

open ZoomCalc Det
open scoped Matrix ComplexConjugate

section
variable {A : Type} [Sub A] [Prices A] {x y : A} {p u : ℝ}

/-- Bounds at a pair of points, with extra smallness for differences. -/
structure Paired (p u : ℝ) (x y : A) : Prop where
  left : Price u x
  right : Price u y
  gap : Price (p + u) (x - y)

theorem Paired.mono {v} (h : Paired p u x y) (e : v ≤ u) : Paired p v x y :=
  ⟨h.left.mono e, h.right.mono e, h.gap.mono (by gcongr)⟩

end
namespace Paired

variable {p u v : ℝ}
section
variable {A : Type} [Ring A] [Prices A] [PriceGroup A] {x y z w : A}

theorem same (h : Price u x) : Paired p u x x := ⟨h, h, by simp⟩

theorem add (h : Paired p u x y) (k : Paired p u z w) :
    Paired p u (x + z) (y + w) :=
  ⟨h.left.add k.left, h.right.add k.right, by rw [add_sub_add_comm]; exact h.gap.add k.gap⟩

theorem sub (h : Paired p u x y) (k : Paired p u z w) :
    Paired p u (x - z) (y - w) :=
  ⟨h.left.sub k.left, h.right.sub k.right, by rw [sub_sub_sub_comm]; exact h.gap.sub k.gap⟩

variable [PriceMul A]

theorem mul (h : Paired p u x y) (k : Paired p v z w) :
    Paired p (u + v) (x * z) (y * w) := by
  refine ⟨h.left.mul k.left, h.right.mul k.right, ?_⟩
  rw [show x * z - y * w = (x - y) * z + y * (z - w) by rw [sub_mul, mul_sub]; abel]
  exact ((h.gap.mul k.left).mono (by linarith)).add ((h.right.mul k.gap).mono (by linarith))

theorem mul0 (h : Paired p u x y) (k : Paired p 0 z w) :
    Paired p u (x * z) (y * w) := by simpa using h.mul k

theorem pow0 [PriceOne A] (h : Paired p 0 x y) (n : ℕ) :
    Paired p 0 (x ^ n) (y ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact .same .one
  | succ _ i => rw [pow_succ, pow_succ]; exact i.mul0 h
end

variable [Zoom] {x y : K}

theorem cast (h : Paired p u x y) : Paired p u (x : KC) (y : KC) :=
  ⟨h.left.ofK, h.right.ofK, by rw [← KC.ofK_sub]; exact h.gap.ofK⟩

theorem abs (h : Paired p u x y) : Paired p u |x| |y| :=
  ⟨h.left.abs, h.right.abs, h.gap.of_abs_le (abs_abs_sub_abs_le_abs_sub x y)⟩

theorem other (h : Paired p u x y) (e : ExactPrice u x) (pos : 0 < p) :
    ExactPrice u y := by
  simpa using e.sub (h.gap.high (show u < p + u by linarith))

theorem inv (h : Paired p u x y) (e : ExactPrice u x) (pos : 0 < p) :
    Paired p (-u) x⁻¹ y⁻¹ := by
  have e' := h.other e pos
  refine ⟨e.low.inv, e'.low.inv, ?_⟩
  rw [inv_sub_inv e.ne_zero e'.ne_zero]
  exact (h.gap.sub_symm.div (e.mul e').low).mono (by linarith)

theorem sqrt (h : Paired p u x y) (e : ExactPrice u x)
    (xn : 0 ≤ x) (yn : 0 ≤ y) : Paired p (u / 2) x.sqrt y.sqrt := by
  have d : Low (u / 2) (x.sqrt + y.sqrt) := by
    refine (e.sqrt xn).low.of_abs_le ?_
    simp [abs_of_nonneg (K.sqrt_nonneg x),
      abs_of_nonneg (add_nonneg (K.sqrt_nonneg x) (K.sqrt_nonneg y)), K.sqrt_nonneg]
  refine ⟨h.left.sqrt, h.right.sqrt, ?_⟩
  have e : x.sqrt - y.sqrt = (x - y) / (x.sqrt + y.sqrt) := by
    rw [eq_div_iff d.ne_zero]
    linear_combination K.sq_sqrt xn - K.sq_sqrt yn
  rw [e]; exact (h.gap.div d).mono (by linarith)

end Paired

variable [Zoom] [Request] [Design] [Forecast] {g : Setup} {r r' : Row g} {p u : ℝ}

abbrev Setup.band (g : Setup) := g.s.bandN

theorem Setup.budget (g : Setup) : 0 ≤ g.band := by eprice [g.s.weight_pos]

abbrev Local (r : Row g) := Lift.Here g.s r.r

structure Compare (r r' : Row g) (p u : ℝ) : Prop where
  first : Local r
  second : Local r'
  charge : ExactPrice u r.q
  pos : 0 < p
  near : Price p (r.r - r'.r)

omit [Request] [Design] [Forecast] in
theorem int_close {x y : K} (ix : IntK x) (iy : IntK y) (d : High 0 (x - y)) : x = y := by
  have e := d.abs_lt (ExactPrice.one (A := K)).low
  rw [abs_one, abs_lt] at e
  by_contra n
  rcases lt_or_gt_of_ne n with h|h
  · linarith only [e, ix.add_one_le iy h]
  · linarith only [e, iy.add_one_le ix h]

namespace Compare

theorem exists_self (h : Local r) : ∃ p u, Compare r r p u :=
  let ⟨u, e⟩ := exists_exact r.ne; ⟨1, u, h, h, e, one_pos, by simp⟩

variable (h : Compare r r' p u)
include h

theorem high : u ≤ 0 := h.charge.price.le r.low

theorem low : -g.band ≤ u := r.tuned.audible.top.le h.charge.low

theorem q : Paired p u r.q r'.q := by
  have d := h.near.fst.snd
  refine ⟨h.charge.price, ?_, d.mono (add_le_of_nonpos_right h.high)⟩
  simpa using h.charge.price.sub (d.mono (h.high.trans h.pos.le))

theorem charge' : ExactPrice u r'.q := h.q.other h.charge h.pos

theorem level : Price u r.l := by
  rw [← div_mul_cancel₀ r.l r.ne]
  simpa using h.first.level.mul h.charge.price

theorem same : r.l = r'.l := by
  have e : High 0 (r.l - r'.l) := h.near.snd.snd.high h.pos
  exact int_close r.int r'.int e

theorem B : Paired p u r.r.B r'.r.B := by
  refine ⟨?_, ?_, h.near.fst.fst.mono (add_le_of_nonpos_right h.high)⟩
  · rw [← div_mul_cancel₀ r.r.B r.ne]; simpa using h.first.pitch.mul h.charge.price
  · rw [← div_mul_cancel₀ r'.r.B r'.ne]; simpa using h.second.pitch.mul h.charge'.price

theorem y : Paired p 0 r.y r'.y := by
  simpa [Row.y, div_eq_mul_inv] using h.B.mul (h.q.inv h.charge h.pos)

theorem energy : Paired p 0 r.energy r'.energy := by
  have d : Price u (2 * r.l + 1) :=
    (((show Price 0 (2 : K) by dprice []).mul h.level).mono (zero_add _).ge).add (.mono .one h.high)
  rw [Row.energy, Row.energy, ← h.same]
  simpa [div_eq_mul_inv] using (Paired.same d).mul (h.q.abs.inv h.charge.abs h.pos)

theorem desk (i : Fin 4) (hi : i ≠ 3) : Paired p 0 (r.desk i) (r'.desk i) := by
  fin_cases i
  · exact h.y
  · exact h.energy
  · exact (h.q.inv h.charge h.pos).mono (neg_nonneg.mpr h.high)
  · contradiction

theorem symm : Compare r' r p u := ⟨h.second, h.first, h.charge', h.pos, h.near.sub_symm⟩

theorem height (m) : Price u (r.height m) :=
  h.level.sub ((g.sign.price.mul (.intCast m)).mono (by simpa using h.high))

theorem weight_price (m) : Price 0 (r.weight m) := by
  induction m using outward_induction with
  | zero => rw [Row.weight_zero]; exact .one
  | step m a ha e ih =>
    have d : Price 0 (radicand m a r.desk) :=
      (h.desk 1 (by decide)).left.sub
        (((Price.intCast _).mul (h.desk 2 (by decide)).left).mono (zero_add _).ge)
    rw [r.weight_out ha e]
    simpa [Row.factor] using ih.mul d.sqrt

theorem weight (m) : Paired p 0 (r.weight m) (r'.weight m) := by
  have e : Paired p 0 (|r'.q| / |r.q|) (|r'.q| / |r'.q|) := by
    simpa [div_eq_mul_inv] using
      (Paired.same h.charge'.abs.price).mul (h.q.abs.inv h.charge.abs h.pos)
  rw [div_self (abs_ne_zero.mpr r'.ne)] at e
  have v := e.sqrt (by simpa using h.charge'.abs.div h.charge.abs)
    (by positivity) (by positivity)
  rw [zero_div, K.sqrt_one] at v
  rw [r.weight_scale h.same.symm]
  simpa using (v.pow0 m.natAbs).mul0 (Paired.same (h.symm.weight_price m))

theorem scale : ExactPrice (u / 2) r.scale := h.charge.abs.sqrt (abs_nonneg _)

theorem pair_scale : Paired p (u / 2) r.scale r'.scale :=
  h.q.abs.sqrt h.charge.abs (abs_nonneg _) (abs_nonneg _)

section
variable [LightTheory]

theorem H (m) :
    UniformZ ((-u) / 2) (Hermite.H (r.height m)) ∧ Price (u / 2) (Hermite.H (r.height m)) := by
  by_cases s : 0 ≤ r.height m
  · have a := neg_nonneg.mpr h.high
    have b : Price (- -u) _ := (h.height m).mono (neg_neg _).le
    refine ⟨LightTheory.hermite.regular (r.height_int _) s a b, ?_⟩
    simpa [neg_div] using LightTheory.hermite.crude (r.height_int _) s a b
  · rw [show Hermite.H (r.height m) = (fun _ => 0) from funext fun _ => ite_eq_left (lt_of_not_ge s)]
    exact ⟨.const _, .zero⟩

theorem radial_price (m x) : Price (2 * u) (r.radial m x) :=
  ((h.weight_price m).mul
    (h.scale.price.sqrt.mul ((h.H m).2 _))).mono (by linarith only [h.high])

theorem radial [ArcTheory] (m) {x x'} (d : Paired p 0 x x') :
    Paired p (2 * u) (r.radial m x) (r'.radial m x') := by
  have e : r'.height m = r.height m := by rw [Row.height, Row.height, h.same]
  have s := h.pair_scale.sqrt h.scale r.scale_pos.le r'.scale_pos.le
  obtain ⟨a, b⟩ := h.H m
  have k : 3 * u / 2 ≤ u / 2 := by linarith only [h.high]
  have v : Paired p (3 * u / 2)
      (Hermite.H (r.height m) (r.scale * x))
      (Hermite.H (r.height m) (r'.scale * x')) :=
    ⟨(b _).mono k, (b _).mono k, (a.price_sub b (h.pair_scale.mul0 d).gap).mono (by linarith)⟩
  rw [Row.radial, Row.radial, e]
  exact ((h.weight m).mul (s.mul v)).mono (by linarith only [h.high])

end

variable [PlaneTheory]
omit [PlaneTheory] h in
/-- The residual key in the oscillator convention.
Doesn't change between these two rows. -/
theorem tune (r : Row g) :
    g.p.tune r.note.lab g.σ = -(g.ε * g.p.Φ * (r.l + 1 / 2)) := by
  rw [← r.spin]
  change g.p.baseKey r.r + g.p.c * r.r.B ^ 2 / r.q + r.r.spin * g.p.Ω = _
  rw [Plane.baseKey, (div_eq_iff r.ne).mpr r.abs_eq]
  unfold Row.l Row.q
  ring

omit [PlaneTheory] in
theorem pitch_sq : Price u (r.r.B ^ 2 / r.q) := by
  rw [sq, mul_div_assoc]
  exact (h.B.left.mul h.first.pitch).mono (add_zero _).ge

theorem key : Price u r.note.key := by
  rw [show r.note.key = g.p.baseKey r.r from rfl, Plane.baseKey, mul_div_assoc,
    (div_eq_iff r.ne).mpr r.abs_eq]
  have half : Price 0 (1 / 2 : K) := by dprice []
  rw [r.spin]
  refine Price.neg (.add (.add ?_ ?_) ?_)
  · simpa using g.bounds.c.price.mul h.pitch_sq
  · exact (g.spin.price.mul g.bounds.Ω.price).mono (by simpa using h.high)
  · exact ((g.sign.price.mul g.exactΦ.price).mul (h.level.add (half.mono h.high))).mono (by simp)

theorem center {X : K4} (d : Price 0 X) :
    Paired p 0 (X 2 - r.y * g.p.ξ (X 3)) (X 2 - r'.y * g.p.ξ (X 3)) :=
  (Paired.same (d.apply _)).sub (h.y.mul0 (.same (g.seedξ.price _)))

theorem normal {X : K4} (d : Price 0 X) : Paired p 0 (r.normal X) (r'.normal X) := by
  rw [Row.normal, Row.normal, div_eq_mul_inv, div_eq_mul_inv]
  exact (h.center d).mul0 (.same (by dprice [g.exactρ (X 3)]))

theorem site {X : K4} (d : Price 0 X) :
    Paired p 0 (g.p.site (-r.y) X 1) (g.p.site (-r'.y) X 1) := by
  let t := X 3
  have x := (g.bounds.ξ.dif t).price
  have s : Price 0 t := d.apply 3
  have w : Price 0 (g.p.W t) := by
    simpa using (g.bounds.W t).price.add (show Price 0 (2 * g.p.c * t) by dprice [g.bounds.c.price, s])
  let v := difZ g.p.ξ t 1
  have y : Paired p 0 (-r.y) (-r'.y) := by simpa using (Paired.same Price.zero).sub h.y
  have a : Price 0 (v * X 2 + X 0) := by unfold v; dprice [x, d.apply 2, d.apply 0]
  have b : Price 0 (v * g.p.ξ t + g.p.W t) := by unfold v; dprice [x, g.seedξ.price t, w]
  have half : Price 0 (2 : K)⁻¹ := by dprice []
  simp only [Plane.site, Matrix.cons_val_one, Matrix.cons_val_zero, div_eq_mul_inv _ (2 : K)]
  exact ((Paired.same (d.apply 1)).sub (y.mul0 (.same a))).sub
    (((y.pow0 2).mul0 (.same half)).mul0 (.same b))

theorem phase {X : K4} (d : Price 0 X) :
    Price (p + u) (r.phase X - r'.phase X) := by
  unfold Row.phase Plane.phase
  simp only [tune, h.same, add_sub_add_right_eq_sub,
    mul_div_assoc]
  let t := X 3
  have c : Price 0 (difZ g.p.ρ t 1 / (2 * g.p.ρ t)) := by
    dprice [(g.bounds.ρ.dif t).price, g.exactρ t]
  rw [add_sub_add_comm, add_sub_add_right_eq_sub]
  exact (h.q.mul0 (h.site d)).gap.add
    (((h.q.mul0 (.same c)).mul0 ((h.center d).pow0 2)).gap)

omit h in
theorem envelope_price (r : Row g) (X : K4) : Price 0 (r.envelope X) := by
  rw [Row.envelope, ← density]
  dprice [g.density_price (X 3)]

theorem envelope {X : K4} (d : Price 0 X) :
    Paired p u (r.envelope X) (r'.envelope X) := by
  refine ⟨(envelope_price r X).mono h.high, (envelope_price r' X).mono h.high, ?_⟩
  rw [Row.envelope, Row.envelope, ← density, ← sub_div]
  simpa using (h.phase d).phase_sub.div (g.density_price (X 3)).low.ofK

variable [LightTheory]

theorem wavelet_price (m) (X) : Price (2 * u) (r.wavelet m X) := by
  rw [Row.wavelet]
  simpa using (envelope_price r X).mul (h.radial_price m (r.normal X)).ofK

theorem wavelet [ArcTheory] (m) {X} (d : Price 0 X) :
    Paired p (3 * u) (r.wavelet m X) (r'.wavelet m X) :=
  ((h.envelope d).mul (h.radial m (h.normal d)).cast).mono (by linarith)

omit [LightTheory] [PlaneTheory] in
theorem fits : FitsWindow g.narrow (-u) g.band r.note.lab :=
  ⟨by eprice [g.s.weight_pos], neg_nonneg.mpr h.high, neg_le.mp h.low, r.ne,
    h.pitch_sq.mono (neg_neg _).le⟩

theorem window (m) : Window (-u) g.band r.note.lab (r.wavelet m) := by
  rw [r.wavelet_eq]
  by_cases hw : r.weight m = 0
  · rw [hw, zero_smul]; exact .zero
  have law := LightTheory.spectral g.hp
  have ne : (r.shifted m).q ≠ 0 := r.ne
  have spin : Price 0 (r.shifted m).spin := UnitSign.price r.valid.spin
  have nn := r.height_nonneg hw
  have i := r.height_int m
  have win := law.window_iff h.fits (law.basis (n := r.shifted m) ne i nn).profile
  refine (win.mpr ?_).const_smul _
  intro x k ix px ik c
  obtain ⟨le, ke⟩ := law.basis_sector (n := r.shifted m) ne i nn spin ix px ik c
  change Price _ (x - r.height m) at le
  change Price _ (k - r.note.key) at ke
  rw [sub_zero, sub_zero, neg_neg]
  constructor
  · simpa using (le.mono (by simpa using h.high)).add (h.height m)
  · simpa using (ke.mono (neg_le_neg h.fits.geometry)).add (h.key.mono h.low)

theorem unif [ElemTheory] (m) : UniformZ g.band (r.wavelet m) :=
  (h.window m).uniform h.fits.radial le_rfl (h.B.left.mono h.low) (h.q.left.mono h.low)

theorem short (m) {X} (hne : r.wavelet m X ≠ 0) : Price 0 (X 2) := by
  have a : Price (- -u) (r.q * X 2 ^ 2) := (h.window m).within X hne
  have d : Price 0 (X 2 ^ 2) := by
    rw [← mul_div_cancel_left₀ (X 2 ^ 2) r.ne]
    simpa using a.div h.charge.low
  rw [← sq_abs] at d
  have e := d.sqrt
  rw [zero_div, K.sqrt_sq (abs_nonneg _)] at e
  exact e.of_abs_le (by simp)
end Compare

/-- Local bounds comparing along a pair. -/
structure Fade (g : Setup) (p a : ℝ) (f f' : K4 → KC) : Prop where
  unif : UniformZ g.band f
  short {X} : ¬ Price 0 (X 2) → f X = 0
  price : Price a f
  pair {X} : Price 0 X → Paired p a (f X) (f' X)

namespace Fade

variable {f f' : K4 → KC}

theorem mono (h : Fade g p u f f') {a} (e : a ≤ u) : Fade g p a f f' :=
  ⟨h.unif, h.short, h.price.mono e, fun d => (h.pair d).mono e⟩

theorem add (h : Fade g p u f f') {j j'} (k : Fade g p u j j') :
    Fade g p u (f + j) (f' + j') where
  unif := h.unif.add' k.unif
  short d := by simp [h.short d, k.short d]
  price := h.price.add k.price
  pair d := (h.pair d).add (k.pair d)

theorem mul (h : Fade g p u f f') {m m' : K4 → KC} {v} (w : UniformZ g.band m)
    (d : ∀ X, Paired p v (m X) (m' X)) :
    Fade g p (v + u) (fun X => m X * f X) (fun X => m' X * f' X) where
  unif := w.mul' h.unif
  short e := by rw [h.short e, mul_zero]
  price X := (d X).left.mul (h.price X)
  pair e := (d _).mul (h.pair e)

end Fade

variable {d : ℕ} {ℓ : K}

theorem Compare.coin {c} (h : Compare r r' p u) (t : g.tight) (k : Coin g d c) :
    Paired p (g.fee d) (c r.desk) (c r'.desk) := by
  let a := fun i e => (h.desk i e).left
  let b := fun i e => (h.desk i e).right
  exact ⟨k.price t a, k.price t b, k.lip t a b (fun i e => by simpa using (h.desk i e).gap)⟩

theorem Thread.full {m} (k : Thread g ℓ d m) (t : g.tight) :
    UniformZ g.band (fun X : K4 => m (X 3)) :=
  let h := (k.unif t).mono' (by eprice [g.s.weight_pos] : g.w ≤ g.band)
  ⟨(LiftsOn.id.apply 3).post h.lifts,
    fun _ => (h.hol _).comp (Hol.id.apply 3) fun _ hy => High.apply hy 3⟩

theorem Packet.fade [LightTheory] [PlaneTheory] [ElemTheory] [ArcTheory]
    (h : Compare r r' p u) (t : g.tight) {f F} (k : Packet g ℓ d f F) :
    Fade g p (g.fee d + g.fee d + 3 * u) (f r) (f r') := by
  induction k with
  | add _ _ i j => exact i.add j
  | @atom c m cc cm i _ =>
    have e : Fade g p (3 * u) (r.wavelet i) (r'.wavelet i) :=
      ⟨h.unif i, fun n => not_ne_iff.mp (fun ne => n (h.short _ ne)),
        fun X => (h.wavelet_price i X).mono (by linarith only [h.high]), h.wavelet i⟩
    exact e.mul ((UniformZ.const _).mul' (cm.full t))
      (fun _ => (h.coin t cc).mul (.same (cm.price t _)))

def Fades (g : Setup) (p : ℝ) (f f' : MF) : Prop :=
  ∀ i j, Fade g p (-Lift.toll g.s) (fun X => f X i j) (fun X => f' X i j)

theorem Fades.sized {f f' : MF} (h : Fades g p f f') {l}
    (pr : Profile l f) (li : Light f) : Lift.Sized g.s l f where
  profile := pr
  light := li
  uniform := (UniformZ.matrix fun i j => (h i j).unif).mono' (by eprice [g.s.weight_pos])
  short X n := by
    by_contra d
    exact n (Matrix.ext fun i j => (h i j).short d)
  price X i j := (h i j).price X

theorem Compare.a [ModeTheory] (h : Compare r r' p u) :
    Paired p (-g.band) r.a r'.a := by
  let d := (K.sqrt (2 * g.s.τ))⁻¹
  have s : Price (-g.band) d := by
    have v : Price (-g.narrow) (2 * g.s.τ)⁻¹ := by
      rw [mul_inv]
      dprice g.s.weight_pos [show Price (-g.narrow) g.s.τ⁻¹ from g.valid.frame.drift.τ_inv_price]
    have n := mul_nonneg (by norm_num : (0 : K) ≤ 2) (Row.tau_pos g).le
    rw [show d = K.sqrt (2 * g.s.τ)⁻¹ from (K.sqrt_eq (inv_nonneg.mpr (K.sqrt_nonneg _))
      (by rw [inv_pow, K.sq_sqrt n])).symm]
    exact v.sqrt.mono (by eprice [g.s.weight_pos])
  have e (r : Row g) : r.amp = d * r.scale⁻¹ := by
    rw [r.amp_eq, mul_right_comm, K.sqrt_mul (mul_nonneg (by norm_num) (Row.tau_pos g).le), mul_inv]
  apply Paired.cast
  rw [e, e]
  exact (Paired.same s).mul0 ((h.pair_scale.inv h.scale h.pos).mono (by linarith only [h.high]))

section
variable [LightTheory] [PlaneTheory] [ElemTheory] [ArcTheory]

theorem Tensor.fades {f F} (k : Tensor g ℓ d f F)
    (h : Compare r r' p u) (t : g.tight) (de : d ≤ 643)
    {x x' : KC} (s : Paired p (-g.band+-g.band) x x') :
    Fades g p (x • f r) (x' • f r') := by
  have v := g.pay (de.trans (by decide))
  intro i j
  exact (((k.part i j).fade h t).mul (.const x) (fun _ => s)).mono
    (le_trans (by eprice [g.s.weight_pos]) (add_le_add le_rfl
      (add_le_add (add_le_add v v) (mul_le_mul_of_nonneg_left h.low (by norm_num)))))

variable [ModeTheory]

theorem Turn.fades (h : Compare r r' p u) (t : g.tight) {L} (k : Turn g ℓ L) :
    Fades g p (r.mark ℓ L) (r'.mark ℓ L) := by
  rw [r.fatten, r'.fatten]
  exact k.tensor.fades h t le_rfl (h.a.mul ((h.q.mono h.low).cast))

theorem Compare.X [TransferTheory] [FilterTheory]
    (h : Compare r r' p u) (t : g.tight) :
    Fades g p r.X r'.X := by
  rw [r.scaled, r'.scaled]
  exact Tensor.wave.fades h t (by decide) (h.a.mono (by linarith only [g.budget]))

end

section
variable [PlaneTheory] [ProfileTheory] {L L' : MF}

theorem Setup.norm (g : Setup) (h : Bud g.s ℓ L) (h' : Bud g.s ℓ L')
    (e : Balm p (L - L')) :
    ∃ D, Bud g.s ℓ D ∧ L = (mon p : KC) • D + L' := by
  let z : KC := mon (-p)
  refine ⟨z • (L - L'), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact ⟨(UniformZ.const z).smul (h.twig.uniform.sub' h'.twig.uniform),
      (h.twig.flo.sub h'.twig.flo).const_smul z,
      fun t => ((h.twig.low t).sub (h'.twig.low t)).const_smul z⟩
  · exact (h.gaussian.sub h'.gaussian).const_smul z
  · have a := Reg.of_uniform h.twig.uniform
    have b := Reg.of_uniform h'.twig.uniform
    change g.p.rest.L _ = _
    rw [g.laws.L_smul (a.sub b), g.laws.L_sub a b]
    change _ • (g.s.rest.L L - g.s.rest.L L') = _
    rw [h.jacobi, h'.jacobi, sub_self, smul_zero]
  · intro X px
    simpa [z] using (Price.mon (-p)).ofK.smul (e X px)
  · rw [smul_smul, show (mon p : KC) * z = 1 by
      unfold z; rw [← KC.ofK_mul, ← mon_add, add_neg_cancel, mon_zero, KC.ofK_one],
      one_smul, sub_add_cancel]

variable [ModeTheory] [LightTheory] [ElemTheory] [ArcTheory]
variable [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory]

theorem Row.mark_linear (r : Row g) (a : Admissible g ℓ)
    (h : Bud g.s ℓ L) (h' : Bud g.s ℓ L')
    {D} (d : Bud g.s ℓ D) {z : KC} (e : L = z • D + L') :
    r.mark ℓ L = z • r.mark ℓ D + r.mark ℓ L' := by
  obtain ⟨_, u⟩ := (variation a d).clean r
  obtain ⟨_, v⟩ := (variation a h').clean r
  have w := g.laws.clean_add (g.laws.clean_smul u z) v
  have m : r.meter ℓ L = z * r.meter ℓ D + r.meter ℓ L' := by
    unfold Row.meter
    split
    · subst ℓ
      rw [r.via h, r.via d, r.via h', e, couple_add_left, couple_smul_left]
    · simp
  have reg := Reg.of_uniform d.twig.uniform
  rw [Row.mark, m, e, g.laws.D2_add (reg.const_smul z) (.of_uniform h'.twig.uniform),
    g.laws.D2_smul reg, g.laws.answer_of_clean w]

theorem Row.X_sized (t : g.tight) (h : Local r) :
    Lift.Sized g.s r.note.lab r.X := by
  obtain ⟨_, _, c⟩ := Compare.exists_self h
  have w := r.X_clean g.laws
  rw [← r.label_zero]
  exact (c.X t).sized w.profile w.light

omit [ProfileTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory] in
theorem Turn.sized (k : Turn g ℓ L) (t : g.tight) (h : Local r) :
    Lift.Sized g.s (r.label ℓ) (r.mark ℓ L) := by
  obtain ⟨_, w⟩ := k.clean r
  obtain ⟨_, _, c⟩ := Compare.exists_self h
  exact (k.fades c t).sized w.profile w.light

theorem Row.cost (t : g.tight) (y : Local r) (a : Admissible g ℓ)
    (h : Bud g.s ℓ L) (h' : Bud g.s ℓ L') (e : Balm p (L - L')) :
    Price (p - Lift.toll g.s) (r.mark ℓ L - r.mark ℓ L') := by
  obtain ⟨D, d, f⟩ := g.norm h h' e
  rw [r.mark_linear a h h' d f, add_sub_cancel_right]
  exact (Price.mon p).ofK.smul ((variation a d).sized t y).price

end

theorem Fades.gap {f f'} (h : Fades g p f f') {X} (px : Price 0 X) :
    Price (p - Lift.toll g.s) (f X - f' X) :=
  fun i j => ((h i j).pair px).gap

variable {s : Stage} {x y : Reed}

theorem paired_choice (hs : s.Valid) (a : Lift.Here s x) (b : Lift.Here s y)
    (pos : 0 < p) (d : Price p (x - y)) :
    ∃ j u, Compare (chosen hs a.test) j p u ∧ j.r = y := by
  let g := taut hs a.test
  let i := chosen hs a.test
  have sy : UnitSign y.spin := (show s.Tuned _ from b.test).valid.spin
  have spin : y.spin = g.σ := (int_close g.spin.int sy.int (d.snd.fst.high pos)).symm
  have sign : |y.q| = g.ε * y.q := by
    change |y.q| = (if 0 ≤ x.q then 1 else -1) * y.q
    have h : |x.q - y.q| < |x.q| := (d.fst.snd.high pos).abs_lt i.low
    split
    next e =>
      rw [abs_of_nonneg e, abs_lt] at h
      rw [abs_of_pos (by linarith only [h] : 0 < y.q), one_mul]
    next e =>
      rw [abs_of_neg (lt_of_not_ge e), abs_lt] at h
      rw [abs_of_neg (by linarith only [h] : y.q < 0), neg_one_mul]
  obtain ⟨_, v⟩ := exists_exact i.ne
  exact ⟨⟨y, b.test, spin, sign⟩, _, ⟨a, b, v, pos, d⟩, rfl⟩

theorem close {l l' f f'} (h : Lift.Sized s l f) (h' : Lift.Sized s l' f')
    (e : 0 < p → ∀ X, Price 0 X → Price (p - Lift.toll s) (f X - f' X)) :
    Close (p - Lift.toll s) (f - f') := by
  intro X y u t
  rw [Pi.sub_apply]
  by_cases pos : 0 < p
  · by_cases x : Price 0 (X 2)
    · exact e pos X (by intro i; fin_cases i <;> assumption)
    · rw [not_ne_iff.mp (mt (h.short X) x), not_ne_iff.mp (mt (h'.short X) x), sub_self]
      exact .zero
  · exact ((h.price X).sub (h'.price X)).mono (by linarith)

variable [PlaneTheory] [ArcTheory] [ElemTheory] [TransferTheory]
variable [FilterTheory] [IntegrationTheory] [GenericTheory]
variable [ModeTheory] [LightTheory] [ProfileTheory]

theorem bounds (hs : s.Valid) : Lift.Bounds s := by
  have w : ∀ {x}, Lift.Here s x → Lift.Sized s (s.baseNote x).lab (wave0 s x) :=
    fun a => Row.X_sized (r := chosen hs a.test) trivial a
  have v : ∀ {k}, OkTag s k → ∀ {L}, Bud s (tag s k).ell L →
      ∀ {x}, Lift.Here s x →
        Lift.Sized s ((s.baseNote x).lab + mute (tag s k).ell) (var0 s k L x) := by
    intro k hk L h x a
    let i := chosen hs a.test
    rw [show var0 s k L x = i.mark _ L from i.marked k]
    have k := Turn.sized (r := i) (variation (.tag hk) h) trivial a
    rw [i.label_eq] at k; exact k
  refine ⟨w, v, ?_, ?_⟩
  · intro x y a b p d
    refine close (w a) (w b) fun pos X px => ?_
    obtain ⟨_, _, c, rfl⟩ := paired_choice hs a b pos d
    exact (c.X trivial).gap px
  · intro k hk L L' h h' x y a b p e d
    refine close (v hk h a) (v hk h' b) fun pos X px => ?_
    obtain ⟨j, _, c, rfl⟩ := paired_choice hs a b pos d
    let i := chosen hs a.test
    have ad : Admissible (taut hs a.test) (tag s k).ell := .tag hk
    have u : var0 s k L x = i.mark (tag s k).ell L := i.marked k
    have v : var0 s k L' j.r = j.mark (tag s k).ell L' := j.marked k
    rw [u, v, ← sub_add_sub_cancel _ (j.mark (tag s k).ell L X)]
    exact (((variation ad h).fades c trivial).gap px).add
      (Row.cost trivial c.second ad h h' e X)

end

section

open ZoomCalc Det

theorem lifting [PlaneTheory] [ArcTheory] [ElemTheory] [TransferTheory]
    [FilterTheory] [IntegrationTheory] [GenericTheory]
    [ModeTheory] [LightTheory] [ProfileTheory] [CombatTheory] [BeamTheory] [WF.HermiteTheory] :
    LiftTheory :=
  ⟨plain, answered, bounds⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Mode.Ladder.lifting

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Ladder
