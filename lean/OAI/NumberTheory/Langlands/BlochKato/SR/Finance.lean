module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Trip.Route
public import OAI.NumberTheory.Langlands.BlochKato.SR.Station.Miss
import Mathlib.Tactic.LinearCombination

/-!
# Transfer accounting

Paper 9 SR §42 destination inequality. Optimize the slot
multiplier to give the square-root form. We specialize to the
oriented range

```
1 ≤ a/b ≤ E
```

where E is the volume scale at which the tile is slid, and single out
the vertical displacement for savings. We also bundle costs into an
allowance `r` which should at least cover E times all displacements.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands

open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι}
variable {D : Deck} {L : Layer R D} {w : D.X → R.M.Space}

namespace Station

variable (j : Station D)

/-- Upper estimates d, m on the pure and joint lengths. m can be
small if the vertical displacement is small. -/
structure Caps (d m : ℝ) : Prop where
  px : dist j.x j.p ≤ d
  xz : dist j.x j.z ≤ d
  qx : dist j.x j.q ≤ m
  pz : dist j.p j.z ≤ m

variable {j} {d m : ℝ}

lemma Caps.nd (h : j.Caps d m) : 0 ≤ d := dist_nonneg.trans h.px
lemma Caps.nm (h : j.Caps d m) : 0 ≤ m := dist_nonneg.trans h.qx

lemma Caps.due (h : j.Caps d m) : j.due ≤ d * m :=
  j.due_le_mul.trans (mul_le_mul h.px h.qx dist_nonneg h.nd)

lemma Caps.bound_h (h : j.Caps d m) (g : Stamp D) {ℓ : ℝ} (hx : g.η j.x ≤ ℓ) :
    g.γ j.p - g.γ j.z - halfDist j.p j.z ≤
      2*d*(ℓ + m) - j.b * (D.d.v j.z - j.v) := by
  have := (g.nonneg _).trans hx
  have := h.nd
  have hu := h.due
  unfold Station.due at hu
  rw [j.vert_eq]
  linear_combination
    g.cost j.p j.z +
    dist j.p j.z * (g.lip j.x j.p + hx + h.px) +
    ℓ * (j.pz_le + h.xz) + d * h.pz +
    mul_nonneg h.nd ((g.nonneg _).trans hx) +
    hu + j.vgap_nonneg

lemma Caps.bound_v (h : j.Caps d m) (g : Stamp D) {ℓ : ℝ} (hx : g.η j.x ≤ ℓ) :
    g.γ j.q - g.γ j.z - halfDist j.q j.z ≤
      2*d*(ℓ + m) - j.a * (D.d.h j.z - j.h) := by
  have := (g.nonneg _).trans hx
  have := h.nm
  have hu := h.due
  unfold Station.due at hu
  rw [j.horiz_eq]
  linear_combination
    g.cost j.q j.z +
    dist j.q j.z * (g.lip j.x j.q + hx + h.qx) +
    (ℓ + m) * (j.qz_le + h.xz) +
    mul_nonneg h.nd ((g.nonneg _).trans hx) +
    hu + j.hgap_nonneg

end Station

/-- Envelope version of fare. -/
def Spectrum.rate (R : Spectrum ι) (w : D.X → R.M.Space) (f : Age R.G) (j : Station D) :=
  Age.V f * j.h + Age.H f * j.v - ⟪R.M.vec f, w j.z⟫

namespace Trip

variable {s : Slot L} {T : Trip s w} {j : Station D} {d m K c : ℝ}

private lemma local_fee (cap : j.Caps d m) (hd : d ≤ T.r)
    (hc : 0 < c) (t : Ticket s) (i : s.Place)
    (hx : (t.st i).η j.x ≤ T.ℓ)
    (ht : t.toll i ≤ c * T.z * (K * T.r ^ 2 - (t.st i).γ j.x)) :
    let M := j.a * Age.H s.f + j.b * Age.V s.f
    let fee := 2*d*(T.ℓ + m) + c * M * ((T.ℓ+d)^2/2)
    t.fee j j false (c • s.f) c i ≤
      (j.a * j.b * (c*T.z*((K+2)*T.r^2)) + j.a * (fee - j.b*(D.d.v j.z - j.v))) +
      j.b * (fee - j.a*(D.d.h j.z - j.h)) * Age.u i.z := by
  intro M fee
  have ha := j.ha
  have hb := j.hb
  have hu := Age.u_pos i.z
  have nz := T.nz
  have hp : (t.st i).η j.z ≤ T.ℓ + d := ((t.st i).lip ..).trans (add_le_add hx cap.xz)
  have sq := pow_le_pow_left₀ ((t.st i).nonneg _) hp 2
  have dp : (t.st i).γ j.z - (t.st i).γ j.x ≤ 2 * T.r ^ 2 := by
    have := (t.st i).cost j.z j.x
    rw [dist_comm] at this
    apply this.trans
    have up : T.ℓ + d ≤ 2*T.r := by linarith [T.le]
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul (hp.trans up) (cap.xz.trans hd) dist_nonneg
      (mul_nonneg (by norm_num) T.nr)
  have toll :
      t.toll i - c * R.M.r s.f i.z * (t.st i).γ j.z ≤ c*T.z*((K+2)*T.r^2) := by
    have := (t.st i).γ_nonneg j.z
    linear_combination ht + c * T.z * dp +
      c * (t.st i).γ j.z * T.tax _ i.pos.ne'
  rw [Ticket.one_fee, Ticket.test]
  simp only [Bool.false_eq_true, ↓reduceIte]
  change _ + M * _ * _ * _ + _ ≤ _
  have hM : 0 ≤ M := add_nonneg (mul_nonneg ha.le s.tile.H) (mul_nonneg hb.le s.tile.V)
  unfold fee
  linear_combination
    j.a * cap.bound_h _ hx + j.b * Age.u i.z * cap.bound_v _ hx +
    M * (j.a + j.b * Age.u i.z) * c * sq / 2 + j.a * j.b * toll

private lemma raw (cap : j.Caps d m) (hd : d ≤ T.r)
    (h : T.Route (fun _ => j.x) K) (hc : 0 < c) :
    let M := j.a * Age.H s.f + j.b * Age.V s.f
    let fee := 2*d*(T.ℓ + m) + c * M * ((T.ℓ+d)^2/2)
    let toll := c*T.z*((K+2)*T.r^2)
    j.a*j.b * (c * (T.price - K*T.risk c - R.rate w s.f j)) ≤
      j.a*j.b * (j.S + toll * (c * Age.H s.f)) + M * c * fee := by
  intro M fee toll
  obtain ⟨t, ht, hp, hx⟩ := h.ride c hc
  have bd := T.ex.single j
    (B := j.a * j.b * toll + j.a * (fee - j.b*(D.d.v j.z - j.v)))
    (C := j.b * (fee - j.a*(D.d.h j.z - j.h))) hc ht
    (fun i => local_fee cap hd hc t i (hx i).1 (hx i).2)
  have := j.ab_pos
  rw [Spectrum.fare] at bd
  rw [Spectrum.rate, show M = j.a * Age.H s.f + j.b * Age.V s.f from rfl] -- unfold M at one occurrence
  linear_combination bd + j.a * j.b * hp

/-- Destination hypotheses at volume scale E with size bound B. -/
structure Cover (T : Trip s w) (j : Station D) (d m E B : ℝ) : Prop where
  scale : 1 ≤ E
  nn : 0 ≤ B
  h : E * Age.H s.f ≤ B
  v : Age.V s.f ≤ E * B
  z : T.z ≤ E * B
  u : j.S ≤ T.u^2
  aspect : j.b ≤ j.a
  ratio : j.a ≤ E * j.b
  cap : j.Caps d m
  r : 1 ≤ T.r
  length : E * (T.ℓ + d) ≤ T.r

namespace Cover

variable {E B : ℝ} (p : T.Cover j d m E B)

def factor (K B : ℝ) := K + B^2 * (K+2) + 2*B^2

include p

lemma ep : 0 < E := lt_of_lt_of_le zero_lt_one p.scale

lemma d_le : d ≤ T.r :=
  (le_add_of_nonneg_left T.nh).trans
    ((le_mul_of_one_le_left (add_nonneg T.nh p.cap.nd) p.scale).trans p.length)

lemma mass_le : j.a * Age.H s.f + j.b * Age.V s.f ≤ 2*j.b*(E*B) := by
  have := j.hb
  have := p.nn
  have := s.tile.H
  linear_combination Age.H s.f * p.ratio + j.b * p.h + j.b * p.v + j.b * B * p.scale

lemma tax_le : T.z * Age.H s.f ≤ B^2 := by
  have := p.nn
  have := s.tile.H
  linear_combination Age.H s.f * p.z + B * p.h

lemma swage :
    ((j.a * Age.H s.f + j.b * Age.V s.f) * (T.ℓ + d))^2 ≤
      (4 * B^2 * T.r^2) * (j.a * j.b) := by
  have := p.cap.nd
  have := T.nh
  have := p.nn
  have := j.ha
  have := j.hb
  have := s.tile.H
  have := s.tile.V
  calc
    _ ≤ (2*j.b*B*T.r)^2 := by
      apply pow_le_pow_left₀ (by positivity)
      linear_combination (T.ℓ+d) * p.mass_le + 2*j.b*B * p.length
    _ ≤ _ := by
      linear_combination 4 * B^2 * T.r^2 * j.b * p.aspect

private lemma quad (h : T.Route (fun _ => j.x) K) (hc : 0 < c) :
    let test := 4*B * (E / j.a) * (d * (T.ℓ + m))
    c * (T.price - R.rate w s.f j - K*T.u - test) ≤
      T.u^2 + c^2 * (factor K B) * T.r^2 := by
  let M := j.a * Age.H s.f + j.b * Age.V s.f
  have raw₀ := raw p.cap p.d_le h hc
  change
    j.a*j.b * (c * (T.price - K*(T.u + c*T.r^2) - R.rate w s.f j)) ≤
      j.a*j.b * (j.S + c*T.z*((K+2)*T.r^2) * (c * Age.H s.f)) +
      M * c * (2*d*(T.ℓ + m) + c * M * ((T.ℓ+d)^2/2)) at raw₀
  intro test

  have := j.ha
  have := j.hb
  have := h.nn
  have hm : M * (2*d*(T.ℓ + m)) ≤ j.a*j.b * test := by
    apply (mul_le_mul_of_nonneg_right p.mass_le (mul_nonneg
      (mul_nonneg (by norm_num) p.cap.nd) (add_nonneg T.nh p.cap.nm))).trans
    unfold test
    apply le_of_eq
    field_simp
    ring
  have sq := p.swage
  change (M * _)^2 ≤ _ at sq
  unfold factor
  apply le_of_mul_le_mul_left _ j.ab_pos
  linear_combination
    raw₀ + j.a*j.b * p.u + j.a*j.b*c^2*(K+2)*T.r^2 * p.tax_le +
    c * hm + c^2 / 2 * sq

omit p in
private lemma optimize {r u D X : ℝ} (hr : 0 < r) (hu : 0 ≤ u)
    (h : ∀ c, 0 < c → c * X ≤ u^2 + c^2 * D * r^2) :
    X ≤ (1+D) * r * u := by
  rcases hu.eq_or_lt with he | hu
  · subst u
    rw [mul_zero]
    by_contra! hx
    let y := |D * r^2|
    have hy : 0 ≤ y := abs_nonneg _
    let c := X / (y+1)
    have hc : 0 < c := by unfold c; positivity
    have lo : c * (D * r^2) < X := by
      apply (mul_lt_mul_of_pos_left
        ((le_abs_self (D*r^2)).trans_lt (lt_add_one y)) hc).trans_le
      exact le_of_eq (div_mul_cancel₀ _ (by positivity))
    have := mul_lt_mul_of_pos_left lo hc
    linarith only [this, h c hc]
  · have hc : 0 < u/r := by positivity
    apply le_of_mul_le_mul_left _ hc
    apply (h _ hc).trans
    exact le_of_eq (by field_simp)

def shield (K B : ℝ) := K + 1 + factor K B + 4*B

omit p in
lemma shield_nonneg (hk : 0 ≤ K) (hb : 0 ≤ B) : 0 ≤ shield K B := by
  unfold shield factor; positivity

theorem protect (h : T.Route (fun _ => j.x) K) :
    T.price - R.rate w s.f j ≤
      shield K B * (T.r*T.u + (E/j.a) * (d * (T.ℓ + m))) := by
  have bd := optimize (lt_of_lt_of_le zero_lt_one p.r) T.nu
    (fun c hc => p.quad h hc)
  have := j.ha
  have := p.nn
  have := h.nn
  have := p.ep
  have := T.nh
  have := T.nu
  have := T.nr
  have := p.cap.nd
  have := p.cap.nm
  have h₁ : 0 ≤ 4*B*T.r*T.u := by positivity
  have h₂ : 0 ≤ (K+1+factor K B) * (E/j.a) * (d * (T.ℓ + m)) := by
    unfold factor; positivity
  unfold shield
  linear_combination bd + K*T.u*p.r + h₁ + h₂

end Cover
end Trip
end OAI.NumberTheory.Langlands.BlochKato.SR
