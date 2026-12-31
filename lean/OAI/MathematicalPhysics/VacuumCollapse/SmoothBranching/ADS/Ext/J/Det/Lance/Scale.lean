module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Lance.Ground.Continuity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.LiftRay

/-!
# Scale of bond interactions

Conclude the proof of the lower bound for a prescribed bond.
Dilation transports the nondegenerate small-ratio interaction
to the desired charges; apply the level recurrence.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Lance

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc Mode Mode.Ladder
open scoped Matrix ComplexConjugate

namespace Ground

variable [Zoom]

structure Form (u : MF) : Prop where
  reg : Reg u
  short : Short u
  sym : SymF u

theorem Form.bar {u} (h : Form u) : Form (bar u) := ⟨h.reg.bar, h.short.bar, h.sym.bar⟩

theorem Form.scale {u} (h : Form u) (c : KC) : Form (c • u) :=
  ⟨h.reg.const_smul c,
    let ⟨r, a⟩ := h.short
    ⟨r, fun X n => a X (fun e => n (by simp [e]))⟩,
    h.sym.smul fun _ => c⟩

def push (d : K) (u : MF) := (d : KC) ^ 2 • penF d u

theorem trio_push [IntegrationTheory] [ProfileTheory] {p : Plane} (hp : p.rest.Valid)
    {u v w} (a : Form u) (b : Form v) (c : Form w) {d} (h : 0 < d) :
    p.rest.trio (push d u) (push d v) (push d w) =
      (d : KC) ^ 7 * p.rest.trio u v w := by
  have r := (hp.field.reg_D2 a.reg b.reg).eePair c.reg
  have s : Short (fun X => EE.pair (p.rest.D2 u v X) (w X)) :=
    let ⟨r, k⟩ := c.short
    ⟨r, fun X n => k X (fun e => n (by simp [e, EE.pair]))⟩
  have g := hp.field.D2_pen h.ne' a.reg b.reg a.sym b.sym
  rw [Plane.pen_rest _ h.ne'] at g
  unfold push
  rw [trio_scale hp (a.reg.penF d) (b.reg.penF d)]
  unfold Rest.trio
  rw [g, couple_comm, couple_pen h.ne' r.lifts s, abs_of_pos h, couple_comm, KC.smul_def]
  ring

theorem bar_push (d) (u) : bar (push d u) = push d (bar u) := by
  rw [push, push, bar_smul, map_pow, KC.conj_ofK, bar_penF]

theorem push_G (p : Plane) (σ r B : K) {d} (h : 0 < d) :
    push d (G p σ r B) = G p σ (d * r) B :=
  (dilate _ _ _ _ h.ne').symm

theorem R_pos (t : K) : 0 < R t := K.sqrt_pos.mpr (by positivity)

section
variable [LightTheory] {p : Plane} {w} (hp : p.Valid w)
include hp

theorem wave_form {σ r : K} (a : σ = 1 ∨ σ = -1) (h : 0 < r) (B) :
    Form (W p (index σ r B)) :=
  let k := shell hp (r := index σ r B) ⟨a, .zero, le_rfl⟩ (pow_ne_zero _ h.ne')
  ⟨k.prof.reg, k.prof.short, k.light.sym⟩

variable [PlaneTheory] [ElemTheory]

theorem form {σ r : K} (a : σ = 1 ∨ σ = -1) (h : 0 < r) (B) :
    Form (G p σ r B) :=
  (wave _ _ hp h).symm ▸ (wave_form hp a h B).scale _

theorem scale_D [IntegrationTheory] [ProfileTheory] {σ d t : K} (a : σ = 1 ∨ σ = -1)
    (hd : 0 < d) (ht : 0 < t) (B : K) :
    k (d * R t) * k (d * t) * k d *
      (p.rest.trio
        (bar (W p (index σ (d * R t) (t * B))))
        (W p (index (-1) (d * t) (R t * B)))
        (W p (index σ d 0))).re =
      d ^ 7 * D p σ B t := by
  have r := R_pos t
  have v := (PlaneTheory.geometry hp).valid
  have e := trio_push v (form hp a r (t * B)).bar
    (form hp (.inr rfl) ht (R t * B)) (form hp a zero_lt_one 0) hd
  rw [← bar_push, push_G _ _ _ _ hd, push_G _ _ _ _ hd, push_G _ _ _ _ hd, mul_one,
    wave _ _ hp (mul_pos hd r), wave _ _ hp (mul_pos hd ht), wave _ _ hp hd,
    bar_smul, KC.conj_ofK, trio_scale v (wave_form hp a (mul_pos hd r) _).bar.reg
      (wave_form hp (.inr rfl) (mul_pos hd ht) _).reg,
    ← KC.ofK_mul, ← KC.ofK_mul, ← KC.ofK_pow] at e
  simpa only [KC.mul_re, KC.ofK_re, KC.ofK_im, zero_mul, sub_zero] using! congrArg KC.re e

end

section

variable [Request] [Design] [Forecast] {s : Stage} {z : Bond} {t E : ℝ}

theorem k_price [LightTheory] {q m r : K} (h : Bond.Window s q m)
    (hr : 0 < r) (sq : r ^ 2 = q) :
    Price (-s.bandN) (k r) := by
  have l := h.low.sqrt h.pos.le
  rw [← sq, K.sqrt_sq hr.le] at l
  have b : Low 0 (scale r) := by
    simpa using! (l.sqrt hr.le).mul LightTheory.hermite.zero_unit.2
  rw [k, sq]
  simpa using ((Shadows.ofNat 2).price.mul h.price).div b

variable (h : z.Valid s t E)
include h

theorem radii :
    ∃ d p, 0 < d ∧ 0 < p ∧ p ^ 2 < K.real t ∧ d ^ 2 = z.1.q ∧ (d * p) ^ 2 = z.δ ∧ (d * R p) ^ 2 = z.2.q := by
  let d := K.sqrt z.1.q
  let p := K.sqrt (z.δ / z.1.q)
  have r := div_pos h.δ_pos h.pos
  have D : d ^ 2 = z.1.q := K.sq_sqrt h.pos.le
  have P : p ^ 2 = z.δ / z.1.q := K.sq_sqrt r.le
  refine ⟨d, p, K.sqrt_pos.mpr h.pos, K.sqrt_pos.mpr r, P.trans_lt h.ratio, D, ?_, ?_⟩
  · rw [mul_pow, D, P, mul_div_cancel₀ _ h.pos.ne']
  · rw [mul_pow, D, R, K.sq_sqrt (by positivity), P, mul_add, mul_div_cancel₀ _ h.pos.ne', mul_one]
    exact add_sub_cancel ..

variable [PlaneTheory] (hs : s.Valid)
include hs

theorem indices {d p : K} (D : d ^ 2 = z.1.q) (P : (d * p) ^ 2 = z.δ) (Q : (d * R p) ^ 2 = z.2.q) :
    ∃ B, (B = offset s.toPlane ∨ B = -offset s.toPlane) ∧
      index z.1.spin d 0 = level (first s z) 0 ∧
      index z.1.spin (d * R p) (p * B) = level (second s z) 0 ∧
      index (-1) (d * p) (R p * B) = level (diff s z) 0 := by
  have b : s.toPlane.Bounds := PlaneTheory.bounds hs.frame.plane
  have sq : (offset s.toPlane) ^ 2 = s.κ / (-s.c) :=
    K.sq_sqrt (div_pos b.κ_pos (neg_pos.mpr b.c_neg)).le
  have p2 : p ^ 2 = z.δ / z.1.q := by
    rw [mul_pow, D] at P
    exact (eq_div_iff_mul_eq h.pos.ne').mpr (by rwa [mul_comm])
  have e : (z.target s * z.2.q) ^ 2 = (d * R p * (p * offset s.toPlane)) ^ 2 := by
    rw [mul_pow, h.target_sq hs, mul_pow (d * R p), Q, mul_pow, sq, p2]
    have := h.pos₂
    field_simp
  obtain ⟨B, B0, B1⟩ : ∃ B, (B = offset s.toPlane ∨ B = -offset s.toPlane) ∧
      d * R p * (p * B) = z.target s * z.2.q := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with H|H
    · exact ⟨_, .inl rfl, H.symm⟩
    · exact ⟨_, .inr rfl, by rw [mul_neg, mul_neg, ← H]⟩
  refine ⟨B, B0, ?_, ?_, ?_⟩
  · rw [index, mul_zero, D]; rfl
  · rw [index, B1, Q, h.spin]; rfl
  · refine Prod.ext (Prod.ext ?_ P) rfl
    change d * p * (R p * B) = z.target s * z.2.q - 0
    rw [← B1]
    ring

end

variable [ElemTheory] [PlaneTheory] [LightTheory] [Request] [Design] [Forecast]
  [IntegrationTheory] [GenericTheory] [ArcTheory] [FilterTheory] [TransferTheory]
  [ProfileTheory] [GaugeTheory] [ModeTheory] [CombatTheory]

theorem scale_theorem (s : Stage) (hs : s.Valid) : ∃ t, 0 < t ∧ Bond.TrueScale s t := by
  obtain ⟨t, pt, _, low⟩ := threshold hs
  refine ⟨t, pt, ?_⟩
  intro z E _ h
  apply Resonance.scale h hs
  obtain ⟨d, p, hd, hp, r, D, P, Q⟩ := radii h
  obtain ⟨B, b, i, j, l⟩ := indices h hs D P Q
  have eq := scale_D (p := s.toPlane) hs.frame.plane h.fst.spin hd hp B
  rw [i, j, l] at eq
  have ld := h.window₁.low.sqrt h.pos.le
  rw [← D, K.sqrt_sq hd.le] at ld
  intro high
  have a := k_price h.window₁ hd D
  have b' := k_price h.window₂ (mul_pos hd (R_pos p)) Q
  have c := k_price h.window₃ (mul_pos hd hp) P
  apply (ld.pow 7).mul (low p hp.le r B b _ h.fst.spin)
  rw [← eq]
  exact (((b'.mul c).mul a).mul_high high).mono (by eprice [s.weight_pos])

end Ground

theorem provider [ElemTheory] [PlaneTheory] [LightTheory] [IntegrationTheory] [GenericTheory]
    [ArcTheory] [FilterTheory] [TransferTheory] [ProfileTheory] [GaugeTheory] [ModeTheory]
    [CombatTheory] :
    BondScaleTheory :=
  ⟨Ground.scale_theorem⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Det.Lance.provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Lance
