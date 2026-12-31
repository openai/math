module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Data.Bit

/-!
# Artin–Schreier crossing along a held displacement
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly

variable {p : ℕ} [Fact p.Prime] {N L : Type}

/-- Price at displacement `v` from the vertical site. -/
def here (t : ℝ) (v : Plane) (b : ℝ) : Price := (t • Complex.I + v, b)

@[simp] lemma here_snd (t v b) : (here t v b).2 = b := rfl

@[simp] lemma here_zero (t b) : here t 0 b = vert t b := by simp [here, vert]

lemma eval_here (t v b q) : eval (here t v b) q = t*q.im + ⟪v,q⟫ + b := by
  rw [here, eval]
  simp only [inner_add_left, real_inner_smul_left]
  rw [show ⟪Complex.I,q⟫ = q.im by simp]

lemma site_here (a : Apt N) (t v b) : a.site (here t v b).1 = a.atTime t v := by
  simp [Apt.site, Apt.atTime, here]

lemma here_interp (t b v c) (s : ℝ) :
    (1-s) • vert t b + s • here t v c = here t (s • v) ((1-s)*b + s*c) := by
  refine Prod.ext ?_ rfl
  change (1-s) • _ + s • (t • Complex.I + v) = _
  rw [smul_add, ← add_assoc]
  rw [vert]
  dsimp only
  rw [← add_smul, sub_add_cancel, one_smul]
  rfl

namespace Data

open Topology BaseLaw

variable {d : Data p N L} {w : d.W} {t b c s : ℝ} {x : d.Z} {a : Apt N} {v : Plane}

lemma secured_here :
    d.Secured w a x (here t v b) ↔ d.Read w (a.atTime t v) x b := by
  rw [Secured, site_here, here_snd]

/-- If a reading along the path implies a grade beating the endpoint loss
rate (and that endpoint bound), one can cross to the endpoint at zero. -/
lemma crossing_geometry [Law d] {r} (hx : d.Val w t x r) (hr : 0 < r) (b : ℝ)
    (h : ∀ s : ℝ, s ∈ Set.Icc (0:ℝ) 1 → d.Secured w a x (here t (s • v) 0) →
      d.Secured w a x (here t v (-(1-s)*b)) ∧ ∃ c > s*b, d.Val w t x c) :
    d.Secured w a x (here t v 0) := by
  let S := Set.Icc (0:ℝ) 1 ∩ {s | d.Secured w a x (here t (s • v) 0)}
  have hS : IsCompact S :=
    isCompact_Icc.inter_right ((isClosed_secured hx.1 a).preimage <|
      show Continuous (fun s : ℝ => here t (s • v) 0) by unfold here; fun_prop)
  have z : 0 ∈ S := ⟨⟨le_rfl, zero_le_one⟩, by simpa using (hx.mono hr.le).secured a⟩
  obtain ⟨s, ⟨hs, hx'⟩, last⟩ := hS.exists_isMaxOn ⟨_, z⟩ continuousOn_id
  obtain ⟨endpt, c, hc, g⟩ := h s hs hx'
  rcases hs.2.eq_or_lt with rfl | lt
  · simpa using endpt
  have cp : 0 < (1-s)*c + s*(-(1-s)*b) :=
    by nlinarith only [mul_pos (sub_pos.mpr lt) (sub_pos.mpr hc)]
  have cont : Continuous fun r => (1-r)*c + r*(-(1-s)*b) := by fun_prop
  obtain ⟨r, hpr, hr, hr'⟩ := ((cont.continuousWithinAt (x := s) (s := Set.Ioi s) |>.eventually
    (lt_mem_nhds cp)).and (Ioo_mem_nhdsGT lt)).exists
  have hr0 := hs.1.trans hr.le
  have sec := convex_secured hx.1 a (g.secured a) endpt
    (sub_nonneg.mpr hr'.le) hr0 (sub_add_cancel ..)
  rw [here_interp] at sec
  change d.Secured _ _ _ _ at sec
  exact (hr.not_ge (last ⟨⟨hr0, hr'.le⟩, sec.mono hx.1 rfl hpr.le⟩)).elim

variable [Law d] {e : Set L}

lemma holds_path (he : d.Holds w (0,t) e) (hend : d.Holds w (a.atTime t v) e)
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    d.Holds w (a.atTime t (s • v)) e := by
  rw [← site_here _ _ _ ((1-s)*0+s*0), ← here_interp]
  exact Law.convex_holds w a e
    (x := (vert t 0).1) (y := (here t v 0).1)
    (by simpa) (by simpa [site_here]) (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel ..)

lemma Name.rep_natCast (w : d.W) (t : ℝ) (n : ℕ) :
    (n : d.Name w t).Rep w (n : d.Z) := by
  induction n with
  | zero => simpa using rep_zero le_rfl
  | succ _ ih => rw [Nat.cast_succ, Nat.cast_succ]; exact ih.add (rep_one le_rfl)

variable [Nontrivial N]

lemma val_prime : d.Val w t (p : d.Z) (Real.log p) :=
  (Name.rep_natCast w t p).of_grade Name.grade_prime

/-- Artin–Schreier crossing.

`x` is a compact signal with ray on the low side of `b`, agreeing to
positive grade with a bit. The bit is held at endpoint as well.

Assume the octave signal `x^p - x`, whenever read along the path at
intercept zero, has grade at least `s*c`, where `s` is the path parameter
and `c` strictly beats `b`. (To be deduced from having upgraded the low
`c` spectrum of the octave signal.)

Then the octave signal is read at endpoint. -/
lemma crossing (he : d.Holds w (0,t) e) (hl : d.Live w t (d.bit e))
    (hend : d.Holds w (a.atTime t v) e)
    (hb : 0 ≤ b) (bc : b < c) (hc : c ≤ Real.log p)
    (hx : d.Compact w x) (hray : d.Ray w a x (v,-b))
    {r} (hg : d.Val w t (x - d.bit e) r) (hr : 0 < r)
    (h : ∀ s : ℝ, s ∈ Set.Icc (0:ℝ) 1 →
      d.Secured w a (x^p-x) (here t (s • v) 0) → d.Val w t (x^p-x) (s*c)) :
    d.Secured w a (x^p-x) (here t v 0) := by
  have mix {z r} (hez : d.Holds w z e) (hz : d.Read w z (x - d.bit e) r) :
      d.MixedRead w t e z (x - d.bit e) r :=
    ⟨hez, sub_mem hx.mem_mixed mixed_bit, hg.1, hz⟩
  have step {q} (heq : d.Holds w (a.atTime t q) e)
      (hq : d.Secured w a (x - d.bit e) (here t q 0)) :
      d.Secured w a x (here t q 0) ∧ d.Secured w a (x^p-x) (here t q 0) := by
    rw [secured_here] at hq
    have mx := (mix heq hq).add (heq.mixedBit hl)
    rw [sub_add_cancel] at mx
    have pow := mx.pow p
    rw [mul_zero] at pow
    exact ⟨secured_here.mpr mx.read, secured_here.mpr (pow.sub mx).read⟩
  suffices endpt : d.Secured w a (x - d.bit e) (here t v 0) from (step hend endpt).2
  apply crossing_geometry hg hr b
  intro s hs sec
  obtain ⟨sx, sk⟩ := step (holds_path he hend hs) sec
  constructor
  · -- endpoint bound from ray
    have q := sx.along (hx.live t) hray (sub_nonneg.mpr hs.2)
    have eq : here t (s • v) 0 + (1-s) • (v, -b) = here t v (-(1-s)*b) := by
      refine Prod.ext ?_ ?_
      · change t • Complex.I + s • v + (1-s) • v = t • Complex.I + v
        rw [add_assoc, ← add_smul, add_sub_cancel, one_smul]
      · change 0 + (1-s)*(-b) = -(1-s)*b
        rw [zero_add, mul_neg, neg_mul]
    rw [eq, secured_here] at q
    have nonpos := mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sub_nonneg.mpr hs.2)) hb
    exact secured_here.mpr
      ((hx.mixedRead hend q t).sub ((hend.mixedBit hl).mono nonpos)).read
  · rcases hs.1.eq_or_lt with rfl | pos
    · exact ⟨r, by simpa, hg⟩
    -- bootstrap at origin
    have mk := ((hx.pow p).sub hx).mixedRead he (h s hs sk).2 t
    have bound : s*c ≤ Real.log p :=
      (mul_le_of_le_one_left (hb.trans bc.le) hs.2).trans hc
    exact ⟨_, mul_lt_mul_of_pos_left bc pos, hg.1,
      ((mix he hg.2).bootstrap hr hl mk ((val_prime (t := t)).mono bound).2).read⟩

end Data

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly
