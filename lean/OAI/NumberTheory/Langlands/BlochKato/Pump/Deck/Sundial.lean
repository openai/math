module

public import OAI.NumberTheory.Langlands.BlochKato.Pump.Deck.Iris
public import OAI.NumberTheory.Langlands.BlochKato.Shade
public import OAI.NumberTheory.Langlands.BlochKato.Radar.Blend
public import OAI.NumberTheory.Langlands.BlochKato.Pump.Deck.Ledger
public import OAI.NumberTheory.Langlands.BlochKato.Surface.Slot
import Mathlib.Tactic.LinearCombination

/-!
# The global sundial

Aperture-scale shade: ordinary lens isometry if slopes are small,
and release estimate at a bounded score depth.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Section Section.Fam

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {F : Fam B.D}

namespace Deck

variable (D : Deck F)

variable [F.Sound] [ChargeAPI] {i : Bool} {d : B.D}

theorem lens_concave (hd : 0 ≤ d) (hm : 0 < B.D.deg d i)
    (p : (D.lens i d).Room) : GeoConcaveOn (D.g F.free i).dom
      (fun Z => D.g F.free i Z + B.D.deg d i * (D.lens i d).J Z p) := by
  revert p; rw [D.lens_eq hd hm]
  intro p
  have h := F.ord.concave (D.phys_nn hd) F.free i p
  refine ⟨h.1, ?_⟩
  intro X hx Y hy t ht ht'
  simp only [g_eq, ← D.deg_u d i]
  have := D.pos
  linear_combination D.u * h.2 hx hy ht ht'

variable [Scope.SunAPI] {D} {X Y : Score2 F.Generic} {k u : ℝ}

omit [ChargeAPI] [Scope.SunAPI] in
private lemma small {a b : ℝ} (h : ∀ t : ℝ, 0 < t → t ≤ 1 → a ≤ t * b) : a ≤ 0 := by
  by_contra! ha
  have hb := h 1 one_pos le_rfl
  rw [one_mul] at hb
  have bp := ha.trans_le hb
  have := h (a/2/b) (by positivity) ((div_le_one bp).mpr (by linarith))
  rw [div_mul_cancel₀ _ bp.ne'] at this
  linarith

/-- Shade controls generic separation up to slope costs. -/
theorem Fit.shade_le (hx : D.Fit X k) (hy : D.Fit Y k)
    (hd : 0 ≤ d) (hm : 0 < B.D.deg d i) (hu : 0 ≤ u) :
    B.D.deg d i * (u * dist X Y^2 - shade (D.lens i d) X Y u)
      ≤ 4 * k * dist X Y := by
  have sf := (D.window i d).sf
  rw [← sub_nonpos]
  apply small (b := B.D.deg d i * u * dist X Y^2)
  intro t ht h1
  apply le_of_mul_le_mul_left _ ht
  have ht' := sub_nonneg.mpr h1
  have cg := D.lens_concave hd hm (sunspot (D.lens i d) Y u)
  have a := cg.2 (hy.mem i) (hx.mem i) ht.le h1
  have b := (hy i).le (cg.1 (hy.mem i) (hx.mem i) ht.le h1)
  rw [dist_comm, dist_interp_left _ _ ht.le h1, dist_comm Y] at b
  have c := (hx i).le (hy.mem i)
  have p := sf.shade_nn (interp Y X t) Y hu
  have q : shade (D.lens i d) Y Y u ≤ 0 := by simpa using sf.shade_le Y Y hu
  have r := dist_interp_sq_le Y X 0 ht.le h1
  rw [dist_comm Y X] at r
  unfold shade at p q ⊢
  linear_combination 2*a + 2*b + 2*t*c +
    B.D.deg d i * (p + (1-t)*q + u*r)

/-- For bounded scores a short shade is controlled by view distance. -/
theorem Fine.shade_view (hx : D.Fine X k) (hy : D.Fine Y k)
    (hu : 0 < u) (hk : 8*k*u ≤ 1) (i d) :
    shade (D.lens i d) X Y u ≤ u * (4 * dist (D.view i d X) (D.view i d Y)^2) := by
  let t := 2*u
  have ht : 0 < t := by unfold t; positivity
  have rng {Z} (hz : D.Fine Z k) : (dilate t Z).InRange (t*(-k)) (t*k) := by
    have r := Z.toScore.grid.realizes_constant
    have sc (a : ℝ) : ((Score.constant a : Score F.Generic).scale t) = Score.constant (t*a) :=
      ((r a).scale ht.le).eq_of (r _) (fun _ => rfl)
    rw [Score2.dilate_eq, Score.InRange, ← sc, ← sc]
    exact ⟨Score.scale_mono hz.range.1 _, Score.scale_mono hz.range.2 _⟩
  have h := (D.window i d).depth.sun_le 1 _ _ (rng hx).1 (rng hx).2 (rng hy).1 (rng hy).2
  have dd Z : D.view i d (dilate t Z) = dilate t (D.view i d Z) := by
    rw [Score2.dilate_eq, Score2.dilate_eq, D.view_scale]
  change (1-_) * dist (sunspot _ X t) (sunspot _ Y t)^2 ≤
    1 * dist (D.view i d (dilate t X)) (D.view i d (dilate t Y))^2 at h
  rw [dd, dd, beam_sq _ _ _ ht] at h
  rw [dist_dilate _ _ ht.le] at h

  have sh := (D.window i d).sf.shade_half X Y ht
  rw [show t/2 = u by unfold t; ring] at sh
  apply sh.trans
  apply le_of_mul_le_mul_left _ ht
  have b := beam_nn (D.lens i d) X Y t
  dsimp [t] at *
  linear_combination 2*h + (2*u)^2*beam (D.lens i d) X Y (2*u)*hk

end Deck
end OAI.NumberTheory.Langlands.BlochKato.Pump

/-!
## Ordinary arc

Treat axis-ribbon or relative-slot phase blending in calibrated units.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Section Section.Fam

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {F : Fam B.D}

namespace Deck

variable (D : Deck F)

open _root_.MeasureTheory

variable {Ω : Type} [MeasurableSpace Ω]

/-- Ordinary ribbon of observations; weights and depths in calibrated units.
The two instances are short relative arcs and axis primes. -/
structure Arc (g : Ω → Gauge F) (μ : Measure Ω) (k : Ω → ℝ)
    (i : Bool) (d : B.D) (f : Ω → ℝ) : Prop where
  sees : Scope.Recorded (fun z => (g z).scope) μ
  d_nn : 0 ≤ d
  f_nn (z) : 0 ≤ f z
  k_nn (z) : 0 ≤ k z
  total : (∫ z, k z * f z ∂μ) = B.D.deg d i
  weight : Integrable (fun z => k z * f z) μ
  mix : Radar.Blend g μ k i (D.phys d) (fun z => D.u⁻¹ * f z)

variable {D} {g : Ω → Gauge F} {μ : Measure Ω} {k : Ω → ℝ}
    {i : Bool} {d : B.D} {f : Ω → ℝ} (a : D.Arc g μ k i d f)
    (X Y : Score2 F.Generic) {u t : ℝ}

namespace Arc

include a

theorem nonneg : 0 ≤ B.D.deg d i := by
  rw [← a.total]
  exact integral_nonneg fun z => mul_nonneg (a.k_nn z) (a.f_nn z)

theorem tint (hu : 0 ≤ u) :
    Integrable (fun z => k z * D.tintSq (g z).scope X Y (f z * u)) μ ∧
    (∫ z, k z * D.tintSq (g z).scope X Y (f z * u) ∂μ) =
      B.D.deg d i * shade (D.lens i d) X Y u := by
  have eq z : k z * D.tintSq (g z).scope X Y (f z * u) =
      k z * f z * (u * (dist X 0^2 + dist Y 0^2)) -
        2*D.u * (k z * (g z).scope.J X ((g z).scope.sun
          (dilate (D.u⁻¹ * f z) (dilate u Y)))) := by
    rw [tintSq_eq, sunspot, dilate_dilate Y (mul_nonneg D.upos.le (a.f_nn z)) hu,
      mul_assoc D.u⁻¹]
    ring
  simp only [eq]
  refine ⟨(a.weight.mul_const _).sub ((a.mix.integrable ..).const_mul _), ?_⟩
  rw [integral_sub (a.weight.mul_const _) ((a.mix.integrable ..).const_mul _),
      integral_mul_const, a.total, integral_const_mul, ← a.mix.val]
  rw [mul_assoc 2, ← mul_assoc D.u, D.deg_u]
  rcases a.nonneg.eq_or_lt with h|h
  · rw [← h]; ring
  rw [D.lens_eq a.d_nn h, shade, sunspot]; ring

variable [F.Sound] [ChargeAPI] [Scope.SunAPI] {X Y}

theorem haze_cost (hu : 0 ≤ u) {c} (hx : D.Fit X c) (hy : D.Fit Y c) :
    Integrable (fun z => k z * D.haze (g z).scope X Y (f z * u)) μ ∧
    (∫ z, k z * D.haze (g z).scope X Y (f z * u) ∂μ) ≤ 4*c*dist X Y := by
  obtain ⟨hi, eq⟩ := a.tint X Y hu
  have ar z : k z * D.haze (g z).scope X Y (f z * u) =
      k z * f z * (u * dist X Y^2) - k z * D.tintSq (g z).scope X Y (f z * u) := by
    unfold haze; ring
  simp only [ar]
  refine ⟨(a.weight.mul_const _).sub hi, ?_⟩
  rw [integral_sub (a.weight.mul_const _) hi, integral_mul_const, a.total, eq, ← mul_sub]
  rcases a.nonneg.eq_or_lt with h|h
  · rw [← h, zero_mul]; have := hx.nonneg; positivity
  exact hx.shade_le hy a.d_nn h hu

variable [Scope.MeasAPI]

/-- Ordinary lens isometry. -/
theorem loss {s : Scale}
    (hx : D.Fit X (s (-4000))) (hy : D.Fit Y (s (-4000))) (hdist : s.Cap 3 (dist X Y))
    (ht : 0 < t) (small : ∀ z, f z ≤ s 1 * t) (mass : s (-1) ≤ B.D.deg d i) :
    (∫ z, k z * f z * (dist X Y^2 - D.flash (g z).scope X Y t) ∂μ)
      ≤ B.D.deg d i * s (-10) := by
  obtain ⟨hi, hc⟩ := a.haze_cost (s.nn (-31)) hx hy
  let loss z := k z * f z * (dist X Y^2 - D.flash (g z).scope X Y t)
  have hint : Integrable loss μ := by
    simp only [loss, mul_sub]
    exact (a.weight.mul_const _).sub (D.int_flash X Y a.sees ht a.weight)
  have cmp := integral_mono
    ((hint.sub' (a.weight.mul_const (s (-20)))).const_mul (s (-31))) hi
    (fun z => by
      dsimp only [loss]
      have sm : f z * s (-31) ≤ s (-30)*t := by
        apply (mul_le_mul_of_nonneg_right (small z) (s.nn (-31))).trans
        rw [mul_right_comm, s.mul]
        exact le_rfl
      have := a.k_nn z
      linear_combination k z *
        D.melt (a.sees.valid z) hdist ht (mul_nonneg (a.f_nn z) (s.nn _)) sm)
  rw [integral_const_mul, integral_sub hint (a.weight.mul_const _), integral_mul_const, a.total] at cmp
  have e := s.peel le_rfl (cmp.trans (hc.trans
    ((((s.const 4).mul (s.cap _)).mul hdist)).le)) (-21)
  have slack : s (-21) ≤ B.D.deg d i * s (-20) := by
    rw [show (-21 : ℤ) = -1 + -20 from rfl, ← s.mul]
    exact mul_le_mul_of_nonneg_right mass (s.nn _)
  change (∫ z, loss z ∂μ) ≤ _
  have := a.nonneg
  linear_combination e + slack + B.D.deg d i * (s.two.mul (s.cap (-20))).atMost (-10)

theorem release {c} (hc : 0 < c) (hx : D.Fine X c) (hy : D.Fine Y c)
    (ht : 0 < t) (deep : ∀ z, 0 < f z → 8*c*t ≤ f z) :
    (∫ z, k z * f z * D.flash (g z).scope X Y t ∂μ)
      ≤ 4 * B.D.deg d i * dist (D.view i d X) (D.view i d Y)^2 := by
  let u := (8*c)⁻¹
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨hi, eq⟩ := a.tint X Y hu.le
  apply le_of_mul_le_mul_left _ hu
  rw [← integral_const_mul]
  apply (integral_mono ((D.int_flash X Y a.sees ht a.weight).const_mul _) hi (fun z => ?_)).trans
  · rw [eq]
    have sh := hx.shade_view hy hu mul_inv_le_one i d
    have := a.nonneg
    linear_combination B.D.deg d i * sh
  dsimp only
  have cmp : f z * u * D.flash (g z).scope X Y t ≤ D.tintSq (g z).scope X Y (f z*u) := by
    rcases (a.f_nn z).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
      exact D.tintSq_nn X Y (a.sees.valid z) le_rfl
    apply D.le_tintSq X Y (a.sees.valid z) ht
    rw [show f z * u = f z / (8*c) by rw [div_eq_mul_inv]]
    rw [le_div_iff₀' (by positivity)]
    exact deep z h
  have := a.k_nn z
  linear_combination k z * cmp

end Arc
end Deck
end OAI.NumberTheory.Langlands.BlochKato.Pump

/-!
## Ordinary arcs at both kinds of slots
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Section Section.Fam

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {F : Fam B.D}

namespace Deck

open Analysis.Langlands

variable (D : Deck F)

open _root_.MeasureTheory

def stripe (B : Surface G) (i : Bool) (p : Nat.Primes) := B.axis i (B.prime p (Mask.const 1))

theorem stripe_deg (i p) : B.D.deg (stripe B i p) = wp i (logPrime p) 0 := by
  simp [stripe, B.mass_prime]

variable {D} [F.Sound] [ChargeAPI] [Radar.BlendAPI]

theorem Valid.rel_arc (h : D.Valid) {f : Age G} (hf : 0 ≤ f) (hw : Surface.Short f) (i) :
    D.Arc D.radar.rel (TimeGroup.kappa G) (fun z => if i then Age.u z else 1)
      i (B.rel f) f where
  sees := h.rel_laws.recorded
  d_nn := B.rel_nonneg.mpr hf
  f_nn z := hf z
  k_nn z := by split <;> [exact (Age.u_pos z).le; exact zero_le_one]
  total := by cases i <;> simp <;> rfl
  weight := by
    cases i
    · simpa using f.integrable
    · exact f.integrable_u
  mix := by
    obtain ⟨a, b, _, w⟩ := hw
    rw [phys_eq, ← map_smul]
    exact h.toCore.blend.rel i (smul_nonneg D.upos.le hf)
      ((w.compact (Metric.isBounded_Icc a b)).smul _)

theorem Valid.axis_arc (h : D.Valid) {p} (hp : p ∈ B.good) (i) :
    D.Arc (D.radar.axis i p) (phaseMeasure G p) (fun _ => 1)
      i (stripe B i p) (fun _ => 1) where
  sees := (h.axis_laws i hp).recorded
  d_nn := (Surface.Slot.axis i hp (Mask.const.nonneg zero_le_one)).nonneg
  f_nn _ := zero_le_one
  k_nn _ := zero_le_one
  total := by simp [stripe_deg]
  weight := integrable_const _
  mix := by
    rw [phys_eq, stripe, ← map_smul, ← map_smul]
    exact h.toCore.blend.axis i hp (smul_nonneg D.upos.le (Mask.const.nonneg zero_le_one))

end Deck
end OAI.NumberTheory.Langlands.BlochKato.Pump
