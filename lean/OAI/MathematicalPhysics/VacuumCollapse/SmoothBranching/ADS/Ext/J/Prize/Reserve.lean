module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Prize.Ribbon
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice

/-!
# Reserve adjustments

ADS janchor and jbelt. Specialize the real decoding estimates to
Reserve. The columns realize a large normalization; there is substantial
room to pay low residual costs. Here we assume the detection bounds on
the tested columns at that normalization.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Prize

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Soft Det
open scoped ZoomCalc.Tablet FastAdd Classical ComplexConjugate

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {G : Rest} {z : Zed}

/-! ## Prices of the scales -/

theorem price_tScale (hs : s.Valid) (n : ℕ) :
    Price (-s.bandN - n * ((-s.bandN + s.fy s.geom)/2)) (tScale s n) := by
  have hn : Price (-s.bandN) s.n := by
    rw [Params.n, Params.fy, mul_neg]
    exact Price.mon _
  exact hn.div (hs.scale_low.pow n)

theorem low_tScale (hs : s.Valid) (n : ℕ) :
    Low (-s.bandN - n * ((-s.bandN - s.fy s.geom)/2)) (tScale s n) := by
  have hn : Low (-s.bandN) s.n := by
    rw [Params.n, Params.fy, mul_neg]
    exact (ExactPrice.mon _).low
  exact hn.div (hs.scale_price.pow n) (pow_ne_zero n hs.scale_pos.ne')

theorem price_rScale (hs : s.Valid) :
    Price (-s.ny (s.v 230.456)) (rScale s) := by
  refine ((price_tScale hs 5).mul ((Price.mon _).pow _)).mono ?_
  rw [Nat.cast_sub (show 1 ≤ s.L by eprice [])]
  eprice [s.weight_pos]

theorem low_rScale (hs : s.Valid) :
    Low (-s.ny (s.v 230.455)) (rScale s) := by
  refine ((low_tScale hs 5).mul ((ExactPrice.mon _).low.pow _)).mono ?_
  rw [Nat.cast_sub (show 1 ≤ s.L by eprice [])]
  eprice [s.weight_pos]

/-! ## Symmetries -/

omit [Request] [Design] [Forecast] in
theorem rev_iff (v : Ribbon) :
    revR v = v ↔ ∀ a, a.key < 0 → v a = 0 := by
  constructor
  · intro h a ha
    apply neg_eq_self.mp
    simpa only [revR, ite_eq_left (show a.key.val < 0 from ha)] using congrFun h a
  · intro h
    funext a
    unfold revR
    split
    · rw [h a ‹_›, neg_zero]
    · rfl

omit [Request] [Design] [Forecast] in
theorem im_zero {v : Ribbon} (h : conjR v = v) (a) : (v a).im = 0 :=
  neg_eq_self.mp ((KC.conj_im _).symm.trans (congrArg KC.im (congrFun h a)))

structure ReserveOK (s : Stage) (y : Ribbon) : Prop where
  padded : Padded y
  free : keep s 0 y = y
  real : conjR y = y
  rev : revR y = y

theorem ReserveOK.zero (s : Stage) : ReserveOK s 0 :=
  ⟨.zero, keep_zero .., conjR_zero, revR_zero⟩

theorem ReserveOK.van {y} (h : ReserveOK s y) {a : Soft.Mark}
    (ha : a ∈ LowMark s) (hz : z < |a.key|) (hn : ¬Here s (.reserve z) 0 a) :
    y a = 0 := by
  rcases lt_or_ge a.key 0 with hh|hh
  · exact (rev_iff _).mp h.rev a hh
  · rw [abs_of_nonneg hh] at hz
    exact (keep_eq_iff ..).mp h.free a fun k =>
      hn ⟨ha, by rw [ear_zero]; exact k, hh, hz⟩

theorem Valid.reserve_ok [Fourier] {v}
    (hv : Valid s (.reserve z) 0 v) (hs : s.Valid) : ReserveOK s v where
  padded := hv.padded hs
  free := by rw [← ear_zero]; exact (hv.eligible hs).free
  real := hv.reality rfl
  rev := (rev_iff _).mpr fun _ ha => hv.van fun hh => ha.not_ge hh.2.2.1

/-! ## Tested values -/

def factor (s : Stage) (j : ℝ) : K := (mon j * rScale s)⁻¹

def tested (s : Stage) (j : ℝ) (y : Ribbon) : Form :=
  realForm (scaled (factor s j) (fun _ => y))

variable {j : ℝ} {y : Ribbon} {a : Soft.Mark}
variable {B S : Type} [Reps B S] {c : B → Ribbon}

theorem factor_ne (hs : s.Valid) (j) : factor s j ≠ 0 :=
  inv_ne_zero (mul_ne_zero (mon_pos j).ne' (rScale_pos hs).ne')

variable [Fourier]

theorem target (hs : s.Valid) (hy : Padded y) :
    Target s (.reserve z) (tested s j y) := by
  obtain ⟨b, h⟩ := hy
  exact (scaled_target hs _ (Rows.rconst h.lifts) (fun _ _ => h.padded)).real

theorem tested_forms (hs : s.Valid) (hc : Rows c Set.univ) (kc : ∀ b, Padded (c b)) :
    Forms s (.reserve z) (fun b => tested s j (c b)) where
  add b := (target hs (kc b)).add ()
  smul b := (target hs (kc b)).smul ()
  lifts hb _ hv kv :=
    ((LiftsOn.const _).smul (lifts_omega hs (hc.pull hb (fun _ _ => trivial))
      hv (fun _ _ => kc _) kv)).re

theorem target_price [Temper] [TemperLaw]
    (hs : s.Valid) (hG : Calm s G) (hy : Padded y) {p} (hp : Price p y) :
    AtMost s G (.reserve z) (p-j) (tested s j y) := by
  intro i v hv hz
  have he := hv.eligible hs
  have ht := (TemperLaw.size hs hG he hz).price
  rw [tested, realForm, scaled, omega, Fourier.ribbon.comm hy (hv.padded hs).spin]
  have hd := Fourier.ribbon.price (by eprice [s.weight_pos]) he.pad.spin hy (price_spin ht) hp
  exact (((ExactPrice.mon j).low.mul (low_rScale hs)).inv.smul hd).re.mono
    (by eprice [s.weight_pos])

variable [GenericTheory]

theorem tested_read (hs : s.Valid) (hy : Padded y) (ha : a ∈ LowMark s) (j) :
    tested s j y 0 (read a) = factor s j * (y a).re := by
  rw [tested, realForm, scaled, omega_read hs hy ha, KC.smul_re]

variable [Tabular B]

theorem entry_payment (hs : s.Valid) (hy : ReserveOK s y) (hc : ∀ b, ReserveOK s (c b))
    {x} (h : ∀ v, Valid s (.reserve z) 0 v →
      payment (fun b => tested s j (c b)) x 0 v = tested s j y 0 v)
    (ha : a ∈ LowMark s) (hz : z < |a.key|) :
    (∫ᶻ b, x b • c b a ∂tabZ B) = y a := by
  by_cases hh : Here s (.reserve z) 0 a
  swap
  · rw [hy.van ha hz hh]
    exact tabInt_zero fun b => by rw [(hc b).van ha hz hh, smul_zero]
  apply KC.ext
  · have k := h _ (valid_read hs rfl hh)
    rw [payment, tested_read hs hy.padded ha] at k
    rw [re_integralZ]
    apply mul_left_cancel₀ (factor_ne hs j)
    rw [← integralZ_const_mul, ← k]
    exact tabInt_congr fun b => by
      rw [tested_read hs (hc b).padded ha, KC.smul_re, mul_left_comm]
  · rw [im_integralZ, im_zero hy.real]
    exact tabInt_zero fun b => by rw [KC.smul_im, im_zero (hc b).real, mul_zero]

/-! ## Adjustments -/

variable [Temper] [TemperLaw] [IntegrationTheory] [TableTheory]

theorem reserve_adjust (h : Rich s G (.reserve z) (fun b => tested s j (c b)))
    (hc : ∀ b, ReserveOK s (c b))
    (hy : ReserveOK s y) {p} (hp : Price p y) :
    ∃ x : B → K, Lifts x ∧ Price (p-j) x ∧ ∀ a ∈ LowMark s, z < |a.key| →
      (∫ᶻ b, x b • c b a ∂tabZ B) = y a := by
  obtain ⟨x, lx, kx, e⟩ := h.decode (target (j := j) h.stage hy.padded)
    (target_price h.stage h.calm hy.padded hp)
  exact ⟨x, lx, kx.mono (by eprice [s.weight_pos]), fun _ => entry_payment h.stage hy hc (e 0)⟩

theorem reserve_jitter (h : Rich s G (.reserve z) (fun b => tested s j (c b)))
    (hc : ∀ b, ReserveOK s (c b)) :
    ∃ x : B → K, Lifts x ∧ (∀ b, Price (s.ny (s.v 230.214)) (|x b| - 1)) ∧
      ∀ a ∈ LowMark s, z < |a.key| → (∫ᶻ b, x b • c b a ∂tabZ B) = 0 := by
  obtain ⟨x, lx, kx, e⟩ := h.jitter
  refine ⟨x, lx, fun b => (kx b).mono (by eprice [s.weight_pos]),
    fun _ ha hz => entry_payment (j := j) h.stage (.zero s) hc ?_ ha hz⟩

  intro v hv
  have k := Fourier.ribbon.smul Padded.zero (hv.padded h.stage).spin 0
  rw [smul_zero, zero_mul] at k
  rw [e _ _ hv, tested, realForm, scaled, omega, k, smul_zero, KC.zero_re]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Prize
