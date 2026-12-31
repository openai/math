module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Prize.Colors
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysPanel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice

/-!
# Decoding for symplectic ribbon targets

ADS janchor and jbelt. Use targets given by testing a residual via
the seam symplectic form, still on low coordinates. Also record how to
get back to ribbon entries after paying by a combination of columns.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Prize

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Soft Det
open scoped ZoomCalc.Tablet FastAdd Classical ComplexConjugate

variable [Zoom]

/-! ## Reading an entry -/

def read (a : Soft.Mark) : Ribbon := -spin (Pi.single a 1)

theorem spin_read (a) : spin (read a) = Pi.single a 1 := by
  rw [read, spin_neg, spin_spin, neg_neg]

theorem read_ne (a) : read a ≠ 0 := by
  intro h
  have he := congrFun (spin_read a) a
  rw [h, spin_zero, Pi.zero_apply, Pi.single_eq_same] at he
  exact zero_ne_one he

theorem read_real (a) : conjR (read a) = read a := by
  have h : conjR (Pi.single a 1) = Pi.single a 1 := by
    funext b
    by_cases h : b = a
    · subst b; rw [conjR, Pi.single_eq_same, map_one]
    · rw [conjR, Pi.single_eq_of_ne h, map_zero]
  rw [read, conjR_neg, ← spin_conjR, h]

variable {a : Soft.Mark}

theorem read_van {b : Soft.Mark} (h : b.flip ≠ a) : read a b = 0 := by
  simp [read, spin, Pi.single_eq_of_ne h]

theorem read_price (a) : Price 0 (read a) := by
  refine (price_spin (v := Pi.single a 1) (p := 0) ?_).neg
  intro b
  by_cases h : b = a
  · subst b; rw [Pi.single_eq_same]; exact Price.one
  · rw [Pi.single_eq_of_ne h]; exact Price.zero

variable [Request] [Design] [Forecast]
variable {s : Stage} {G : Rest} {i : Beat} {g : Game} {v y : Ribbon} {p : ℝ}

theorem free_ear (s : Stage) (i) : Free s (ear i) = Free s i :=
  free_neg s i

theorem here_flip (h : Here s g i a) : Here s g i a.flip :=
  ⟨h.1, (free_flip ..).mpr h.2.1, by cases g <;> exact h.2.2⟩

theorem panel_valid [Temper] {l} (h : Panel s G i v) (hi : s.Need l i) :
    Valid s (.layer l) i v :=
  ⟨hi, h.eligible.pad.lifts,
   fun b hb => ⟨by_contradiction fun k => hb (h.low _ k),
     by_contradiction fun k => hb ((keep_eq_iff ..).mp h.eligible.free b k), trivial⟩,
   h.reality⟩

variable [Fourier]

theorem Valid.panel [Temper] (h : Valid s g i v) (hs : s.Valid)
    (hz : Sized s G (ear i) v) :
    Panel s G i v :=
  ⟨h.eligible hs, fun _ ha => h.van fun k => ha k.1, h.reality, hz⟩

theorem pad_read (hs : s.Valid) (ha : a ∈ LowMark s) :
    Pad (freqLow s) (read a) :=
  (pad_single (price_of_mem_low hs ha) 1).spin.neg

theorem valid_read (hs : s.Valid) (hi : Play s g i) (ha : Here s g i a) :
    Valid s g i (read a) where
  play := hi
  lifts := (pad_read hs ha.1).lifts
  support b hb := by
    have e : b.flip = a := by_contradiction fun n => hb (read_van n)
    rw [← b.flip_flip, e]
    exact here_flip ha
  reality _ := read_real a

theorem omega_read [GenericTheory] (hs : s.Valid)
    (hy : Padded y) (ha : a ∈ LowMark s) :
    omega y (read a) = y a := by
  rw [omega, Fourier.ribbon.sum (spool s) hy (pad_read hs ha).spin.padded,
    spin_read, tabInt_single (i := ⟨a, ha⟩)]
  · rw [Pi.single_eq_same, mul_one]
  · intro b hb
    rw [Pi.single_eq_of_ne (fun h => hb (Subtype.ext h)), mul_zero]
  · intro b hb
    rw [spin_read, Pi.single_eq_of_ne (fun h : b = a => hb (h ▸ ha)), mul_zero]

omit [Request] [Design] [Forecast] in
theorem omega_add (hy : Padded y) (hv : Padded v) {w} (hw : Padded w) :
    omega y (v + w) = omega y v + omega y w := by
  have k := Fourier.ribbon
  unfold omega
  rw [spin_add, k.comm hy (hv.spin.add hw.spin), k.add hv.spin hw.spin hy,
    k.comm hy hv.spin, k.comm hy hw.spin]

omit [Request] [Design] [Forecast] in
theorem omega_smul (hy : Padded y) (hv : Padded v) (c : KC) :
    omega y (c • v) = c * omega y v := by
  have k := Fourier.ribbon
  unfold omega
  rw [spin_smul, k.comm hy (hv.spin.smul c), k.smul hv.spin hy c, k.comm hy hv.spin]

omit [Request] [Design] [Forecast] in
theorem omega_smulK (hy : Padded y) (hv : Padded v) (c : K) :
    omega y (c • v) = c • omega y v := by
  have e : c • v = KC.ofK c • v := funext fun _ => KC.smul_def ..
  rw [e, omega_smul hy hv, KC.smul_def]

theorem panel_price [GenericTheory] [Temper] [TemperLaw]
    (hs : s.Valid) (hG : Calm s G) (hi : Tick s i)
    (hy : Padded y) (hf : keep s i y = y)
    (hp : ∀ v, Panel s G i v → Price p (omega y v))
    (ha : a ∈ LowMark s) :
    Price (p - s.fy (s.v 230.20)) (y a) := by
  by_cases h : Free s i a
  swap
  · rw [(keep_eq_iff ..).mp hf a h]; exact Price.zero
  have he : Det.Eligible s (ear i) (read a) := by
    refine ⟨tick_ear hi, rfl, pad_read hs ha, (keep_eq_iff ..).mpr fun b hb => read_van ?_⟩
    intro e
    rw [← e, free_flip] at h
    rw [free_ear] at hb
    exact hb h
  obtain ⟨c, hc, hz⟩ := TemperLaw.resize hs hG he (read_ne a)
  have he' : Det.Eligible s (ear i) (c • read a) :=
    ⟨he.tick, he.pure, he.pad.smulK _, by rw [keep_smulK, he.free]⟩
  have hl : Low (s.fy (s.v 230.20)) c := fun h' =>
    (TemperLaw.size hs hG he' hz).lower
      ((h'.price.smul (read_price a)).mono (add_zero _).ge)

  have k : Panel s G i (c • read a) := by
    refine ⟨he', fun b hb => ?_, fun _ => by rw [conjR_smulK, read_real], hz⟩
    have hh : b.flip ≠ a := fun e => hb (show b.flip ∈ LowMark s by rwa [e])
    rw [Pi.smul_apply, read_van hh, smul_zero]
  have hh := hp _ k
  rw [omega_smulK hy he.pad.padded, omega_read hs hy ha] at hh
  have g := hl.inv.smul hh
  rwa [inv_smul_smul₀ hc.ne', add_comm, ← sub_eq_add_neg] at g

/-! ## Forms from symplectic evaluation -/

theorem Valid.padded (h : Valid s g i v) (hs : s.Valid) : Padded v :=
  (h.eligible hs).pad.padded

variable {D R B S : Type} [Reps D R] [Reps B S] {U : Set D}

theorem lifts_omega (hs : s.Valid) {y v : D → Ribbon} (hy : Rows y U) (hv : Rows v U)
    {i : D → Beat} (ky : ∀ d ∈ U, Padded (y d)) (kv : ∀ d ∈ U, Valid s g (i d) (v d)) :
    LiftsOn (fun d => omega (y d) (v d)) U :=
  (Fourier.ribbon.lifts hv.spin hy
    (fun d hd => ((kv d hd).eligible hs).pad.spin) ky).congr
      (fun d hd => Fourier.ribbon.comm ((kv d hd).padded hs).spin (ky d hd))

def scaled (u : K) (y : Beat → Ribbon) : CForm :=
  fun i v => u • omega (y i) v

theorem scaled_forms (hs : s.Valid) (u) {z : B → Beat → Ribbon}
    (hz : Rows (fun a : B × Beat => z a.1 a.2) Set.univ)
    (kz : ∀ b i, Play s g i → Padded (z b i)) :
    CForms s g (fun b => scaled u (z b)) where
  add b _ _ _ h k := by
    unfold scaled
    rw [omega_add (kz b _ h.play) (h.padded hs) (k.padded hs), smul_add]
  smul b _ _ h _ _ := by
    unfold scaled
    rw [omega_smul (kz b _ h.play) (h.padded hs), mul_smul_comm]
  lifts hb hi hv h := (LiftsOn.const _).smul (lifts_omega hs (hz.pull (hb.pair hi) (fun _ _ => trivial))
    hv (fun d hd => kz _ _ (h d hd).play) h)

theorem scaled_target (hs : s.Valid) (u) {z : Beat → Ribbon} (hz : Rows z Set.univ)
    (kz : ∀ i, Play s g i → Padded (z i)) : CTarget s g (scaled u z) :=
  scaled_forms hs u (hz.pull LiftsOn.id.snd (fun _ _ => trivial)) (fun _ => kz)

theorem omega_im (hs : s.Valid) (hy : Padded y)
    (hr : conjR y = y) (hv : Valid s g 0 v) : (omega y v).im = 0 := by
  suffices h : conj (omega y v) = omega y v from
    neg_eq_self.mp ((KC.conj_im _).symm.trans (congrArg KC.im h))
  rw [omega, Fourier.ribbon.sum (spool s) hy (hv.padded hs).spin, conj_integralZ]
  · have e : conjR (spin v) = spin v := by rw [← spin_conjR, hv.reality rfl]
    exact tabInt_congr fun a => by
      rw [map_mul, show conj (y a) = _ from congrFun hr _, show conj (spin v a) = _ from congrFun e _]
  · intro a ha
    simp [spin, hv.van (a := a.flip) (fun h => ha h.1)]

/-! ## Tanner problem, with price rescaling

Columns here are normalized; the target is stated at actual scale.
-/

variable [GenericTheory] [Temper]

/-- Normalization divisor for a layer. -/
def divideBy (s : Stage) (l : ℕ) : K := mon (s.digit l) * s.n

omit [GenericTheory] [Fourier] [Temper] in
theorem exact_divideBy (s : Stage) (l) :
    ExactPrice (s.digit l - s.bandN) (divideBy s l) :=
  (ExactPrice.mon _).mul (by rw [Params.n, Params.fy, mul_neg]; exact ExactPrice.mon _)

variable [Tabular B] [TemperLaw] [IntegrationTheory] [TableTheory]

theorem layer_decode {l} {c : B → CForm} (h : CRich s G (.layer l) c)
    {z : Beat → Ribbon} (hz : Rows z Set.univ)
    (kz : ∀ i, s.Need l i → Padded (z i))
    (hr : conjR (z 0) = z 0)
    (hp : ∀ i v, s.Need l i → Panel s G i v →
      Price (s.digit l - 0.89 * repFee s) (omega (z i) v)) :
    ∃ d, Lifts d ∧ ∀ i v, s.Need l i → Panel s G i v →
      Price (s.digit l - 0.6 * repFee s)
        (divideBy s l • (if i = 0 then KC.ofK (prize c d i v).re else prize c d i v) -
          omega (z i) v) := by
  have hy := scaled_target (g := .layer l) h.stage (divideBy s l)⁻¹ hz kz
  have hd := exact_divideBy s l
  obtain ⟨d, ld, k⟩ := h.decode hy
    (fun _ hv => by rw [scaled, KC.smul_im, omega_im h.stage (kz _ hv.play) hr hv, mul_zero])
    (fun i v hv hw => (hd.low.inv.smul (hp i v hv.play (hv.panel h.stage hw))).re.mono (by
      eprice [s.weight_pos]))

  refine ⟨d, ld, fun i v hi hv => ?_⟩
  have a := hd.price.smul (k i v (panel_valid hv hi) hv.sized)
  rw [scaled, smul_sub, smul_inv_smul₀ hd.low.ne_zero] at a
  exact a.mono (by eprice [s.weight_pos])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Prize
