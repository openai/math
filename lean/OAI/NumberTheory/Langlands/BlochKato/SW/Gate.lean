module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Verse
import OAI.NumberTheory.Langlands.BlochKato.SW.Paint
import OAI.NumberTheory.Langlands.PhaseUnfold

/-!
# Unfolding active legs

The live event as seen from a shifted leg is a simple gate: mask and
membership in a translated interval-condition. We unfold against this
gate with either one of the two axes retained.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter
open scoped Classical Topology
open Test
open TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {R A : Type} {d : Knobs B} {g : Layout d.input R A} {W : Wave B} {p : B.C.split} {c : Clip R A}

abbrev Wave.Stage (W : Wave B) (p : Nat.Primes) (i : W.I) :=
  Phase (B.C.G (W.k i)) p

abbrev Wave.phase (W : Wave B) (p : Nat.Primes) (i : W.I) :=
  phaseMeasure (B.C.G (W.k i)) p

lemma Wave.mask_add (j k i) (z : W.Ray p i) :
    Patch.rel.Mask (W.pull (.leg (j+k)) i z) ↔ Patch.rel.Mask (W.pull (.leg j) i z) := by
  change B.C.paint (B.C.blur _ (B.C.leg _ (j+k) z)).2 = 1 ↔
    B.C.paint (B.C.blur _ (B.C.leg _ j z)).2 = 1
  simp [B.C.leg_add_right _ j k z,B.C.paint_flag _ _ p.prop]

lemma Wave.pitch_add (j k i) (z : W.Ray p i) :
    W.pitch (.leg (j+k)) i z = W.pitch (.leg j) i z + k * logPrime p := by
  change (phaseLeg _ _ z).1.toAdd = (phaseLeg _ _ z).1.toAdd + _
  rw [phaseLeg_time,phaseLeg_time, Int.cast_add]; ring

lemma preserving_pitch (e : Side) : MeasurePreserving e.pitch volume volume := by
  cases e
  · exact Measure.measurePreserving_neg volume
  · exact .id _

section
variable (g) (p) (c)

def jump (k : ℤ) (y : ℝ) :=
  c.move.side.pitch (y / g.s.X - k * g.q p)

@[fun_prop] lemma continuous_jump (k) : Continuous (jump g p c k) := by
  unfold jump
  cases c.move.side <;> unfold Side.pitch <;> fun_prop

variable (W)

def gate (k : ℤ) (i : W.I) : Set (W.X .rel i) :=
  {x | jump g p c k (Patch.rel.y x) ∈ c.region ∧ Patch.rel.Mask x}

end

lemma live_gate (j k i) (z : W.Ray p i) :
    z ∈ live g W p c j i ↔ W.pull (.leg (j+k)) i z ∈ gate g W p c k i := by
  change _ ∧ _ ↔ jump g p c k (W.pitch (.leg (j+k)) i z) ∈ c.region ∧ _
  rw [W.mask_add,W.pitch_add,and_comm,jump,add_div,
    mul_div_assoc, show logPrime p / g.s.X = g.q p from rfl, add_sub_cancel_right,
    ← pitch_coord g.s c.move.side,pitch_pitch]

namespace Window

open MeasureTheory.Langlands

variable (h : Window c)
include h

lemma lt_top : volume c.region < ⊤ := by
  obtain ⟨b,hb⟩ := h.bound
  exact (measure_mono (t:=Set.Icc (-b) b) (fun x hx => abs_le.mp (hb _ hx))).trans_lt
    measure_Icc_lt_top

lemma measurable_gate (k i) : MeasurableSet (gate g W p c k i) :=
  (((continuous_jump g p c k).measurable.comp Patch.rel.measurable_y) h.measurable).inter
    Patch.rel.measurable_mask

lemma volume_jump (k) (hx : 0 < g.s.X) :
    volume (jump g p c k ⁻¹' c.region) = ENNReal.ofReal g.s.X * volume c.region := by
  let u := fun y => c.move.side.pitch (y - k * g.q p)
  have m : MeasurePreserving u volume volume :=
    (preserving_pitch c.move.side).comp (measurePreserving_sub_right volume _)
  unfold jump
  simp only [div_eq_mul_inv]
  change volume ((· * g.s.X⁻¹) ⁻¹' (u ⁻¹' c.region)) = _
  rw [Real.volume_preimage_mul_right (inv_ne_zero hx.ne'),inv_inv,abs_of_pos hx,
    m.measure_preimage h.measurable.nullMeasurableSet]

lemma measure_gate (k i) (hx : 0 < g.s.X) :
    W.μ .rel i (gate g W p c k i) =
      (ENNReal.ofReal g.s.X * volume c.region) *
      haarProb B.C.base.G {x | B.C.paint x = 1} := by
  have e : gate g W p c k i =
      (Multiplicative.toAdd ⁻¹' (jump g p c k ⁻¹' c.region)) ×ˢ
      (B.C.tr _ ⁻¹' {x | B.C.paint x = 1}) := rfl
  rw [e]
  change (volume.prod (haarProb _)) _ = _
  rw [Measure.prod_prod,
    preserving_toAdd.measure_preimage
      ((continuous_jump ..).measurable h.measurable).nullMeasurableSet,
    h.volume_jump k hx, (haarProb_preserving _ (B.C.tr_surjective _)).measure_preimage
      (clopen_paint B.C 1).isClosed.measurableSet.nullMeasurableSet]

lemma finite_gate (k i) (hx : 0 < g.s.X) :
    W.μ .rel i (gate g W p c k i) < ⊤ := by
  rw [h.measure_gate k i hx]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.lt_top) (measure_lt_top ..)

lemma real_gate (k i) (s : g.s.Good d.input.J) :
    (W.μ .rel i).real (gate g W p c k i) = g.s.L * c.length := by
  have j : (B.C.mask.d : ℝ) ≠ 0 := by exact_mod_cast B.C.mask.d_pos.ne'
  rw [measureReal_def,h.measure_gate k i s.X_pos,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal s.X_pos.le,s.XL, ← measureReal_def,← measureReal_def,prob_paint]
  change (B.C.mask.d : ℝ) * g.s.L * c.length * _ = _
  field_simp

end Window

def Wave.retain (W : Wave B) {p : Nat.Primes} (b : Bool) (i) (z : W.Ray p i) :=
  if b then z.2 else z.1

@[fun_prop]
lemma Wave.measurable_retain (W : Wave B) (p : Nat.Primes) (b : Bool) (i) :
    Measurable (W.retain (p:=p) b i) := by
  cases b
  · exact measurable_fst
  · exact measurable_snd

namespace Window
variable (h : Window c)
include h

lemma open_gate (hx : 0 < g.s.X) (f : Verse W p) (k : ℤ) (b : Bool)
    {G : ∀ i, W.X .rel i × W.Stage p i → ℝ}
    (calm : Calm G)
    (write : ∀ j i z, f j i z =
      G i (W.pull (.leg (j+k)) i z,W.retain b i z)) (i) :
    (∫ z, sing g c f i z ∂W.leg p i) =
      ∫ x, (gate g W p c k i).indicator
        (fun x => ∫ u, G i (x,u) ∂W.phase p i) x ∂W.μ .rel i := by
  let S := gate g W p c k i
  let μ := W.μ .rel i
  let ν := W.phase p i
  let T := S ×ˢ (Set.univ : Set (W.Stage p i))
  have fin : (μ.prod ν) T < ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (h.finite_gate _ _ hx) (measure_lt_top ..)
  have : IsFiniteMeasure ((μ.prod ν).restrict T) := ⟨by simpa using fin⟩
  let Z := T.indicator (G i)
  have int : Integrable Z (μ.prod ν) :=
    (integrable_indicator_iff ((h.measurable_gate ..).prod MeasurableSet.univ)).mpr (calm.integrable i)
  have : SFinite μ := inferInstanceAs (SFinite (kappa (B.C.G (W.k i))))
  let φ := B.C.phi (W.k i) p
  calc
    _ = ∫ z, ∑' j, Z (phaseRun p φ b (j,z)) ∂W.leg p i := by
      congr 1; funext z
      rw [← (Equiv.addRight k).tsum_eq (fun j => Z (phaseRun p φ b (j,z)))]
      refine tsum_congr fun j => ?_
      change _ = T.indicator _ (W.pull (.leg (j+k)) i z,W.retain b i z)
      simp [T,S,Set.indicator,live_gate j k,write]
    _ = ∫ x, Z x ∂(μ.prod ν) := integral_phaseRun p φ int b
    _ = _ := by
      rw [integral_prod Z int]
      refine integral_congr_ae (.of_forall fun x => ?_)
      change (∫ y, Z (x,y) ∂ν) = S.indicator (fun x => ∫ y, G i (x,y) ∂ν) x
      by_cases x ∈ S <;> (rename_i hS; simp [Z,T,hS])

end Window

lemma Window.open_side (h : Window c) (sc : g.s.Good d.input.J)
    (b : Bool) {F : ∀ i, W.Stage p i → ℝ}
    (calm : Calm F) (i) :
    (∫ z, sing g c (fun _ i z => F i (W.retain b i z)) i z ∂W.leg p i) =
      g.s.L * c.length * ∫ u, F i u ∂W.phase p i := by
  rw [h.open_gate sc.X_pos _ 0 b (G:=fun i x => F i x.2)
    (calm.pull (fun _ => measurable_snd)) (fun _ _ _ => rfl),
    integral_indicator (h.measurable_gate ..)]
  dsimp only
  rw [setIntegral_const, h.real_gate _ _ sc]
  rfl

end OAI.NumberTheory.Langlands.BlochKato.SW
