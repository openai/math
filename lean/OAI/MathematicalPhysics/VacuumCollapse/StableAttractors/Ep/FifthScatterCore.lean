module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterCoreLaw
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthScatterSplitWorks -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cast.FifthScatterLaunchAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Truss.Hall.FifthScatterOptical -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Truss.Hall.FifthScatterPacket -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Truss.Hall.FifthScatterPolar -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Truss.Hall.FifthScatterAnchor -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBdRewrite -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfileOps -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamSafeOps -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic

-- internal

/-!
# Unit principal law

Complete the proof of `CoreLaw`: from the normalized launch comparison
(`Packet`), to the outputs through wire receipt or printing. Use the probe
constructions (`Polar`) and LF phase (`Optical`).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

-- begin internal

section
namespace Truss
open scoped Dominance EvRW Price
open Fifth ER
attribute [local instance] Truss.split
open scoped Matrix Accelerate

namespace Hall
open scoped BdRewrite

variable [Epoch]
variable {b : ℋ Hall} {k : ℋ Addr} {β : ℋ Bool}

/-! ## Normalization through flight -/

/-- The normalization applied in `rawBare`. -/
def normalization [Cur] (b : Hall) (k : Addr) : ℝ :=
  K.val ^ (-(1 - a + delay (b.g.shift (b.row k).out)))

theorem normalization_eq [Cur] (b : Hall) (k : Addr) :
    b.normalization k =
      Real.exp (-mark (b.g.shift (b.row k).out)) * (H.val / K.val) := by
  set j := b.g.shift (b.row k).out
  change K.val ^ (-(1 - a + delay j)) = Real.exp (-mark j) * (K.val ^ a / K.val)
  have h : K.val ^ (-delay j) = Real.exp (-mark j) := by
    rw [Real.rpow_def_of_pos K.pos, mul_neg, delay, mul_div_cancel₀ _ (Real.log_pos K.one_lt).ne']
  rw [show -(1-a + delay j) = -delay j + (a-1) by ring, Real.rpow_add K.pos,
    h, Real.rpow_sub K.pos, Real.rpow_one]

variable [Rigged]

private theorem norm_mag (h : Installed b k) :
    K.Mag (a - 1 - Cell.duration (b.flight (b.row k).out)) (b.normalization k) := by
  have he : K.Mag (Cell.duration (b.flight (b.row k).out)) (Real.exp (mark (b.g.shift (b.row k).out))) := by
    refine (Cell.duration_epoch ((h.good.born h.out).mono fun t => t.ok)).congr ?_
    evt [cellNet, h.good] with net g
    change Real.exp (mark (Cell.flight ..).outEp - mark b.j) = _
    rw [Cell.outEp_gate_out g, mark_add, add_sub_cancel_left]
  simp only [normalization_eq, Real.exp_neg]
  dominance only [he]

variable {τ δ : ℝ} {e : ℋ LF} {u : ℋ (Addr → Profile)}

private theorem Installed.carry {n : ℋ ℤ} (h : Installed b k)
    (hn : Tone n) (he : BeamLF τ e) (hu : Ripe (b.row k) τ 0 u) :
    Cast.Carry (b.flight (b.row k).out) (b.row k).out n τ (a - 1 - 0.00001) e
      (rowOp e b.g b.j (b.row k) n u) := by
  have ht := h.good.born h.out
  exact Cast.carry (ht.mono fun t => t.ok) (ht.mono fun t => t.input) hn he
    (Cast.launch h.good _ h.has (fun _ => h.good.chart_match) hn he hu).rapid

private theorem Installed.rapid {n : ℋ ℤ} (h : Installed b k)
    (hn : Tone n) (he : BeamLF τ e) (hu : Ripe (b.row k) τ 0 u) :
    K.Rapid (τ - a) (-0.0001) (b.g.rawBare e b.j k n u) :=
  ((h.carry hn he hu).rapid.smul (norm_mag h).bd).mono le_rfl (by price only)

private theorem Hand.rapid (h : Hand b k τ δ e u) :
    K.Rapid (τ - a) (-0.0001) (b.g.bare e b.j k u) :=
  h.toInstalled.rapid Tone.one h.beam h.ripe

private theorem Hand.initial_bd (h : Hand b k τ δ e u) (Y : ℋ (X 3)) :
    K.Bd 0.001 (b.initial (b.row k) e u Y) := by
  unfold initial
  dominance only [h.launch.rapid.pays Y]

/-- Receipt after the flight: model propagation from initial tensors. -/
private theorem Hand.pass (h : Hand b k τ δ e u)
    {Y : ℋ (X 3)} (hy : K.Bd 0 Y) {l : ℋ (X 3)}
    (hl : Ev (Cast.localOut (b.flight (b.row k).out) (b.row k).out (H.val⁻¹ • Y) = l)) :
    K.Bd (-δ - 0.020)
      (b.g.bare e b.j k u l -
        b.receive (b.row k).out Y e (b.initial (b.row k) e u Y)) := by
  have err := (h.toInstalled.carry Tone.one h.beam h.ripe).pass
    (y := H.val⁻¹ • Y) (by dominance only [hy])
  refine (((norm_mag h.toInstalled).bd.smul err).mono (by price only [h.save])).congr ?_
  evt [h.good.born h.toInstalled.out, hl] with ht hl
  have label : Cast.localIn (b.flight (b.row k).out) (b.row k).out (H.val⁻¹ • Y) = Y :=
    (ht.label _).trans (smul_inv_smul₀ H.pos.ne' _)
  rw [hl, label, smul_sub]
  congr 1
  simp only [Int.cast_one, one_mul, receive, initial, smul_apply, ferry_apply]
  rw [Matrix.mulVec_smul, smul_comm, normalization_eq, mul_smul,
    ← center_flight, ← ht.shift, ← ht.tube]
  rfl

/-! ## Linked rows -/

variable [RailLaw]

private theorem Hand.linked (h : Hand b k τ δ e u)
    (hl : Ev ((b.row k).out ∈ b.g.links))
    {m : ℋ (X 4 → ℝ)} (hm : Phase b (b.row k) e m)
    {l : ℋ (X 3)} (hs : K.Bd 0 l) :
    K.Bd (-δ - 0.009) ((b.g.receiver k).read (b.g.bare e b.j k u) l -
      b.g.integralWith k m (b.g.reads u) l) ∧
    K.Bd (-δ - 0.018) ((b.g.receiver k).debris (b.g.bare e b.j k u) l) := by
  let Y : ℋ (X 3) := (b.g.tx (b.row k).out).back l
  let A : ℋ (Ten ℂ) := b.g.bare e b.j k u l
  let v : ℋ (Ten ℂ) := b.initial (b.row k) e u Y
  let S : ℋ Splitter := (b.g.sends (b.row k).out).splitter l
  obtain ⟨hY, label, hq, damp⟩ := h.good.receipt hl e hs
  have diff : K.Bd (-δ - 0.020) (A - b.receive (b.row k).out Y e v) := h.pass hY label
  have s₁ : K.Bd 0 S.read := (SplitGood.read _).bd.all_val l
  constructor
  · change K.Bd _ (S.read A - Prism.printAmp b.g k m (b.g.reads u) Y)
    bdrew [diff] only [s₁]
    exact (h.packet hm hY hq :)
  · have s₂ : K.Bd 0.000001 S.mount := (SplitGood.mount _).bd.all_val l
    change K.Bd _ (A - S.mount (S.read A))
    bdrew [diff] only [s₁, s₂]
    exact (damp v (h.initial_bd Y)).mono (by price only [h.le])

omit [RailLaw] in
private theorem Installed.hand (hg : Installed b k)
    {d w : ℝ} (ha : SharpAt δ d w) (he : LFGood d 1.001 e)
    (hu : Prism.UnitInput b.g k δ w u) :
    ∃ τ, Hand b k τ δ e u := by
  have : Ladder := inferInstance
  obtain ⟨τ, ht, hd, hw, hs⟩ :
      ∃ τ, BeamCap τ ∧ d ≤ τ ∧ w ≤ τ-a ∧ δ + 2*τ ≤ 0.959 := by
    rcases ha.low with h | ⟨hl, hw⟩
    · exact ⟨0.051, ⟨by price, le_rfl⟩, ha.lf, ha.width, by price⟩
    · exact ⟨0.002, ⟨by price, by price⟩, by price, by price, by price only [ha.le]⟩
  exact ⟨τ, hg,
    fun i hi => ⟨(hu _ hi).1, (hu _ hi).2.mono hw le_rfl⟩,
    ⟨ht, he.widen hd⟩, ha.nonneg, ha.le, hs⟩

private theorem Installed.correct (hg : Installed b k)
    (hl : Ev ((b.row k).out ∈ b.g.links))
    {d w : ℝ} (ha : SharpAt δ d w) (he : LFGood d 1.001 e)
    {m : ℋ (X 4 → ℝ)} (hm : Phase b (b.row k) e m) :
    Prism.Correct b.g k δ w e b.j m := by
  intro u hu y hy
  obtain ⟨τ, h⟩ := hg.hand ha he hu
  exact h.linked hl hm hy

private theorem link {g : ℋ Gate} (hg : OnBoard g) (hk : Ev (k ∈ g.recipe.keys))
    (hl : Ev ((g.recipe.row k).out ∈ g.links)) :
    Prism.Link g k where
  accuracy ha _ he j := by
    have h : Installed ⟨g, j⟩ k := ⟨hg, hk⟩
    obtain ⟨m, hm⟩ := h.accuracy he
    exact ⟨m, hm.continuous, hm.pays, h.correct hl ha he hm⟩
  exact_phase ha j := by
    have h : Installed ⟨g, j⟩ k := ⟨hg, hk⟩
    exact h.correct hl ha View.Band.zero phase_zero
  insertion j _ he hs := by
    have : Ladder := inferInstance
    have ha : SharpAt 0.95 0.001 0.001 :=
      ⟨by price, le_rfl, by price, by price, .inr ⟨le_rfl, le_rfl⟩⟩
    have h : Installed ⟨g, j⟩ k := ⟨hg, hk⟩
    obtain ⟨m, hm, eq⟩ := h.insertion he hs
    exact ⟨m, hm.continuous, hm.pays, eq, fun t ht =>
      h.correct hl ha ((he.const_smul ht).grow (by price)) (hm.smul ht)⟩

/-! ## Printing -/

private theorem Hand.print (h : Hand b k τ 0.91 e u)
    (ho : Ev (b.g.Prints (b.row k).out β))
    {x : ℋ (X 4)} (hx : K.Bd (-z) (x - Ep.event (.print β) b.j)) :
    let p : ℋ Port := b.g.port (b.row k).out
    Prism.PrintCorrect p b.j x b.g k u
      ((b.printed β).response e ((b.printed β).slot p) 1
        (K.val ^ (χ / 2) • b.g.bare e b.j k u) x) := by
  intro p
  have : Ladder := inferInstance
  let y : ℋ (X 3) := (duct p b.j).labels x
  let Y : ℋ (X 3) := H.val • y
  let C : ℋ Cell := b.printed β
  -- Print input U: bare result B after scalar rescaling
  let c : ℋ ℝ := K.val ^ (χ / 2)
  have hc : K.Bd (χ / 2) c := by unfold c; dominance only
  let B : ℋ Profile := b.g.bare e b.j k u
  let U : ℋ Profile := c • B
  have hu : K.Rapid (τ-a) (-0.0002) U :=
    (h.rapid.smul hc).mono le_rfl (by price only)
  let R : ℋ (Ten ℂ) := C.response e (C.slot p) 1 U x
  have hl := h.good.lit ho
  have ph : Photo p β b.j x := Photo.mk (hl.mono fun h => h.prints) hx
  have hy := ph.label
  have hY : K.Bd 0 Y := by unfold Y y; dominance only [hy]

  -- Model the response R from U by short propagation T times print-cell LF phase
  let T : ℋ (Ten ℂ →L[ℂ] Ten ℂ) := Photo.expose p β b.j x
  have hT : K.Bd 0.00001 T := ph.light
  let μ : ℋ ℂ := Cast.cis (Cast.shift (duct p b.j) e C.lo ((duct p b.j).time x) y)
  have hμ : K.Mag 0 μ := cis_mag _
  have hR : K.Bd (-0.93) (R - μ • T (U Y)) := by
    have ec : Cell.duration C = 0 := Cell.duration_none (.all rfl)
    have et : Ev (Cast.tube C (C.slot p) = duct p b.j) := by
      evt [hl, ph.tube] with hl ht
      exact (congrArg _ hl.slot).trans ht
    have car := Cast.carry (c := C) (.all (Cell.print_ok ..))
      (hl.mono fun h => h.receives) Tone.one h.beam hu
    have ht : K.Bd (-a) ((Cast.tube C (C.slot p)).labels x) :=
      hy.congr (by evt [et]; rw [et])
    refine ((car.response _ ph.view ht).mono (by price only [h.save, ec])).congr ?_
    evt [et, hl]
    rw [Cast.nominalIn, et, Int.cast_one, one_mul, hl.mark]
    rfl

  have rough : K.Bd 0.001 R := by
    have ht : K.Bd _ (T (U Y)) := hT.clm_apply (hu.pays Y)
    dominance only [hR, ht, hμ]
  refine ⟨rough, ?_⟩

  -- Model B from initial launch tensor; packet reads this through z⁻¹ times
  -- P ∘ T ∘ (model flight propagation), hence μ*z multiplier in the conclusion
  obtain ⟨m, hm⟩ := h.toInstalled.accuracy h.beam.good
  obtain ⟨z, hz, hq⟩ := h.good.photo_probe ho hx e
  refine ⟨m, μ*z, hm.continuous, hm.pays, by dominance only [hμ, hz], ?_⟩
  let v : ℋ (Ten ℂ) := b.initial (b.row k) e u Y
  let V : ℋ (Ten ℂ) := b.receive (b.row k).out Y e v
  let A : ℋ Amp := Prism.printAmp b.g k m (b.g.reads u) Y
  let P : ℋ Map := Prism.detector (printFrameAt p b.j) x
  have hP : K.Bd 0 P := ph.observe
  have diff : K.Bd (-0.91 - 0.020) (B Y - V) :=
    h.pass hY (hl.mono fun h => (h.label_out _).trans (smul_inv_smul₀ H.pos.ne' _))
  have pkt : K.Bd (-0.91 - 0.009) (z⁻¹ • P (T V) - A) := (h.packet hm hY hq :)

  change K.Bd _ (P R - (μ*z*c) • A)
  bdrew [hR, ← pkt] only [hP, hμ, hz, hc]
  simp only [U, Pi.smul_apply]
  bdrew [diff] only [hP, hμ, hT, hc]
  refine Scale.Bd.zero.congr ?_
  evt [hz.lo.ne_zero] with hn
  rw [← Complex.coe_smul, map_smul, map_smul, map_smul, smul_smul,
    smul_smul, mul_right_comm μ z, mul_inv_cancel_right₀ hn, sub_self]

end Hall

open Hall

theorem prism [Epoch] [Rigged] [RailLaw] : Prism.CoreLaw where
  weight := by
    intro g hg k hk
    exact Installed.weights (b := ⟨g, 0⟩) ⟨hg, hk⟩
  rough := by
    intro g hg k hk ho e he j n hn u hu
    have : Ladder := inferInstance
    have h : Installed ⟨g, j⟩ k := ⟨hg, hk⟩
    exact h.rapid hn ⟨⟨by price only, le_rfl⟩, he⟩ hu
  link := by
    intro g hg k hk hl
    exact Hall.link hg hk hl
  frame hp j _ hx := by
    have ph := Photo.mk hp hx
    exact ⟨ph.tetrad, ph.view, by dominance only [ph.label]⟩
  print := by
    intro β p g hg k hk hb hp e he u hu j x hx
    have : Ladder := inferInstance
    have h : Installed ⟨g, j⟩ k := ⟨hg, hk⟩
    have ha : SharpAt 0.91 (χ / 4) (χ / 4) :=
      ⟨by price only, by price only, by price only, by price only,
        .inr ⟨by price only, by price only⟩⟩
    obtain ⟨_, h⟩ := h.hand ha he hu
    evrw [← hp]
    exact h.print hb hx

end Truss
end

-- end internal

namespace Prism

public theorem coreLaw : Usually CoreLaw := /-impl-/ by
  apply Usually.mono Truss.splitWorks
  rintro ep ⟨_, _⟩
  exact Truss.prism

end Prism

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
