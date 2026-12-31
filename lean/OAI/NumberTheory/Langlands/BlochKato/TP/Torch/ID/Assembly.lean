module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.First
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Sectors
public import OAI.NumberTheory.Langlands.BlochKato.TP.KnobDepthAPI.DepthAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Link
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Depth
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.WickAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.KiteAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.EstimateProof
import OAI.NumberTheory.Langlands.Base.Good

/-! Arch-ID assembly from upstream interfaces -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID
open ArithmeticIntersections FundamentalCurve Tower Arith

class Supplies : Prop where
  ambient (B : Base) [B.Valid] : B.R.Ambient
  grouping (B : Base) [B.Valid] : B.R.Grouping
  eval (B : Base) [B.Valid] : B.R.GroupingEval
  trace (B : Base) [B.Valid] : B.R.TraceKit
  adapt {B : Base} [B.Valid] (T : Tower B) [T.Valid]
    [SecondCountableTopology T.K] : Adapt T

attribute [local instance] Supplies.ambient Supplies.grouping Supplies.eval Supplies.trace

open Ramp TimeGroup

section
variable [WickAPI]

private theorem First.lit {B : Base} [B.Valid] [B.R.Ambient] {T : Tower B}
    {q : LieQuotient T.K} {μ : Type} [Finite μ] [Nonempty μ] {a : μ → ℝ}
    {F : GField} {w : ℝ} {hw : 0 < w}
    {t : Tape B.P 0.54} {l : t.Label q.G} {c : Cartridge μ (t.T w).Cut}
    (k : First T q F hw a t l c)
    (ha : ∀ i, 0 < a i) (rat : ∀ i, ∃ x : ℚ, (x : ℝ) = a i) :
    ∃ anchor, Lit F k.isTape hw (tag c) anchor := by
  have hp : 0 < breadth 0 a := by
    let := Fintype.ofFinite μ
    simp only [breadth, Pi.zero_apply, max_self, sub_zero, finprod_eq_prod_of_fintype]
    exact Finset.prod_pos fun i _ => lt_max_of_lt_left (ha i)
  refine ⟨_, k.le, k.mult, wick ha rat UFrame.omega_le_atTop
    (inv_mul_cancel₀ hp.ne') k.tells (fun _ _ h => h) ?_
    (clear_inf (k.isTape.tape.neutral hw.le)) k.pristine.site k.pristine.pin,
    fun f _ => k.tellsAt f, ?_⟩
  · rw [Bundle.Clear, Bundle.d_top, (k.isTape.tape.neutral hw.le).deg, EReal.coe_zero]
  intro v d s hs lt cap
  have hd := hs.trans lt
  have hp : 0 < dot F v.toPlace d := lt_of_le_of_ne (dot_nn hd.le) (by
    intro h
    have e := dot_width F v.toPlace d
    rw [← h, map_zero] at e
    exact (mul_pos v.toPlace.weight_pos hd).ne e)
  simpa [tag, hp] using k.van v d s hs lt cap

end

variable [HavePin] [LevelSourceAPI] [KernelAPI] [FocusSlopeAPI] [Supplies]

theorem depthAPI [PinReadAPI] [Jet.SetupAPI] [SlotsAPI] [LevelPostAPI] :
    KnobDepthAPI where
  knob {_ _ _ T} _ _ _ _ _ _ hl _ hw := knob (PinReadAPI.read T).archMatch hl hw
  sectors T _ _ := sectors (PinReadAPI.read T)
  lower T _ _ := pinLower (PinReadAPI.read T)

variable [HaveArchMatch] [HaveCanSpec] [Base.HaveDual] [Mixed.DualSpindleAPI] [FlameAPI]
  [InkAPI] [OC.PathAPI] [OC.WireAPI]
  [WickAPI] [KiteAPI]

private theorem arch {B : Base} [B.Valid] (T : Tower B) [T.Valid]
    [SecondCountableTopology T.K] : T.ArchMatch := by
  apply HaveArchMatch.archMatch
  intro F L i v z d ε hd he
  obtain ⟨w, hw, cap, ha, hb⟩ := kite_width v hd he (scale_pos z)
  have h₁ : ∀ _ : Unit, (0 : ℝ) < 1 := fun _ => one_pos
  have h₂ : ∀ _ : Unit, ∃ x : ℚ, (x : ℝ) = 1 := fun _ => ⟨_, Rat.cast_one⟩
  obtain ⟨t, l, c, k⟩ := first (a := fun _ : Unit => 1) (Supplies.adapt T) hw h₁ h₂ F
  obtain ⟨_, h⟩ := k.lit h₁ h₂
  exact KiteAPI.gauge hd.le (mul_pos (scale_pos z) hd).le
    (h.kite (estimates B.ordinary) v z hd he cap ha hb)

theorem readAPI : PinReadAPI where
  read T _ _ := read_of (arch T)

theorem kindleAPI : KindleAPI where
  exists_kindle := by
    intro B _ _ T _ _ F μ _ _ w a hw ha rat q
    obtain ⟨t, l, c, k⟩ := first (Supplies.adapt T) hw ha rat F
    obtain ⟨_, h⟩ := k.lit ha rat
    refine ⟨t, l, c, k.toKindle, fun p hp hf => ?_⟩
    simpa [tag, hp] using h.aligned (estimates B.ordinary) (arch T) hp.le hf

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID
