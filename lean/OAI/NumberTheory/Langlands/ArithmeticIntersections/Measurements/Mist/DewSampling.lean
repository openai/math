module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist.Dew
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist.Snow.Socket
public import OAI.NumberTheory.Langlands.Separation.Normal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat
import OAI.NumberTheory.Langlands.UFrame.Saturation

/-! Sampling with vanishing error. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist

open Filter Arith Separation

/-- Local finite-array sampling target. -/
@[expose] def CanSample : Prop :=
  ∀ {I : Type} {c : Clock I} (s : Snow c)
    {R : Arith} [Full R] [LengthComplete R.N]
    {J : Ribbon R.B} (_ : J.Valid)
    {S : Finset (Nozzle c)} (_ : s.Fits S)
    {ε : ℝ} (_ : 0 < ε),
    NormalAt R.N s.N S.card s.L ε →
    ∃ d : Dew c s.i J, ∀ q ∈ S, Damp d (slotsVar s.m) q ε

private theorem dew {I : Type} (c : Clock I) (i : I) {R : Arith} [Full R] (J : Ribbon R.B) :
    Nonempty (Dew c i J) :=
  ⟨⟨⟨R.unit,R.rank_unit, NeutralTensor.unit⟩, fun _ => 0⟩⟩

theorem dampens (localSample : CanSample) (w : NormalAPI.{0}) {I : Type} (c : Clock I)
    {R : I → Arith} [∀ i, Full (R i)]
    (sep : ∀ i, ∃ _ : LengthComplete (R i).N, Separating (R i).N)
    (J : ∀ i, Ribbon (R i).B) (hJ : ∀ i, (J i).Valid)
    (S : Finset (Nozzle c)) : Dampens c J S := by
  obtain ⟨m,N,p,h⟩ := Snow.assemble S
  have one (n : ℕ) : ∀ᶠ i in c.U.f, ∃ d : Dew c i (J i),
      ∀ q ∈ S, Damp d (slotsVar m) q (1 / (n+1 : ℝ)) := by
    have pos : 0 < 1 / (n+1 : ℝ) := by positivity
    filter_upwards [h, (Snow.length_top c p).eventually (w.1 N S.card _ pos)] with i fit norm
    obtain ⟨_,w⟩ := sep i
    exact localSample ⟨i,m,Snow.length c m i,N⟩ (hJ i) fit pos (norm _ w)
  obtain ⟨f,hf,g⟩ := c.U.diagonal one
  have ne (i) := dew c i (J i)
  obtain ⟨ds,e⟩ := c.U.eventually_exists.mp (g.mono fun _ hi => hi _ le_rfl)
  exact ⟨m,p,ds,_,tendsto_one_div_add_atTop_nhds_zero_nat.comp hf,
    fun q hq => e.mono fun _ hi => hi q hq⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist
