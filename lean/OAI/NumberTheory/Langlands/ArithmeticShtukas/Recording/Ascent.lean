module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Chimes
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Audition.Air
public import OAI.Combinatorics.Langlands.NormalGap
public import OAI.NumberTheory.Langlands.Rack.TransferAPI
public import OAI.NumberTheory.Langlands.Cyc.Sample
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum.Chime.Elevation

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open CategoryTheory.Langlands
open BLine Cyc FB Filter FundamentalCurve Hum
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws] {L : T.Lock}
variable [GenericKit.{0}] [VelocityKit.{0}] [LMS.CompletionTheory.{0}]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [TensorMeasured (FG C)]
variable {p : ℕ} [Fact p.Prime]
variable {g : TFun B.R.N (FB C)}

namespace Recording

open Combinatorics.Langlands

variable (r : Recording L (g.seq (genT C)).wireSys p)
variable (W : Set (BLine (K p)) → Rack.Gens (system C) (K p) → Prop)

variable {W} {F : Type} [Field F] [NumberField F] {S : _root_.OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup F}
variable {Kit : LabelKit} {R : RateAtlas Kit}
variable [PotentialLaw p] [Rack.TransferAPI.{0,0}] [Rack.NatTransferWorks.{0,0}]

theorem jump_of_strum
    (hW : ∀ {U g}, W U g → Jensen.On (system C) U g)
    (ch : r.Chimes W)
    {A : Audition S L R} (air : A.Air)
    {w : PosReal} {M : Lab finiteKit}
    {x : (L.prod Bool).Flag (A.wire (R w M))}
    (ha : Active (g (A.wire (R w M)))) (hd : ha.row.dim = 1)
    (hx : A.airy _ w x)
    (y : K p → (g.seq (genT C)).wireSys.Flag (A.wire (R w M)))
    (hy : ∀ z, Good z → A.airy _ w (y z))
    {fee : ℝ} (fee_pos : 0 < fee)
    (sig : Strum W (fun z => ha.row.flare (y z)) fee) :
    r.Jump (fun z => y z.val) x (fun e => e + (10/normalK)*fee) := by
  obtain ⟨χ,hχ,hχ'⟩ := ch ha x fee fee_pos
  intro e late

  have deep : ∀ b : ℝ, ∃ q, Good q ∧ b < v q ∧
      ∃ z, χ.Cross fee q z ∧ gap (y q) z / ha.row.dim ≤ normalK * e := by
    intro b
    obtain ⟨n,⟨f,hf,h⟩,hn⟩ :=
      (late.and_eventually ((tendsto_v_base p).eventually (eventually_gt_atTop b))).exists
    refine ⟨(lagPt p n).val, (lagPt p n).property, hn, f.flag x, hχ n f hf, ?_⟩
    rw [hd, div_one, normal_gap _ _ (air.pair (hy _ (lagPt p n).property) (air.spec hx f)),
      dist_comm]
    exact mul_le_mul_of_nonneg_left h normalK_pos.le
  have near (a : Pt p) (z : (g.seq (genT C)).wireSys.Flag (A.wire (R w M)))
      (hz : χ.Cross fee a.val z) (hz' : A.airy _ w z) :
      dist z (y a.val) ≤ e + (10/normalK)*fee := by
    have h := χ.elevation hW y sig _ deep a.property hz
    rw [hd, div_one, normal_gap _ _ (air.pair (hy _ a.property) hz'), dist_comm] at h
    apply le_of_mul_le_mul_left _ normalK_pos
    exact h.trans (le_of_eq (by have := normalK_pos; field_simp; ring))
  constructor
  · intro n f hf
    exact near _ _ (hχ n f hf) (air.spec hx f)
  · filter_upwards [hχ', air.echo hx r.duo] with z h a
    exact near z _ h a

end Recording
end OAI.NumberTheory.Langlands.ArithmeticShtukas
