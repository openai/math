module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Charter
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalParadeAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalParadeLiftAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Rates
public import OAI.NumberTheory.Langlands.Floor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalMPAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.SlotsSlotsAPI
public import OAI.NumberTheory.Langlands.HeightActionAPI
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore
import OAI.NumberTheory.Langlands.FundamentalCurve.Pennant.PortLift
import OAI.NumberTheory.Langlands.FocusProof
import OAI.NumberTheory.Langlands.TwistPrice
import OAI.NumberTheory.Langlands.RunnerMorphOps
import OAI.NumberTheory.Langlands.BallroomSetup
import OAI.NumberTheory.Langlands.LiftPennant

/-!
# Slots, profile peaks and motion

Paper 2, attainment argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge

open ArithmeticIntersections Arith ED Spec Filter _root_.MeasureTheory
open scoped Ac Analysis.Langlands.Frobenius Topology

namespace Band

private def isoOf {C : Ac} {X Y : C} {f : Mor X Y} (hf : f.IsIso) : IsoA X Y :=
  ⟨f, hf.choose, hf.choose_spec.1, hf.choose_spec.2⟩

variable [Division]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {S : Arith} [Full S] {s : Scalar S} {L' : PrimePlaces S} {m' : PrimeMotion L' G}
variable {ℓ : ℝ}
variable {tape' : Tape L' ℓ} {l' : tape'.Label G} {N : S.N} {X : Parade L' ℓ G Unit}
variable {Y : Type} [MeasurableSpace Y] {f : Profile G}

private def slotLocal (B : Band N X Y) (m' : PrimeMotion L' G) (f : Profile G) :
    LocalArray m' N Unit Y where
  X := X.slotH (m'.D.sub.stage false) 0 f
  p E W := (B.port E W).slotH N N (m'.D.sub.stage false) 0 f

variable {B : Band N X Y}

private theorem witness
    (hb : B.Valid l')
    (facts : X.Facts l' s) (lift : X.LiftKit m' false l' s)
    (hf : l'.SlotOK 0 f) (hm : f.mass = 1)
    {y : Meter N X Y f} (dy : B.DisplaysSlot y) :
    (slotLocal B m' f).Witness s (frame y) := by
  have h := lift.slot 0 hf
  obtain ⟨μ, hg, hd⟩ := dy
  refine ⟨⟨h.pencil, ?_⟩, _, _, hg, hd, fun W => isoOf (h.cmp_iso W),
    h.cmp_natural, fun E he W =>
      let r := (lift.pennant W).ready hf
      ((hb E he W).covers N N r r 0).eq⟩
  have e := Pane.brank_eq (m := (m'.horiz false).realize.toAddMap)
    (isoOf (h.cmp_iso 0)) (m'.horiz false).realize.rank_eq
  exact lt_of_lt_of_eq zero_lt_one (e.trans ((facts.rank _ hf _).trans hm)).symm

theorem paths
    (hb : B.Valid l')
    (facts : X.Facts l' s) (lift : X.LiftKit m' false l' s) :
    B.Paths m' l' s := by
  intro f hf hm z hz hn y w dy dw
  apply LocalArray.cohere (witness hb facts lift hf hm dy)
    (witness hb facts lift hz hn dw)
  have h := lift.slot 0 hf
  exact ⟨fun W => isoOf (h.translate_iso z W), h.translate_natural z,
    fun E he W =>
      let p := lift.pennant W
      let r := p.ready hf
      let r' := p.ready hz
      let m := p.translate hf z
      ((hb E he W).covers_move N N r r r' r' m m 0).eq⟩

end Band

open scoped NNReal

section

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {R : Arith} {L : PrimePlaces R} {m : PrimeMotion L G}
variable {ℓ : ℝ} {tape : Tape L ℓ} {l : tape.Label G}

private theorem peaked [SetupPricesAPI] (h : l.RunSetup m)
    {V} (hv : V ∈ 𝓝 (1 : TimeGroup G)) :
    ∃ f, l.SlotOK 0 f ∧ f.mass = 1 ∧ Function.support f.toFun ⊆ V := by
  have p := h.prices
  obtain ⟨f, hr, ho, hf, -, hs, -⟩ := p.narrow h.tape.pos hv zero_lt_one
  let c : ℝ≥0 := ⟨_, (inv_pos.mpr hf).le⟩
  have hc : 0 < (c : ℝ) := inv_pos.mpr hf
  refine ⟨c • f, ?_, (f.mass_smul c).trans (inv_mul_cancel₀ hf.ne'), ?_⟩
  · obtain ⟨B, hb⟩ := (p.slotOK_iff.mp ho).2.resolve_left hf.asymm
    let B' : Box ℓ := ⟨B.band, c * B.age, mul_pos hc B.pos⟩
    refine p.slotOK_iff.mpr ⟨(p.regularLSC_smul hr c).eligible, .inr ⟨B', fun x => ?_⟩⟩
    rw [Profile.smul_apply]
    refine (mul_le_mul_of_nonneg_left (hb x) hc.le).trans ?_
    rw [Box.profile_apply, Box.profile_apply]
    dsimp [B']
    split
    · exact le_rfl
    · exact le_of_eq (mul_zero _)
  · intro x hx
    change (c • f) x ≠ 0 at hx
    rw [Profile.smul_apply] at hx
    exact hs (right_ne_zero_of_mul hx)

end

theorem Charter.of_slots
    [Division] [ParadeAPI] [ParadeLiftAPI] [SetupPricesAPI] [RatesAPI]
    [DanceFloorAPI] [HeightAPI] [EvalMPAPI] [SlotsAPI] [Jet.SetupAPI] :
    Charter where
  relay {G} := fun _ _ runner => {
    reflect v c := WireSys.SubRightAct.twist_reflectsRat _ false v c
      (runner.left.floor.horiz false).cutExact
    twist v c := WireSys.SubRightAct.twist_rank _ false v c
    peaks := by
      obtain ⟨V, hv⟩ := exists_antitone_basis (𝓝 (1 : TimeGroup G))
      choose f ok mass supp using fun n => peaked runner.left (hv.mem n)
      refine ⟨f, ⟨mass, ?_⟩, ?_⟩
      · intro u hu
        obtain ⟨k, hk⟩ := hv.mem_iff.mp hu
        filter_upwards [eventually_ge_atTop k] with n hn
        exact (supp n).trans ((hv.antitone hn).trans hk)
      · intro n z
        have h := runner.left.slots.right (ok n) z
        refine ⟨h, runner.rates.slotOK ▸ h, ?_⟩
        rw [← mass n]
        exact integral_mul_right_eq_self _ _
    motion :=
      ⟨(HeightAPI.law (runner.right.heightSetup runner.right_valid false)).action,
        (runner.right.floor.translate false).rank⟩
    paths hx _ hb :=
      Band.paths hb
        (ParadeAPI.facts runner.right runner.right_valid hx)
        (ParadeLiftAPI.liftKit runner.right runner.right_valid hx false)
  }

end OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge
