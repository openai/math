module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Coda.Pulse
public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.Host.SoundReturn
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalRunnerMorphAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReturnDiagram
import OAI.NumberTheory.Langlands.EchoIso

/-! # Listening to returned systems via retained probes -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Coda

open ArithmeticIntersections Arith ED
open scoped Ac

open Renewal Filter Topology
open scoped InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {S : Arith} {Q : PrimePlaces S} {t' : Tape Q L}
variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
variable {l' : t'.Label G} {m' : PrimeMotion Q G} {s' : Scalar S}
variable {φ : Map R S}
variable [R.Full] [S.Full]
variable {U : UFrame ℕ} {p : Passage U (fun _ => R) S}
variable [Division] [Division.Laws] [PencilExtension.{0}]
variable (free : U.f ≤ atTop)
variable (here : Venue l m s) (there : Venue l' m' s')
variable (run : ScalarRunner p φ l m s l' m' s')
local notation "V" => m.heightRep s false

omit [Division] [Division.Laws] [PencilExtension] in
private theorem listen {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Submodule ℂ E} {Z : Set H} (hd : Dense Z) {x : E} (hx : x ∈ H) {y : H}
    (h : ∀ z ∈ Z, ⟪x,(z : E)⟫_ℝ = ⟪y,z⟫_ℝ) : x = y := by
  have eq : (⟨x,hx⟩ : H) = y := by
    apply ext_inner_right ℝ
    exact fun z => closure_minimal (fun w => h w)
      (isClosed_eq (continuous_const.inner continuous_subtype_val)
        (continuous_const.inner continuous_id)) (hd z)
  exact congrArg Subtype.val eq

variable [LiftRules p]

variable [TapeMap.PhaseAPI] [SetupPricesAPI]
variable [EvalMPAPI] [RatesAPI]
include free here there run

theorem applause {r : Return φ}
    (g : RunnerMorph r.toMap l' m' s' l m s)
    (hd : Dense {y : V | ∃ B : Diagram Unit R.B, s.Horizontal B ∧ s.vec B 1 = y.val ∧
      ((B.post φ.bundleAF).post r.toMap.bundleAF).IsoOn B Set.univ}) :
    Finale l m s l' m' s' p r := by
  have i := similarity g
  refine ⟨g,?_⟩
  intro d _ v A a w F h
  obtain ⟨k,st,hk⟩ := dress g h.toValid
  refine ⟨k,st,here.number ⟨hk,h.shift_eq,?_⟩⟩
  intro u f hf hp x
  have hf' : l'.SlotOK 0 f := (g.toPhaseMorph.rates.slotOK).symm ▸ hf
  refine listen hd ((m.height s false).smul_mem _
    ((here.guest hk).slot_mem false u hf hp x)) ?_
  rintro y ⟨B,hb,e,iso⟩
  let := (here.ball false).coherent
  let := (there.ball false).coherent
  have hb' := (similarity run.runnerMorph).horiz hb
  have ha := (there.guest h.toValid).facts.horizontal u hf' hp
  have ip (x y : s'.H) : ⟪i.isometry x,i.isometry y⟫_ℝ = ⟪x,y⟫_ℝ :=
    congrArg Complex.re (i.isometry.inner_map_map x y)
  erw [Complex.coe_smul, real_inner_smul_left, ← e,
    ← (i.horiz hb').vec_isoOn here.valid iso,
    ← (i.horiz ha).vec_isoOn here.valid (slot_iso st u hf'),
    i.vec_post_one ha, i.vec_post_one hb', ip]
  exact (probe free here run a w hb e).pay h u hf' hp x

open TopologicalSpace Cardinal

theorem finale [RunnerMorphAPI] [SeparableSpace (m.height s false)]
    {θ} (large : 𝔠 < θ) (ret : ReturnFilter φ θ) :
    ∀ᶠ r in ret.l, Finale l m s l' m' s' p r := by
  have count := aleph0_lt_continuum.trans large
  obtain ⟨A,ha,hd⟩ := here.toHost.probes (c := false)
  have iso : ∀ᶠ r in ret.l, ∀ n, ((A n).post (φ.seq r.toMap).bundleAF).IsoOn (A n) Set.univ :=
    (eventually_cardinal_forall (mk_le_aleph0.trans_lt count)).mpr fun _ => ret.diagram count _
  filter_upwards [run.runnerMorph.back large ret,iso] with r g e
  refine applause free here there run g (hd.mono ?_)
  rintro y ⟨n,hy⟩
  exact ⟨_,ha n,hy,e n⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Coda
