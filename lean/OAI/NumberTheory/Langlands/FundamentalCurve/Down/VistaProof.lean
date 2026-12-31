module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.VistaAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Crossing
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Film
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Admission
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Script
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.AtlasLaw
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Prism
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Rated.Retell

/-! Loom supplies the Panoramic Factory. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED Spindle Var ArithmeticIntersections Arith Vistas
open scoped Ac Analysis.Langlands.Frobenius

set_option autoImplicit false

variable [Serre.Available.{0}]
    {I : Type} {U : UFrame I} [U.CI]
    {R T L : Arith} [R.Full] [T.Full]
    {m : Map T L} {l : ALim U (fun _ => R) m}
    {H : Type} [Group H] [TopologicalSpace H]
    {D : R.wires.SubRightAct (TimeGroup H)} {v : Place R}
    {r : Track l} {p : House l D v}

variable [Division] [TorsionData] [Code.Phases] {s : Scalar T}
variable {M : ModeAlg} {X : Spindle.Clear U R}
    {k : Cabinet D M X} {ρ : TimeGroup H → M.Mat}
    {c : Compass (amber U R X)}
    {Λ : Type} [MeasurableSpace Λ] {a : Atlas M Λ X}

variable [L.Compatible] [L.Complete] [Division.Laws] [PencilExtension.{0}]
    [DisplayAPI] [CrossingAPI]
    {z : Studio M (amber U R X)} {y : Yaw (amber U R X)} {ink : Pigment (Raw U R)}

omit [Serre.Available] [Division] [TorsionData] [Code.Phases]
  [Division.Laws] [PencilExtension] [DisplayAPI] [CrossingAPI] in
private theorem pad_perm {α N N' : Type} [Zero α] (e : N ≃ N') (x : N → α) :
    Gram.pad e.toEmbedding x = x ∘ e.symm := by
  ext j
  obtain ⟨j,rfl⟩ := e.surjective j
  simp only [Function.comp_apply,e.symm_apply_apply]
  exact Gram.pad_apply e.toEmbedding x j

private theorem panorama (law : Law U D) (still : Still U D)
    (hp : p.Valid)
    (hs : s.Valid) (harmony : Harmonious r.g ink s)
    (hz : z.Valid) (hk : k.Valid z ρ) (loom : Loom z ink c y a) :
    Panorama r p s c k ρ a := by
  have cross := CrossingAPI.crossings hs r.tight
  have venue := DisplayAPI.venue r p hp law
  refine ⟨loom.toWoven,loom.steady,venue,law.idle,hs,cross,?_⟩
  intro N _ _ i B j e oc pos t ht
  obtain ⟨G,_,_,S,A,F,_,g,o,m,tight,eqp,ch,cells⟩ := loom.row i.w
  obtain ⟨d,work⟩ := DisplayAPI.display r p hp law still
    z hz k ρ hk S _ o tight eqp.toIllustration
  obtain ⟨ink₁,tints,sketch,transfer⟩ := eqp.ink
  let n := m.map (Ward.pull i.e.toEmbedding) (Ward.meas_pull _)
  have cell (E) : (a.atIndex i).cell E = o.cut (n.cell E 0) := by
    by_cases hE : MeasurableSet E
    · rw [Atlas.atIndex,Meter.cell_map _ hE, Meter.cell_map _ hE,cells]
    rw [Meter.cell_not_meas _ hE,Meter.cell_not_meas _ hE,Cloth.Pool.bot_apply,o.cut_bot]
  have script : Script c oc n o ink₁ := by
    refine ⟨tight,tints.toTints,sketch,?_,eqp.beacon,pos,cell,?_,?_⟩
    · intro x hx W
      apply tight.faithful.of_map_isIso
      apply (amberTrace U R).scales.faithful_one.of_map_isIso
      exact eqp.pitch.mask x hx W
    · rw [← loom.mu i]
      ext E hE
      rw [n.measure_apply hE,Meter.measure_apply _ hE,cell,tight.cut_rk,
        Sb.rk_bot, show rk (⊥ : F.Pool) = 0 from Sb.rk_bot _]
      rfl
    · intro u x q
      exact (ch (u ∘ i.e.symm) (x ∘ i.e.symm) q).map (Ward.meas_pull i.e.toEmbedding)
        (by fun_prop) (by intro w; rw [Ward.read_pull,pad_perm,pad_perm])
        (fun E hE => by rw [Meter.cell_map _ hE])
  let := eqp.tame
  refine factory (d := d) (x₀ := F.m 0) (o := o) (ink := ink₁) (ink' := ink) ht ?_
  intro J _ μ
  obtain ⟨_,lucid⟩ := script.lucid cross μ
  exact ⟨_,lucid,work,tight,transfer,harmony,hs,pos,cross,venue⟩

public theorem vistaAPI [EchoAPI] [Gram.FrameAPI] : VistaAPI := by
  constructor
  intro I U _ R T L _ _ _ _ m l r ink s hs harmony H _ _ J n law still v p hp
    M X Λ _ _ z hz c y b loom q π hπ uni k hk d _ dim
  exact (panorama law still hp hs harmony hz hk loom).issue loom.cash hπ uni dim

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
