module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.ArcCertification
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.ComparisonAction
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.Specialization
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Flags
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus

/-!
# Filtered comparison for the detector
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags

open Period Availability Nonstandard Transport

open FlagInterpolation

lemma draped {H : Hall} {I : Type} [DecidableEq I] [Fintype I]
    (U : LogPanel H I) (j : EmbeddingReturn H) :
    push (U.shot j).P.val (U.panelFlag j.y) = (U.V.fiber j.y).F := by
  funext p
  have e := (glSub (U.V.P j.y)).apply_symm_apply ((U.V.fiber j.y).F p)
  rw [←glSub_inv,glSub_eq_map] at e
  exact e

lemma static_sp {K I : Type} [Field K] [CharZero K] [DecidableEq I] [Fintype I]
    (F : ModuleFlag K I) (good : (F.vecScale (algebraMap K K⸨X⸩)).Good) :
    (F.vecScale (algebraMap K K⸨X⸩)).sp = F := by
  rw [ModuleFlag.scale_good] at good
  obtain ⟨U,p,rfl⟩ := good.exists_framed
  rw [ModuleFlag.scale_frame]
  change (framed (castL U.val) p).sp = _
  rw [← mapCastA_L]
  exact (ModuleFlag.sp_framed (GeneralLinearGroup.map (algebraMap K K⟦X⟧) U) p).trans
    (congrArg (framed · p) (mapCenter_castA U.val))

variable [Tangent.Current]

def DetectorSystem.logPanel {n : Type} [DecidableEq n] [Fintype n]
    {X : SystemData} {Y : HodgeEstimate n} (L : DetectorSystem X Y) : LogPanel X.X.H n :=
  ⟨Y.c.panel.pull L.j, Y.c.N, Y.c.nil⟩

section
variable [M : World] [Arith M] [AutWorld M] [TwoAdic M]
variable {S : Scale} {X : InternalSystem}
variable {n : Ix} [Finite n.E] (Y : EstimateFamily n)

abbrev link (X : InternalSystem) (Y : EstimateFamily n) := ★(DetectorSystem X Y)

abbrev detectorPanel (L : link X Y) : InternalLogPanel X n.E := ✧L.logPanel

variable (j : S.Pick → Y.Step)

/-- Candidate filtered comparison. -/
def detectorComparison (A : Coeff S.K n.E) (F : ModuleFlag S.K n.E) (W : ModuleFlag ℚ n.E) :
    FilteredComparison S.diagram n.E :=
  ⟨Y.snap S j,F,W,A⟩

def Centered (F : ModuleFlag S.K n.E) : Prop :=
  ∀ p, (Y.snap S j).GradingCompatibility p F ∧
    push ((Y.snap S j).P p).val (F.vecScale (S.twist p)) = Y.flag (Y.landing (j p))

lemma centered {g : JumpContext S X} {t} {L : link X Y}
    {d m e : ℕ} {A : Coeff S.K n.E} {C : Matrix n.E n.E S.K}
    {F : ModuleFlag S.K n.E} {G : S.K → ModuleFlag S.K⸨X⸩ n.E}
    (h : Packet g.x g.j t d m Y L j e A C F G) (perf : Y.ArcCertified S j e) :
    Centered Y j F := by
  obtain ⟨_,V,cue,eq⟩ := h.arcs.cue 0
  rw [h.arcs.zero] at eq
  have sp : V.F.sp = F := (congrArg ModuleFlag.sp eq).trans
    (static_sp F (eq ▸ cue.ready.good))
  rw [←sp]
  exact fun p => ⟨(perf.reads cue p).painted,(perf.reads cue p).center⟩
end

lemma detectorComparison_acts : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {S : Scale} {X : InternalSystem}
    {g : JumpContext S X} {t : Test S X}
    {n : Ix} [Finite n.E] {Y : EstimateFamily n} {L : link X Y}
    {j : S.Pick → Y.Step}
    {d m e : ℕ} {A : Coeff S.K n.E} {C : Matrix n.E n.E S.K}
    {F : ModuleFlag S.K n.E} {G : S.K → ModuleFlag S.K⸨X⸩ n.E} (W : ModuleFlag ℚ n.E),
    Packet g.x g.j t d m Y L j e A C F G → Centered Y j F →
    Acts g t (detectorPanel Y L) (detectorComparison Y j A F W) := by
  eventually M =>
  intro _ _ S X g t n _ Y L j d m e A C F G W h f
  have snap : Y.snap S j = g.snap (I:=n.E) (detectorPanel Y L) := by
    unfold EstimateFamily.snap JumpContext.snap
    congr 1
    funext p
    have u := h.jumps p
    transfer +merge [u]
    rw [u,HodgeEstimate.shot,EmbeddingReturn.pass_shot]; rfl
  refine ⟨snap, ?_, ?_⟩
  · intro p
    have k := (f p).2
    rw [snap] at k
    let P := (g.snap (I:=n.E) (detectorPanel Y L)).P p
    have hp : push P.val (g.panelFlag (I:=n.E) (detectorPanel Y L) p) = Y.flag (Y.landing (j p)) := by
      dsimp only [P,JumpContext.snap,ComparisonFamily.fromPointComparison,JumpContext.panelFlag,EstimateFamily.flag]
      lin_simp
      have u := h.jumps p
      congr 1; transfer +merge [u]
      rw [u]; exact draped ..
    change push P.val _ = _ at k
    change F.vecScale _ = _
    rw [← push_left P.isUnit (F.vecScale _),k,←hp,push_left P.isUnit]
  · intro D
    refine ⟨_, h.conn D, ?_⟩
    transfer +merge
    exact Velocity.pulled L.j Y.c _

lemma detectorComparison_full : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {S : Scale} {X : InternalSystem}
    {g : JumpContext S X} {t : Test S X}
    {n : Ix} [Finite n.E] {Y : EstimateFamily n} {L : link X Y}
    {j : S.Pick → Y.Step}
    {d m e : ℕ} {A : Coeff S.K n.E} {C : Matrix n.E n.E S.K}
    {F : ModuleFlag S.K n.E} {G : S.K → ModuleFlag S.K⸨X⸩ n.E} (W : ModuleFlag ℚ n.E),
    Packet g.x g.j t d m Y L j e A C F G →
    (∀ y, W.vecScale (Rat.castHom (★ℂ)) = Y.weight y) →
    Full g (detectorPanel Y L) (detectorComparison Y j A F W) := by
  eventually M =>
  intro _ _ S X g t n _ Y L j d m e A C F G W h wt p
  refine (wt (Y.landing (j p))).trans ?_
  have u := h.jumps p
  unfold EstimateFamily.weight JumpContext.weight
  congr 1
  transfer +merge [u]
  rw [u]; rfl

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization
