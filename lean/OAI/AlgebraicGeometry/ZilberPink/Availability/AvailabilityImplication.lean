module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.GenerationImplication
public import OAI.AlgebraicGeometry.ZilberPink.Availability.CenterProgram
public import OAI.AlgebraicGeometry.ZilberPink.Availability.ArcCertification
import OAI.AlgebraicGeometry.ZilberPink.Availability.CenterRuns
import OAI.AlgebraicGeometry.ZilberPink.Availability.Refinement

/-! Reading a whole broadcast to get the service objective. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open Nonstandard Grid Transport

variable [Tangent.Current]
section
variable [M : World] [Arith M] [BandRules M] [AutWorld M]
variable {i j : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]

open Period

namespace Broadcast
variable {S : Scale} {v : ℕ} {N : ℕ → ℕ} {b : Broadcast S v N}
variable {X : InternalSystem} {e : ★TensorExpr} [Finite (X.track e).E] {d w : (X.track e).E → ℤ}
variable {L : PacketBook S.I} {j : ∀ t, CardAt L t → Jump X}
variable (r : (p : S.Pick) → CardAt L p.1)

private abbrev objectiveDiagram (j : ∀ t, CardAt L t → Jump X) (e : ★TensorExpr) [Finite (X.track e).E] :=
  target X e S.twist (fun p => j _ (r p))

private lemma answer {m : ℕ} {F : ModuleFlag S.K (X.track e).E} {x}
    (bk : DiscChoices S) (whole : b.Whole)
    (picks : ∀ p, cardAut (r p) = p.aut)
    (run : Run S X x (fun p => j _ (r p)) e m d w)
    (high : High X e S.K.subtype (tplace X x) d F)
    (target_ : TargetSpec X e S.twist (fun p => j _ (r p)))
    (q : ∀ y, quiescent (chroma X e y) = asleep X e d y) :
    Nonempty (Answer X m v N S.I L S.k S.b₀ S.b₁ S.K j e d w F) := by
  let T := objectiveDiagram r j e
  obtain ⟨D,lo,cost,match_⟩ := run.focus
  have ref : Both Limited (T.move b.refpt (0 : ★ℤ)) :=
    (target_.move b.refpt (0 : ★ℤ)).symm ▸ dy_both _
  obtain ⟨bound,tune⟩ := whole.reset ref high.high (run.high _ high) lo target_.still
  obtain ⟨E,like,c,wgt⟩ := exact_weight b.good cost match_
  have t := tune.regauge (D := fun s => E (b.visit s)) (fun s => like (b.visit s))
  refine ⟨⟨b.U,b.β,b.window,b.meter,fun s => r (b.visit s),fun s => E (b.visit s),
    fun _ => c _,fun s => wgt (b.visit s),?_,fun _ _ _ _ => whole.marker bk.millRules,?_⟩⟩
  · intro s
    exact (target_.H (b.visit s)) ▸ bound (b.visit s)
  · intro J h
    apply (t.sync h).congr
    intro s
    let p := b.visit s
    change untwist ((target X e _ _).move p _) ((b.meter s).run J
      (scene (target X e _ _) F E p)) = _
    erw [target_.move p (0 : ★ℤ), scene, target_.P p, target_.H p, q]
    change untwist (dyGL _) _ = ValuedLattice.pull _ ((b.meter s).run J (display X e d F (r p) _ _))
    rw [untwist_dy,display,picks]
    rfl

end Broadcast

end

def Live : Prop :=
  ∀ᵂ M, ∀ [AutWorld M] [BandRules M],
    ∃ (v : ℕ) (N : ℕ → ℕ) (c : ★ℝ), Limited c ∧ 1 ≤ c ∧ CentersDefined v N c

theorem availableOfGeneration (back : ArcCertification) (air : Live) : GenerationImpliesAvailability := by
  unfold Live at air
  unfold GenerationImpliesAvailability
  eventually M =>
  intro _ _ X g _
  rintro ⟨u,build⟩
  have p := ‡air
  obtain ⟨v,N,c,lc,hc,on⟩ : ∃ v N c, Limited c ∧ 1 ≤ c ∧ CentersDefined v N c := p
  refine ⟨u,v,N,?_⟩
  intro I L k α b₀ b₁ K x j e _ n d w F h
  obtain ⟨T,a,γ,r,picks,t⟩ := ‡stage h.call lc hc
  let S := staging T k a γ b₀ b₁ c K
  obtain ⟨b,whole⟩ := on S t.good le_rfl
  exact Broadcast.answer (S := S) r (‡back S t.good) whole picks
    (build _ _ _ t e n d w h.stock h.cost h.marks) h.high
    (‡target_spec g e _ _) (‡quiescent_chroma g h.marks)

end OAI.AlgebraicGeometry.ZilberPink.Availability
