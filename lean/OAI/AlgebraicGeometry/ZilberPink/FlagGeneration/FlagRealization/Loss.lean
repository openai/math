module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.BettiComparison
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Filtration
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FormalDetection.Specialization
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Segment

/-!
# Detecting filtration loss along a boundary
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags

open Period Availability Nonstandard Transport

lemma reflect_loss : ∀ᵂ M, ∀ (n : Ix) [Finite n.E]
    (N H : iMat ℂ n.E n.E) (F : iFlt ℂ n.E) (m : ℤ),
    ☆(Antitone F) → (asFlt ℂ n.E F).Good →
    LossMod (asMat ℂ _ _ N) (asFlt ℂ _ F) m (asMat ℂ _ _ H) →
    ☆(LossMod N F ⬡(m : ★ℤ) H) := by
  eventually M =>
  intro n _ N H F m anti good l
  let A : iFlt ℂ n.E := ✧(F.map H)
  let B : iFlt ℂ n.E := ✧(fun p => F.shift ⬡(m : ★ℤ) p ⊔ N.mulVecLin.range)
  have a : asFlt ℂ n.E A = (asFlt ℂ n.E F).map (asMat ℂ _ _ H) := by
    lin_simp
    congr 1
    transfer +zeta +merge; rfl
  have b (p) : asFlt ℂ n.E B p = (asFlt ℂ n.E F).shift m p ⊔
      (asMat ℂ _ _ N).mulVecLin.range := by
    lin_transfer +zeta +merge
    rfl
  suffices ☆(A ≤ B) by
    transfer +zeta +merge [this]
    exact LossMod.iff.mpr this
  apply ‡(asFlt_reflectsLe ℂ) n.E
  · transfer +zeta +merge [anti]
    exact fun _ _ e => Submodule.map_mono (anti e)
  · transfer +zeta +merge [anti]
    exact fun _ _ e => sup_le_sup (anti (sub_le_sub e le_rfl)) le_rfl
  · obtain ⟨p,q⟩ := good.bot
    use p
    rw [a,ModuleFlag.map,q,Submodule.map_bot]
  · obtain ⟨p,q⟩ := good.top
    use p+m
    rw [b,ModuleFlag.shift,add_sub_cancel_right,q,top_sup_eq]
  intro p
  rw [a,b]
  exact LossMod.iff.mp l p

variable [Tangent.Current]

section
variable [M : World] [Arith M] {n : Ix} [Finite n.E]
variable (Y : EstimateFamily n)

/-- Scan along a face leg, testing externally. -/
def Sweep (y : Y.Mark) (a : Y.Slope) (r : ★ℝ) (m : ℕ)
    (H : Matrix n.E n.E (★ℂ)) : Prop :=
  ∀ z, cnorm z < r → Y.continuous y a z ∧ Y.straight y a z ∧
    (Y.flag (Y.visit y a z)).Good ∧
    LossMod (bettiResidue Y) (Y.flag (Y.visit y a z)) m H

abbrev axis {X : InternalSystem} (L : link X Y) : Y.Slope := ✧L.direction

end

lemma visit_zero : ∀ᵂ M, ∀ {n : Ix} (Y : EstimateFamily n) (y : Y.Mark) (a : Y.Slope),
    Y.visit y a 0 = y := by
  eventually M =>
  intro n Y y a
  transfer +merge
  exact HodgeMetric.leg_start ..

open Filter _root_.Topology in
lemma scan : ∀ᵂ M, ∀ {n : Ix} [Finite n.E] {X : InternalSystem} [Finite X.rank.E]
    (Y : EstimateFamily n) (L : link X Y) (m : ℕ) (y : Y.Mark)
    (H : Matrix n.E n.E (★ℂ)) (D : Matrix X.rank.E X.rank.E (★ℂ)) (r : ★ℝ),
    ☆(L.Scans ⬡(m : ★ℕ)) → ☆(∃ s, y = L.j.lift s) → 0 < r →
    H * bettiResidue Y = 0 → bettiProjection Y L * H = D * bettiProjection Y L →
    Sweep Y y (axis Y L) r m H →
    ∃ a : ★ℂ, D = a • (1 : Matrix _ _ (★ℂ)) := by
  eventually M =>
  intro n _ X _ Y L m y H D r sc ym rp hz sq sw
  obtain ⟨H,rfl⟩ := ‡(asMat_surjective ℂ) _ _ H
  obtain ⟨D,rfl⟩ := ‡(asMat_surjective ℂ) _ _ D
  let a := axis Y L
  have knot (z : ★ℂ) (rz : cnorm z < r) :
      Y.continuous y a z ∧ Y.straight y a z ∧
      ☆(LossMod Y.c.nc (Y.hodge (Y.walk y a z)) ⬡((m : ℤ) : ★ℤ) H) := by
    obtain ⟨c,s,g,l⟩ := sw z rz
    refine ⟨c,s,?_⟩
    have h : ☆(Antitone ⬡((✧(Y.hodge ⬡(Y.visit y a z)) : iFlt ℂ n.E))) := by
      transfer +merge
      exact (Y.c.fiber _).opposed.antiF
    have e := ‡reflect_loss n _ H _ m h g l
    transfer +merge [e]
    exact e
  unfold bettiResidue at hz; unfold bettiProjection at sq
  unfold EstimateFamily.continuous EstimateFamily.straight at knot
  simp only [Int.cast_natCast] at knot
  lin_transfer +zeta +merge [sc,ym,rp,hz,sq,knot]
  rintro s ⟨x,rfl⟩ p z e h
  let := L.dec
  have sm : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ < r :=
    Metric.eventually_nhds_iff.mpr ⟨r,p,fun {_} lt => by simpa using lt⟩
  have g := sm.mono h
  exact s.scalarTest x _ (HodgeMetric.leg_start ..)
    (g.mono (fun _ l => ⟨l.1,l.2.1⟩)) H D z e (g.mono fun _ l => l.2.2)

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization
