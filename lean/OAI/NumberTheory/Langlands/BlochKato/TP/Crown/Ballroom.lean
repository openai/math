module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Dress
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Festival

/-!
# Ballroom

The Crown rehearsal is fit for festival. Instantiate the festival
predicate locally at a uniform to obtain finite test criteria.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown

open Studio Armor CMP Local FIN

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {p : ℕ} [Fact p.Prime] {S : Finset VPlace} {s : Stage K} {e : Court s}

/-- FIN festival conclusions needed on a stage. -/
def Ballroom (s : Stage K) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
    (F : Festival s p I), F.Hyp → F.Conclusions

private lemma lit {E : Point} {W : Nominal E.R} {B : Album W}
    (s : B.Sky) (o : B.Basic) : B.Lit := by
  constructor
  intro M T i v f lc inv X a
  have h : OverLoc v {i} a :=
    ⟨⟨lc.comp_continuous (continuous_apply i),
      fun _ _ e ↦ congrArg f (e i (Finset.mem_singleton_self _))⟩, fun _ _ ↦ inv ..⟩
  exact ⟨s.beam_at o h, s.beam_vertex o h⟩

namespace Uniform

variable {I : Type} [Fintype I] [DecidableEq I]
  {k : BKF.Kit p I} {w : k.Wing} {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]}
  (u : Uniform e S w ρ) (a : Axes s.b)

def festival : Festival s p I :=
  ⟨S, here u.safe, a.J, Real.log 2, e.B, e.affix, k, w, ρ, e.g p, u.tier, u.coat⟩

lemma festivity : (u.festival a).Hyp :=
  ⟨e.ready, e.chord, e.strong, e.checked, e.illustrated, scene u.safe, rfl, a.card,
    a.wide, u.safe, u.sound, u.wing, u.res, u.ink, e.lighthouse.vicinal p,
    (e.lighthouse.aglow p).detect, (e.lighthouse.aglow p).horizontal, u.seated, u.warren⟩

lemma criteriaT (ball : Ballroom s) (tate : k.Tate) :
    Criteria.Tate s p e.B (w.ink ρ) u.tier S (Real.log 2) a.J (here u.safe) :=
  (ball _ (u.festivity a)).detect tate

lemma criteriaV (ball : Ballroom s) {r : ℕ} (seed : (w.ink ρ).Seed archSpot r) :
    Criteria.V s p e.B (w.ink ρ) u.tier S (Real.log 2) a.J (here u.safe) r :=
  (ball _ (u.festivity a)).vTest (lit e.sky e.checked.toBasic) r seed

end Uniform
end OAI.NumberTheory.Langlands.BlochKato.TP.Crown
