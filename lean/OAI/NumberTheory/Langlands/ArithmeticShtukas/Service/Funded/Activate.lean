module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Funding
public import OAI.NumberTheory.Langlands.Staging

/-!
# Service activation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology Supply Emission Rush

variable {F : Type} [Field F] [NumberField F]
variable {L : Ac.{0}} [Tensor L]

namespace Service

variable {g : FieldSetup F} {p : Nat.Primes} {Q : Service g L p} {q : Fuel}
variable {y : ℕ → g.QuakeShape} {f : Face}

lemma Funded.site (h : Q.Funded q) {t : Terrain Q.scope y} {w : ℝ}
    (fn : f.Nonempty) (fit : Terrain.Fits f t) (hw : 1 ≤ w) :
    Q.film.Site ⊤ Q.dials (fun _ => g.clock.totalDim) f t w :=
  ⟨h.tempo, h.sunrise fn (fit.const _ |>.season)
    (fun _ _ => (fit.const _).seasonIn _) (.of_forall fun _ => hw)⟩

lemma Funded.active (h : Q.Funded q)
    {J : Type} {V : UFrame J} {T : J → Terrain Q.scope y} {W : J → ℝ}
    {γ : TempoBand (stage V)}
    (fn : f.Nonempty) (ci : V.CI) (time : γ.time (finalTempo V))
    (s : Terrain.Season (stage V) f (T ∘ Sigma.fst))
    (ok : ∀ t, γ.time t → Terrain.Season.In f (T ∘ Sigma.fst) t.regime.lo)
    (w : ∀ᶠ j in V.f, 1 ≤ W j) :
    Q.film.Active γ Q.dials (fun _ => g.clock.totalDim) f T W where
  ci := ci
  time := time
  sunrise := h.sunrise (W := W ∘ Sigma.fst) fn s ok
    (((stageStep V).reindex.eventually_iff (P := fun j => 1 ≤ W j)).mpr w)
  rows := by
    have fs : ∀ᶠ j in V.f, Terrain.Fits f (T j) :=
      ((stageStep V).reindex.eventually_iff (P := fun j => Terrain.Fits f (T j))).mp s.fits
    exact (fs.and w).mono fun _ a => ⟨_,h.site fn a.1 a.2⟩

end Service

end OAI.NumberTheory.Langlands.ArithmeticShtukas
