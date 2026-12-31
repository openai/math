module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.ClaimSample
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.ClaimRepeat
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Loop
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.SleeveRule

/-!
# Sleeve at a stationary claim
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Service

open LatticeModifications Supply Emission Lab

variable {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
    {I : Type} {U : UFrame I}
    {L : Ac.{0}} [Tensor L]
    [Serre.Available.{0}]
    {R : RGov g K L}

variable {P : Nat.Primes} {D : Depot L}
  {Q : Service g.setup L P} {r : Q.RHitch R}
  {a : Q.film.Tariff D}
  {α : r.Guide} {A : Face} {i : R.Pad U}
  {y : ℕ → g.setup.QuakeShape}
  {T : Terrain Q.scope y} {c : Multiplier} {v v₁ v₂ : ℝ}

abbrev plainClaim (Q : Service g.setup L P) (r : Q.RHitch R)
    (a : Q.film.Tariff D) (c : Multiplier) (A : Face) (T : Terrain Q.scope y) (i : R.Pad U) :=
  Q.rClaim r a (fun _ => c) A A (fun _ => T) i

open Loop Filter _root_.CategoryTheory

variable [Theme.GrowLaw] [CableKit] [Price.InitialAPI] [BookLaw] [SplitLaw]
  [U.CI]

lemma claimSleeve (l : D.Law) (B : R.script.Request)
    (vi : i.tempo.Valid)
    (ui : Q.RSlip α a (fun _ => c) A A (fun _ => T) i v)
    (u₁ : Q.RSlip α a (fun _ => c) A A (fun _ => T) (left i) v₁)
    (u₂ : Q.RSlip α a (fun _ => c) A A (fun _ => T) (right i) v₂)
    (w : (D.walk (R.years _) (patch B _) A A (left i) (right i)).pull
      (Q.plainClaim r a c A T (right i)) = Q.plainClaim r a c A T (left i)) :
    Venue.Sleeve U (fun _ => R.hub D A i) (D.accel R.year B A A i)
      (Q.plainClaim r a c A T i) (fun _ => Q.plainClaim r a c A T i) := by
  have st : Venue.Sleeve U (fun _ => R.hub D A i)
      (D.scan (R.years _) (.id (two U)) A (right i).data) (Q.plainClaim r a c A T (right i))
      (fun _ => Q.plainClaim r a c A T i) :=
    u₂.sample_rClaim (f := .id (two U)) (t := fun _ => i.tempo)
      l inferInstance Function.bijective_id ⟨v,ui.receipt.pos l,tendsto_const_nhds⟩
      (.of_forall fun j => vi.sample U j) (.of_forall fun _ => ui)
  have st₁ := st.pre (D.walk (R.years _) (patch B _) A A (left i) (right i))
  rw [w] at st₁
  have st₀ := st₁.pre (D.echo (R.years I) (slow U) A i.data)
  have e : (D.echo (R.years I) (slow U) A i.data).pull
      (Q.plainClaim r a c A T (left i)) = Q.plainClaim r a c A T i :=
    ui.repeat_rClaim l (vi.sync_left _) u₁
  rw [e] at st₀
  exact st₀

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Service
