module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.TollEcho
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.RSlip.TollRibbon
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Auditorium
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.ROvation.Voice
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.RShelf.RShelfWalk

/-!
# Reprise at the solo appointment
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Emission Lab

variable {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
    {I : Type} {U : UFrame I}
    {L : Ac.{0}} [Tensor L]
    [Serre.Available.{0}]
    {R : RGov g K L}

variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    {κ : TFun N L} {m : Seal.Mode}
  [BareLaw] [StandardLaw] [Theme.GrowLaw] [CableKit]
  [DriveLaw N] [CurtainLaw N] [SampleMileage N] [BookLaw]
  [Price.InitialAPI] [SplitLaw]

namespace Service.ROvation

open Loop

variable {d : Donor K} {Q : Service g.setup L d.p}
  {a : Q.film.Tariff (bareDepot L m)}
  {r : Q.RHitch R} {k : g.d.High → ℤ} {b : Spark g} {p : AbsPlan g K}
  {q : Fuel}

lemma soloReprise
    (ρ : Q.ROvation d r) (θ : Q.scope.theta = g.frob d.F)
    (l : Q.LagLodge a)
    (up : RUp R q) (h : R.year.Hum κ)
    (good : ∀ w, (Q.film.year w).Hum κ)
    (rose : Rosette d.p Q a κ)
    (hb : b.Short) (s : p.Shows d k)
    {n i} (hi : R.Seat p n (b.rotated d k).swatch i) (c : Multiplier) :
    R.Reprise h m p b.face (b.rotated d k).swatch i
      (Q.plainClaim r a c b.face (g.plainLag Q.scope k b.colors) i) := by
  have := StandardLaw.main_valid.ci
  have rg := up.ringing hi.ok hi.canvas hi.canvas.nonempty le_rfl
  have sl := ρ.soloSlip θ l hb s hi (fun _ => c)
  refine ⟨?_, ?_, ?_⟩
  · exact (rg.once.grown hi.apt).warm (fun _ => h) m
  · exact sl.ribbon (spark_lights d.p hb (subset_refl _)) s.nonneg h good rose
  · let X := two mainU
    have elig : (County.absolute p).Eligible X ((b.rotated d k).ramp _) :=
      ⟨Swatch.Canvas.static hi.canvas _,hi.ok⟩
    have lit := s.lit elig (Y := b.colors) (fun _ a _ => Spark.rotated_fold a)
      (fun a _ => hb.all_range d a)
    have sh := ρ.lagShelf θ l lit rfl ((b.rotated d k).spot X) (fun _ => c)
    have e : Q.landing (I := Σ _ : MainIdx, MainIdx) (.constant d k)
        ((b.rotated d k).ramp _) = fun _ => g.plainLag Q.scope k b.colors :=
      funext fun _ => congrArg (g.plainLag Q.scope k) (funext Spark.rotated_fold)
    rw [e] at sh
    have s₁ := rg.slow_fits hi.apt
    have s₂ := rg.fast_fits hi.apt
    exact claimSleeve (bareLaw L m) (R.backdrop p (b.rotated d k).swatch) hi.apt.in_time sl
      (sh.ticket s₁) (sh.ticket s₂)
      (sh.walk (bareLaw L m) s₁ s₂ (Tempo.left_le_right hi.apt.in_time hi.apt.in_time))

end Service.ROvation
end OAI.NumberTheory.Langlands.ArithmeticShtukas
