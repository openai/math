module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Station
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.SampleAir
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Echoing
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Incl
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Air
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.HallGreen

/-! The UV transmitter assembly. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications PIT Supply Cuisine Emission

open Tide Probe Lab _root_.Filter

-- Projection aliases.
set_option backward.isDefEq.lazyProjDelta false

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I : Type} {U : UFrame I} {S : Theme I} {x : Years K S}
variable {p : x.Buttons} {s : ℕ → ℕ} {F : Face} {m : S.Records} {c : Seal.Mode} {σ : Bay F}

variable {R : Recipe U (x.lamp m) (Set Unit)}

theorem broadcasting [CanvasLaw] [CastLaw] [ZenithLaw] [DayLaw] [Forge.DialLaw] [BareLaw]
    [UpwindLaw] [FlywheelFactory] [Bonanza] [Guild] [Salaire.Law] [PairMintLaw]
    [Bare.Hand] [EdenLaw] [SealLaw] [PackLaw] [PileLaw] [Test.RFLaw]
    (q : ∀ {J : Type} {W : UFrame J} {N : J → Type} {V : ∀ j, UFrame (N j)}
      (π : (W.bind V).Reindex U), x.GlassTruss π m)
    (up : c.up) (hp : Primed U p s F m) (b : σ.Sound) (l : ULit σ m R) :
    Broadcasting p s c σ m R := by
  have ha : Bears x U c F m σ.Wide R Set.univ (Arch.vertex x U F m)
      (antenna x U c σ m R).arrow :=
    stations up hp b l _
  have sound := echoing (c := c) hp b l Set.univ
  have age := hp.age.choose_spec
  constructor
  · intro v; exact stations up hp b l v
  · intro e
    obtain ⟨f,h,u⟩ := Bears.edge_loop ha ha l.live.choose_spec.1 sound.broad
      (ZenithLaw.polished age).toProduction age.anchor.calibrated
      F.window_covers F.window_enters
      ((gather x U F m).map (Arch.strokeEdge x U F m e.voice (e.close U)))
    exact ⟨f,h.symm,fun g k => u g k.symm⟩
  · intro n r ρ i hp' l' cross peg
    exact climb (v := Arch.vertex x U F m)
      (u := (antenna x U c σ m R).arrow) (u' := (antenna x U c σ n r).arrow)
      i sound (echoing hp' b l' Set.univ) cross peg.incl peg.shape ha
      (stations up hp' b l' (Arch.vertex x U F n))
  · intro J T y V p' br k n r ρ plug h hp' l' cross peg
    exact fly (a := peg.admits) (v := Arch.point x U F m)
      (u := (antenna x U c σ m R).arrow) (u' := (antenna y V c σ n r).arrow)
      h ((age.fertile c).resolves (age.varied hp.wide))
      sound (echoing hp' b l' Set.univ) cross peg.carry ha
      (stations up hp' b l' (Arch.vertex y V F n))
  · intro J W N V π r h g cross peg
    obtain ⟨B,v,hv,rv⟩ := sample_air
      (u' := fun j => (antenna _ (V j) c σ _ (r j)).arrow)
      h (q π) sound.broad cross ha
      (g.mono fun j e => stations up e.1 b e.2 _) peg
    exact ⟨B,v,hv,.of_forall rv⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
