module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Braided

/-!
# For glass, reduced to the paired pin loom
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace

set_option backward.isDefEq.lazyProjDelta false
open LatticeModifications Supply PIT Emission Cuisine Tide Stereo Cache
open Podium Galley DG _root_.CategoryTheory Filter
open scoped Ac

class LoomLaw : Prop where
  spins {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] [Db.Law] [CanvasLaw]
      {S : Store} {r : S.Routes} [S.Pulls]
      {a o : Room K r} [a.U.CI] [o.U.CI]
      {e : Link a o} {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}
      {s : ℕ → ℕ} {x y : Panel} {d : ℕ} {σ : Strait (x.twin y)}
      (W : u.Awake (x.twin y).face (joint r)) :
    e.Beside s d x y → Rigged a (x.twin y) → Rigged o (x.twin y) → σ.Sound →
      Timber a (x.twin y) ∧
      ∃ (ι : Type) (_ : Fintype ι) (d : ι → ℕ)
        (s : Lab.Stencil ι (x.twin y).face) (p : Tracer a _ d s) (q : Tracer o _ d s),
        Braided W σ p q

theorem glassLaw [DayLaw] [CastLaw] [CanvasLaw] [ScannerLaw] [WakeLaw]
    [PrismLaw] [Probe.PricingAPI] [InkLaw] [Rollout.Tools] [MedalLaw] [LoomLaw] : GlassLaw where
  shines W v Ω b h x y := by
    obtain ⟨w,_,_,_,_,_,_,s⟩ := LoomLaw.spins W b x.rig y.rig x.sound
    exact parallel W v h x y (s.sync (polished x.rig) (polished y.rig) w _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
