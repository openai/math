module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Window

/-!
# Single matched yoke needed for the specialization comparison
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
open LatticeModifications Cuisine Tide Emission Supply Cache
open DG Podium Galley


set_option backward.isDefEq.lazyProjDelta false

class GlassLaw : Prop where
  shines {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] [Db.Law]
      {S : Store} {r : S.Routes} [S.Pulls]
      {a o : Room K r} [a.U.CI] [o.U.CI] {M : Type} [GeneralizedBooleanAlgebra M]
      {e : Link a o} {g : SSP.Gate a.br.W o.br.W}
      {s : ℕ → ℕ} {x y : Panel} {d : ℕ} {σ : Strait (x.twin y)}
      {ρ : Jacquard a M} {τ : Jacquard o M} {u : Arc e g}
      (W : u.Awake (x.twin y).face (joint r))
      (v : JointWord a (x.twin y)) (Ω : M) :
    e.Beside s d x y →
    Ticket e σ ρ τ →
    Abundant σ ρ Ω → Abundant σ τ Ω →
    Parallel (F := (e.pass (x.twin y).face (joint r)).h) σ
      (w := W.echo v) (v := v) (W.start v (.unit g)) ρ τ Ω

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
