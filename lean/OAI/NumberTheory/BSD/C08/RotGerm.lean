module

public import OAI.NumberTheory.BSD.C08.Core.Sample
public import OAI.NumberTheory.BSD.C08.Rot

public section

open Filter Topology

namespace OAI.NumberTheory.BSD.Rot

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr}
variable {G : PhaseGroup} (R : Rot V G)

structure Germ where
  u : Ultrafilter V.Sample
  θ : Z G
  pu : u.map PlaceEnv.Sample.n = Rot.up
  tends : Tendsto (fun s : V.Sample => R.θ s.n s.p s.e) u (𝓝 θ)
  good (F : V.Sample → ℝ) (hn : ∀ s, 0 ≤ F s)
    (ht : ∀ᶠ n in Rot.up, V.Tame F n)
    (hz : Tendsto (V.total F) Rot.up (𝓝 0)) : Tendsto F u (𝓝 0)

end OAI.NumberTheory.BSD.Rot
