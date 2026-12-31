module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Manifest.Turnpike
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Postcard
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.PathOps
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lander.Park

/-!
# Year expansion of parkable paths
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {L : Ac.{0}} [Tensor L]

variable [Serre.Available.{0}]
variable {s : Stage g.d.N} {S : Finset Nat.Primes}
variable {R : RGov g K L} {G : GGov g L}

variable {D : Depot L}

variable {H : Type} {X : UFrame H} {M : Manifest V X}
    {N : Type} {Z : UFrame N} {r : X.Reindex Z}
    {x y z : Lander g K s N} {v : N → Vista g K} {e : s.Packet → TimeGroup K}
    {p : Spark g}

variable {δ : g.d.Leg → ℝ} {d : H → g.d.Leg → ℝ}
variable {q : Fuel} {t : Tempo V} {i : G.Pad U} {j j' : R.Pad V}

variable {u : Traffic R G s} {b : U.Branch V}

open Traffic

open scoped MotionKit
variable {Ξ : Galaxy g K} {o : Payroll D R Ξ} {m : H → Ξ.Table}

namespace Manifest.Turnpike

variable {t₀ : Tempo U} (w : M.Turnpike r b t₀ t) (hx : Lander.Path S Z x y v)

include w

omit [Serre.Available] in
lemma late : Lander.Late b (M.hitch r) := .of_forall w.after

omit [Serre.Available] in
lemma near (cmp : x.Compares z Z e) :
    g.WindNear s b (M.jet (x.map r))
      (((fun _ => e) ∘ b.base) * M.jet (z.map r)) := by
  have j := cmp.near w.late
  exact j

include hx

lemma arrival [MotionKit] (day : R.Daytrip D q) (hp : p.Short) :
    ∃ j, (Camp.joint M (v ∘ r) (x.map r) (y.map r)).Arrival R S b t p (x.map r) j := by
  have parks := hx.toParks.map r
  exact Camp.arrival day (Camp.joint_secure M parks) hp w.ci w.steady
    (Camp.opens M parks) (hx.flight w.late)


omit [Serre.Available] in
lemma launch (hp : p.Short) (dist : Tendsto (x.distance v) Z.f (𝓝 δ)) :
    M.Sortie S b (v ∘ r) (x.map r) δ p := by
  have good (i) : (M.spread (x.map r)).OK (b.over i) :=
    hx.primary.map ⟨_, w.after i⟩
  refine M.sortie hp (hx.toParks.map r) (dist.comp r.tendsto)
    ⟨hx.prime, .of_forall good, ?_⟩ (fun i => (good i).escapes)
  refine ⟨1, .of_forall fun _ => tendsto_const_nhds.congr fun _ => ?_⟩
  exact (mul_inv_cancel _).symm

end Manifest.Turnpike
end OAI.NumberTheory.Langlands.ArithmeticShtukas
