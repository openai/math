module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Expedition
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.Flew
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lander.PathSpark

/-!
# Sortie to primary campaign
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
    {x y z : Lander g K s H} {v : H → Vista g K}
    {p : Spark g}

variable {δ : g.d.Leg → ℝ} {d : H → g.d.Leg → ℝ}
variable {q : Fuel} {t : Tempo V} {i : G.Pad U} {j j' : R.Pad V}

variable {u : Traffic R G s} {b : U.Branch V} {C : Camp M v}

open Traffic

abbrev Manifest.jet (M : Manifest V X) (x : Lander g K s H) := (M.spread x).motion

namespace Camp

abbrev Touch (C : Camp M v) (R : RGov g K L) (S : Finset Nat.Primes)
    (b : U.Branch V) (t : Tempo V) (p : Spark g) (x : Lander g K s H)
    (d : H → g.d.Leg → ℝ) (j : R.Pad V) :=
  Flew R S b t p (M.jet x) C.land (d ∘ M.row) j

abbrev arc (C : Camp M v) (u : Traffic R G s) (D : Depot L) (b : U.Branch V)
    (p : Spark g) (i : G.Pad U) (x : Lander g K s H) (d : H → g.d.Leg → ℝ)
    (j : R.Pad V) :=
  u.arc D b p i (M.jet x) C.land (d ∘ M.row) j

omit [Serre.Available] in
lemma Secure.touch (h : C.Secure) (f : g.Flight S s b (M.jet x) C.land)
    (hj : R.Here C.grounds p.slot t (M.flag p x.lag) j) :
    C.Touch R S b t p x x.lag j :=
  ⟨f, h.land, Lander.twine_spin (r := M.proj) (x := x) (p := p) (b := b), hj⟩

end Camp


namespace Manifest

structure Sortie (M : Manifest V X) (S : Finset Nat.Primes)
    (b : U.Branch V) (v : H → Vista g K) (x : Lander g K s H) (δ : g.d.Leg → ℝ)
    (p : Spark g) : Prop extends M.Sojourn v x δ p x.lag where
  soars : g.Soars S s b (M.spread x)
  fresh : Lags.Fresh b (M.spread x).k

omit [Serre.Available]

lemma sortie (M : Manifest V X) (hp : p.Short) (h : x.Parks y X v)
    (hd : Tendsto (x.distance v) X.f (𝓝 δ))
    (hs : g.Soars S s b (M.spread x)) (hf : Lags.Fresh b (M.spread x).k) :
    M.Sortie S b v x δ p :=
  ⟨⟨M.expedition h hd, Camp.left.opens (Camp.opens M h), hp⟩, hs, hf⟩

lemma Sortie.flight (h : M.Sortie S b v x δ p) :
    g.Flight S s b (M.jet x) (M.solo v x).land := by
  refine ⟨h.soars.flyable.stabilizes, fun w hw => ?_⟩
  have he : w = (M.spread x).visit := List.mem_singleton.mp hw
  exact ⟨_, he.symm, h.soars⟩

lemma Sortie.touch (h : M.Sortie S b v x δ p)
    (hj : R.Here (M.solo v x).grounds p.slot t (M.flag p x.lag) j) :
    (M.solo v x).Touch R S b t p x x.lag j :=
  h.secure.touch h.flight hj

end Manifest
end OAI.NumberTheory.Langlands.ArithmeticShtukas
