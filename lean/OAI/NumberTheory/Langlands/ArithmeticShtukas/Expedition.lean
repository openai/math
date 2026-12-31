module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.FlyFlag
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Berths
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore

/-!
# Primary visit expedition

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

abbrev Lander.distance (x : Lander g K s H) (v : H → Vista g K) (k) :=
  (v k).r - x.lag k

namespace Manifest

abbrev solo (M : Manifest V X) (v : H → Vista g K) (x : Lander g K s H) :=
  Camp.solo M v x
abbrev spread (M : Manifest V X) (x : Lander g K s H) := x.map M.row

structure Expedition (M : Manifest V X) (v : H → Vista g K) (x : Lander g K s H)
    (δ : g.d.Leg → ℝ) : Prop where
  secure : (M.solo v x).Secure
  tendsto : Tendsto (x.distance v) X.f (𝓝 δ)
  visit : x.OK X
  room : ∀ᶠ k in X.f, x.Room k (v k)

omit [Serre.Available] in
lemma expedition (M : Manifest V X) (h : x.Parks y X v)
    (hd : Tendsto (x.distance v) X.f (𝓝 δ)) :
    M.Expedition v x δ :=
  ⟨Camp.left_secure M h, hd, h.primary, h.left⟩

structure Sojourn (M : Manifest V X) (v : H → Vista g K) (x : Lander g K s H)
    (δ : g.d.Leg → ℝ) (p : Spark g) (d : H → g.d.Leg → ℝ) : Prop
    extends M.Expedition v x δ where
  opens : (M.solo v x).OpenTo d
  short : p.Short


omit [Serre.Available]
namespace Sojourn

variable (h : M.Sojourn v x δ p d)
include h

lemma pal : (M.solo v x).grounds.Pal p.slot (M.flag p d) :=
  h.opens.land.spin h.short

lemma eligible : (M.solo v x).field.Eligible V (M.flag p d).toRamp :=
  ⟨⟨p.nonempty, h.pal.all⟩, h.secure.land⟩

lemma lit :
    (M.solo v x).field.LitBerth V (M.flag p d).toRamp (M.spread x).visit δ :=
  .of_long h.eligible (List.mem_cons_self) (h.tendsto.comp M.tendsto)

end Sojourn
end Manifest
end OAI.NumberTheory.Langlands.ArithmeticShtukas
