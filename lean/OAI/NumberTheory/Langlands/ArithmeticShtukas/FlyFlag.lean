module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camp.Banner
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Parade.MarchDrum

/-!
# Banners raised at spinning palettes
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

namespace Manifest

variable {q : Fuel} {t : Tempo V}
    {n : ℕ} {a b : Palette g.clock V} {i j : R.Pad V}
    {z₀ : H → g.d.Leg → ℝ}

abbrev flag (M : Manifest V X) (p : Spark g) (d : H → g.d.Leg → ℝ) :=
  p.spin V (d ∘ M.row)

abbrev patch (M : Manifest V X) (a : Palette g.clock V) (k) :=
  a.reindex mainU (M.slice k)

abbrev post (M : Manifest V X) (R : RGov g K L) (i : R.Pad V) (k) :=
  i.piece (M.slice k) mainTempo

omit [Serre.Available] in
lemma patch_flag (M : Manifest V X) (p : Spark g) (d : H → g.d.Leg → ℝ) (k) :
    M.patch (M.flag p d) k = (p.atTurn (d k)).palette mainU := by
  unfold patch flag
  have e : (d ∘ M.row) ∘ M.slice k = fun _ => d k := by ext; simp
  rw [p.spin_reindex, e, p.spin_const]

end Manifest

namespace Camp

variable {C : Camp M v} {q : Fuel} {t : Tempo V} {d : H → g.d.Leg → ℝ}

lemma Secure.flag [Theme.GrowLaw] (h : C.Secure) (o : C.OpenTo d)
    (w : R.Daytrip D q) (ci : X.CI) (hp : p.Short) (ht : (M.beat t).Steady) :
    ∃ i, C.Banner R t p.slot (M.flag p d) i := by
  apply (h.parade w ci).drum_exists ht (o.land.spin hp)
  refine (o.out.turn hp).mono fun k hk => ?_
  change (C.row k).Pal p.slot (M.patch (M.flag p d) k)
  rw [M.patch_flag]
  exact hk.abs_pal

end Camp
end OAI.NumberTheory.Langlands.ArithmeticShtukas
