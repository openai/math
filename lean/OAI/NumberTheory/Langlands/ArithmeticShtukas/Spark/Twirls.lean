module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.WindOps
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.Short.SparkMission
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tandem
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore

/-!
# Spinning palettes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {s : Stage g.d.N} {S : Finset Nat.Primes}

open Supply

namespace Spark

abbrev twirl (p : Spark g) (V : UFrame J) (h : J → s.Packet → TimeGroup K) :=
  p.spin V (g.lag s ∘ h)

abbrev roll (p : Spark g) (U : UFrame I) (V : UFrame J)
    (h : J → s.Packet → TimeGroup K) : Tandem g U V :=
  ⟨p.palette U, (p.twirl V h).colors⟩

variable {p : Spark g} {b : U.Branch V}
    {h z : J → s.Packet → TimeGroup K} {k : I → s.Packet → TimeGroup K}

omit [Group K] [TopologicalSpace K] [GalCompact K] in
lemma twirl_col (a) : (p.twirl V h).col a =
    g.relag s h (fun _ => p.colors a) := by
  funext j
  change (p.spin _ _).colors j a = _
  rw [spin_colors, atTurn_colors]
  rfl

lemma Short.twirl_pal (hp : p.Short) (hw : g.Weave s V h) :
    (g.district s J).Pal p.slot (p.twirl V h) :=
  p.spin_pal V (fun a => (hp.packet V s a).relag hw.lim)

omit [Group K] [TopologicalSpace K] [GalCompact K] in
lemma roll_weld :
    Ramp.Weld (g.Weft s b h) (p.roll U V h).src.toRamp (p.roll U V h).tgt.toRamp := by
  intro a _
  change g.Weft s b h (fun _ => p.colors a) ((p.twirl V h).col a)
  rw [twirl_col]
  exact Config.Weft.exact

lemma twirl_weld (near : g.WindNear s b ((k ∘ b.base) * h) z) :
    Ramp.Weld (g.Weft s b h) (p.twirl U k).toRamp (p.twirl V z).toRamp := by
  intro a _
  rw [twirl_col, twirl_col]
  exact Config.Weft.relag_iff.mpr (near.symm.weft Config.Weft.exact)

end Spark
end OAI.NumberTheory.Langlands.ArithmeticShtukas
