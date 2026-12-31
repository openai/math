module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Foyer
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Motor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.Open.Air
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore
import OAI.NumberTheory.Langlands.LatticeModifications.Crossing

/-!
Open traffic supplies motion air for approved shifted pads.
-/


@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

open Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {L : Ac.{0}} [Tensor L]


variable {G : GGov g L}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]

variable (p : Spark g) (z : Fin g.n → ZF K g.ι)

private lemma packets : ((loose g).pack : g.d.High → g.d.High) = id :=
  funext (Stage.pack_last _)

lemma lag_direction : g.lag (loose g) (g.start z) = direction g z := by
  unfold Config.lag
  rw [packets]
  rfl

lemma thrust : g.Weave (loose g) mainU (fun _ => g.start z) :=
  ⟨.of_forall fun _ => by
    unfold Config.Stabilizes
    rw [packets]
    exact g.fixes_start z, _, tendsto_const_nhds⟩

lemma twine :
    g.Twine (loose g) (.id mainU) (fun _ => g.start z)
      (fullSpark p).toRamp (shifted p z).toRamp :=
  ⟨rfl, fun a _ => .of_forall fun _ => tendsto_const_nhds.congr fun _ => by
    change 0 = (p.atTurn _).colors a -
        g.clock.shift (g.lag (loose g) (g.start z)) (p.colors a)
    rw [Spark.atTurn_colors, lag_direction, sub_self]⟩

lemma drift :
    g.DriftTo (loose g) mainU (fun _ => g.start z) 0 (direction g z) := by
  rw [← lag_direction]
  exact Config.DriftTo.zero tendsto_const_nhds

variable [Evaluators K] [Serre.Available.{0}]
variable {R : RGov g K L} {u : Traffic R G (loose g)} {S : Finset Nat.Primes} {q : Fuel}

variable {p z}

theorem motion_air (high : GUp G q (loose g)) (a : u.Open S)
    {i : G.Pad mainU} (hi : OpenPad G (fullSpark p) i)
    (dst : Allowed (shifted p z)) {m}
    (b : (u.weave (.id mainU) (fun _ => g.start z)).Boarded
      (G.gPatch (shifted p z).toRamp) i m) :
    (u.weave (.id mainU) (fun _ => g.start z)).Air (G.coupon _) (G.coupon _) g.dimensions
      p.face i.data m (g.clock.vol (direction g z)) := by
  have c : (u.weave (.id mainU) (fun _ => g.start z)).Crossing fixedBand fixedBand (G.coupon _)
      (G.coupon _) g.dimensions (G.gPatch (fullSpark p).toRamp)
      (G.gPatch (shifted p z).toRamp) p.face p.face (slotScale (g.clock.vol (direction g z))) :=
    ⟨foyer high hi.allowed p.nonempty le_rfl, foyer high dst p.nonempty le_rfl,
      a.woven _ (thrust z), (a.weave (thrust z) (twine p z) (drift z)
        hi.allowed.toVariegated dst.toVariegated).lets _ _⟩
  simpa only [slotScale, p.slots, Finset.prod_singleton] using
    c.air ⟨hi.fits le_rfl,hi.time⟩ b

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
