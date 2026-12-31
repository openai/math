module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Maker.Imprint
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tips.Silent

/-!
Payload availability and obtaining the published edition.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications _root_.Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {L : Ac.{0}} [Tensor L]

variable [Serre.Available.{0}]
variable {s : Stage g.d.N} {S : Finset Nat.Primes}
variable {R : RGov g K L} {G : GGov g L}

variable {D : Depot L}

namespace Maker

open _root_.CategoryTheory SatakeEq DG

variable (t : Maker G)

variable {d : Donor K} {Q : Service g.setup L d.p} {h : Q.GHitch K G (Stage.last g.N_pos)}
    {a : Q.film.Tariff D} {u : Traffic R G (Stage.last g.N_pos)}
variable {roots : Donor K → g.Emb → Fin g.n → ℂˣ}

lemma edition_eq (trial : Q.Trial d h a) (η) (c : Multiplier) :
    t.edition D η d Q h a c =
      t.triple D η ((Q.tips d h a).read (fun _ => c) t.p t.i) := by
  unfold edition
  refine congrArg (t.triple D η) (trial _ t.short t.full ?_).symm
  exact Lags.fresh_left _ (l := fun _ n j => ((Fin.val j + 1) * n : ℕ))
    (fun _ => Lags.ray Fin.val Fin.val_injective)

def Covered (G : GGov g L) : Prop :=
  ∀ (p : Spark g) (i : G.Pad mainU),
    p.Short → G.GApt (p.ramp _) i → i.tempo = mainTempo →
      ∃ t : Maker G, p = t.p ∧ i = t.i

def Supplies (u : Traffic R G (Stage.last g.N_pos)) (S : Finset Nat.Primes)
    (roots : Donor K → g.Emb → Fin g.n → ℂˣ) (x : Tips D G) : Prop :=
  ∀ (t : Maker G) (c : Multiplier),
    ∃ act, t.Driven D u act ∧ t.Imprint D S roots act (x.read (fun _ => c) t.p t.i)

variable {V : Type} {e : PlacementData (ZF K g.ι) V} {r : V → Multiset ℂ}

lemma Supplies.edition (covered : Covered G) (trial : Q.Trial d h a)
    (ok : Supplies u S roots (Q.tips d h a)) (detect : ¬ (Q.tips d h a).Silent)
    (lifts : HasLifts e (fun p => g.Marked S roots (r p))) :
    ∃ (t : Maker G) (c : Multiplier) (η : _), t.Legitimate D u η ∧
      (t.edition D η d Q h a c).Experiments motionWeight e r := by
  unfold Tips.Silent at detect
  push Not at detect
  obtain ⟨c, p, i, hp, hi, hv, ne⟩ := detect
  obtain ⟨t, rfl, rfl⟩ := covered _ _ hp hi hv
  obtain ⟨act, v, imprint⟩ := ok t c
  have := v.entry
  refine ⟨t, c, peel act, v.legitimate, ?_⟩
  rw [edition_eq t trial]
  exact imprint.experiments v ne lifts

end Maker
end OAI.NumberTheory.Langlands.ArithmeticShtukas
