module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CellularTrace.Packet
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CellularTrace.TestLattice
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.WitnessAPI
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.WitnessPerm

/-!
# Realizing test packets

Over the geometric line we realize all levels using a single cover
and a single motion. Here the deck/Frobenius combination happens:
the sail's main map on the geometric cover `V` covers both

* `wind.main` on the geometric line,
* the specified deck endomorphism on the arithmetic cover.

There will thus be three compatible point counts: on this `V`, on
the completion, and on the boundary.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle

open Function OAI.NumberTheory.Transcendence Deep
open _root_.AlgebraicGeometry CategoryTheory

namespace Test
open La Sea

variable {p ℓ r : ℕ} [Fact p.Prime]

open Limits

/-- Model and movement for a geometric permutation realization. -/
structure Voyage [Fact ℓ.Prime] (P : Packet p ℓ) (r : ℕ) where
  V : Scheme.{0}
  g : V ⟶ Sp (Gg p)
  [fin : IsFinite g]
  M : (C p).Model g
  S : Coast.Sail M (wind p r)
  w (n) : Witness g (base (P.F n)) (ZMod (ℓ^n))
  red {n m} (h : n ≤ m) :
    (w m).Align (w n) (baseMap (P.map h)).arrow (𝟙 _) ((ATower.base ℓ).map h)
  run (n) : (w n).Align (w n) (P.spin r n).U S.main (.id _)

attribute [instance] Voyage.fin

private lemma baseMap_unit {A B : SystemCoeff p} (f : A.Hom B) :
    (baseMap f).arrow.comp (Sea.unit A) = (Sea.unit B).comp f.arrow :=
  ((down p).pullAbArrow_nat f).symm

lemma spin_U_base (P : Packet p ℓ) (r n) :
    (P.spin r n).U.base = EtSite.map (wind p r).main :=
  Geom.comp_id _

private lemma voyage_of_cover [Fact ℓ.Prime] (P : Packet p ℓ)
    {V : Scheme.{0}} (v : V ⟶ Sp (G p)) [IsFinite v] [Etale v]
    (d : V ⟶ V) (hd : d ≫ v = v)
    (w : ∀ n, Witness v (P.F n) (ZMod (ℓ^n)))
    (red : ∀ {n m} (h : n ≤ m),
      (w m).Align (w n) (P.map h).arrow (𝟙 _) ((ATower.base ℓ).map h))
    (run : ∀ n, (w n).Align (w n) (P.deck n).arrow d (.id _)) :
    Nonempty (Voyage P r) := by
  let t := Sp.map (cG p)
  let g := pullback.snd v t
  let a := pullback.fst v t
  have pb : IsPullback a g v t := .of_hasPullback ..
  obtain ⟨b, ba, bg⟩ := pb.exists_lift (a ≫ d) (g ≫ (wind p r).main)
    (by rw [Category.assoc, Category.assoc, hd, pb.w, over_base])
  obtain ⟨M, S, bs⟩ := (wind p r).lift b bg.symm
  have up n : (Sea.unit (P.F n)).IsPull := (down p).isPull_pullAbArrow _
  choose z hz using fun n => (w n).exists_pull pb (Sea.unit _) rfl (up n)
  refine ⟨⟨_, g, M, S, z, ?_, ?_⟩⟩
  · intro n m h
    apply (hz m).of_comp (up m)
    · rw [baseMap_unit, Category.id_comp, ← Category.comp_id a]
      exact (hz n).comp (red h)
    · rw [EtSite.map_id, Geom.comp_id]
      exact Geom.id_comp _
  · intro n
    apply (hz n).of_comp (up n)
    · rw [bs, ba]
      change (w n).Align (z n)
        (((baseMap (P.deck n)).arrow.comp (actBase _ _)).comp (Sea.unit _)) _ _
      rw [AbSh.Arrow.comp_assoc, act_unit, baseMap_unit]
      exact (hz n).comp (run n)
    · rw [spin_U_base, ← EtSite.map_comp, ← EtSite.map_comp, S.main_comm]

variable {H : Type} [Group H] [Fintype H]
variable (m : Monodromy (EtSite (Sp (G p))) H)

/-- Regular permutation packet. -/
abbrev regular (ℓ : ℕ) [Fact ℓ.Prime] (a : H) : Packet p ℓ where
  toShLattice := m.regular ℓ
  deck _ := m.map (FRep.right a)
  square _ := rfl

theorem voyage [Fact ℓ.Prime] (a : H) :
    Nonempty (Voyage (regular m ℓ a) r) := by
  obtain ⟨V, v, _, _, d, w, hd, run, red⟩ := m.witness_reg a
  exact voyage_of_cover _ v d hd (fun n => w (ℓ^n))
    (fun _ => red _ _ _ _ (fun _ _ _ => rfl))
    (fun _ => run _)

end Test
end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
