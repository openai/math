module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Air.Radar
import OAI.NumberTheory.Langlands.SpoolSupply
import OAI.NumberTheory.Langlands.LatticeModifications.Armor.ArmorFloats

/-!
# Generating probe stocks by passive banners
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Air
open Filter
open scoped Topology Ac
open LatticeModifications Lander Mirror
variable [Wires.ExtensionKit.{0,0}]

namespace Radar

variable {A B : Cloud} [QLinear A.C] (r : Radar A B) (d : SpanW)

abbrev depotWire (X : A.N) : (r.depot d).cat := (r.ink d).of (incl A X)

abbrev run {A : Cloud} [QLinear A.C] (d : SpanW) {X Y : A.N}
    (f : Mor (incl A X) (incl A Y)) :
    Mor (A.W.eval d X) (A.W.eval d Y) :=
  (skin A d).ev.map f

/-- Every support-free cut is the range of a paid passive arrow after a unit battery. -/
def Banners : Prop :=
  ∀ {X : A.N} (p : Sb (A.W.eval d X)), A.R.SupportsSb ⊥ p →
    ∃ (F : A.N) (f : Mor (incl A (X ⊗ₒ F)) (incl A (X ⊗ₒ F))),
      A.W.rank F = 1 ∧ r.s.Covers d (run d f) ∧
        (run d f).range = A.R.cyl F p

/-- All static arrows can be used. -/
structure Still (k : Armor) (j : TFun k.B.N A.armor.B.N) : Prop where
  all : (r.depot d).Script j
  rank (X) : A.armor.B.rank (j X) = k.B.rank X
  onto : Function.Surjective j.obj


variable {r d} {k : Armor} {j : TFun k.B.N A.armor.B.N}

private theorem Still.floats (h : r.Still d k j) {F : (r.depot d).cat}
    (hr : (r.depot d).g.rank F = 1) : (r.depot d).g.Floats F := by
  let e := h.all.write
  have onto : Function.Surjective e.obj := h.onto
  obtain ⟨X, rfl⟩ := onto F
  have hX := (h.rank X).symm.trans hr
  obtain ⟨Y,hY,⟨i⟩⟩ := k.stable_iso (k.B.rank_unit.trans hX.symm)
  exact ⟨hr, e Y, (h.rank Y).trans hY,
    ⟨(e.iso ((tLUnit Y).symm.trans i)).trans (e.mul X Y).symm⟩⟩

private lemma narrow {X F : A.N} {a : (base A d).palet.Cut (incl A X)}
    {f : Mor (incl A (X ⊗ₒ F)) (incl A (X ⊗ₒ F))}
    (h : (run d f).range = A.R.cyl (X := X) F ((A.widen d).sb a)) :
    (base A d).palet.map f ⊤ = (base A d).palet.wr a (incl A F) := by
  refine (A.widen d).sb_injective ?_
  refine ((A.widen d).app_map f _).trans ?_

  rw [(A.widen d).app_top]
  exact (((run d f).push_top).trans h).trans
    (((A.widen d).cyl a (incl A F)).trans (A.center_cyl _ _)).symm

theorem ready (supply : Spigot.Supply A.W.rank) (still : r.Still d k j)
    (ban : r.Banners d) :
    (r.depot d).Ready where
  rotors := supply.ofSurj (r.script d).write (fun _ => rfl) A.armorInner.bij.2
  floats := still.floats
  covers {Y} {a} ha := by
    let X := A.decenter ((r.ink d).incl Y)
    obtain ⟨F, f, hF, hf, p⟩ := ban _ (free A d (X := X) ha)
    have allow : (r.ink d).allows f := hf.print
    exact ⟨r.depotWire d F, r.depotWire d (X ⊗ₒ F), hF, (r.ink d).arrow allow, hf, narrow p⟩

end Radar
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Air
