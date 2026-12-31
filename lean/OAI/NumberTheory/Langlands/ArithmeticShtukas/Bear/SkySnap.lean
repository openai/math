module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Answers
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Viewfinder

/-! Subobjects synchronized along a snapshot. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications PIT Supply Cuisine Emission

open Lab _root_.Filter Probe
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ} {c : Seal.Mode}
variable {F : Face} {m : S.Records} {n : T.Records} {r : ℝ}
variable {σ : Type} [Fintype σ] {d : σ → ℕ} {st : Stencil σ F}

open Projector

variable {Z : Type} {w w' : Qty → Prop}
  {R : Recipe U (x.lamp m) Z} {S' : Recipe V (y.lamp n) Z}
  {z : Z} {a : (k.projector F m n).Admits} {v : (branch x U F m).Obj}

/-- Subobject crossing law (defeq the `Tide.Cross` spelling). -/
abbrev SnapCross (h : (k.projector F m n).Plugged) (wide : Qty → Prop)
    (R : Recipe U (x.lamp m) Z) (S' : Recipe V (y.lamp n) Z) :=
  ∀ {i : (k.projector F m n).Band} {a a' q yr mk val} (s : Strip i a a'), wide q →
    Swell (x.machine m) (m.station U F) q a yr mk val →
    ∀ ha z,
    Mor.push ((s.place h).total ha).hom (h.flash.left.sub (R.k q a z)) =
      (Flash.right b (y.lot V F n).H).sub (S'.k q a' z)

variable {A : (x.venue U c F m).C.Obj}
  {u : (showSeed x U c F m).obj ((gather x U F m).obj v) ⟶ A}

theorem snap_holds (snap : k.Snapshot F m n r d st) (eq : FlatSnap snap)
    {h : (k.projector F m n).Plugged} (cross : SnapCross h w R S')
    (ok : (x.see U F m snap.src).Fits)
    (sp : (k.projector F m n).Splice (x.see U F m snap.src) (y.see V F n snap.tgt))
    (rp : Reply x U c F m w R z st 1 snap.src (gather x U F m) v u)
    {t} (ww : far x U F m w snap.src ((gather x U F m).obj v) t) (hl) :
    Mor.push (sp.iso a h ok v t hl).hom
      (h.flash.left.sub (cut x U F m R z snap.src ((gather x U F m).obj v) t)) =
      (Flash.right b (y.lot V F n).H).sub
        (cut y V F n S' z snap.tgt ((gather y V F n).obj ((sends a).v v)) t) := by
  unfold cut
  rw [← eq a v t]
  obtain ⟨_,sw⟩ := rp.swell t hl
  exact cross (sp.strip v.1.val t) ww sw (ok ((gather x U F m).obj v) t hl) z

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
