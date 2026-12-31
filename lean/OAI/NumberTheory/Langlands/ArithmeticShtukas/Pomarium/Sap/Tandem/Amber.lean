module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap.Sketch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap.Tandem
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap.Ride
import OAI.NumberTheory.Langlands.DG.Linear

/-! # Looking through resin -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap
open _root_.CategoryTheory LatticeModifications Supply PIT Shuttle Emission DG Cache Pane Stand

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {L : Theme I} {x : Years K L} {U : UFrame I}
    {F G : Face} {m : L.Records} {h : Perch x U F G m}
    {M : Type}
variable [GeneralizedBooleanAlgebra M] {c : Trolley h M}
    {op : Nick M h.X h.X} {q : Tint c}

namespace Tandem
variable (t : Tandem q op) (r : Read h)
    {D : Gleaner x U m} {e : Draw h.ex U F m D} {p : h.tX.Packet}

omit [Serre.Available] in
private lemma bridge {X N : Type} [Category.{0} X] {Z : Metal}
    {E : X ⥤ Z.C.Obj} {a b u v x y x' y' : X} {i : u ≅ a} {j : v ≅ b}
    {k : E.obj u ⟶ E.obj v} {f : E.obj a ⟶ E.obj b}
    {F : N → (x ⟶ x')} {G : N → (y ⟶ y')} {g : x ≅ a} {l : y ≅ b}
    (h : Panel.Lift Z E F G g l f) (s : Sandwich E i j k f) :
    Panel.Lift Z E F G (g ≪≫ i.symm) (l ≪≫ j.symm) k := by
  constructor
  rw [s.eq]
  simpa using h.ride

open Resin in
private lemma lit (z : Hit c q.val D e p)
    {v w R S} (hv : c.HotX v p) (hw : c.HotX w p)
    (a : c.LeaseX v q.val R) (b : c.LeaseX w q.val S)
    (la : Live h (seed a) p) (lb : Live h (seed b) p)
    (f : Shoot (x.machine m) v.grain w.grain)
    (ew : v.grain.w = w.grain.w) (ed : v.grain.width = w.grain.width) :
    Panel.Lift D.metal (see h.ex U F m D p) R.cash S.cash a.iso b.iso
      (printLine h D e p (seed a) (seed b) la lb (Freight.haul (c.wy q.val) f)) :=
  ⟨z.respects hv hw a b la lb f ew ed⟩

private lemma gleam (z : Resin.Hit c q.val D e p)
    {v R} (hv : c.HotX v p) (a : c.LeaseX v q.val R) :
    Panel.Gleam D.metal (see h.ex U F m D p) R.cash :=
  ⟨z.bright hv a⟩

private lemma safe {W : Qty → Prop} (s : Sketch h p W)
    (hot : ∀ v : h.seed, W v.grain.width → c.HotX v p)
    (z : Resin.Hit c q.val D e p) :
    (s.panel (p := p) r e).Safe (t.laden r) (fun a => a) (fun n => natH (op.cash n)) where
  ride {v w} hv hw f ew ed := by
    have h₁ := lit (q := q) z (hot v hv) (hot w hw) (t.rent.lease v) (t.rent.lease w)
      (s.live (v := t.yoke.L v) (p := p) hv) (s.live (v := t.yoke.L w) (p := p) hw)
      f ew ed
    have h₂ := s.panel_line r (D := D) e (v := t.yoke.L v) (w := t.yoke.L w) (p := p)
      hv hw (f.spectate t.yoke.d)
    have h₃ := bridge h₁ h₂
    exact h₃
  bright {v} hv := gleam (q := q) z (hot v hv) (t.rent.lease v)

omit [Serre.Available] in
private lemma combo {A B C : DGCat.{0}} (f : A ⟶ B) (g : Strict B C) :
    (f.h ⋙ g.h).Additive := inferInstance

include t r in
theorem yields {c' : Trolley h M} {op' : Nick M h.X h.X} {q' : Tint c'}
    (t' : Tandem q' op')
    (resin : Resin.Holds c) (resin' : Resin.Holds c')
    (draw : ∀ D : Gleaner x U m, D.Good 1 → Nonempty (Draw h.ex U F m D))
    (sketch : ∀ p (W : Qty → Prop), (∀ v : h.seed, W v.grain.width → c.HotX v p) → Sketch h p W) :
    Yields c c' op op' := by
  refine ⟨(t.laden r).base, (t'.laden r).base, (t.laden r).twist (t'.laden r), ?_⟩
  intro D good p W hot hot'
  have s := sketch p W hot
  obtain ⟨e⟩ := draw D good
  have : (see h.ex U F m D p).Additive :=
    combo (look h.ex U F m D) ((test h.ex U F m).atPacket D.metal.C p)
  have a := t.safe r s hot (resin _ q.property D good e p)
  have b := t'.safe r s hot' (resin' _ q'.property D good e p)
  exact ⟨a.drops, b.drops, a.carries b, b.carries a⟩

end Tandem
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap
