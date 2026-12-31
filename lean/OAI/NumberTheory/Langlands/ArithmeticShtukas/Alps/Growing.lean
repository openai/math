module

public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.KinPack
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Pose.Reberth
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Bridges
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RevWire

/-!
# Tilting a year's packet
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
open Filter LatticeModifications
open scoped Ac

section
variable {C D : Ac} [Abel D] (F : C → D)

private lemma sameWash {A : C → Type} (wash : ∀ X, A X → Sb (F X))
    {X Y : C} (e : X = Y) {a : A X} {b : A Y} (h : a ≍ b) :
    (ifSame (F X) (F Y)).push (wash _ a) = wash _ b := by
  cases e
  rw [eq_of_heq h]
  simp [ifSame_self]

variable {E : Ac} (G : C → E)

omit [Abel D] in
private lemma sameColor (color : ∀ X Y, Mor (G X) (G Y) → Mor (F X) (F Y))
    {X X' Y Y' : C} (ex : X = X') (ey : Y = Y')
    {g : Mor (G X) (G Y)} {g' : Mor (G X') (G Y')} (h : ArrowEq g g') :
    color _ _ g ≫ₐ ifSame (F Y) (F Y') = ifSame (F X) (F X') ≫ₐ color _ _ g' := by
  subst X' Y'
  rw [h.eq]
  simp [ifSame_self]

end


open PIT Supply Place

private lemma match_eval (b : Bench) {R R' : Graded b.N PIT.Grade} {T} (k : R.Covers R' T)
    {p q} {f : Mat R b.A p q} {f' : Mat R' b.A p q}
    (hp : p.Housed T) (hq : q.Housed T)
    (e : (Cart.twins _ _ T).Matched (p' := fun _ => p) (q' := fun _ => q) f (fun _ => f')) :
    ArrowEq f.eval f'.eval :=
  let M : Machine Unit := { bench := fun _ => b, R := fun _ => R }
  Machine.same_fire (M := M) (i := ()) (R := fun _ => R') k hp hq ((Cart.twins.matched_iff k hp hq).mp e)

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {hp : m.Polished} {v : t.Valid}
open Timbral Vista

namespace Rise

open High
variable (rd : x.RawD s r) (z : x.Pose v)


variable {r' : x.Forms t} (rd' : x.RawD s r')
variable (j)
open Cart

abbrev trayWords (r : x.Forms t) (i) := (r.tray i).kit.tokens

abbrev RawD.Growth (i : I) :=
  (rd.jD i).coat.Kin (rd'.jD i).coat (trayWords r i)

namespace Pose
variable {i : I}

abbrev tipping (p : rd.pk i) (p' : rd'.pk i) :=
  ifSame (z.column j rd p) (z.column j rd' p')

variable (v) in
abbrev mount (p : rd.pk i) :=
  ((t.adder v s (x.host i) (j.level i).val (rd.jD i)).packet
    ((x.shell t i).armor.eye (j.level i)) p)

variable (v) in
abbrev Tips (p : rd.pk i) (p' : rd'.pk i) :=
  mount j v rd p = mount j v rd' p'

variable {rd rd' j}
variable {p q : rd.pk i} {p' q' : rd'.pk i}

lemma tips (h : rd.Growth rd' i) (hp : p.Housed (trayWords r i)) (e : p = p') :
    Tips j v rd rd' p p' := by
  cases e
  exact h.packet _ _ _ rfl hp

lemma column_tipping (e : Tips j v rd rd' p p') :
    z.column j rd p = z.column j rd' p' :=
  congrArg (fun m => (((z.halo i).armor.eye (j.level i)).eval (z.rawF i (Coat.Mount.wire m)))) e

lemma price_tipping (e : Tips j v rd rd' p p')
    {c : rd.cost j p} {c' : rd'.cost j p'} (h : c ≍ c') :
    (z.tipping j rd rd' p p').push (z.stain j rd p c) = z.stain j rd' p' c' :=
  sameWash (fun X => ((z.halo i).armor.eye (j.level i)).eval (z.rawF i X))
    (fun X => ((z.probe i).film (j.level i)).wash X)
    (congrArg Coat.Mount.wire e) (Coat.Mount.restain e h)

lemma board_tipping (h : rd.Growth rd' i)
    (hp : p.Housed (trayWords r i)) (hq : q.Housed (trayWords r i))
    (ep : p = p') (eq : q = q')
    {f : rd.mat p q} {f' : rd'.mat p' q'} {g}
    (e : (Cart.twins _ _ (trayWords r i)).Matched (p' := fun _ => p') (q' := fun _ => q')
      f (fun _ => f'))
    (b : rd.Boards v (j.level i) f g) :
    ∃ g', rd'.Boards v (j.level i) f' g' ∧
      z.color rd j g ≫ₐ z.tipping j rd rd' q q' =
        z.tipping j rd rd' p p' ≫ₐ z.color rd' j g' := by
  cases ep
  cases eq
  have ap : Tips j v rd rd' p p := tips h hp rfl
  have aq : Tips j v rd rd' q q := tips h hq rfl
  let m := (x.shell t i).armor.eye (j.level i)
  have e' : ArrowEq (m.map f.eval) (m.map f'.eval) :=
    (match_eval (x.shell t i).bench (f := f) (f' := f') h.gear hp hq e).map _
  obtain ⟨g',ok,fit,k⟩ := Coat.Mount.reboard ap aq (rd.pigment v i (j.level i)).toMedium e' b.ok b.fits
  refine ⟨g',⟨ok,fit⟩,?_⟩
  exact sameColor (fun X => ((z.halo i).armor.eye (j.level i)).eval (z.rawF i X))
    (x.shell t i).bench.F
    (fun _ _ => ((z.probe i).film (j.level i)).sp)
    (congrArg Coat.Mount.wire ap) (congrArg Coat.Mount.wire aq) k

end Pose
end Rise
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
