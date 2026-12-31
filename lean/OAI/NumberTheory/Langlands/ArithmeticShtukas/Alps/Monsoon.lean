module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Breeze
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.ShoalPass

/-!
# Replay pavilion for literal replay and for slot replay
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
open Filter LatticeModifications
open scoped Ac
open PIT Supply Place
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


private abbrev Common {W : I → Vista.Width} (r s : Ray (x.shell t) W) :=
  ∃ (K : Type) (T : UFrame K) (C : K → Ac.{0})
    (_ : ∀ i, Abel (C i)) (_ : ∀ i, Measured (C i)) (m : Bulk T C)
    (_ : QLinear m.plan.cat),
    Nonempty (Pavilion r s m)

variable {J : Type} {V : UFrame J}
variable (π : V.Reindex U)
variable (a : Pennant I) (x v)

private abbrev shares (u : x.Reads) (w : (x.pre π).Reads) :=
  Common (a.flash U (x.pose v u)) (a.glimpse π ((x.pre π).pose v w))

private lemma along (u : x.Reads) : shares x v π a u (u.pre π) := by
  let c := (a.along π).current ((x.pre π).pose v (u.pre π)) V
  refine ⟨_,_,_,_,_,c,inferInstance,⟨?_⟩⟩
  cases u with
  | ep e s =>
    exact (a.flash U (x.pose v (.ep e s))).pavilion π c (.of_forall fun _ => rfl)
  | slot k r e b =>
    exact (a.flash U (x.pose v (.slot k r e b))).pavilion π c (.of_forall fun _ => rfl)

variable {k : Cabin} (r : k.Reindex x.cabin) (e : Bool)

abbrev pebbling (i) (b : Pack (chart p) k) : t.Pebbling (x.dBand i) x.cabin k where
  r := r
  K := b.padding t
  shot := b.shoot t v (x.isle i) e


open Display

omit [QLinear B.N] in
private lemma pebble_eq {A : Band (chart p)} {c : Cabin} (u w : t.Pebble A c)
    (addr : u.addr = w.addr) (pad : u.pad = w.pad) (point : u.point = w.point)
    (thick : u.thick.val = w.thick.val) : u = w := by
  cases u; cases w
  exact Pebble.mk.injEq .. |>.mpr ⟨addr,pad,point,Subtype.ext thick⟩

omit [QLinear B.N] in
private lemma samePebble (i)
    (b : Pack (chart p) x.cabin) (g : Pack (chart p) k) (l : x.cabin.J) (n : k.J)
    (back : r n = l) (spin : b.spin l = g.spin n)
    (copies : b.copies l = g.copies n) (scale : b.scale = g.scale) :
    (x.pebbling v (.id _) e i b).atPoint l = (x.pebbling v r e i g).atPoint n := by
  apply pebble_eq _ _ back.symm
  · exact congrArg (fun z => cushion _ z.val) copies
  · exact congrArg ((x.isle i).turn e) spin
  · change b.time l = g.time n
    rw [Pack.time, Pack.time, scale, copies]


variable {π} {x}

private lemma common {u : x.Reads} {w : (x.pre π).Reads}
    (h : Policy.Replay π u w) : shares x v π a u w := by
  cases h with
  | pre => exact along x v π a _
  | @slot k r e packs b f hr back spin copies scale =>
    let l : t.Shoal x.dBand x.cabin a.width k U id :=
      { b := a.current (x.pose v (.slot k r e packs)) U
        sample := fun i => x.pebbling v r e i (packs i) }
    let s : t.Shoal x.dBand x.cabin a.width x.cabin V π :=
      { b := (a.along π).current ((x.pre π).pose v (.slot x.cabin (.id _) e b)) V
        sample := fun j => x.pebbling v (.id _) e (π j) (b j) }
    let : QLinear t.pebbleLens.A.C := t.pebbleLens.qLinear
    refine ⟨_,_,_,_,_,Timbral.Shoal.surf s.b,inferInstance,⟨?_⟩⟩
    refine s.swap v (fun _ => courtesy v _ _) l (Shoal.passage _) (Shoal.passage _) f hr ?_ ?_
    · exact fun j l => samePebble x v r e _ _ _ _ _ (back j l) (spin j l) (copies j l) (scale j)
    · exact .of_forall fun j => congrArg (a.factor (π j) / ·) (scale j)

end Rise

theorem monsoon : Breeze l y v where
  blows a h := Rise.common v a h

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
