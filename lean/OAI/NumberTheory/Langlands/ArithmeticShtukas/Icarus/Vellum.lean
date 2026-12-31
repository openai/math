module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Canopy
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Meadow
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Design.Vintage

/-!
# Vintage ink binding

All poses use a single price design (for one face). The D and Epic
annual prints can be, literally, those computed from D's own record.
They agree almost everywhere with the print in the corresponding Old year;
we don't need to modify the D print outside this set.

This file supplies
* the normalized Book syntax, and validity on the Old side;
* the `Binding` (for native slot receipts) and its across-EP extension
  `Across` (for Epic receipts).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open _root_.Filter LatticeModifications
open scoped Ac

open Cart Tablet

abbrev point {I : Type} {S : Theme I} (d : Design) (r : S.Records)
    (i : I) : ℝ := (r.scale i).unit (r.mark d.f i)

abbrev poster {I : Type} {S : Theme I} (d : Design) (r : S.Records)
    (i : I) : Print := ⟨r.tray i, point d r i⟩

theorem relabel {I J : Type} {S : Theme I} {R : Theme J}
    (d : Design) (r : S.Records) (p : R.Records) (i j)
    (h : r.tray i = p.tray j) (e : r.scale i = p.scale j) :
    point d r i = point d p j := by
  have m : r.mark d.f i = p.mark d.f j :=
    congrArg (fun t : Supply.Tray => t.mark d.f) h
  unfold point
  rw [e,m]
open PIT Supply Place Display Alps Coat

namespace Atlas
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Atlas F B U V} {k : x.Voyages} {n : x.Fleet} {T : I → Tray}
variable {c : Cabin}
variable {b : Tablet}

abbrev folioO (x : Atlas F B U V) (b : Tablet) : Book x.old b :=
  ⟨poster b.d x.old.recs⟩

abbrev folioD (n : x.Fleet) (b : Tablet) (c) : Book (x.ship n c) b :=
  ⟨poster b.d (n c)⟩

abbrev folioA (n : x.Fleet) (b : Tablet) (c e) : Book (x.stay c e) b :=
  ⟨fun j => poster b.d (n c) j.1⟩

structure Concordant (x : Atlas F B U V) (n : x.Fleet) (d : Design) : Prop where
  age : ∃ D, x.old.years.Age U x.old.buttons d.s D d.f x.old.recs
  scale (c : Cabin) (j : J) : (n c).scale j = x.old.recs.scale (x.b.base j)

structure Bound (z : Cache k n T) (b : Tablet) : Prop where
  binds (c : Cabin) : ∃ ho hd, ∀ e, Cache.Binding.Across (z := z)
    ⟨point b.d x.old.recs, x.folioO b, folioD n b c, ho, hd⟩ (folioA n b c e)
  valid : (x.folioO b).count.Valid (x.plot b.d.f)
    (b.d.f.window b.d.f) 1 (.id _)

namespace Bound

variable {z : Cache k n T}

def binding (h : Bound z b) (c) : z.Binding b c :=
  let p := h.binds c
  ⟨point b.d x.old.recs,x.folioO b,folioD n b c,p.choose,
    p.choose_spec.choose⟩

theorem across (h : Bound z b) (c e) : (h.binding c).Across (folioA n b c e) :=
  (h.binds c).choose_spec.choose_spec e
end Bound

theorem concord [JacketKit] [Dust.ChartKit] [Design.VintageLaw]
    (z : Cache k n T) (h : Packed k n T) (w : x.Welkin) (u : x.Concordant n b.d) :
    Bound z b := by
  obtain ⟨D,g⟩ := u.age
  have staffed : ∀ᶠ i in U.f, (x.old.actor i).Staffed :=
    .of_forall fun i => (h.ready i).toStaffed
  have v := Design.VintageLaw.valid b.d w.on staffed g
    (q := point b.d x.old.recs) (.of_forall fun _ => rfl)
  refine ⟨fun c => ?_,v.1⟩
  let q := point b.d x.old.recs
  have qa : ∀ᶠ j in V.f, poster b.d (n c) j = ⟨x.secondTray T j, q (x.b.base j)⟩ := by
    rw [x.b.eventually_iff]
    filter_upwards [h.tray] with i hi
    filter_upwards [x.b.back i] with j hj
    subst i
    exact congrArg₂ Print.mk (z.tray c j)
      (relabel _ _ _ _ _ ((z.tray c j).trans hi.symm) (u.scale c j))
  let r := z.bind (x.folioO b) (folioD n b c) q (by
    filter_upwards [v.2,h.tray,h.sound] with i g hi hi'
    rw [←hi]
    exact ⟨rfl,g,h.ready i,hi'⟩)
    qa (.of_forall (w.readyD c)) w.on
  refine ⟨r.oldOK,r.dOK,fun e => r.across z (folioA n b c e) ?_⟩
  exact qa.mono fun _ t _ => t

end Atlas

namespace Elbow
open Supply Place Rush Tyrol Alps
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m} {hp : m.Polished} {s : g.Shop}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Channel l y U V} {f : Face} {b : Elbow t hp s x f}
variable {dim : ℕ → ℕ} {M : Model t hp s l y}
variable {k : b.atlas.Voyages} {n : b.atlas.Fleet}

theorem Equipped.concordant (h : b.Equipped dim) (g : b.Loaded M k n) :
    b.atlas.Concordant n ⟨f,dim⟩ where
  age := ⟨_,h.age⟩
  scale := g.scale

end Elbow

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
