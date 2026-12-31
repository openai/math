module

public import OAI.NumberTheory.Langlands.Monsoon
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Twin.Aboard
import OAI.NumberTheory.Langlands.SpoolSupply
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Hold.Manifest

/-! Actual twin ammunition. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Twin

open CategoryTheory.Langlands
open scoped Ac
open LatticeModifications Place Display Yard Gyro PIT

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} [QLinear B.N] {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m} {g : Foundry B S}
variable {s : g.Shop} {x : Host l y} (q : t.Twin s x) (w : Height)


abbrev kiln : Desk m := ⟨t,q.valid,x.1.a,x.2⟩

lemma winch : q.fleet.Winch w :=
  letI : QLinear (q.hold w).A.op.C := m.minusQ
  letI : QLinear (q.hold w).B.op.C := (epLens m x.2).qLinear
  fun X p Z => (q.hold w).ship_rcyl X p Z

lemma goes (X Y : q.kiln.N) (f : q.fleet.Cable X Y) :
    q.fleet.APass w f (q.kiln.send X Y f) :=
  ⟨rfl⟩

lemma sync (X Y : q.kiln.N)
    {f : @Mor q.kiln.D.B.N X Y} {g : @Mor q.kiln.Ep.B.N X Y}
    (p : q.kiln.Paired w q.z X Y f g) :
    q.fleet.DPass w f g :=
  ⟨p.ok,p.eq⟩

variable [ActionRealization.{0}] [RotorKit.{0,0}]
variable {h : Grade}

theorem drive (supply : Spigot.Supply m.A.op.W.rank)
    {T E R : q.kiln.N} {f : q.kiln.Row (q.fleet.coeff h) T E R} {loss}
    (ann : q.kiln.Annual w f (q.fleet.rootHiD w h) loss) :
    ∃ a, q.fleet.Watt w (h := h) (R := R) (F := E ⊗ₒ R) f.nozzle loss a :=
  letI : QLinear m.A.op.C := m.minusQ
  q.fleet.watt w (h := h) (T := T) (E := E) (R := R)
    (supply.ofSurj (N := q.fleet.A.B.N) m.A.op.armorInner.incl (fun _ => rfl)
      m.A.op.armorInner.bij.2) (q.winch w)
    f ann.valid (t := f.trim) ann.cover
    (q.goes w T (q.fleet.coeff h ⊗ₒ E) _) (q.goes w R (q.fleet.coeff h ⊗ₒ E ⊗ₒ R) _)

theorem thunder [Ammo] (h : Material t) : q.fleet.Thunder w := by
  intro u
  obtain ⟨b,r⟩ := Ammo.panel (d := q.kiln) (w := w) (X := q.fleet.coeff u)
    h (q.fleet.cameoD w u).hi (q.fleet.CD.hot (q.fleet.D.socket w) u).2
  obtain ⟨a,k⟩ := q.drive w h.supply (h := u) (T := b.T) (E := b.E) (R := b.R)
    (f := b.row q.z) (r.annual q.z)
  obtain ⟨d,j⟩ := q.fleet.squall w (h := u) (T := b.T) (E := b.E) (R := b.R)
    b.cell r.valid r.cover (g := (b.row q.z).nozzle)
    (q.sync w b.R (q.fleet.coeff u ⊗ₒ b.E ⊗ₒ b.R) (r.nozzle q.z)) k
  exact ⟨d,a,j⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Twin
