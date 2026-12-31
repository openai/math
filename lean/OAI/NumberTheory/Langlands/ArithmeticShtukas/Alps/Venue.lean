module

public import OAI.NumberTheory.Langlands.Vase
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Painting
public import OAI.NumberTheory.Langlands.Orbit

/-!
# Season playbills

Seed words live using the era Years and its stage Hedge; only the
admissible arrows need to change when changing guard width.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise
open Filter LatticeModifications Place Supply PIT
open scoped Ac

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


namespace RawD
variable (rd : x.RawD s r) (v : t.Valid) (U : UFrame I) (f : Face) (H : I → ℝ)

@[instance_reducible]
def hedge : Hedge (x.engine s r) :=
  { ((x.dYears t s).stage U).hedge r f with guard := rd.guard v H }

end RawD

namespace Season.Vase

variable (a : j.Vase s r U f D ι) (rd : x.RawD s r) (v : t.Valid) (H : I → ℝ)

@[instance_reducible]
def rawBill (β : x.Ballot s r D) (R : Reader (x.engine s r) D) :
    Playbill (x.engine s r) D ι where
  edict := a.edict rd v H β
  reader := R
  grove := (rd.hedge v U f H).grove
  stamp := (((x.dYears t s).stage U).bill f r).stamp

/-- Reader-specific D bill. -/
abbrev bill (β : x.Ballot s r D) (p : x.Reads) :=
  a.rawBill rd v H β (a.watch rd v p)

abbrev seeds [AddCommGroup D] :=
  (rd.hedge v U f H).grove.seeds a.head.eff

end Season.Vase

namespace Season.Glass

variable {hp : m.Polished} {n : x.Pages m} (a : j.Glass s hp n U f D ι)

@[instance_reducible]
def paint : (x.epYears s hp).Painting (x.burst U) f n D ι :=
  ⟨a.head,a.orders,a.reader⟩

abbrev bill := a.paint.bill

end Season.Glass
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise

end
end

/-!
# Era venues

Data header shared when doing ERA mechanics, D and EP.
All EP orbits must be admitted; we leave abstract what
records have been made available. Concrete venues specify these.
The only commitments here are syntactic. In particular there is
no choice of ballot.
-/

@[expose] public section
noncomputable section


namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Filter LatticeModifications Place Supply PIT
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face}
variable {D ι : Type}




/-- An ERA venue. -/
structure Arena (x : Rise l y I) (t : Timbral m) (s : g.Shop) (U : UFrame I)
    (f : Face) (D ι : Type) where
  v : t.Valid
  hp : m.Polished
  deck : Deck U
  r : x.Forms t
  rd : x.RawD s r
  j : x.Season
  H : I → ℝ
  vase : j.Vase s r U f D ι
  seen : Bool → x.Pages m → Prop
  raw {e n} : seen e n → x.RawEp s hp r n
  glass : ∀ {e n}, seen e n → j.Glass s hp n U f D ι

namespace Arena
variable (a : Arena x t s U f D ι)

structure Ground : Prop where
  status : x.Status t f a.deck a.r
  width (i) : x.W i ≤ (a.j.level i).val
  paper (i) : a.j.level i ≤ Cloud.normalize (a.H i)
  span : ∀ᶠ i in U.f, 1 ≤ x.W₀ i
  pages (e) : ∃ n, a.seen e n
  ok {e n} : a.seen e n → x.PageOK m e a.deck n
  head {e n} (h : a.seen e n) : a.vase.head = (a.glass h).head

/-- Epic trajectory. Records plus a choice of EP orbit. -/
structure Trail (a : Arena x t s U f D ι) where
  e : Bool
  n : x.Pages m
  seen : a.seen e n
  spin : x.Orbit

abbrev Ballot := x.Ballot s a.r D
abbrev engine := x.engine s a.r


abbrev office := a.vase.office
abbrev old := a.vase.old
abbrev kiosk := a.vase.kiosk a.rd a.v
abbrev home := a.vase.home a.rd a.v
abbrev watch := a.vase.watch a.rd a.v
abbrev crew := a.vase.crew a.rd a.v
abbrev paper := a.rd.paper a.v a.H
/-- Paper at sleeve width L. -/
abbrev sleeve := a.rd.paper a.v a.j.L

abbrev edict (β : a.Ballot) := a.vase.edict a.rd a.v a.H β
abbrev rawBill (β : a.Ballot) := a.vase.rawBill a.rd a.v a.H β
abbrev bill (β : a.Ballot) := a.vase.bill a.rd a.v a.H β

abbrev hedge := a.rd.hedge a.v U f a.H
abbrev seeds [AddCommGroup D] := a.vase.seeds a.rd a.v a.H

namespace Trail
variable {a} (c : a.Trail)
abbrev glass := a.glass c.seen
abbrev engine := x.epEngine s a.hp c.n
abbrev office := c.glass.office
abbrev reader := c.glass.reader
abbrev edict := c.glass.edict
abbrev bill := c.glass.bill

abbrev policy := x.ep c.e c.spin
abbrev turns := x.turns c.e c.spin
abbrev raw := a.raw c.seen
abbrev twins := x.twins a.v a.rd c.raw c.turns

abbrev left := a.watch c.policy
end Trail


namespace Ground
variable {a} (ok : a.Ground)
include ok

lemma has (e) (σ : x.Orbit) : ∃ c : a.Trail, c.e = e ∧ c.spin = σ := by
  obtain ⟨n,h⟩ := ok.pages e
  exact ⟨⟨e,n,h,σ⟩,rfl,rfl⟩

lemma covers {P : Bool → x.Orbit → Prop} (h : ∀ c : a.Trail, P c.e c.spin)
    (e) (σ) : P e σ := by
  obtain ⟨c,rfl,rfl⟩ := ok.has e σ
  exact h c

end Ground
end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
