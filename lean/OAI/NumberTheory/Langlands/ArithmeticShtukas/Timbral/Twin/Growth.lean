module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Outfit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Twin.Aboard

/-!
# Growing a Twin
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

open scoped Ac
open LatticeModifications LatticeModifications.Place Coat Display Yard Cloud

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} [QLinear B.N] {p : Nat.Primes} {m : Actual B p}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape} {g : Foundry B S}
variable {t : Timbral m} {s : g.Shop} {x : Host l y}

namespace Twin

variable (r : t.Twin s x) (w : Height)

variable (r' : t.Twin s x)

/-- Repaint with the second twin's outfit, keeping the epic choice z
of the first one. Thus when z same, this reproduces r'.fleet literally. -/
@[instance_reducible]
def outfit : r.fleet.Outfit where
  ambient := r'.fleet.ambient
  d := r'.fleet.dressD
  a := r'.fleet.dressA

open Filter Supply Dust

structure Growing : Prop where
  prev : r.d.Sound
  next : r'.d.Sound
  enlarges : r'.d.Enlarges r.d
  prev_tray : r.d.tray = r.T
  next_tray : r'.d.tray = r'.T
  cabin : ∀ᶠ i in x.2.V.f, (r.n i).Sound ∧ (r'.n i).Sound ∧
    (r'.n i).Enlarges (r.n i) ∧ (r.n i).tray = r.T ∧ (r'.n i).tray = r'.T

variable {r r'} [JacketKit] [ChartKit]

lemma Growing.tailor (h : r.Growing r') (e : g.costumer.On)
    (d : (t.costume s x).Ready) (a : (m.costume r.polished s).Ready) :
    Fleet.Tailor (r.outfit r') r.T.kit.tokens where
  ambient := e.ambient_covers (h.next_tray ▸ h.next.names)
    (h.prev_tray ▸ h.next_tray ▸ h.enlarges.sub)
  d := d.kin e h.prev h.next h.enlarges h.prev_tray h.next_tray r.JD r'.JD
  a := h.cabin.mono fun i ⟨p,q,h,r₀,r₁⟩ => a.kin e p q h r₀ r₁ (r.JA i) (r'.JA i)

end Twin

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
