module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Currency
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Shipment.Coin
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Mine.MinePrice

/-!
# Actual value cradle: quoted prices on Live fees. "Gem" coupons.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
open Filter LatticeModifications Custodian Epic Mirror
open scoped Ac


/-- Quoted prices on Live fees. -/
structure Quote {I : Type} {σ : Type} {U : UFrame I} {g : I → Gear}
    {Y : Wire g} (O : Pillar.Orchard σ) (x : σ → ℝ) (p : Crate U g O.S Y) : Prop where
  healthy : p.Healthy
  pay {a} : p.Room a → O.weak x a → p.value a = O.pay x a

lemma quote_of_promising {I : Type} {σ : Type} {U : UFrame I} {g : I → Gear}
    {Y : Wire g} {O : Pillar.Orchard σ} {x : σ → ℝ}
    {p : Register U g O.S Y} {L}
    (h : p.Promising O L x) : Quote O x p.crate :=
  ⟨h.fiscal.special.healthy, h.pay⟩

set_option linter.unusedSectionVars false

open Lander Place Cabinet Supply

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
    [GenericKit.{0}] [VelocityKit.{0}]
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {B : Backdrop} [QLinear B.N] {m : Actual B p}
    {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {t : Timbral m} {g : Foundry B S} {s : g.Shop} {H : Fleet B.rates p}
    (w : m.Warranty s l H)
variable {Z : Finset ℕ} {σ : Type} (L : Legend l y Z σ)
    (z : Island l y)
    {I : Type} (U : UFrame I) (T : I → Terrain l y) (e : I → ℝ)
    (ρ : I → Badge → ℕ) (A : Badges)

namespace East
variable (m)

abbrev shed := fun i => Timbral.ground m (T i)
abbrev cap := Shed.cap B.gears (shed m T) ρ A
abbrev dust := Nugget (cap m T ρ A) (heights e)
abbrev sites (i) : Drawer.Spots (M := L.O.S) (shed m T i) := eastSite m L (T i)
abbrev ore := Drawer.mine B.gears (shed m T) ρ A (sites m L T)

variable {m}

abbrev faces := fun i => eastStamp w (e i) (marks ρ A i)
abbrev vessel := Drawer.vessel B.gears (shed m T) ρ A (faces w e ρ A)
abbrev crate :=
  Drawer.crate B.gears (shed m T) ρ A (sites m L T) (faces w e ρ A) U
abbrev mint := (vessel w T e ρ A).coin

lemma eq : crate w L U T e ρ A =
    (vessel w T e ρ A).crate (ore m L T ρ A).store U :=
  Drawer.crate_eq B.gears _ ρ A (sites m L T) (faces w e ρ A) U

lemma room (a : L.O.Fee) :
    (crate w L U T e ρ A).Room a ↔ Admits U (heights e) a :=
  Drawer.room_iff B.gears _ ρ A (sites m L T) (faces w e ρ A)

variable (m) in
abbrev gems (a : L.O.Fee) : dust m T e ρ A :=
  fun i => gem m L (T i) (e i) (marks ρ A i) a

lemma cost (E : dust m T e ρ A) (i) :
    (crate w L U T e ρ A).cost (mint w T e ρ A E) i =
      rk (E i) / (cap m T ρ A).unit i := by
  rw [eq]
  exact (vessel w T e ρ A).cost_coin (ore m L T ρ A) E i

lemma pays (a : L.O.Fee) (E : dust m T e ρ A) :
    (crate w L U T e ρ A).Pays a (mint w T e ρ A E) ↔
      (ore m L T ρ A).Catches U (heights e) a E := by
  rw [eq]
  exact (vessel w T e ρ A).pays_coin (ore m L T ρ A) E


variable {L w U T e ρ A} {a : L.O.Fee} {x : σ → ℝ}

lemma lower (econ : (crate w L U T e ρ A).Healthy) (adm : Admits U (heights e) a)
    {r} (reach : (ore m L T ρ A).Reaches U (heights e) a r) :
    r ≤ (crate w L U T e ρ A).value a := by
  rw [eq] at econ ⊢
  obtain ⟨_,catch_,price⟩ := ((vessel w T e ρ A).price_mine (ore m L T ρ A) econ adm).1
  exact reach.le catch_ price

lemma full (quote_ : Quote L.O x (crate w L U T e ρ A))
    (adm : Admits U (heights e) a) (live : L.O.Live x a) (E : dust m T e ρ A) :
    (crate w L U T e ρ A).Full a (mint w T e ρ A E) ↔
      Credible (ore m L T ρ A) U (heights e) a (L.O.pay x a) E :=
  Drawer.full_iff quote_.healthy adm (quote_.pay ((room ..).mpr adm) live.weak) E

/-- For native years, the terrain's hue is fixed. -/
lemma gem_full (quote_ : Quote L.O x (crate w L U T e ρ A))
    (width : ∀ i, L.width (T i) A = x) {f}
    (on : Terrain.On U f A ρ) (ne : A.Nonempty)
    (adm : Admits U (heights e) a) (live : L.O.Live x a) :
    (crate w L U T e ρ A).Full a (mint w T e ρ A (gems m L T e ρ A a)) := by
  rw [full quote_ adm live]
  have repl : gems m L T e ρ A a =
      Drawer.drawn B.gears _ ρ A (sites m L T) (heights e) a (L.O.pay x a)
        (fun _ _ => True) := by
    funext i
    unfold gems gem marks
    rw [Badges.forget_withZoom,width]
  rw [repl]
  have rr := (room w L U T e ρ A a).mpr adm
  obtain ⟨E,hE⟩ := Drawer.exists_paint_full quote_.healthy rr
  exact Drawer.success quote_.healthy adm (quote_.pay rr live.weak) on ne (fun _ _ => True)
    ⟨E, eventually_true _, hE⟩

open scoped _root_.Topology

lemma full_price (econ : (crate w L U T e ρ A).Healthy)
    (adm : Admits U (heights e) a) (E : dust m T e ρ A) :
    (crate w L U T e ρ A).Full a (mint w T e ρ A E) ↔
    (ore m L T ρ A).Catches U (heights e) a E ∧
      Tendsto (fun i => rk (E i) / (cap m T ρ A).unit i) U.f
        (𝓝 ((crate w L U T e ρ A).value a)) := by
  rw [eq] at econ ⊢
  exact (vessel w T e ρ A).full_coin_iff (ore m L T ρ A) econ adm E

end East

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
