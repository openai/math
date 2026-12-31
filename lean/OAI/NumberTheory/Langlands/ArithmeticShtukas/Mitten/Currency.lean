module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Pouch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Thaw
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Shipment.Coin

/-!
# D currency for one flight. The cargo realizers (SKU "flint") chosen with no
knowledge of the ultrafilter pass the local test.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
open Filter LatticeModifications Custodian Epic Mirror
open scoped Ac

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
    {I : Type} (U : UFrame I) (c : I → Cabin) (e : I → ℝ)
    (ρ : I → Badge → ℕ) (A : Badges)

open Chief

abbrev marks (i : I) := A.withZoom (ρ i)
abbrev heights := fun i => span (e i)
abbrev hue := L.width z.v.base A

variable (t)

/-- Capsule of wage inequalities in raw units (before stamping). -/
abbrev dCap := t.cap (rows z c) ρ A
abbrev dDust := Nugget (dCap t z c ρ A) (heights e)
abbrev dOre := t.ore L (rows z c) ρ A
abbrev dFaces := fun i => stamp t w (rows z c i) (e i) (marks ρ A i)
abbrev dShed := fun i => t.shed (rows z c i)
abbrev dSites (i) : Drawer.Spots (M := L.O.S) (dShed t z c i) := dSite t L (rows z c i)
abbrev dVessel :=
  Drawer.vessel B.gears (dShed t z c) ρ A (dFaces t w z c e ρ A)
abbrev bank :=
  Drawer.crate B.gears (dShed t z c) ρ A (dSites t L z c) (dFaces t w z c e ρ A) U

abbrev dMint := (dVessel t w z c e ρ A).coin
abbrev dPeg (a : L.O.Fee) :=
  Credible (dOre t L z c ρ A) U (heights e) a (L.O.pay (hue L z A) a)
abbrev dFlint (a : L.O.Fee) : dDust t z c e ρ A :=
  fun i => flint t L (rows z c i) (e i) (marks ρ A i) a
abbrev Visible := t.Visible (rows z c) ρ A (fun i => span_pos (e i))

set_option linter.unusedSectionVars false

lemma flint_visible (a : L.O.Fee) (i) :
    Visible t z c e ρ A (dFlint t L z c e ρ A a) i :=
  flint_shows t L (rows z c i) (e i) (marks ρ A i) a

lemma bank_eq :
    bank t w L z U c e ρ A =
      (dVessel t w z c e ρ A).crate (dOre t L z c ρ A).store U :=
  Drawer.crate_eq B.gears _ ρ A (dSites t L z c) (dFaces t w z c e ρ A) U

lemma bank_room (a : L.O.Fee) :
    (bank t w L z U c e ρ A).Room a ↔ Admits U (heights e) a :=
  Drawer.room_iff B.gears _ ρ A (dSites t L z c) (dFaces t w z c e ρ A)


open FieldSetup.Scope

variable (P : Legend.Patch l) (ω : FrostCode S.clock.totalDim) (f : Face)

/-- Hypotheses activated at any given face of a given island. -/
structure Season : Prop extends Thaw w t P ω y where
  mild : z.Mild P L f
  islet : Alps.Islet z f
  slots : f.slots = Z
  zone : Z.card = 1
  mix : L.O.native.Mixable

structure Episode : Prop extends Season t w L z P ω f where
  on : Terrain.On U f A ρ
  mask : A.slots = Z

namespace Episode


variable {P ω f}
variable {t w L z U ρ A}
variable (h : Episode t w L z U ρ A P ω f)
include h

lemma card : A.slots.card = 1 := h.mask ▸ h.zone

lemma ne : A.Nonempty := by
  by_contra hn
  have ha : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
  have h' := h.card
  simp [ha, Badges.slots] at h'

lemma giltOre : t.Gold P L U f (rows z c) ρ A (hue L z A) := by
  have d : Host.Palm P L U f (rows z c) := h.mild.palm U
  obtain ⟨u,tone,gold⟩ := h.gold.gold d h.on h.card h.mask
  have eq : u = hue L z A := tendsto_nhds_unique tone tendsto_const_nhds
  exact eq ▸ gold


variable [U.CI]

lemma mineral :
    (dVessel t w z c e ρ A).Mineral U L.O (hue L z A) (dOre t L z c ρ A).store :=
  (h.giltOre c).mineral (dVessel t w z c e ρ A)

lemma gilt : (bank t w L z U c e ρ A).Gilt L.O (hue L z A) := by
  rw [bank_eq]
  exact (h.mineral c e).gilt

variable {e} {a : L.O.Fee}

lemma quoted (live : L.O.Live (hue L z A) a) (adm : Admits U (heights e) a) :
    (bank t w L z U c e ρ A).value a = L.O.pay (hue L z A) a :=
  (h.gilt c e).pay ((bank_room ..).mpr adm) live.weak

lemma dFull_iff (live : L.O.Live (hue L z A) a) (adm : Admits U (heights e) a)
    (E : dDust t z c e ρ A) :
    (bank t w L z U c e ρ A).Full a (dMint t w z c e ρ A E) ↔
      dPeg t L z U c e ρ A a E :=
  Drawer.full_iff (h.gilt c e).healthy adm (h.quoted c live adm) E

lemma witness (adm : Admits U (heights e) a) :
    ∃ E, (∀ i, Visible t z c e ρ A E i) ∧
      (bank t w L z U c e ρ A).Full a (dMint t w z c e ρ A E) := by
  have room := (bank_room t w L z U c e ρ A a).mpr adm
  rw [bank_eq] at room ⊢
  exact (h.giltOre c).seen (dVessel t w z c e ρ A) room


lemma dFlint_peg (live : L.O.Live (hue L z A) a) (adm : Admits U (heights e) a) :
    dPeg t L z U c e ρ A a (dFlint t L z c e ρ A a) := by
  obtain ⟨E,vis,full⟩ := h.witness c adm
  let Q := fun i => Shows t (rows z c i) (e i) (marks ρ A i)
  have eq : dFlint t L z c e ρ A a =
      Drawer.drawn B.gears _ ρ A (dSites t L z c) (heights e) a
        (L.O.pay (hue L z A) a) Q := by
    funext i
    unfold dFlint flint marks
    rw [Badges.forget_withZoom]
    rfl
  rw [eq]
  exact Drawer.success (h.gilt c e).healthy adm (h.quoted c live adm) h.on h.ne Q
    ⟨E, Eventually.of_forall vis, full⟩

lemma dFlint_full (live : L.O.Live (hue L z A) a) (adm : Admits U (heights e) a) :
    (bank t w L z U c e ρ A).Full a (dMint t w z c e ρ A (dFlint t L z c e ρ A a)) :=
  (h.dFull_iff c live adm _).mpr (h.dFlint_peg c live adm)


abbrev Squad (P : Legend.Patch l) (L : Legend l y Z σ) (U : UFrame I) (f : Face)
    (z : Island l y) (c : I → Cabin) := Host.Wing P L U f (rows z c)

lemma wing (valid : L.O.Valid a) (adm : Admits U (heights e) a) (ε : ℝ) (pos : 0 < ε) :
    ∃ b k T, Squad P L U f z c b k T ∧
      (Timbral.farm m L (rows z c) ρ A k).Reaches (Cabin.era U c)
        (fun j => heights e j.1) a ((bank t w L z U c e ρ A).value a - ε) := by
  apply ((h.giltOre c).florin _ valid adm).reach _ ε pos
  · exact fun i => span_pos _
  · rw [bank_eq]
    exact ((dVessel t w z c e ρ A).price_mine (dOre t L z c ρ A)
      (h.mineral c e).gilt.healthy adm).2
end Episode

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
