module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Gem
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Shipment.Coin

/-!
# Convert D receipts, at the D price, into actual ones. Full transfers at Live
fees (the two quotes agree); otherwise we have Pays plus control on cost.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
open Filter LatticeModifications Custodian Epic Mirror
open scoped Ac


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
    {I : Type} (U : UFrame I) (c : I → Cabin) (e : I → ℝ)
    (ρ : I → Badge → ℕ) (A : Badges)

open scoped _root_.Topology
open Chief Episode

structure Route where
  hop : Spots z c
  venues : Cabin.Ix c → Venue l y
  terrain : Terrain l y

abbrev loft {α : Type*} (a : I → α) := fun j : Cabin.Ix c => a j.1

lemma loft_adm {α : Type*} (a : α → ℝ) :
    Admits (Cabin.era U c) (heights (loft c e)) a ↔ Admits U (heights e) a := by
  unfold Admits
  refine and_congr_right fun _ => exists_congr fun b => and_congr_right fun _ =>
    and_congr_right fun _ => ?_
  exact (Cabin.fst U c).eventually_iff (P := fun i => b ≤ heights e i)

lemma Sees.rank_length {v : t.Valid} {x : Host l y} {w : Sigils} {e k}
    {E : dCoin t x e w} {G}
    (h : Sees v x e w k E G) :
    Tendsto (fun j => rk (G j)) x.2.V.f (𝓝 (rk E)) := by
  have q := (t.lap v _ _ k).size h.on
  rw [h.eq] at q
  change _ = rk E at q
  rw [← q]
  exact (t.scene x.1.a x.2).single.length _

lemma batch {x : I → ℝ} {u} {y : Cabin.Ix c → ℝ}
    (h : Tendsto x U.f (𝓝 u))
    (g : ∀ i, Tendsto (fun j => y ⟨i,j⟩) (c i).V.f (𝓝 (x i))) :
    Tendsto y (Cabin.era U c).f (𝓝 u) := by
  intro S hS
  exact U.eventually_bind.mpr
    ((h.eventually (eventually_eventually_nhds.mpr hS)).mono fun i hi => (g i).eventually hi)

namespace Route
variable {c z} (d : Route z c)

abbrev posts : Host.Posts (rows z c) := fun j => d.hop j.1 j.2
abbrev T := Host.floors (rows z c) d.venues
abbrev Good (P : Legend.Patch l) (f : Face) :=
  Squad P L U f z c d.posts d.venues d.terrain

abbrev crate := East.crate w L (Cabin.era U c) d.T (loft c e) (loft c ρ) A
abbrev mint := East.mint w d.T (loft c e) (loft c ρ) A

lemma room (a : L.O.Fee) :
    (d.crate w L U e ρ A).Room a ↔ Admits U (heights e) a :=
  (East.room ..).trans (loft_adm ..)

variable (m)

abbrev dust := East.dust m d.T (loft c e) (loft c ρ) A
abbrev cap := East.cap m d.T (loft c ρ) A
abbrev ore := East.ore m L d.T (loft c ρ) A
abbrev Rich (a : L.O.Fee) :=
  (d.ore m L ρ A).Reaches (Cabin.era U c) (heights (loft c e)) a


variable {m e ρ A} (v : t.Valid)

def Twin (E : dDust t z c e ρ A) (G : d.dust m e ρ A) : Prop :=
  ∀ i, Sees v (rows z c i) (e i) (marks ρ A i) (d.hop i) (E i) (fun j => G ⟨i,j⟩)

lemma twin {E} (vis : ∀ i, Visible t z c e ρ A E i) :
    ∃ G, d.Twin v E G := by
  have shows (i) : Shows t (rows z c i) (e i) (marks ρ A i) (E i) := vis i
  choose g hg using fun i => Shows.sees v (shows i) (d.hop i)
  exact ⟨fun j => g j.1 j.2, hg⟩

variable {d v} {E : dDust t z c e ρ A} {G : d.dust m e ρ A}

lemma Twin.price (twin : d.Twin v E G) {x}
    (h : Tendsto (fun i => rk (E i) / (dCap t z c ρ A).unit i) U.f (𝓝 x)) :
    Tendsto (fun j => rk (G j) / (d.cap m ρ A).unit j) (Cabin.era U c).f (𝓝 x) :=
  batch U c h fun i => (twin i).rank_length.div_const ((dCap t z c ρ A).unit i)

end Route


namespace Episode
open FieldSetup.Scope

variable {P : Legend.Patch l} {ω : FrostCode S.clock.totalDim} {f : Face}
variable {w L z U ρ A}
variable (h : Episode t w L z U ρ A P ω f)
include h
variable {e} [U.CI] {a : L.O.Fee}

lemma route (valid : L.O.Valid a) (adm : Admits U (heights e) a)
    (ε : ℝ) (pos : 0 < ε) :
    ∃ d : Route z c, d.Good L U P f ∧
      d.Rich m L U e ρ A a ((bank t w L z U c e ρ A).value a - ε) := by
  obtain ⟨b,k,T,ok,rich⟩ := h.wing c valid adm ε pos
  exact ⟨⟨fun i j => b ⟨i,j⟩, k, T⟩, ok, rich⟩

lemma dFull_price (adm : Admits U (heights e) a) (E : dDust t z c e ρ A) :
    (bank t w L z U c e ρ A).Full a (dMint t w z c e ρ A E) ↔
    (dOre t L z c ρ A).Catches U (heights e) a E ∧
      Tendsto (fun i => rk (E i) / (dCap t z c ρ A).unit i) U.f
        (𝓝 ((bank t w L z U c e ρ A).value a)) := by
  rw [bank_eq]
  exact (dVessel t w z c e ρ A).full_coin_iff (dOre t L z c ρ A)
    (h.mineral c e).gilt.healthy adm E

variable {c} {d : Route z c} {v : t.Valid}
    (good : d.Good L U P f) (adm : Admits U (heights e) a)
    {E : dDust t z c e ρ A} {G : d.dust m e ρ A}
    (full : (bank t w L z U c e ρ A).Full a (dMint t w z c e ρ A E))
    (twin : d.Twin v E G)

include adm full twin

lemma cost_ep :
    Tendsto ((d.crate w L U e ρ A).cost (d.mint w e ρ A G))
      (Cabin.era U c).f (𝓝 ((bank t w L z U c e ρ A).value a)) := by
  have price := twin.price U ((h.dFull_price c adm E).mp full).2
  exact price.congr (fun j => (East.cost w L (Cabin.era U c) _ _ _ _ G j).symm)

include good

lemma catches_ep (valid : L.O.Valid a) :
    (d.ore m L ρ A).Catches (Cabin.era U c) (heights (loft c e)) a G :=
  ((h.giltOre c).florin (fun _ => span_pos _) valid adm).ep v good (fun _ => span_pos _)
    (q := G)
    (Eventually.of_forall fun i => (twin i).on)
    (Eventually.of_forall fun i => (twin i).eq)
    ((h.dFull_price c adm E).mp full).1

lemma pays_ep (valid : L.O.Valid a) :
    (d.crate w L U e ρ A).Pays a (d.mint w e ρ A G) :=
  (East.pays ..).mpr (h.catches_ep good adm full twin valid)

lemma full_ep (live : L.O.Live (hue L z A) a)
    (pr : Quote L.O (hue L z A) (d.crate w L U e ρ A)) :
    (d.crate w L U e ρ A).Full a (d.mint w e ρ A G) := by
  have rev : (d.crate w L U e ρ A).value a = (bank t w L z U c e ρ A).value a :=
    (pr.pay ((Route.room ..).mpr adm) live.weak).trans (h.quoted c live adm).symm
  have price := twin.price U ((h.dFull_price c adm E).mp full).2
  rw [← rev] at price
  exact (East.full_price pr.healthy ((loft_adm ..).mpr adm) G).mpr
    ⟨h.catches_ep good adm full twin live.valid, price⟩

end Episode

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
