module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Plan.Burn.Locker
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Fuel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Confluence.Beacon

/-! # Choosing late lights -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open _root_.CategoryTheory


open LatticeModifications Emission Diagonal

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]

open Filter Topology Confluence Bench
open scoped Ac

variable {x : Plan s} {q : Budget} {j : x.Battery} {P B : x.Cargo}

variable {C : Ac.{0}} [Abel C] [Measured C] {H : AF K C} {ac : Active H}
  [Brew] {r : s.Repeat} {D : Stored S ac} {b : s.Floor H}

namespace Plan.Burn.Locker
variable {c : Plan.Burn q j P B} (l : c.Locker)

/-- Lights held in the reserve, fresh relative to the floor and level. -/
structure Flight (w : j.Lights) (b : s.Floor H) : Prop where
  loaded : l.Loaded w
  fresh : Battery.Fresh b w
  flat (k) : (w k).Flat b

private abbrev bin (tag : x.N → s.D.S.Region) (k : x.tide.Late) :=
  (l.post k).shore \ tag k.2.2.2.1

omit [Serre.Available] [Abel C] [Measured C] [Brew] in
private theorem fresh
    (tag : x.N → s.D.S.Region)
    (cofinal : ∀ r, s.D.S.Tiny r → ∀ᶠ i in x.n.f, r ≤ tag i)
    {w : j.Lights} (h : ∀ k, (w k).Held (bin l tag k)) :
    Battery.Fresh b w := by
  intro i X Y f
  obtain ⟨r, tiny, s⟩ := s.D.R.stored.exists_tiny (b.fixed f)
  have event : ∀ᶠ k in (x.tide.blade.over i).f, r ≤ tag k.2.2.2.1 := by
    change ∀ᶠ _ in x.tide.m.f, ∀ᶠ _ in x.tide.a.f, ∀ᶠ z in x.n.f,
      ∀ᶠ _ in x.y.f, r ≤ tag z
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
      (cofinal r tiny).mono fun _ ht => Eventually.of_forall fun _ => ht
  exact event.mono fun k ht => s.commute (h k) (disjoint_sdiff_self_right.mono_left ht)

theorem fly (F : Fuel q j r D b)
    (t : x.tide.Late → s.D.S.Region) (tiny : ∀ k, s.D.S.Tiny (t k)) :
    ∃ w : j.Lights, l.Flight w b ∧ ∀ k, (w k).Held ((l.post k).shore \ t k) := by
  obtain ⟨tag, h, cofinal⟩ := F.quorum
  have bank (k) : s.D.S.Bank (bin l tag k \ t k) :=
    ((l.post k).bank.sdiff (h _)).sdiff (tiny _)
  choose w flat held using fun k => flat_shuttle F.floor (F.laws k.2.1) F.splits (bank k)
  exact ⟨w,
    ⟨fun k => (held k).mono (sdiff_le.trans sdiff_le),
      fresh l tag cofinal (fun k => (held k).mono sdiff_le), flat⟩,
    fun k => (held k).mono (sdiff_le_sdiff_right sdiff_le)⟩

variable {l} {w : j.Lights} (g : l.Flight w b)
include g

/-- The right line comes from horizontal rows supported in the seed. -/
theorem Flight.row (F : Fuel q j r D b) (k : x.tide.Late) :
    ∃ u, b.hmat (s.root (P.X k.1)) (s.root (B.X k.1)) u = c.starboard w k ∧
      ∀ i, D.Supports x.seed (u i) := by
  have level := (c.atLate k).levelR F.floor (F.laws _) (F.horizontal _) (g.flat k)
  exact level.row x.seed F.seed
    (((l.post k).heldR (g.loaded k)).mono (l.post k).le) F.floor

theorem Flight.aurora (F : Fuel q j r D b) {h : x.Helm} (e : h.Engine r D b)
    (m : x.Records) :
    (h.bladeScope m).Aurora (Battery.radiant w) (fun _ => berth s x.seed) :=
  e.blade m j (fun _ => ⟨⟨_, F.laws _⟩, F.horizontal _⟩) w g.fresh

end Plan.Burn.Locker
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel
