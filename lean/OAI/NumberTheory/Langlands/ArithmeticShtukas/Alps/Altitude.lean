module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Altimeter

/-!
# Synchronizing heights

We will want high altitudes on both sides of each movement,
to compare wages.
* For related stations (inclusion or re-coring), use
  lowering and diagonalization to choose the altitude.
* For replays or samples: employ the standard EP pages (buttons)
  in the test of adequacy of the height. This makes the sprays
  match across the movement. For samples build from row heights.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open _root_.CategoryTheory DG
open scoped Ac


open _root_.Filter LatticeModifications Supply Rush Place Emission

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {f : Face}

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S}
variable {m : Actual B p} {t : Timbral m} {hp : m.Polished} {s : g.Shop}

set_option backward.isDefEq.lazyProjDelta false

namespace Alps

open Tyrol

variable {μ : Mist l y t}

namespace Rise.TallPort

omit [QLinear B.N]

lemma lower {x : Rise l y I} {d : Deck U} {r H H'}
    (a : x.TallPort μ f d r H) (h : x.base.High U d H') (le : H' ≤ H) :
    x.TallPort μ f d r H' where
  toPort := a.toPort
  high := h
  pages e :=
    let ⟨n,w⟩ := a.pages e
    ⟨n,w.toPageOK,w.gentle.down (.of_forall le)⟩

end Rise.TallPort

open Rise

variable {z : Island l y} {c : Cabin}

/-- Sprays computed via canonical pages. -/
abbrev gust (μ : Mist l y t) (f : Face) (z : Island l y) (c : Cabin) (d : Deck U)
    (r : (steady z c I).Forms t) (e) :=
  (steady z c I).mist μ f r e ((steady z c I).leafButton m d e)



namespace Calm

variable (o : Oxygen t hp s l y f) (q : Calm μ f z)
include o q

lemma below_gust {d : Deck U} {r : (steady z c I).Forms t} {K : I → ℝ}
    (hr : (steady z c I).Port t f d r)
    (hd : Tendsto K U.f atTop) (hw : ∀ i, (Cloud.normalize z.W).val ≤ K i) :
    ∃ H, (steady z c I).TallPort μ f d r H ∧
      (∀ e, Gentle U (gust μ f z c d r e) H) ∧ H ≤ K := by
  have pages := hr.snow.leafButton o
  obtain ⟨H,h,g,le⟩ := (temperate_all (fun e => q hr (pages e))).exists_lower
    (b := (steady z c I).base) hr.valid hr.nonempty (fun _ => rfl) hd hw
  have gh := gentle_all.mp g
  exact ⟨_,⟨hr,⟨h,fun e => ⟨_,pages e,gh e⟩⟩⟩,gh,le⟩

lemma gusts {d : Deck U} {r : (steady z c I).Forms t}
    (hr : (steady z c I).Port t f d r) :
    ∃ H, (steady z c I).TallPort μ f d r H ∧
      ∀ e, Gentle U (gust μ f z c d r e) H := by
  obtain ⟨K,k⟩ := q.tall o hr
  obtain ⟨_,h,g,-⟩ := q.below_gust o hr k.high.deep k.high.tall
  exact ⟨_,h,g⟩


lemma common {k : Cabin} {d d' : Deck U} {r r'}
    (a : (steady z c I).Port t f d r)
    (b : (steady z k I).Port t f d' r') (sub : d ⊆ d') :
    ∃ H, (steady z c I).TallPort μ f d r H ∧ (steady z k I).TallPort μ f d' r' H := by
  obtain ⟨K,u⟩ := q.tall o a
  obtain ⟨H,h,-,le⟩ := q.below_gust o b u.high.deep u.high.tall
  have k := h.high.sub b.valid sub a.nonempty
  exact ⟨_,u.lower ⟨k.tall,k.deep,k.frozen⟩ le,h⟩

end Calm

omit [QLinear B.N] in
lemma gust_pull {d : Deck U} {d' : Deck V} (r : (steady z c I).Forms t) (e)
    {g : J → I} (sync : d.Sync g d') :
    gust μ f z c d r e ∘ g = gust μ f z c d' ((steady z c I).form r g) e := by
  have b := Theme.Patch.button_sync (A := (steady z c I).side m e) sync
  unfold gust leafButton circle
  change _ = (steady z c J).mist μ f _ e ((steady z c J).leafPage
    ((((steady z c I).side m e).pull g).button _))
  rw [← b]
  rfl


lemma Calm.match_pre (o : Oxygen t hp s l y f) (q : Calm μ f z)
    {d : Deck U} {d' : Deck V} {r} {p : V.Reindex U}
    (a : (steady z c I).Port t f d r)
    (b : (steady z c J).Port t f d' ((steady z c I).form r p))
    (sync : d.Sync p d') :
    ∃ H, (steady z c I).TallPort μ f d r H ∧
      (steady z c J).TallPort μ f d' ((steady z c I).form r p) (H ∘ p) := by
  obtain ⟨_,h,w⟩ := q.gusts o a
  refine ⟨_,h,b,h.high.pre a.nonempty p sync,fun e => ⟨_,b.snow.leafButton o e,?_⟩⟩
  have k := (w e).pre p
  rw [gust_pull r e sync] at k
  exact k


omit [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit] [VelocityKit] in
lemma frozen_rows {d : Deck (U.bindConst V)} {di : I → Deck V} {H : (Σ _ : I,J) → ℝ}
    (ne : d.Nonempty) (sync : ∀ᶠ i in U.f, d.Sync (rowIn J i) (di i))
    (rows : ∀ᶠ i in U.f, (di i).epoch.Frozen (H ∘ rowIn J i)) :
    d.epoch.Frozen H := by
  change ∀ᶠ i in U.f, ∀ᶠ j in V.f, ∀ᶠ j' in (d.epoch.inn ⟨i,j⟩).f, H j' = H ⟨i,j⟩
  filter_upwards [sync,rows] with i s h
  filter_upwards [h] with j hj
  let r : ((di i).epoch.inn j).Reindex (d.epoch.inn ⟨i,j⟩) :=
    ⟨rowIn J i,s.epoch ne j⟩
  exact r.eventually_iff.mp hj


lemma Calm.match_sample (o : Oxygen t hp s l y f) (q : Calm μ f z)
    {d : Deck (U.bindConst V)} {di : I → Deck V} {r}
    (a : (steady z c _).Choir t f d di r) :
    ∃ H, (steady z c _).TallPort μ f d r H ∧
      ∀ᶠ i in U.f, (steady z c J).TallPort μ f (di i)
        ((steady z c _).form r (rowIn J i)) (H ∘ rowIn J i) := by
  let ri i := (steady z c _).form r (rowIn J i)
  have w (i : I) :
      ∃ K, (∀ j : J, (Cloud.normalize z.W).val ≤ K j) ∧
        ((steady z c J).Port t f (di i) (ri i) →
          (steady z c J).TallPort μ f (di i) (ri i) K ∧
          ∀ e, Gentle V (gust μ f z c (di i) (ri i) e) K) := by
    by_cases h : (steady z c J).Port t f (di i) (ri i)
    · obtain ⟨_,b,e⟩ := q.gusts o h
      exact ⟨_,b.high.tall,fun _ => ⟨b,e⟩⟩
    · exact ⟨fun _ => _,fun _ => le_rfl, (h · |>.elim)⟩
  choose K lo result using w
  have rows := a.rows.mono result
  have tall := rows.mono (fun _ h => h.1)
  have high := tall.mono (fun _ h => h.high)
  let H : (Σ _ : I, J) → ℝ := fun x => K x.1 x.2
  refine ⟨H,⟨a.port,⟨?_,?_⟩⟩, tall⟩
  · refine ⟨fun x => lo _ _,?_,?_⟩
    · exact tendsto_def.mpr fun _ h => show ∀ᶠ i in U.f, ∀ᶠ j in V.f, K i j ∈ _ from
        high.mono (fun _ g => g.deep h)
    · exact frozen_rows a.port.nonempty a.sync (high.mono (fun _ h => h.frozen))
  · intro e
    refine ⟨_,a.port.snow.leafButton o e,?_⟩
    change Gentle (U.bindConst V) (gust μ f z c d r e) H
    apply Gentle.bind
    filter_upwards [rows,a.sync] with i b s
    change Gentle V (gust μ f z c d r e ∘ rowIn J i) (K i)
    rw [gust_pull r e s]
    exact b.2 e

end Alps
end OAI.NumberTheory.Langlands.ArithmeticShtukas
