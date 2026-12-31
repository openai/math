module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.SunPort
public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Well.Flash
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Checkout
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Live
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Clip
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret.Wing

/-!
# Year terrain flash descends to deck
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open _root_.Filter Supply Stereo Cuisine Tide Anchor

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {g : Foundry B S} {s : g.Shop}
variable {I : Type} {W : I → WireSys B.N} {U : UFrame I}
variable [GenericKit.{0}]
variable {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}

variable (L : Daylight S) (d : Oasis.Dial l a) (ρ : ℝ)
variable (deck : Deck U)
variable (r q : Mission.Run W o l (fun _ => a))
variable (K : Career s U W)
variable (x : ℕ) {D : Face} (b : Bay D)

open Gig Oasis

variable {shape : Script}
variable {L d ρ deck r K x b}
variable {ask : Terrain l (fun _ => a) → shape.Request}
variable {t : Terrain l (fun _ => a)}
variable {A : (B.theme S W).Patch}
variable {f : Face} {sched : I → Schedule S.clock} {v : ℝ}

structure Parasol (L : Daylight S) {p : Nat.Primes} {l : S.Scope p}
    (d : Oasis.Dial l a) (ask : Terrain l (fun _ => a) → shape.Request) : Prop where
  login : Login ask
  light {I : Type} {U : UFrame I} {w : Well l a U shape} :
    w.Licensed L ask d → w.StageLight L d

lemma Parasol.sunPort [Theme.GrowLaw] (parasol : Parasol L d ask)
    (ch : Checkout L d deck f sched (pitch U r) r.site t v)
    (u : deck.Under f) (cov : deck.Covers d.pair.face)
    (ok : A.OK deck K.m)
    (sub : D ⊆ d.pair.face) (slots : D.slots = {x})
    (hub : b.hub ∈ D) (slot : b.hub.1 = x)
    (bound : b.bound = d.hi * d.j)
    {c : S.clock.Color} (speed : S.clock.speed c = d.w)
    (lock : ∀ᶠ j in (r.during U).f, (r.site j).colors b.hub = c ∧
      TagSynch ρ (Cradle.residual S o.p) ((r.site j).venue.tag x)) :
    SunPort L d ρ deck r K x b := by
  intro k hk hi
  let p := pitch U r
  obtain ⟨m,e,lic⟩ := ch.licence parasol.login u cov ok
  let w : Well l a (r.during U) shape := ⟨proceed deck p,r.site,t,m⟩
  have flash := parasol.light (w := w) lic x D sub slots
    (k.reindex (r.down U)) (clip hk (r.down U) (.of_forall e))
    ⟨_,hub,bound ▸ hi.2⟩
  let z := fun i => (deck.tray i).badgeZoom
  have zoom : w.zoom = r.zoom z := by
    funext j
    exact congrArg Tray.badgeZoom ((proceed_sync u.valid p).tray j).symm


  have year : w.d.epoch = p.playback.up deck.epoch := proceed_epoch u p
  unfold Well.Flash Well.FlashAt at flash
  rw [zoom,year] at flash
  apply (r.down U).eventually_iff.mp
  filter_upwards [flash,(p.playback.up deck.epoch).eventually_iff.mp lock]
    with j glock shade
  let V := deck.epoch.inn (p.base j)
  obtain ⟨B',word,_,on,_,dawn⟩ := glock
  refine ⟨B',?_,?_⟩
  · apply (r.down V).eventually_iff.mp
    refine word.mono fun i wi => ?_
    let make := fun t : Tray => (t.base (k.bag (p.base i))).withZoom t.badgeZoom
    exact (congrArg make (e i)).trans wi.symm
  · rintro _ inc t' ⟨cl,fit⟩
    have shade' : ∀ᶠ j in (r.during V).f, _ := shade
    have color := tendsto_nhds_unique_of_eventuallyEq
      (cl.colors _ (sub hub)) tendsto_const_nhds (shade'.mono fun i h => h.1)
    refine ⟨slot,color.symm ▸ speed,
      Finset.insert_subset_iff.mpr ⟨inc (sub hub),on.face.trans inc⟩,
      (Cabaret.sees (U := V) (z := z) (V := fun i => (r i).U) on).flight,
      shade'.mono fun i h => h.2, dawn t' cl fit⟩


omit [GenericKit] in
private lemma coordinate {D : Face} {x : ℕ} (s : D.slots = {x}) (p : D) :
    (x,p.val.2) = p.val := by
  have h : p.val.1 ∈ D.slots := Finset.mem_image_of_mem _ p.property
  rw [s, Finset.mem_singleton] at h
  rw [← h]

lemma Parasol.promenade [Theme.GrowLaw] (parasol : Parasol L d ask)
    (ch : Checkout L d deck f sched (pitch U r) r.site t v)
    (u : deck.Under f) (cov : deck.Covers d.pair.face)
    (ok : A.OK deck K.m)
    {c : S.clock.Color} (speed : S.clock.speed c = d.w)
    (anchor : ∀ᶠ j in (r.during U).f, (r.site j).colors d.left = c)
    (tag : TagSynch ρ (Cradle.residual S o.p) (t.venue.tag d.pair.x)) :
    Promenade L d ρ deck r K := by
  have twin := ch.approval.twin
  have l : (level d).left.hub = d.left := coordinate twin.left d.left
  have rr : (level d).right.hub = d.right := coordinate twin.right d.right
  have hx := ch.approval.climate.venue d.pair.x (by rw [twin.slots]; exact Finset.mem_insert_self ..)
  have lock : ∀ᶠ j in (r.during U).f,
      TagSynch ρ ((r.site j).venue.tag d.pair.x) (t.venue.tag d.pair.x) :=
    eventually_all.mpr fun i => hx i ρ

  constructor
  · refine parasol.sunPort ch u cov ok Finset.subset_union_left twin.left
      (l.symm ▸ d.left.property) rfl rfl speed ?_
    rw [l]
    exact anchor.and (lock.mono fun _ i => tag.trans i.symm)
  · refine parasol.sunPort ch u cov ok Finset.subset_union_right twin.right
      (rr.symm ▸ d.right.property) rfl rfl speed ?_
    rw [rr]
    filter_upwards [anchor,lock,ch.approval.sync] with i h k m
    exact ⟨m.1.symm.trans h,m.2 ▸ tag.trans k.symm⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
