module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Growing
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetty
public import OAI.NumberTheory.Langlands.Cableway

/-!
# Listing under growth
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
open Filter LatticeModifications
open scoped Ac
open PIT Supply Place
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
variable {hp : m.Polished} {v : t.Valid}
open Timbral Vista

namespace Rise

open High
variable (rd : x.RawD s r) (z : x.Pose v)


variable {r' : x.Forms t} (rd' : x.RawD s r')
variable (j)
open Cart

namespace Season.Vase

variable {j}
variable {a : j.Vase s r U f D ι} {b : j.Vase s r' U f D ι}
variable {d : j.Sounding s r D} {d' : j.Sounding s r' D}

variable (a b d d') in
structure Tilt : Prop where
  left : a.Sound d
  right : b.Sound d'
  housed {p : a.Cargo} : a.value p → ∀ᶠ i in U.f, (p.box i).Housed (trayWords r i)
  grows : ∀ᶠ i in U.f, rd.Growth rd' i
  tips : ∀ᶠ i in U.f, ∀ y w (p : rd.pk i), p.Housed (trayWords r i) →
    ∀ c, d y w i p c → ∃ c', d' y w i p c' ∧ c ≍ c'

variable {rd rd'}
variable {p q : a.Cargo} {p' q' : b.Cargo}
local notation "couples" => Couple a b (x.inclBridge s r r' U)

lemma Couple.samePackets (hp : couples p p') : ∀ᶠ i in U.f, p.box i = p'.box i :=
  hp.wrapped.mono fun _ e => (Cart.twins.eq e).symm

namespace Tilt

variable (h : Tilt rd rd' a b d d')

include h
variable (v) in
lemma tipsPackets (hp : couples p p') : ∀ᶠ i in U.f, Pose.Tips j v rd rd' (p.box i) (p'.box i) :=
  ((h.grows.and (h.housed hp.left)).and hp.samePackets).mono fun _ e =>
    Pose.tips e.1.1 e.1.2 e.2


abbrev shift (hp : couples p p') :
    IsoA (z.berth j U rd p.box) (z.berth j U rd' p'.box) :=
  (z.dome j U).seatIso (X := z.panes rd j p.box) (Y := z.panes rd' j p'.box)
    ((h.tipsPackets v hp).mono fun _ => z.column_tipping)

abbrev current (p : a.Cargo) (p' : b.Cargo) :=
  fun i => z.tipping j rd rd' (p.box i) (p'.box i)

lemma hinge (hp : couples p p') :
    (a.viewSq rd z p).Hinge (b.viewSq rd' z p') (h.shift z hp).hom := by
  apply Sq.MatchesOver.hinge
  intro w
  obtain ⟨c,hc⟩ := stitchAE (h.left.has hp.left w)
  have tp := h.tipsPackets v hp
  have : ∀ᶠ i in U.f, ∃ c', d' p'.tag.yaw w i (p'.box i) c' ∧ c i ≍ c' := by
    filter_upwards [h.tips, hc, h.housed hp.left, hp.samePackets] with i t e u r
    rw [← r, ← hp.yaw]
    exact t _ _ _ u _ e
  obtain ⟨c',hc'⟩ := stitchAE this
  rw [h.left.rim rd z hp.left c hc, h.right.rim rd' z hp.right c' (hc'.mono fun _ e => e.1)]
  let n := z.dome j U
  let t := fun i => z.stain j rd (p.box i) (c i)
  change (n.plan.map (z.berth j U rd p.box) (z.berth j U rd' p'.box)
    (current (rd := rd) (rd' := rd') z p p')).push (n.plan.sub _ t) = _
  rw [← ULPlan.sub_push]
  exact n.shard_ae ((tp.and hc').mono fun _ e => z.price_tipping e.1 e.2.2)


noncomputable def jetty : Jetty a b (x.inclBridge s r r' U) rd rd'
    (Mast.native z j U) (Mast.native z j U) where
  link hp := (h.shift z hp).hom
  hinge hp := (h.hinge z hp).map (Mast.native z j U).exact
  rig {p q p' q'} hp hq {f f' g} m b := by
    have : ∀ᶠ i in U.f, ∃ g', rd'.Boards v (j.level i) (f' i ()) g' ∧
        z.color rd j (g i) ≫ₐ z.tipping j rd rd' (q.box i) (q'.box i) =
          z.tipping j rd rd' (p.box i) (p'.box i) ≫ₐ z.color rd' j g' := by
      filter_upwards [h.grows,h.housed hp.left,h.housed hq.left,hp.samePackets,hq.samePackets,
        m,b] with i k u w e r t s
      exact z.board_tipping k u w e r t s
    obtain ⟨g',e⟩ := stitchAE this
    let n := z.dome j U
    exact ⟨g', e.mono fun _ r => r.1,
      (n.thread_seq (z.line rd j g) (current (rd := rd) (rd' := rd') z q q')).trans <|
        Eq.trans (n.thread_ae (e.mono fun _ r => r.2)) (n.thread_seq ..).symm⟩

end Tilt
end Season.Vase
end Rise
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
