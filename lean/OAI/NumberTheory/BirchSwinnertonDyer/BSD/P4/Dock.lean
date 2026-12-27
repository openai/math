module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Compact.CompactTame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.MapTame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Polish
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WireBox.Records.Motion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Formula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Calibre
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Fiber
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Mirror

/-!
# Criterion for tameness via motion in windows

To check tameness of a family of wide maps with compact endpoints, it
suffices to pass the test `Docks` locally: for any high input cap,
exhibit a payable high output cap, and show the section map is tame
(e.g., by giving a formula on sections, lifted as usual).

Run this test after reindexings with possibly enlarged budget.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD

open _root_.CategoryTheory CategoryTheory BSD.Bound

namespace P4.Wide

variable {C : Type*} [Category* C] [Preadditive C] {T : TameSys C} [T.Law]

variable {I : Type} {u w : I → ℝ} {X Y : I → Wide (Place ℚ) C}
variable {f : ∀ i, X i ⟶ Y i}

def Docks (T : TameSys C) (u : I → ℝ) (f : ∀ i, X i ⟶ Y i) : Prop :=
  ∀ ⦃a⦄, PoleCtrl u a → ∀ ha : ∀ i, (X i).High (a i),
  ∃ b, SmallPole Place.sizeR u b ∧
    ∃ (hb : ∀ i, (Y i).High (b i)) (e : ∀ i, (f i).Allows (a i) (b i)),
    T.GoodMap u (fun i => (f i).onE (ha i) (hb i) (e i))

namespace Docks

lemma down (h : Docks T u f) (l : Lin u w) (e : Poly w u) :
    Docks T w f := by
  intro a ma ha
  obtain ⟨b,mb,hb,pay,g⟩ := h (ma.mono l) ha
  exact ⟨b,mb.mono e,hb,pay,g.mono e⟩

lemma locally (h : Locally (fun r => Docks T (u ∘ r) (fun i => f (r i)))) :
    Docks T u f := by
  intro a ma ha
  obtain ⟨K,_,p,H⟩ := h.on_fibers
  let r k := @Subtype.val I (fun i => p i = k)
  choose b mb hb e good using fun k => H k (ma.comp (r k)) (fun i => ha (r k i))
  let c i := b _ ⟨i,rfl⟩
  have ec (k) : c ∘ r k = b k := funext <| by
    rintro ⟨i,rfl⟩
    rfl
  let hc i := hb _ ⟨i,rfl⟩
  let d i := e _ ⟨i,rfl⟩
  refine ⟨c,?_,hc,d,?_⟩
  · exact Moderate.fiberCover r (fun k => by
      change SmallPole Place.sizeR (u ∘ r k) (c ∘ r k)
      rw [ec]; exact mb k) (fun i => ⟨_,⟨i,rfl⟩,rfl⟩)
  · refine TameSys.GoodMap.locally ((Locally.cases p).mono ?_)
    rintro J _ s ⟨k,sk⟩
    let t j : {i // p i = k} := ⟨s j,sk j⟩
    let q := fun (z : J → Pole (Place ℚ)) =>
      ∀ (hz : ∀ j, (Y (s j)).High (z j)) (pay : ∀ j, (f (s j)).Allows (a (s j)) (z j)),
        T.GoodMap (u ∘ s) (fun j => (f (s j)).onE (ha (s j)) (hz j) (pay j))
    have l : q (b k ∘ t) := fun _ _ => (good k).reindex t
    rw [← ec k] at l
    exact l (fun j => hc (s j)) (fun j => d (s j))

end Docks

theorem MapTame.of_docks {F : ∀ i, (X i).Frame} {G : ∀ i, (Y i).Frame}
    (hx : Frame.Tame T Place.sizeR u F) (hy : Frame.Tame T Place.sizeR u G)
    (test : ∀ {J} (r : J → I) {w}, Lin w (u ∘ r) → Docks T w (fun i => f (r i))) :
    MapTame T Place.sizeR u f := by
  intro J v r e
  refine MapTest.of_tests ((hx.reindex r).mono e) ((hy.reindex r).mono e) ?_
  intro a ma ha
  obtain ⟨w,hw,l,g⟩ := ((boost_poly v).and (e.boost.and ma.boost)).exists
  obtain ⟨b,mb,hb,pay,good⟩ := test r l g ha
  exact ⟨b,mb.mono hw,hb,pay,good.mono hw⟩

end P4.Wide

namespace P4
open Log

namespace Ribbon

variable {C : Context} {I : Type} {u : I → ℝ} {X Y : I → Ribbon}
variable {f : ∀ i, (X i).wide C ⟶ (Y i).wide C}

/-- Generic compact criterion: pass Docks for an arbitrary light
layout obtained by reindexing and enlarging budget. -/
theorem Compact.map_of_docks (kx : Compact C X) (ky : Compact C Y)
    (cx : Ctrl C u X) (cy : Ctrl C u Y)
    (test : ∀ (W : WX C) [Nonempty W.α] (r : W.α → I), W.b.Light → Lin W.b.u (u ∘ r) →
      ∀ {p q : W.Pose}, p.Lays (X ∘ r) → q.Lays (Y ∘ r) →
        Wide.Docks C.tame W.b.u (fun i => f (r i))) :
    Wide.MapTame C.tame Place.sizeR u f := by
  refine Wide.MapTame.of_docks (kx.frame_tame cx) (ky.frame_tame cy) ?_
  intro J r w l
  refine Wide.Docks.locally ((kx.reindex r).local₂ (ky.reindex r)
    ((cx.comp r).mono l) ((cy.comp r).mono l) ?_)
  intro V s W _ _ _ p q hx hy
  have light : W.b.Light := Budget.light_basic _
  exact (test W (r ∘ s) light (W.b.v_lin.trans (l.comp s)) hx hy).down
    W.b.v_lin light.u_poly

end Ribbon


namespace WX.WireBox.Records

open Filter

variable {C : Context} {W : WX C} {X Y : W.α → TreeWire C}
variable {x y : W.WireBox} {hx : x.Records X} {hy : y.Records Y}

lemma high_tail (x : W.WireBox) : ∀ᶠ a in atTop, x.High a := by
  let v : W.Plc := .const _ .two
  let a := v.single x.ceil
  have ha : x.ceil ≤ a.deg := by simp [a]
  exact (eventually_ge_atTop a).mono (fun _ e => ha.trans (P2.Ctrl.deg_mono e))

lemma Strict.docks (sx : hx.Strict) (sy : hy.Strict)
    {m : Motions X Y}
    (h : ∀ a, ∀ᶠ b in atTop, ∃ g, hx.OnE hy a b m g) :
    Wide.Docks C.tame W.b.u m := by
  intro z mz hz
  let a : W.Cap := ⟨_,mz⟩
  have ha := (hx.high a).mpr hz
  obtain ⟨b,hb,g,d⟩ := ((high_tail y).and (h a)).exists
  exact ⟨_,b.poleCtrl.smallPole,(hy.high _).mp hb,d.allows,
    (d.lifts ha hb).hom.good.goodMap (sx.strictE a ha) (sy.strictE b hb)⟩

end WX.WireBox.Records

namespace WX.Pose.Lays

open Filter

lemma docks {C : Context} {W : WX C} {X Y : W.α → Ribbon} {p q : W.Pose}
    (hx : p.Lays X) (hy : q.Lays Y) (light : W.b.Light)
    {m : ∀ i, (X i).wide C ⟶ (Y i).wide C}
    (h : ∀ a, ∀ᶠ b in atTop, ∃ g, hx.records.OnE hy.records a b m g) :
    Wide.Docks C.tame W.b.u m :=
  (hx.strict light).docks (hy.strict light) h

end WX.Pose.Lays
end P4
end BSD

end

/-!
# Sails dock

In particular, gives tameness of switches and resets for compact
geometry.
-/

public section

namespace BSD.P4

namespace WX.Pose.Lays

open Filter

variable {C : Context} {W : WX C} {X Y : W.α → Ribbon} {p q : W.Pose}
variable {hx : p.Lays X} {hy : q.Lays Y}
variable {m : Moves X Y}

lemma Sail.docks (light : W.b.Light) {r d f} (h : hx.Sail (d:=d) hy r m f) :
    Wide.Docks C.tame W.b.u m :=
  hx.docks hy light <| by
    intro a
    obtain ⟨b,pay⟩ := h.funded a
    exact (eventually_ge_atTop b).mono (fun _ ge => ⟨_,h.onE (pay.weaken le_rfl ge)⟩)

end WX.Pose.Lays

namespace Ribbon.Compact

variable {C : Context} {I : Type} {u : I → ℝ} {X Y : I → Ribbon}
variable (kx : Compact C X) (ky : Compact C Y) (cx : Ctrl C u X) (cy : Ctrl C u Y)
include kx ky cx cy

lemma switch_tame (h : ∀ i, Switch (X i) (Y i)) :
    Wide.MapTame C.tame Place.sizeR u (fun i => res C (X i) (Y i)) :=
  kx.map_of_docks ky cx cy (by
    intro W _ r light _ _ _ hx hy
    exact (hx.sail_go hy (fun i => h (r i))).docks light)

lemma restrict_tame (h : ∀ i, Restrict (X i) (Y i)) :
    Wide.MapTame C.tame Place.sizeR u (fun i => res C (X i) (Y i)) :=
  kx.switch_tame ky cx cy (fun i => (h i).switch)

lemma reset_tame {v : I → Place ℚ} (h : ∀ i, Reset (X i) (Y i) (v i)) :
    Wide.MapTame C.tame Place.sizeR u (fun i => res C (X i) (Y i)) := by
  refine kx.map_of_docks ky cx cy ?_
  intro W _ r light _ _ _ hx hy
  obtain ⟨w,mw,_,hw⟩ := hx.geo.cap hy.geo (fun i => h (r i))
  exact (hx.sail_reset hy ⟨w,mw⟩ hw).docks light

end Ribbon.Compact
end BSD.P4

end
end OAI.NumberTheory.BirchSwinnertonDyer
