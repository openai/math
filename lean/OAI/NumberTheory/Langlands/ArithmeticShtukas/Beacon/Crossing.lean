module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon.Glyph
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Kite
import OAI.NumberTheory.Langlands.Price.Complete
import OAI.NumberTheory.Langlands.Price.Compare
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.Probe.Network
import OAI.NumberTheory.Langlands.LatticeModifications.Test.Ranked.Rank

/-! # Reading the static answer -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon

open _root_.CategoryTheory DG LatticeModifications Lab Peak Sweep UpperHalfPlane

open Probe ArithmeticGeometry.Langlands.Slot

section

variable {X Y : Dial} [PricingAPI] {d : ℕ} {s : Sonar d Y}

theorem bounded_hear (t : s.TruePrice) (z : ℍ) (y : ℚ) :
    (Y.price z).MapBounded s.base.P (s.hear y).h := by
  have b := bounded_vert ⟨s.base.P, s.base.full⟩ (d := one d)
    (z := here z) (fun _ => z.im_pos) (pt y)
  exact ((t z).mapBounded.trans b).of_iso (DMap.hComp _ _).symm

end

section

variable {X Y D : DGCat.{0}} {M ι κ σ : Type}
  {U : Test ι} {V : Test κ}

/-- Static interpretation of `S`: evaluate Y (using `f`) and pull
back in X along a diagram. -/
def sound {K : DG.Shape} (r : Cache.Rack M X Y U V)
    (f : Y ⟶ D) (p : Diag K U.T) : X ⟶ (K ⤇ D) :=
  DMap.mk r.S.tgt ≫ f.diag _ ≫ (p.pre D).arr

variable [Stable X] [Stable Y] [Stable D] [PricingAPI] [FundingAPI] [Fintype σ]

/-- A bound on all vertices gives a bound on the sound action. -/
theorem sound_bounded {r : Cache.Rack M X Y U V}
    {P : Price X.triCat} {Q : Price Y.triCat}
    (hb : ∀ u, P.MapBounded Q (r.SAt u).tgt.h)
    (R : {r : Price D.triCat // r.Complete}) {f : Y ⟶ D}
    (hf : Q.MapBounded R.val f.h)
    {d : σ → ℕ} {p : Diag (Probe.shape ℚ d) U.T} {σ' : Stencil σ ι}
    (st : U.Staged p σ')
    {w : σ → ℂ} (hw : w ∈ upper) :
    P.MapBounded (price d R w) (sound r f p).h := by
  refine bounded_of_vert _ hw 0 (Filter.Eventually.of_forall fun x => ?_)
  obtain ⟨u, _, _, ⟨e⟩⟩ := st x
  rw [sound, Category.assoc, Category.assoc, pre_vert, DMap.diag_vert, vert_arr_eq e,
    ← Category.assoc]
  change P.MapBounded R.val (DMap.mk (r.SAt u).tgt ≫ f).h
  exact (((hb u).of_iso (DMap.hMk _).symm).trans hf).of_iso (DMap.hComp _ _).symm

end

section

variable {X Y D : DGCat.{0}} {M ι κ σ : Type}
  {U : Test ι} {V : Test κ}

variable [Stable D] [PricingAPI] [Test.PianoLaw] [Fintype σ]

theorem sound_fare (r : Cache.Rack M X Y U V) (f : Y ⟶ D)
    {b} (rich : U.Rich b) (R : {r : Price D.triCat // r.Complete})
    {d : σ → ℕ} {p : Diag (Probe.shape ℚ d) U.T} {σ' : Stencil σ ι}
    (st : U.Staged p σ')
    {w : σ → ℂ} (hw : w ∈ upper)
    {z} (hz : z ∈ U.cone.tube) (hz' : σ'.route w = z)
    (h : U.Feasible D) (v : X.Obj) :
    (price d R w).fare ((sound r f p).obj v) =
      ((U.venue R.val h).P.price z).fare ((DMap.mk r.S.tgt ≫ f.diag _).obj v) := by
  subst z
  have sh : (p.pre D).arr.Shows ((U.venue R.val h).P.price (σ'.route w)) (price d R w) 1 :=
    DMap.shows_one.mpr ((st.display rich R hw hz).of_iso (p.pre D).hArr.symm)
  rw [sound, ← Category.assoc, Price.fare_iso _ (DMap.objComp _ _ v)]
  exact sh.fare_one _

end

section

variable {M : Type} {X Y : Dial} {σ : Type} [Fintype σ]
variable [PricingAPI] [RoofLaw] [Test.PianoLaw] [Test.TariffLaw]

/-- Evaluate the static fare of a kite at a route, by using any
staged probe on that route. -/
theorem sound_static {d : ℕ} {k : Kite M X Y} (ready : k.Ready d)
    (u : k.x.Rod d) (s : Sonar d Y) (y : ℚ)
    {b : σ → ℕ} {p : Diag (Probe.shape ℚ b) k.u.T}
    {σ' : Stencil σ k.ι} (st : k.u.Staged p σ')
    {w : σ → ℂ} (hw : w ∈ upper) {z : ℍ}
    (route : σ'.route w = k.x.σ.route (here z))
    (v : X.C.Obj) :
    (price b ⟨s.base.P, s.base.full⟩ w).fare
      ((sound k.rack (s.hear y) p).obj v) =
      ((s.base.shell d).price z).fare ((s.listen y).obj ((k.line u).tgt.ob v)) := by
  obtain ⟨_, rich⟩ := ready.x.rich
  have h := (rich.priced s.base.full).feasible
  have hz := ready.x.interior z
  have hv := sound_fare k.rack (s.hear y) rich ⟨s.base.P, s.base.full⟩
    u.staged (fun _ => z.im_pos) hz rfl h v
  rw [sound_fare _ _ rich _ st hw hz route h v, ← hv]
  rw [sound, ← pre_diag, ← Category.assoc]
  apply Price.fare_iso
  change (DMap.mk (k.line u).tgt ≫ s.listen y).obj v ≅ _
  exact DMap.objComp _ _ _ ≪≫ (s.listen y).h.mapIso (DMap.objMk _ _)

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon

open _root_.CategoryTheory DG LatticeModifications Lab Peak Sweep UpperHalfPlane
open PIT Supply Wall Rees Kiosk Cleaver

variable {r : Roster} {S : Wall.Shape r} {ι : Type} {B : Machine ι} {x y : Pod S B}
  {w : Kiosk B} {H : Heart} {A : Mint H} {K : Type} {b : Bourse x y H K}

namespace Call

variable {L : Call w A b}
  {h a : ℚ} {px : Deck x} {py : Deck y} {t : Twins w A b (L.cost h) a px py}

open Probe ArithmeticGeometry.Langlands.Slot

section

variable [PricingAPI] [FundingAPI] [RoofLaw] [Test.PianoLaw] [Test.TariffLaw]

variable {v : L.X.C.Obj} {Z : Diag DG.seq (cpx w.Seed)} {s : Score}

/-- Static fare comparison.

Assume a sonar whose evaluation at `r` can be identified with a vertex
of a detector `fy` on the Y-face, and a detector `fx` on the X-face.
We need:
* `delayX`, `delayY`: detectors are compatible on *paid* test
  diagrams with ordinary evaluation along the respective paid
  pencils (`F`, `G`), postcomposed with the *same* coefficient map `q`.
* `tap`: above compatibility with sonar, through Y ticket.
* `priceX`: X detector reads prices at coordinates `ω`.
* `st`, `route`: *bare* X pencil staged; `ω` routes to right place.

`g` identifies `S` through Y-ticket on *bare* X pencil, with the
entry of one oxygen pack. `both` and the detector equations let us
read the quote using the **other** pack.

Before using this, safety (entry-wise boundedness `hb`) should already
be known. -/
theorem Scored.crossing
    (sc : L.Scored v Z s) (ha : 0 < a) (le : a ≤ h)
    {M : Type} {d : ℕ} {k : Kite M L.X L.Y} (ready : k.Ready d)
    (u : k.x.Rod d) (n : Sonar d L.Y) (tn : n.TruePrice)
    {p : Diag px.shape k.u.T}
    (g : Glyph t p (DMap.mk L.j ≫ DMap.mk k.rack.S.tgt))
    (okayX : (w.rack x y (L.cost h) .Y px).Valid)
    (okayY : (w.rack x y (L.cost h) .X py).Valid)
    (both : Both (b := b) t.left t.right)
    {F : Diag px.shape x.test.T} {G : Diag py.shape y.test.T}
    (liftX : px.Lift F) (liftY : py.Lift G)
    {q : A.metal.C ⟶ n.C}
    {fx : L.Rx.C ⟶ (px.shape ⤇ n.C)}
    {fy : L.Ry.C ⟶ (py.shape ⤇ n.C)}
    (delayX : L.showx ≫ fx = (F.pre _).arr ≫ q.diag _)
    (delayY : L.showy ≫ fy = (G.pre _).arr ≫ q.diag _)
    (good : py.Good) {r m} (one : py.One m r)
    (tap : n.hear r = L.θy ≫ fy ≫ (vert _ (py.point m)).arr)
    [Fintype px.σ] {σ : Stencil px.σ k.ι} (st : k.u.Staged p σ)
    {ω : ℍ → px.σ → ℂ} (upper : ∀ z, ω z ∈ Probe.upper)
    (route : ∀ z, σ.route (ω z) = k.x.σ.route (here z))
    (priceX : ∀ z, fx.Shows (L.Rx.price z)
      (Probe.price px.d ⟨n.base.P, n.base.full⟩ (ω z)) 1)
    (hb : ∀ i, (L.X.price I).MapBounded (L.Y.price I) (k.rack.SAt i).tgt.h) :
    ∃ c, Answer L.q.K (fares L.X v) s .X a (L.turn r) (L.amount a)
      (fares (n.base.shell d) ((n.listen r).obj ((k.line u).tgt.ob v))) c := by
  let R : Dial := {
    C := px.shape ⤇ n.C
    price := fun z => Probe.price px.d ⟨n.base.P, n.base.full⟩ (ω z) }
  have over : DMap.mk L.j ≫ sound k.rack (n.hear r) p = DMap.mk (L.playX t m) ≫ fx := by
    rw [sound, tap, ← Category.assoc]
    exact g.cross okayX okayY both liftX liftY delayX delayY m
  have mb := sound_bounded hb ⟨n.base.P, n.base.full⟩ (bounded_hear tn I r) st (upper I)
  obtain ⟨bill, ans⟩ := sc.quoteStatic (t := t) ha le good one (R := R)
    (Probe.complete ..) mb priceX over
  refine ⟨bill, answer_replace ans rfl fun z => ?_⟩
  erw [fares_coe, fares_coe]
  exact sound_static ready u n r st (upper z) (route z) v

end
end Call

open Probe ArithmeticGeometry.Langlands.Slot

/-- Comparing sonar and detector taps when we have a common glance.
Packets need not be equal; only rank and label matter. -/
theorem tap_of_glance
    {ι : Type} {V : Test ι} (ranked : V.Ranked)
    {Y : Dial} {E : DGCat.{0}} [Stable E] {t : Tuner Y V E}
    {K : DG.Shape} {g : Diag K V.T} {m : K.Obj}
    {u : V.Packet} (e : V.gen.obj u ≅ g.ob m)
    {r : ℚ} (lab : t.Tuned u r)
    {R : DGCat.{0}} {θ : Y.C ⟶ R} {f : R ⟶ (K ⤇ E)}
    (glance : θ ≫ f = t.glance ≫ (g.pre E).arr)
    [RoofLaw] {d : ℕ} (p : t.Rod d) (D : Drum E) :
    (t.sonar D p).hear r = θ ≫ f ≫ (vert E m).arr := by
  rw [t.hear, ← Category.assoc, glance, Category.assoc, pre_vert]
  have ok := t.tuned p r
  obtain ⟨i⟩ := ranked.iso (ok.2.trans lab.2.symm) (ok.1.trans lab.1.symm)
  rw [← vert_arr_eq (i ≪≫ e)]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon
