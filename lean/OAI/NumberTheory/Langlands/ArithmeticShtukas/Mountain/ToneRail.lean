module

public import OAI.NumberTheory.Langlands.BUP.UltraAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Salon
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.KiteAPI
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Door
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Whisk
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic

/-!
# Transfer the meter

For release it suffices to match a single pair of lines; intra-station
plainness compares to *some* rod, enough for the flight of all rods by
kite kinematics. The scan version goes via bulk, using a probe/sampling
compatibility fact (`Pavilion`, separately to be proved).
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open LatticeModifications Sweep Cache Probe DG _root_.CategoryTheory UpperHalfPlane Filter Topology

/-- There is a display to a complete price. -/
def Sheltered {C : DGCat.{0}} [Stable C] (P : Price C.triCat) : Prop :=
  ∃ (D : DGCat.{0}) (_ : Stable D) (b : Drum D) (f : C ⟶ D), f.Shows P b.P 1

variable [PricingAPI]

/-- Lofting over a bulk fleet. -/
class Pavilion : Prop where
  sample {I : Type} {U : UFrame I} [U.CI] {X : Dial} {x : I → Dial}
    {K : BUP U (fun i => (x i).C)} {f : X.C ⟶ K.cat}
    (s : Gift.ScanDial X x K f) {d : ℕ} {w : ℍ}
    (h : ∀ᶠ i in U.f, Sheltered ((x i).price w))
    (v : (axle d X.C).Obj) (u : (axle d K.pre).Obj)
    (e : (pipe d f).obj v ≅ (pipe d (.mk K.q)).obj u) (z : ℍ) :
    Tendsto (fun i => loft ((x i).price w) d z ((pipe d (K.eval i).arr).obj u))
      U.f (𝓝 (loft (X.price w) d z v))

variable [RoofLaw] [KiteAPI]
variable {C D : DGCat.{0}} [Stable C] [Stable D]
    {P : Price C.triCat} {Q : Price D.triCat} {d : ℕ}

lemma Sheltered.iso (h : Sheltered P) {v u : (axle d C).Obj} (e : v ≅ u) (z : ℍ) :
    loft P d z v = loft P d z u := by
  obtain ⟨_, _, b, f, s⟩ := h
  rw [KiteAPI.loft b s, KiteAPI.loft b s]
  exact Track.iso (X := b.shell d) ((pipe d f).h.mapIso e) z

lemma Sheltered.eq (h : Sheltered Q) {f : C ⟶ D} (m : f.Shows P Q 1)
    {v u} (e : (pipe d f).obj v ≅ u) (z : ℍ) :
    loft P d z v = loft Q d z u := by
  obtain ⟨_, _, b, g, s⟩ := h
  have ms : (f ≫ g).Shows P b.P 1 := by simpa using m.trans s
  rw [KiteAPI.loft b ms, KiteAPI.loft b s]
  exact Track.iso (X := b.shell d) (objPipeComp d f g v ≪≫ (pipe d g).h.mapIso e) z

namespace Carousel

variable {M : Type} {X Y X' Y' : Dial}

lemma shelter {k : Kite M X Y} (r : k.Ready d) (w : ℍ) :
    Sheltered (Y.price w) :=
  let p := (r.y.rod).some
  let s := k.y.sonar k.drum p
  ⟨_, _, s.base.loop d w, s.see,
    DMap.shows_one.mpr (KiteAPI.wave_sound k.y r.y p w)⟩

variable {a : Carousel M X Y} {b : Carousel M X' Y'}
variable {τ : Task M} {m : Meter}

/-- Moving the release between satellites. -/
lemma Plain.flies (g : a.Plain d) (r : a.Ready d) {l} (h : a.Valid l)
    (f : (a.kite l).Flies d m τ.label τ.a a.rate) :
    a.Flies d τ m := by
  intro l' h'
  obtain ⟨p, q, ⟨e⟩⟩ := g h' h
  refine KiteAPI.cross (r.kite h') (r.kite h) p q f (fun v => ⟨v, Track.refl, ?_⟩)
  funext z w
  exact (shelter (r.kite h) w).iso (Row.tgtIso (Nick.evalIso e v)) z

lemma Rail.flies {Z Z' : DGCat.{0}}
    {e : X.C ⟶ Z} {e' : X'.C ⟶ Z'} {fx fy fz}
    (s : a.Rail b d e e' fx fy fz)
    (r : a.Ready d) (r' : b.Ready d)
    (g : a.Plain d)
    (t : a.rate = b.rate)
    (dx : X.Shows X' fx 1) (dy : Y.Shows Y' fy 1)
    (f : b.Flies d τ m) :
    a.Flies d τ m := by
  obtain ⟨_, ⟨l, h, p, rfl⟩, _, ⟨l', h', q, rfl⟩, e⟩ := s.S
  refine g.flies r h ?_
  rw [t]
  refine KiteAPI.cross (r.kite h) (r'.kite h') p q (f h')
    (fun v => ⟨_, Track.of_shows dx v, ?_⟩)
  funext z w
  exact (shelter (r'.kite h') w).eq (dy w) (Row.tgtIso (e.eval v).some) z

variable [Pavilion] [BUP.Law]
variable {I : Type} {U : UFrame I} [U.CI] {x y : I → Dial}
variable {K : BUP U (fun i => (x i).C)} {L : BUP U (fun i => (y i).C)}
variable {fx : X.C ⟶ K.cat} {fy : Y.C ⟶ L.cat}

lemma Panels.flies {b : ∀ i, Carousel M (x i) (y i)}
    (s : a.Panels b d K L fx fy)
    (r : a.Ready d) (r' : ∀ᶠ i in U.f, (b i).Ready d)
    (g : a.Plain d)
    (t : Tendsto (fun i => (b i).rate) U.f (𝓝 a.rate))
    (dx : Gift.ScanDial X x K fx) (dy : Gift.ScanDial Y y L fy)
    (f : ∀ᶠ i in U.f, (b i).Flies d τ m) :
    a.Flies d τ m := by
  classical
  obtain ⟨_, ⟨l, h, p, rfl⟩, agg, bulk, old, dry, wet⟩ := s.S
  let Good (i) := ∃ (l : (b i).ι) (q : ((b i).kite l).x.Rod d),
    ((b i).kite l).Ready d ∧
    ((b i).kite l).Flies d m τ.label τ.a (b i).rate ∧
    bulk.Square (((b i).kite l).line q) (K.eval i).arr (pipe d (L.eval i).arr)
  have good : ∀ᶠ i in U.f, Good i := by
    filter_upwards [wet, r', f]
    rintro i ⟨_, ⟨l, v, q, rfl⟩, e⟩ ri fi
    exact ⟨l, q, ri.kite v, fi v, e⟩
  -- Repeat a good row at any bad indices, so the flight test can
  -- use total rod data there too.
  obtain ⟨j, hj, jgood⟩ : ∃ j : I → I, j =ᶠ[U.f] id ∧ ∀ i, Good (j i) := by
    obtain ⟨k, hk⟩ := good.exists
    refine ⟨fun i => if Good i then i else k, good.mono fun _ hi => ite_eq_left hi,
      fun i => ?_⟩
    dsimp only
    split
    · assumption
    · exact hk
  have tj : Tendsto j U.f U.f := tendsto_id.congr' hj.symm
  unfold Good at jgood
  choose m' q ready flights wet' using jgood
  refine g.flies r h (KiteAPI.sample
    (A := fun i => x (j i)) (B := fun i => y (j i))
    (L := fun i => (b (j i)).kite (m' i))
    r.pos (t.comp tj) (r.kite h) p q (fun i => (ready i).y.rod)
    (.of_forall ready) (.of_forall flights) ?_)
  intro v
  obtain ⟨u, hu, ⟨eq⟩⟩ := dx.passport.rep v
  have track : ∀ᶠ i in U.f, Track (x i) (x (j i)) (u i) (u (j i)) :=
    hj.mono fun i e => by rw [show j i = i from e]; exact Track.refl
  refine ⟨(fun i => u (j i)),
    (dx.passport.floe ⟨hu, ⟨eq⟩⟩).turn Track.refl track, ?_⟩
  let Ux : K.pre.Obj := ⟨u, hu⟩
  have base : fx.obj v ≅ (DMap.mk K.q).obj Ux :=
    eq ≪≫ (DMap.hMk K.q).symm.app Ux
  intro z w
  have sh : ∀ᶠ i in U.f, Sheltered ((y i).price w) := by
    filter_upwards [good]
    rintro i ⟨_, _, ri, -⟩
    exact shelter ri w
  let vdry := ((a.kite l).line p).tgt.h.obj v
  let vwet := bulk.tgt.h.obj Ux
  -- Representation in the bulk erases the choice of row lines.
  have step : (pipe d fy).obj vdry ≅ (pipe d (.mk L.q)).obj vwet :=
    Row.tgtIso ((old.eval v).some ≪≫ agg.plays.mapIso base ≪≫ (dry.eval Ux).some.symm)
  refine ((Pavilion.sample dy sh vdry vwet step z).comp tj).congr
    (fun i => (shelter (ready i) w).iso ?_ z)
  exact Row.tgtIso
    (((wet' i).eval Ux).some ≪≫
      (((b (j i)).kite (m' i)).line (q i)).plays.mapIso
        ((K.eval (j i)).hArr.app Ux))

end Carousel
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
