module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Tone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Folio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Hall
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Script

/-! ## Heard -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

open Drum
variable {d : Drum C.R (Cab k)} {p : d.pedal} {c : d.Listener G}

variable (h c)

abbrev Heard {X Y : (h.wx u).vp} : (h.pulse u d).Hom X Y →
    (h.edge u).Hom ((h.ink u).f.obj X) ((h.ink u).f.obj Y) → Prop :=
  d.Chord (A := h.base u) (X := X.raw) (Y := Y.raw)
    (x := (h.ink u).f.obj X) (y := (h.ink u).f.obj Y) c (h.booth X) (h.booth Y)

lemma heard_equivar {X Y : (h.wx u).vp} {a : (h.pulse u d).Hom X X}
    {b : (h.pulse u d).Hom Y Y} {a' b'} (ha : h.Heard c a a') (hb : h.Heard c b b')
    {f} (e : (h.pulse u d).Equivar f a b) :
    (h.edge u).Equivar ((h.ink u).f.map f) a' b' :=
  ha.equivar hb (h.fits f) e

variable {h c}

lemma beatChord (h : C.Covers G s) (u : I → ℝ) (hp : d.Rings c p) :
    d.Chord c (h.unitBooth u) (h.unitBooth u) (d.beat u p) (G.unit (h.base u)) :=
  d.chord_beat (h.base u) c p hp

end BSD.P4.Context.Covers
end

/-! ## Brush -/

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

open Drum P3.Vol

abbrev photo (h : C.Covers G s) (u : I → ℝ) := (h.ink u).f

abbrev white (h : C.Covers G s) (u : I → ℝ) := (h.base u).one (Cab k)

abbrev glassId (h : C.Covers G s) (u : I → ℝ) :
    h.white u ≅ (h.photo u).obj (h.plain u) :=
  Vec.pushIso _

section
variable (h u) (r : J → I)

abbrev widen := ((h.change r (.refl (u ∘ r))).reindex (Cab k)).functor

abbrev recut := (h.step r (.refl (u ∘ r))).pullG (.clear _)

variable {u}

abbrev refocus (X : (h.wx u).vp) :
    (h.widen u r).obj ((h.photo u).obj X) ≅ (h.photo (u ∘ r)).obj ((h.recut u r).obj X) :=
  (h.inkAlong r (.refl (u ∘ r))).iso.app X

abbrev nib (X : (h.wx u).vp) := h.rear r (.refl (u ∘ r)) X

variable {X : (h.wx u).vp}
variable (f : (h.recut u r).obj X ⟶ h.plain (u ∘ r))
variable (g : h.plain (u ∘ r) ⟶ (h.recut u r).obj X)

abbrev flash : (h.widen u r).obj ((h.photo u).obj X) ⟶ h.white (u ∘ r) :=
  (h.nib r X).send (h.plugLook _) ((h.wx _).album.map f)

abbrev flare : h.white (u ∘ r) ⟶ (h.widen u r).obj ((h.photo u).obj X) :=
  (h.plugLook _).send (h.nib r X) ((h.wx _).album.map g)

lemma flash_eq :
    h.flash r f ≫ (h.glassId _).hom =
    (h.refocus r X).hom ≫ (h.photo _).map f := by
  change _ = (h.inkAlong r _).iso.hom.app X ≫ _
  erw [along_snap,ink_unit_hom,← h.ink_send f]
  exact Arch.Snap.cmp_naturality (h.nib r X) (h.plugLook _) (h.snap _ _) (h.snap _ _)
    ((h.wx _).album.map f)

lemma flare_eq :
    h.flare r g ≫ (h.refocus r X).hom =
    (h.glassId _).hom ≫ (h.photo _).map g := by
  change h.flare r g ≫ (h.inkAlong r _).iso.hom.app X = _
  erw [along_snap,ink_unit_hom,← h.ink_send g]
  exact Arch.Snap.cmp_naturality (h.plugLook _) (h.nib r X) (h.snap _ _) (h.snap _ _)
    ((h.wx _).album.map g)

variable {K : Type} (l : K → J)

lemma flash_deeper :
    (h.widen _ l).map (h.flash r f) = h.flash (r ∘ l) ((h.recut _ l).map f) :=
  Arch.Snap.pull_send (h.step l (.refl _)).archPass (h.nib r X) (h.plugLook _) ((h.wx _).album.map f)

lemma flare_deeper :
    (h.widen _ l).map (h.flare r g) = h.flare (r ∘ l) ((h.recut _ l).map g) :=
  Arch.Snap.pull_send (h.step l (.refl _)).archPass (h.plugLook _) (h.nib r X) ((h.wx _).album.map g)
end

abbrev matPhoto (h : C.Covers G s) (X : (h.wx u).vp) : (h.base u).FCat (Cab k) :=
  ((h.photo u).obj X).format

variable {X : (h.wx u).vp} (A : h.LineRow X)

namespace LineRow

lemma small : (h.base u).Static A.m :=
  mSize_iff.mpr A.size.moderate

abbrev press := h.flash Sigma.fst A.c
abbrev release := h.flare Sigma.fst A.b

/-- The flattened representative. -/
abbrev wand : Motion.Rod (h.matPhoto X) (h.matPhoto X) :=
  Motion.wand A.m A.small (Proj.frame A.press) (Proj.frame A.release)

abbrev print := sound G A.wand

end LineRow

lemma Score.printed (S : h.Score) :
    ∃ a, h.Heard S.ear (S.edge A) a ∧ a.val = A.print := by
  erw [Score.edge, Leaflet.run, beat, zip_mark]
  exact S.d.manifest (A := h.base u) (X := X.raw) (x := (h.photo u).obj X)
    (F := A.c.raw) (f := A.press) (C := A.b.raw) (g := A.release)
    S.ear (h.booth X) A.m S.p S.rings A.size A.small
    (h.fits_look (h.nib Sigma.fst X) (h.plugLook _) A.c)
    (h.fits_look (h.plugLook _) (h.nib Sigma.fst X) A.b)

end BSD.P4.Context.Covers
end

/-! ## Play -/

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

open Drum
variable {d : Drum C.R (Cab k)} {p : d.pedal} {c : d.Listener G}

lemma Heard.epi {X Y : (h.wx u).vp} {a : (h.pulse u d).Hom X X}
    {b : (h.pulse u d).Hom Y Y} {a' b'} (ha : h.Heard c a a')
    (f : X ⟶ Y) (hf : IsSplitEpi f)
    (e : (h.pulse u d).Equivar f a b)
    (e' : (h.edge u).Equivar ((h.ink u).f.map f) a' b') :
    h.Heard c b b' := by
  obtain ⟨⟨g,hg⟩⟩ := hf
  have t : h.Heard c ((h.pulse _ d).pre g ((h.pulse _ d).post a f))
      ((h.edge _).pre ((h.ink _).f.map g) ((h.edge _).post a' ((h.ink _).f.map f))) :=
    (ha.post (h.fits f)).pre (h.fits g)
  erw [e,e',← Bimod.comp_pre,← Bimod.comp_pre,
    ← Functor.map_comp,hg,CategoryTheory.Functor.map_id,Bimod.id_pre,Bimod.id_pre] at t
  exact t

namespace Score
open Filter
variable (S : h.Score)

lemma clear {w n} (x : h.Token u w [] n) :
    ∃ a, h.Heard S.ear (S.mark x) a := by
  rw [S.edge_eq]
  exact (S.printed x.stave).imp (fun _ => And.left)

lemma hasAct (u : I → ℝ) (w : I × Cab k → Wrd ↥s) :
    ∃ θ : Theta (h.edge u) (h.panel u w []),
      ∀ n (x : h.Token u w [] n), h.Heard S.ear (S.mark x) (θ.act (t := n) x.pose) := by
  by_cases hh : (h.wx u).Valid w ∧ Still w
  · choose a ha using fun n (x : h.Token u w [] n) => S.clear x
    obtain ⟨θ,q⟩ := Theta.extend (h.panelPM_nil hh.1) (tokens_high hh.1 hh.2)
      (fun _ x => x.pose) a (by
        intro _ _ x y l
        erw [x.pic_inc y l]
        exact h.heard_equivar S.ear (ha _ x) (ha _ y) (S.inc x y l))
    exact ⟨θ,fun n x => q n x ▸ ha n x⟩
  · exact ⟨0,fun _ x => (hh ⟨x.valid,x.still⟩).elim⟩

def song (u : I → ℝ) (w ps) :
    Theta (h.edge u) (h.panel u w ps) :=
  (S.hasAct u w).choose.preSlot (h.tm u) ps

lemma song_base {w n} (x : h.Token u w [] n) :
    h.Heard S.ear (S.mark x) ((S.song u w []).act (t := n) x.pose) := by
  rw [song, Theta.preSlot_nil]
  exact (S.hasAct u w).choose_spec n x

lemma song_π (w) {ps} (hc : h.CutsOK (u := u) ps) :
    (S.song u w []).Natural (S.song u w ps)
      (h.onMap (QSlot.π ((h.ink u).pa w) _)) := by
  rw [song, Theta.preSlot_nil]
  exact Theta.natural_preSlot _ _ hc.exists_map

lemma song_slot {w} (hv : (h.wx u).Valid w) (hs : Still w) (g : h.Hatch u) (hc : h.CutsOK g.ps)
    {n} (l : g.Live w n) :
    ∃ y : h.Token u w g.ps n,
      h.Heard S.ear (S.mark y) ((S.song u w g.ps).act (t := n) y.pose) := by
  obtain ⟨x,y,e⟩ := l.project hv hs hc
  refine ⟨y,Heard.epi (S.song_base x) _ e (S.proj x y) ?_⟩
  rw [← x.pic_proj y]
  exact (S.song_π w hc).act (t := n) x.pose y.pose

lemma song_eval {w w'} (a : Gate (h.wx u).b ↥s) (ha : a.WF)
    {ps} (e : ps = a.cuts (h.wx u).dial) (hc : h.CutsOK ps)
    (sx : Still w) (sy : Still w') {f : ∀ i, WOp (w i) (w' i)}
    {t₀} (hf : (h.wx u).station.Has ps t₀ f)
    (sg : ∀ i, (f i).Single (a.key i)) (mf : FixedMat f)
    {n₀} (le : t₀ ≤ (h.tm u).lin n₀) :
    (S.song u w ps).Respects (S.song u w' ps)
      (((h.ink u).push ((h.wx u).station.eval ps t₀ f)).trunc (h.tm u) le) := by
  apply Theta.respects_high (h.panelPM (x := ⟨w,ps⟩) ⟨hf.src.valid,hf.src.reg⟩)
    (h.panelPM (x := ⟨w',ps⟩) ⟨hf.tgt.valid,hf.tgt.reg⟩)
  subst ps
  let g : h.Hatch u := ⟨a,ha⟩
  filter_upwards [lives_high (g := g) hf.src.valid hf.tgt.valid hc n₀] with n ⟨l,m⟩
  obtain ⟨x,hx⟩ := S.song_slot hf.src.valid sx g hc l
  obtain ⟨y,hy⟩ := S.song_slot hf.tgt.valid sy g hc m
  refine ⟨_,_,x.pose,y.pose,?_⟩
  have E := S.eval x y a ha rfl hf sg mf le le_rfl (Txn.fee_iff.mpr le le_rfl)
  have q := h.heard_equivar S.ear hx hy E
  unfold Token.fly at q
  erw [← (h.ink u).send_push x.rep y.rep] at q
  exact q

lemma slide {w n} (x : h.Token u w [] n) (r : J → I) (hr : Lin v (u ∘ r)) :
    (h.edge v).Equivar (x.slide r hr).hom
      ((h.pull r hr).edge ((S.song u w []).act (t := n) x.pose))
      ((S.song v _ []).act (t := reindexNT s r hr n) (x.pull r hr).pose) := by
  rw [Token.slide_eq]
  exact ((S.song_base x).pull (h.change r hr) hr).equivar (S.song_base (x.pull r hr))
    (h.fits_link r hr x.obj (x.cmp r hr).hom) (S.step x r hr)

lemma song_step (r : J → I) (hr : Lin v (u ∘ r))
    {x y} (hx : (h.wx u).Valid x) (sx : Still x)
    (e : (h.step r hr).word x = y) :
    (h.onStep r hr ((h.inkAlong r hr).model hx e)).Matches
      (h.pull r hr) (S.song u x []) (S.song v y []) := by
  have t := (h.step_word r hr x).symm.trans e
  cases t
  apply Txn.matches_high (h.panelPM_nil (e ▸ (h.step r hr).valid hx)) (rays_reindexNT s r hr)
  filter_upwards [tokens_high (h := h) hx sx] with n x'
  refine ⟨_,_,x'.pose,(x'.pull r hr).pose,?_⟩
  erw [Txn.trunc_repIso]
  exact S.slide x' r hr

private lemma swung {P : Type*} [Category* P] [Preadditive P] {A B : Obj P} {X Y Z}
    (r : RepBy A X) (s : RepBy B Y) (e : Y ≅ Z) (f : A ⟶ B) :
    r.send (s.post e) f = r.send s f ≫ e.hom := by
  have a := (r.rel_send s f).comp (s.rel_post e)
  rw [Category.comp_id] at a
  exact (r.rel_send ..).unique a

private lemma enter {P : Type*} [Category.{0} P] [Preadditive P] [HasVectors P]
    {W : WX C} (i : W.Paint P) [Vec.Push i.f] {n X Y}
    (r : RepAt (W.station.X (fun _ => 1)) n X)
    (s : RepAt (i.pa (fun _ => 1)) n Y)
    (l : n ≤ .base W.ref) :
    s.send i.unitRep ((Γ _).map (homOfLE l)) =
      (s.cmp (i.rep (ps := []) r)).hom ≫
      (i.f.map (r.send (W.unitRep _) ((Γ _).map (homOfLE l))) ≫ (Vec.pushIso i.f).inv) := by
  erw [← Category.id_comp ((Γ (i.pa _)).map _), RepBy.send_comp (s := i.rep (ps := []) r)]
  apply congrArg (_ ≫ ·)
  let t := i.txn (fun _ => 1) []
  erw [WX.Paint.unitRep,swung]
  exact congrArg (· ≫ _) (Txn.viaTxn_send t t r (W.unitRep _) (t.naturality l))

lemma song_unit {X}
    (r : RepAt (h.panel u (fun _ => 1) []) (reference C.R u s) X)
    (le : h.tm u (reference C.R u s) ≤ .base (h.wx u).ref) :
    (h.edge u).Equivar
      (r.send (h.ink u).unitRep
        ((Γ ((h.ink u).tray (h.wx u).unitTray)).map (homOfLE le)))
      ((S.song u (fun _ => 1) []).act r) (G.unit (h.base u)) := by
  erw [enter (h.ink u) (h.heart u).rep r le]
  refine Bimod.Square.comp ((S.song u _ []).act_cmp r (h.heart u).pose) ?_
  exact (S.song_base (h.heart u)).equivar (beatChord h u S.rings)
    (h.fits_unit u (h.entry u)) (S.entry u)

end Score

end BSD.P4.Context.Covers
end

/-! ## Anywhere -/

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

lemma Heard.mono {d : Drum C.R (Cab k)} {c : d.Listener G}
    {X Y : (h.wx u).vp} {a : (h.pulse u d).Hom X X}
    {b : (h.pulse u d).Hom Y Y} {a' b'} (hb : h.Heard c b b')
    (f : X ⟶ Y) (hf : IsSplitMono f)
    (e : (h.pulse u d).Equivar f a b)
    (e' : (h.edge u).Equivar ((h.ink u).f.map f) a' b') :
    h.Heard c a a' := by
  obtain ⟨⟨g,hg⟩⟩ := hf
  have t : h.Heard c ((h.pulse _ d).post ((h.pulse _ d).pre f b) g)
      ((h.edge _).post ((h.edge _).pre ((h.ink _).f.map f) b') ((h.ink _).f.map g)) :=
    (hb.pre (h.fits f)).post (h.fits g)
  erw [← e, ← e', Bimod.post_post, Bimod.post_post,
    ← Functor.map_comp,hg,CategoryTheory.Functor.map_id,Bimod.post_id,Bimod.post_id] at t
  exact t

open scoped SharedCat.Cut in
lemma Score.heard_at (S : h.Score) {w} (hv : (h.wx u).Valid w) (hs : Still w) {n g}
    (eq : h.tm u n = g) {X} (r : RepAt ((h.wx u).station.slot w []) g X) :
    h.Heard S.ear ((S.theta u w []).actAt eq r)
      ((S.song u w []).actAt eq ((h.ink u).rep r)) := by
  cases eq
  obtain ⟨x,rfl⟩ := Script.exists_script hv hs
  obtain ⟨m,l,y⟩ := x.cofinal n
  refine Heard.mono (S.song_base y.token) _ ?_ ((S.theta ..).act_le r y.token.display l) ?_
  · exact (r.rel_send ..).mono.mp (x.frame.mono_Γ x.pm.toIsSheaf (homOfLE l))
  · have a := (S.song u x.moving []).act_le ((h.ink u).rep r) y.token.pose l
    let t := (h.ink u).txn x.moving []
    erw [← Txn.viaTxn_send t t r y.token.rep (t.naturality ((h.tm u).monotone l))]
    exact a

end BSD.P4.Context.Covers
end

end OAI.NumberTheory.BirchSwinnertonDyer
