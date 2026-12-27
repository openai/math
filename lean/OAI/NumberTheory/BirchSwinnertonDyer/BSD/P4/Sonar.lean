module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ViewerBridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FiTest

/-!
# Sensor test for a representative

`sonar s hx r`: Viewer at a probe `s`, from an integral Viewer
`r` at a solid box. Peer computes reductions on arrows tracked from
integral sections. It is coherent in powers: if sensor arrows are
compatible under reduction (TracksRed), their raw matrices (peer)
are also compatible.

`sonarFi` works similarly from an Fi viewer; compatible with sonar
when obtained by entering (`wxFi`) with an integral viewer.

All comparison squares are also available as Viewer.Bridge.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Log P2 Skip

namespace Sonde
variable {α I : Type} {R : Realization} [R.World] {b : Budget α}
    {B : α → AxBlock ℝ I} (s : Sonde R b B)

/-- Fi reduction to the sensor. -/
abbrev rawFi : Raw (R.Fi s.p) ⥤ s.Chip :=
  Raw.baseChange (R.redF s.p s.n)

omit [R.World] in
lemma rawFi_comp :
    Raw.baseChange (R.afi s.p) ⋙ s.rawFi = s.raw :=
  Raw.cseq (RingHom.ext fun _ => R.redF_afi ..)

variable {m : ℕ} (h : m ≤ s.n)

abbrev redChip : s.Chip ⥤ (s.power m).Chip :=
  Raw.baseChange (R.red (pow_dvd_pow s.p.val h))

omit [R.World] in
lemma raw_redChip : s.raw ⋙ s.redChip h = (s.power m).raw :=
  Raw.cseq (RingHom.ext fun _ => R.red_reduce ..)

omit [R.World] in
lemma rawFi_redChip : s.rawFi ⋙ s.redChip h = (s.power m).rawFi :=
  Raw.cseq (RingHom.ext (R.red_redF s.p h))

lemma red_forget :
    Obj.change (s.sense.redOver h) ⋙ Obj.change (s.power m).forget =
      Obj.change s.forget ⋙ Obj.change (s.redChip h) :=
  (Obj.change_comp ..).symm.trans (Obj.change_comp s.forget (s.redChip h))

end Sonde

namespace WX.Box
variable {C : Context} {W : WX C}
    (s : W.Probe) {x y : W.Box} (hx : x.Solid) (hy : y.Solid)

/-! ### Reduction -/

section
variable {m : ℕ} (h : m ≤ s.n)

abbrev transferRed :
    (Obj.change (s.sense.redOver h)).obj (x.xs s) ≅ x.xs (s.power m) :=
  (hx.redSlot s h).app _

abbrev traceRed := Skip.mk _ (transferRed s hx h).hom

lemma trace_red :
    trace s hx ≫ₛ traceRed (m := m) s hx h = trace (s.power m) hx :=
  (hx.same_red s h).stamp_seq _

def TracksRed (f : x.xs s ⟶ y.xs s)
    (g : x.xs (s.power m) ⟶ y.xs (s.power m)) : Prop :=
  (Obj.change (s.sense.redOver h)).map f ≫ (transferRed s hy h).hom =
    (transferRed s hx h).hom ≫ g

lemma tracksRed_iff (f g) :
    TracksRed s hx hy h f g ↔
      here f ≫ₛ traceRed (m := m) s hy h = traceRed (m := m) s hx h ≫ₛ here g :=
  square_iff.symm

lemma tracksRed_of_tracks {f f' f''}
    (e : Tracks s hx hy f f') (e' : Tracks (s.power m) hx hy f f'') :
    TracksRed s hx hy h f' f'' := by
  rw [tracksRed_iff]
  refine (tight_trace s hx).cancel rfl ?_
  rw [← reassoc ((tracks_iff ..).mp e), trace_red, ← Skip.assoc, trace_red]
  exact (tracks_iff ..).mp e'

end

/-! ### Integral viewer -/

section

variable {X Y : Raw C.R.A}
variable (r : Viewer (VP.eval s.i) x.sec X) (t : Viewer (VP.eval s.i) y.sec Y)

/-- Probe viewer. -/
def sonar : Viewer s.forget (x.xs s) (s.raw.obj X) :=
  r.sendAcross _ _ (tight_trace s hx) s.change_forget_obj

lemma bridge_sonar :
    r.Bridge (sonar s hx r) (trace s hx) s.raw (𝟙 _) :=
  Viewer.bridge_sendAcross ..

lemma peer_sonar_tracks {f g} (e : Tracks s hx hy f g) :
    (sonar s hx r).peer (sonar s hy t) g = s.raw.map (r.peer t f) :=
  (bridge_sonar ..).square_id (bridge_sonar ..) ((tracks_iff ..).mp e)

variable {m : ℕ} (h : m ≤ s.n)

lemma bridge_sonar_red :
    (sonar s hx r).Bridge (sonar (s.power m) hx r)
      (traceRed (m := m) s hx h) (s.redChip h)
      ((eqToHom (s.raw_redChip h)).app X) := by
  refine Viewer.Bridge.lower _ _ (bridge_sonar ..) (tight_trace ..) (s.red_forget h) ?_ _
  rw [trace_red]
  exact bridge_sonar ..

lemma peer_sonar_red {f g} (e : TracksRed s hx hy h f g) :
    ((sonar (s.power m) hx r).peer (sonar (s.power m) hy t) g).matrix =
      ((sonar s hx r).peer (sonar s hy t) f).matrix.map (C.R.red (pow_dvd_pow s.p.val h)) :=
  (Raw.matrix_cseq_map_iff (RingHom.ext fun _ => C.R.red_reduce ..) _ _).mpr
    ((bridge_sonar_red s hx r h).square (bridge_sonar_red s hy t h)
      ((tracksRed_iff ..).mp e))

end

lemma Film.chart_eq {X : Dress C} (a : x.Film s.i X) :
    a.chart s = sonar s a.solid (Film.integral s a) := rfl

/-! ### Fi viewer -/

abbrev xsFi (x : W.Box) (p) :=
  (Γ (x.slotFi p)).obj x.d

abbrev transferFi :
    (Obj.change (W.FiTest s.p s.i s.n)).obj (x.xsFi s.p) ≅ x.xs s :=
  (hx.testFi s.p s.i s.n).app x.d

abbrev traceFi := Skip.mk _ (transferFi s hx).hom

lemma tight_traceFi : (traceFi s hx).Tight :=
  inferInstanceAs (IsIso (transferFi s hx).hom)

lemma traceFi_red {m : ℕ} (h : m ≤ s.n) :
    traceFi s hx ≫ₛ traceRed (m := m) s hx h = traceFi (s.power m) hx :=
  (hx.testFi_red s.p s.i h).stamp_seq _

def TracksFi (f : x.xsFi s.p ⟶ y.xsFi s.p) (g : x.xs s ⟶ y.xs s) : Prop :=
  (Obj.change (W.FiTest s.p s.i s.n)).map f ≫ (transferFi s hy).hom =
    (transferFi s hx).hom ≫ g

lemma tracksFi_iff (f g) :
    TracksFi s hx hy f g ↔ here f ≫ₛ traceFi s hy = traceFi s hx ≫ₛ here g :=
  square_iff.symm

lemma changeFi_forget :
    Obj.change (W.FiTest s.p s.i s.n) ⋙ Obj.change (probe% W s.p s.i s.n).forget =
      Obj.change (VP.eval s.i) ⋙ Obj.change s.rawFi :=
  (Obj.change_comp ..).symm.trans (Obj.change_comp (VP.eval s.i) s.rawFi)


section

variable {X Y : Raw (C.R.Fi s.p)}
variable (r : Viewer (VP.eval s.i) (x.xsFi s.p) X) (t : Viewer (VP.eval s.i) (y.xsFi s.p) Y)

/-- Probe viewer. -/
def sonarFi : Viewer s.forget (x.xs s) (s.rawFi.obj X) :=
  r.sendAcross _ _ (tight_traceFi s hx) (changeFi_forget s)

lemma bridge_sonarFi :
    r.Bridge (sonarFi s hx r) (traceFi s hx) s.rawFi (𝟙 _) :=
  Viewer.bridge_sendAcross ..

lemma peer_sonarFi_tracks {f g} (e : TracksFi s hx hy f g) :
    (sonarFi s hx r).peer (sonarFi s hy t) g = s.rawFi.map (r.peer t f) :=
  (bridge_sonarFi ..).square_id (bridge_sonarFi ..) ((tracksFi_iff ..).mp e)

variable {m : ℕ} (h : m ≤ s.n)

lemma bridge_sonarFi_red :
    (sonarFi s hx r).Bridge (sonarFi (s.power m) hx r)
      (traceRed (m := m) s hx h) (s.redChip h)
      ((eqToHom (s.rawFi_redChip h)).app X) := by
  refine Viewer.Bridge.lower _ _ (bridge_sonarFi ..) (tight_traceFi ..) (s.red_forget h) ?_ _
  erw [traceFi_red s hx h]
  exact bridge_sonarFi ..

lemma peer_sonarFi_red {f g} (e : TracksRed s hx hy h f g) :
    ((sonarFi (s.power m) hx r).peer (sonarFi (s.power m) hy t) g).matrix =
      ((sonarFi s hx r).peer (sonarFi s hy t) f).matrix.map (C.R.red (pow_dvd_pow s.p.val h)) :=
  (Raw.matrix_cseq_map_iff (RingHom.ext (C.R.red_redF s.p h)) _ _).mpr
    ((bridge_sonarFi_red s hx r h).square (bridge_sonarFi_red s hy t h)
      ((tracksRed_iff ..).mp e))

end

/-! ### Entering Fi -/

section

variable (p : Nat.Primes) (i : W.α)
    {X Y : Raw C.R.A}
    (r : Viewer (VP.eval i) x.sec X)
    (t : Viewer (VP.eval i) y.sec Y)

abbrev skipFi (x : W.Box) : Skip x.sec (x.xsFi p) :=
  x.skip (.clear _) (Glass.towerIntPlus _ p)

lemma tight_skipFi : (x.skipFi p).Tight :=
  x.tight_skip ..

/-- Fi Viewer obtained by base change. -/
def wxFi : Viewer (VP.eval i) (x.xsFi p) ((Raw.baseChange (C.R.afi p)).obj X) :=
  r.sendAcross _ (x.skipFi p) (tight_skipFi p)
    (W.more_test (.clear _) (Glass.towerIntPlus _ p) i)

lemma bridge_wxFi :
    r.Bridge (wxFi p i r) (x.skipFi p) (Raw.baseChange (C.R.afi p)) (𝟙 _) :=
  Viewer.bridge_sendAcross ..

lemma peer_wxFi {f : x.sec ⟶ y.sec} {g : x.xsFi p ⟶ y.xsFi p}
    (h : here f ≫ₛ y.skipFi p = x.skipFi p ≫ₛ here g) :
    (wxFi p i r).peer (wxFi p i t) g = (Raw.baseChange (C.R.afi p)).map (r.peer t f) :=
  (bridge_wxFi ..).square_id (bridge_wxFi ..) h

lemma SeesG.wxFi_see {D : Dress C} (a : x.Sees i D) :
    wxFi p i a.see = (a.push (Glass.towerIntPlus _ p)).see :=
  (bridge_wxFi p i a.see).unique_target (tight_skipFi p)
    (a.more_ray (Glass.towerIntPlus _ p))

end

lemma skipFi_traceFi :
    x.skipFi s.p ≫ₛ traceFi s hx = trace s hx :=
  (hx.testFi_clear s.p s.i s.n).stamp_seq _

variable {X Y : Raw C.R.A}
    (r : Viewer (VP.eval s.i) x.sec X)
    (t : Viewer (VP.eval s.i) y.sec Y)

lemma bridge_sonarFi_wxFi :
    (sonarFi s hx (wxFi s.p s.i r)).Bridge (sonar s hx r)
      (here (𝟙 _)) (𝟭 _) ((eqToHom s.rawFi_comp).app X) := by
  have g := (bridge_wxFi s.p s.i r).seq_id (bridge_sonarFi s hx _)
  erw [skipFi_traceFi s hx] at g
  exact Viewer.Bridge.lower_local _ g (tight_trace s hx) (bridge_sonar s hx r) s.rawFi_comp

lemma peer_sonarFi_wxFi (f : x.xs s ⟶ y.xs s) :
    ((sonarFi s hx (wxFi s.p s.i r)).peer (sonarFi s hy (wxFi s.p s.i t)) f).matrix =
      ((sonar s hx r).peer (sonar s hy t) f).matrix :=
  (Raw.matrix_cseq_iff (RingHom.ext fun _ => C.R.redF_afi ..) _ _).mpr
    ((bridge_sonarFi_wxFi s hx r).square (bridge_sonarFi_wxFi s hy t) (by simp))

lemma peer_sonar_tracksFi {f g} (h : TracksFi s hx hy f g) :
    ((sonar s hx r).peer (sonar s hy t) g).matrix =
      ((wxFi s.p s.i r).peer (wxFi s.p s.i t) f).matrix.map (C.R.redF s.p s.n) := by
  rw [← peer_sonarFi_wxFi, peer_sonarFi_tracks _ _ _ _ _ h]
  rfl

namespace Film

variable {D E : Dress C} (a : x.Film s.i D) (b : y.Film s.i E)

abbrev seesFi := a.sees.push (Glass.towerIntPlus _ s.p)

lemma peer_tracksFi {f g} (h : TracksFi s a.solid b.solid f g) :
    ((a.chart s).peer (b.chart s) g).matrix =
      ((a.seesFi s).send (b.seesFi s) f).matrix.map (C.R.redF s.p s.n) := by
  have e := peer_sonar_tracksFi s _ _ a.sees.see b.sees.see h
  erw [SeesG.wxFi_see _ _ a.sees,SeesG.wxFi_see _ _ b.sees] at e
  exact e

lemma peer_red {m : ℕ} (h : m ≤ s.n) {f g} (e : TracksRed s a.solid b.solid h f g) :
    ((a.chart (s.power m)).peer (b.chart (s.power m)) g).matrix =
      ((a.chart s).peer (b.chart s) f).matrix.map (C.R.red (pow_dvd_pow s.p.val h)) :=
  peer_sonar_red s _ _ a.sees.see b.sees.see h e

lemma bridge_red {m : ℕ} (h : m ≤ s.n) :
    (a.chart s).Bridge (a.chart (s.power m))
      (traceRed (m := m) s a.solid h) (s.redChip h)
      ((eqToHom (s.raw_redChip h)).app D.raw) :=
  bridge_sonar_red s _ a.sees.see h

end Film
end WX.Box
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
