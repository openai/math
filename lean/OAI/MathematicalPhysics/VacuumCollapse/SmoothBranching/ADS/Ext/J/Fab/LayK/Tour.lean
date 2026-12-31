module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.LayK.Chirps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.CodeTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.LoomMill
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Showroom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldWFBrackets

/-!
# Trying, then touring

Verification of the Tanner layout property.

1. Put the catalog into a larger catalog. Try playing our music,
   verifying the conditions at each experiment.
2. Tour the Latin squares for campaigns and lock matching.
   `Hall.Valid.layout`: verified the full layout including tags.
3. Construction and guarantees: issue actual frequencies,
   using the coding, loom, choir, and arithmetic engines.

The contract is `LayKTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.LayK

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

/-!
## Trying the music in the catalog

We now have a sheet of reeds, valid to high precision. We'll see
how this transfers to a nominal-frequency catalog on the wired
hardware if its reeds are sufficiently close to our sheet.

* `Disc`: data on the hardware alone. We verify the geometric
  condition `TannerWF` here.
* `Hall`: the catalog can itself be part of a full catalog; we
  must operate on its experiments in that setting. We assume
  expansion data and the echo guarantees from the code, and
  precision on the pole gaps. Here we verify:
    * sounding the locks;
    * the single-experiment qualification, including expansion
      in the locks;
    * tagging for one position;
    * opportunities for matching, from copious exact repetitions
      on the sheet.
-/

section
noncomputable section
open Det Det.Tanner Fab.Code Det.Code Macro ZoomCalc

variable [Zoom] [Request] [Design] [Forecast] {s : Stage} {h : Header s} {t : Ticket h}

-- Avoid expanding the large hardware sizes during unification.

attribute [local irreducible] mass Cab.extra

section

variable {N : ℕ} {w : Wiring t}

/-- Available error, global pitch frame. -/
abbrev fee (s : Stage) := s.ny (s.v 230.35)

/-- Finalized catalog on the hardware. -/
structure Disc (w : Wiring t) where
  plan : Plan t
  scale : ℝ
  track : Track w
  freq : w.Wave → Freq
  voice : w.Wave → Voice

namespace Disc

variable (d : Disc w)

def book := w.record d.freq d.voice

def album : Album where
  toBook := d.book
  amp := w.amp

def cast (u : Stave N w.Wave) : Cast d.book N := u

structure Valid [Stencil] [Chime] : Prop where
  stage : s.Valid
  wiring : w.Valid
  plan : d.plan.Valid d.scale
  music : d.track.Music d.plan
  accurate (i) : Price (fee s) ((d.book.reed s i).1 - (d.track.reed i).1)
  exact (i) : (d.book.reed s i).2 = (d.track.reed i).2

end Disc

/-- Bigger catalog with an occurrence of the disc and an expansion
net. -/
structure Hall (w : Wiring t) extends Disc w where
  whole : Album
  inserter : InAlbum toDisc.album whole
  net : whole.Net

namespace Hall
variable (g : Hall w)

abbrev inc : InBook g.book g.whole.toBook := g.inserter.toInBook

structure Valid [Stencil] [Chime] : Prop extends g.toDisc.Valid where
  respects : g.inserter.Respects
  full : g.inc.Full .tanner
  echo : w.Echo g.inc g.net
  discrepancy (i) : Price (s.fy (3 * s.e))
    ((g.whole.coupon s i).Gap s - mon (s.pole (g.whole.weight i)))

/-- Cast on the full catalog. -/
def readout (u : Stave N w.Wave) : Cast g.whole.toBook N :=
  (g.cast u).push g.inc

def booth (x : t.Ex) : Booth g.whole.toBook (len t x.1) where
  d := w.site x
  p := g.inc.probe x
  σ := g.readout (w.portList (leaf w x false))
  hook := Quire.last

end Hall
end

variable {N : ℕ} {w : Wiring t}

/-! ### Playback on the disc -/

omit [Zoom] [Request] [Design] [Forecast] in
theorem no_repeat {A : Type} {u : Stave N A} (hu : u.Simple) :
    u.word.ink = Finset.univ.val.map u := by
  classical
  have supp : u.word.support = Finset.univ.image (fun i => (u i).2) := by
    ext
    simp only [hu.mem, Finset.mem_image, Finset.mem_univ, true_and]
  have e : Ink.word (Finset.univ.val.map u) = u.word := by
    rw [Ink.word, Multiset.map_map]; rfl
  rw [← e, Ink.ink_word_eq_iff, e, Word.len_eq, supp, Finset.sum_image
    (Function.Injective.injOn hu)]
  simp [hu.entry]

theorem Disc.cast_rep (d : Disc w) {u : Stave N w.Wave} (hu : u.Simple) :
    (d.cast u).Represents u.word := (no_repeat hu).symm

theorem site_sits (hw : w.Valid) (x) : Sits s (w.site x) :=
  (sits_iff s).mpr (hw.weave.pos_bound (note w x false Quire.last))

theorem check_sits (hw : w.Valid) (e) : Sits s (w.checkPos e) :=
  (sits_iff s).mpr (hw.weave.pos_bound (w.wire e (0, false)))

theorem bill (s : Stage) : tiny s ≤ fee s - s.belt := by eprice [s.weight_pos]
theorem due (s : Stage) : s.ny 2 ≤ tiny s := by eprice [s.weight_pos]
theorem tiny_pos (s : Stage) : 0 < tiny s := by eprice [s.weight_pos]

variable [Stencil] [Chime]

namespace Disc.Valid

variable {d : Disc w} (hd : d.Valid)
include hd

theorem valid (i) : (d.book.reed s i).Valid := by
  obtain ⟨x, y, z⟩ := hd.music.valid i
  constructor <;> simp only [Reed.spin, Reed.level, hd.exact] <;> assumption

theorem loc {z} (hz : Sits s z) (i) :
    Price (tiny s) (here d.book s z i - d.track.there z i) := by
  have b : Price (fee s) ((d.book.reed s i).B - (d.track.reed i).B) := (hd.accurate i).fst
  have q : Price (fee s) ((d.book.reed s i).q - (d.track.reed i).q) := (hd.accurate i).snd
  have e := (sits_iff s).mp hz
  have k : tiny s ≤ fee s := by eprice [s.weight_pos]
  refine ⟨⟨?_, q.mono k⟩, ?_⟩
  · change Price _ ((_ - z * _) - (_ - z * _))
    rw [sub_sub_sub_comm, ← mul_sub]
    refine (b.mono k).sub ((e.mul q).mono ?_)
    simpa only [neg_add_eq_sub] using bill s
  · change Price _ ((d.book.reed s i).2 - _)
    rw [hd.exact]
    change Price _ (_ - (d.track.reed i).2)
    rw [sub_self]
    exact .zero

omit hd [Stencil] [Chime] in
theorem cast_eq (d : Disc w) (u : Stave N w.Wave) (z i) :
    (d.cast u).score s z i = signed (u i).1 (here d.book s z (u i).2) :=
  (signed_local (u i).1 (d.book.reed s (u i).2) z).symm

theorem cost (u : Stave N w.Wave) {z} (hz : Sits s z) :
    Price (s.ny 2) ((d.cast u).score s z - d.track.score z u) := by
  intro i
  rw [Pi.sub_apply, cast_eq]
  exact signed_price _ ((hd.loc hz _).mono (due s))

variable [StencilLaw] [ChimeLaw]

theorem sounded {u : Stave N w.Wave} {z} (hz : Sits s z)
    (h : (d.track.score z u).Sounded s) :
    ((d.cast u).score s z).Sounded s :=
  h.move hd.stage
    (fun i => by rw [cast_eq]; exact signed_valid _ (localReed_valid _ (hd.valid _)))
    (hd.cost u hz)

/-- Geometry for the wavefront argument. -/
theorem wf : d.book.TannerWF s := by
  intro x
  change t.Ex at x
  let c := d.cast (w.portList (leaf w x false))
  refine ⟨w.site x, _, c, d.cast_rep (w.port_simple _), fun _ => rfl, ?_⟩
  have hs : (c.score s (w.site x)).Sounded s :=
    hd.sounded (site_sits hd.wiring _) (hd.music.probe x)
  obtain ⟨_, f, ht, sh⟩ := hs.playable
  exact ⟨f, (patterns hd.stage).arranged ht, sh⟩

end Disc.Valid

/-! ### Sitting in the bigger catalog -/

namespace Hall.Valid

variable {g : Hall w} (hg : g.Valid)
include hg

theorem sub : g.inc.Respects := hg.respects.toRespects

theorem reed (i) : g.whole.reed s (g.inc.wave i) = g.book.reed s i := by
  simp only [Book.reed, Book.note, Book.lab, hg.sub.freq, hg.sub.voice]

theorem score (u : Stave N _) (z) :
    (g.readout u).score s z = (g.cast u).score s z :=
  Cast.score_push hg.sub ..

theorem booth_cost (x) :
    Price (s.ny 2) ((g.booth x).score s - g.track.probe x) := by
  change Price _ ((g.readout _).score s _ - _)
  erw [hg.score]
  exact hg.toValid.cost _ (site_sits hg.wiring x)

theorem own (i) : Price (tiny s)
    (here g.whole.toBook s (w.pos i) (g.inc.wave i) - g.track.own i) := by
  erw [here, hg.reed]
  apply hg.toValid.loc
  exact (sits_iff s).mpr (hg.wiring.weave.pos_bound i)

theorem own_leg (i) : Price (tiny s)
    (asLeg s (here g.whole.toBook s (w.pos i) (g.inc.wave i)) -
      asLeg s (g.track.own i)) :=
  (hg.music.tall i).lip' (tiny_pos s) (hg.own i)

theorem tall (i) : Tall s (here g.whole.toBook s (w.pos i) (g.inc.wave i)) :=
  (hg.music.tall i).change ((hg.own_leg i).high (tiny_pos s))

theorem partner (i : w.Wave) :
    g.whole.bond (g.inc.wave i) = g.inc.wave (w.bond i) :=
  hg.sub.bond i

theorem site_partner (i) : w.pos (w.bond i) = w.pos i :=
  hg.wiring.weave.bond i

theorem port (x j i) :
    Port g.whole.toBook s (w.site x) (g.inc.wave (note w x j i)) := by
  refine ⟨hg.sub.weight _, hg.tall _, ?_⟩
  rw [hg.partner]
  change Tall _ (here _ _ (w.pos (note w x j i)) _)
  rw [← hg.site_partner (note w x j i)]
  exact hg.tall _

theorem close {i j} (e : g.track.own i = g.track.own j) :
    Price (tiny s) (here g.whole.toBook s (w.pos i) (g.inc.wave i) -
      here g.whole.toBook s (w.pos j) (g.inc.wave j)) :=
  (hg.own i).sub_trans (e.symm ▸ (hg.own j).sub_symm)

theorem gap (i) (hi : g.whole.weight i = .tanPort) :
    Price (s.pole .tanPort + tiny s) ((g.whole.coupon s i).Gap s - mon (s.pole .tanPort)) := by
  have h := hg.discrepancy i
  rw [hi] at h
  exact h.mono (by simp only [Params.pole, reduceCtorEq, ↓reduceIte]; eprice [s.weight_pos])

theorem twin_here {i j} (hi : g.whole.weight (g.inc.wave i) = .tanPort)
    (hj : g.whole.weight (g.inc.wave j) = .tanPort)
    (e : g.track.Dyad i j) :
    Twin g.whole.toBook s (w.pos i) (g.inc.wave i) (w.pos j) (g.inc.wave j) where
  reed := hg.close e.1
  mate := by
    erw [hg.partner, hg.partner, ← hg.site_partner i, ← hg.site_partner j]
    exact hg.close e.2
  gap := (hg.gap _ hi).sub_trans (hg.gap _ hj).sub_symm

/-- Latin cells and variants have the needed twin precision. -/
theorem twin (b l l' v v' i) (e : Rhymes l l' i) :
    let x := g.booth (b, l, v)
    let y := g.booth (b, l', v')
    Twin g.whole.toBook s x.d (x.wave i) y.d (y.wave i) :=
  hg.twin_here (hg.port ..).weight (hg.port ..).weight (hg.music.pod b l l' v v' i e)

/-! ### Support, casts and hook -/

theorem probe_cast (x) :
    (g.booth x).σ.Represents (g.whole.probe (g.inc.probe x)) := by
  erw [hg.sub.probe]
  exact (g.toDisc.cast_rep (w.port_simple _)).push g.inc

theorem buddy_cast (x) :
    (g.readout (w.portList (leaf w x true))).Represents (g.net.dummy (g.inc.probe x)) := by
  erw [hg.echo.dummy x]
  exact (g.toDisc.cast_rep (w.port_simple _)).push g.inc

omit hg [Request] [Design] [Forecast] [Stencil] [Chime] in
theorem occurrence {b : Book} {c : Cast b N} {v} (h : c.Represents v)
    {i} (hi : i ∈ v.support) : ∃ j, (c j).2 = i :=
  let ⟨_, k⟩ := Word.mem_support_iff.mp hi
  let ⟨j, e⟩ := h.mem.mp k
  ⟨j, congrArg _ e⟩

theorem buddy_port (x i) (hi : i ∈ (g.net.dummy (g.inc.probe x)).support) :
    Port g.whole.toBook s (w.site x) i := by
  obtain ⟨_, rfl⟩ := occurrence (hg.buddy_cast x) hi
  exact hg.port x true _

omit hg [Stencil] [Chime] in
theorem marked (x : t.Ex) :
    w.bond (note w x false Quire.last) = note w x true Quire.last := by
  change w.bond (w.arm _ ((format t x.1).seat false Quire.last)) =
    w.arm _ ((format t x.1).seat true Quire.last)
  rw [Cab.seat_last, Cab.seat_last]
  rfl

theorem target (x) : (g.booth x).target = g.inc.wave (note w x true Quire.last) :=
  (hg.partner _).trans (congrArg _ (marked x))

theorem last (x i j)
    (e : w.bond (note w x false i) = note w x true j) :
    note w x false i = note w x false Quire.last := by
  cases j using tailCases with
  | old j =>
    have f : (!((format t x.1).seat false i).2) = ((format t x.1).seat true j.old).2 :=
      congrArg Prod.snd (congrArg Prod.snd (Sum.inl.inj e))
    rw [seat_false, Cab.seat_old] at f
    contradiction
  | last =>
    have hinj : Function.Injective w.bond :=
      Function.Involutive.injective hg.wiring.structural.bond_bond
    exact hinj (e.trans (marked x).symm)

theorem hooked (x) :
    Hooked g.net (g.inc.probe x) ((g.booth x).wave (g.booth x).hook) where
  in_probe := (hg.probe_cast x).mem_support _
  targets := by
    change (g.booth x).target ∈ _
    erw [hg.target]
    exact (hg.buddy_cast x).mem_support Quire.last
  unique _ h k := by
    obtain ⟨i, rfl⟩ := occurrence (hg.probe_cast x) h
    obtain ⟨j, e⟩ := occurrence (hg.buddy_cast x) k
    exact congrArg g.inc.wave
      (hg.last x i j (g.inc.wave.injective ((hg.partner _).symm.trans e.symm)))

/-! ### Tagging -/

section
omit hg [Request] [Design] [Forecast] [Stencil] [Chime] [Zoom]
variable {A B : Type} [Fintype A]

theorem as_sum (u : A → B) : Finset.univ.val.map u = ∑ i, ({u i} : Multiset B) := by
  rw [← Multiset.sum_map_singleton (Finset.univ.val.map u), Multiset.map_map]
  rfl

theorem extra_list (u : Quire (N+1) → B) (v : A → B) (j : B) (e : A ≃ Quire N)
    (hj : j = u Quire.last)
    (hv : ∀ i, v i = u (e i).old) :
    Finset.univ.val.map u = j ::ₘ Finset.univ.val.map v := by
  rw [as_sum, as_sum, sum_tail, hj, add_comm, Multiset.singleton_add]
  congr 1
  exact (Fintype.sum_equiv e _ _ (fun i => by rw [hv])).symm
end

theorem exact_spin (i) :
    (g.whole.reed s (g.inc.wave i)).spin = (g.plan.sketch w i).spin := by
  erw [hg.reed, ← hg.music.spin]
  exact congrArg Prod.fst (hg.exact i)

theorem aimed (x i) :
    let j := note w x true i
    let v := g.plan.sketch w j
    Aimed g.whole.toBook s v.spin v.q v.I (g.inc.wave j) := by
  intro j v
  have small : s.ny 0.1 ≤ tiny s := ((ny_mono s (by norm_num)).le.trans (due s))
  have h := (hg.own_leg j).mono small
  have q : v.q = (asLeg s (g.track.reed j)).q := (hg.music.charge x i).symm
  exact
    { spin_eq := hg.exact_spin j
      charge := by rw [q]; exact h.fst.fst
      action := Price.sub_trans (b := (asLeg s (g.track.reed j)).I) h.snd
        ((hg.music.action j).mono (ny_mono s (by norm_num)).le) }

theorem tagged (x : t.Ex) {c spin q I}
    (h : Labels (format t x.1) (g.plan.pod x.1 x.2.1) c spin q I) :
    Tagged c s spin q I g.net (g.booth x) where
  aim := by
    rw [hg.target, ← h.tint Quire.last, ← h.charge, ← h.action]
    exact hg.aimed ..
  extras := by
    obtain ⟨e, he⟩ := h.index
    refine ⟨fun i => g.inc.wave (note w x true (e i).old), ?_, fun i => ?_⟩
    · refine (hg.buddy_cast x).symm.trans (extra_list _ _ _ e ?_ ?_)
      · rw [h.sign, hg.target]; rfl
      · intro i
        rw [(he i).1, ← markSign_old]
        rfl
    · rw [(he i).2.1, (he i).2.2, ← h.tint (e i).old]
      exact hg.aimed ..

/-! ### Powers and tilt -/

theorem power (i) : g.whole.power (g.inc.wave i) = w.shop.power i :=
  congrArg (·^2) (hg.respects.amp i)

theorem test (x) : tilt g.whole s (g.booth x).p = w.test x := by
  rw [tilt]
  change (g.whole.probe (g.inc.probe x)).dot _ = _
  erw [hg.sub.probe, Word.push_dot]
  refine Word.dot_congr _ ?_
  intro i _
  exact congrArg (s.mouth / ·) (hg.power i)

theorem level (b l) : tilt g.whole s (g.booth (b, l, 0)).p = 0 :=
  (hg.test _).trans (hg.wiring.levels.balance _ (by decide : (0 : Fin 3) ≠ 2))

theorem tilted (b l) :
    Low (s.ny 50) (tilt g.whole s (g.booth (b, l, 2)).p) := by
  rw [hg.test]
  exact (hg.wiring.levels.tilt _ rfl).mono (ny_mono s (by norm_num)).le

/-- The powers agree across a batch at variant zero. -/
theorem power_line (b l l' i) :
    g.whole.power ((g.booth (b, l, 0)).wave i) =
    g.whole.power ((g.booth (b, l', 0)).wave i) := by
  obtain ⟨_, e⟩ := hg.wiring.levels.pattern
  exact (hg.power _).trans ((e _ i).trans ((e (b, l', 0) i).symm.trans (hg.power _).symm))

/-! ### Echoes and locks -/

theorem remote_lock (x l) (hl : l ∉ Set.range (w.lane g.inc x)) :
    Price (remote s) (g.net.link (g.booth x).p l) :=
  (hg.echo.remote x l hl).mono (by eprice [s.weight_pos])

variable [StencilLaw] [ChimeLaw]

theorem hear {l} {u : Stave N _} (hu : Script w l u) :
    Hear g.whole.toBook s (w.checkPos l.1) (g.inc.lock l) ((g.cast u).score s (w.checkPos l.1)) := by
  refine ⟨hg.toValid.sounded (check_sits hg.wiring _) (hg.music.lock hu),
    g.readout u, ?_, hg.score ..⟩
  have e : u.word = g.book.lock l := hu.word
  erw [hg.sub.lock, ← e]
  exact (g.toDisc.cast_rep hu.simple).push g.inc

theorem heard (l) : Heard g.whole.toBook s (w.checkPos l.1) (g.inc.lock l) :=
  let ⟨_, _, hu⟩ := script w l
  ⟨_, _, hg.hear hu⟩

theorem locks (l) (hl : g.whole.lockTeam l = .tanner) :
    ∃ z, Sits s z ∧ Heard g.whole.toBook s z l := by
  obtain ⟨_, rfl⟩ := hg.full.lock l hl
  exact ⟨_, check_sits hg.wiring _, hg.heard _⟩

/-- Matching scores on our sheet yield very close hearings. -/
theorem hear_twin {l l'} {u v : Stave N _}
    (hu : Script w l u) (hv : Script w l' v)
    (e : g.track.lock l u = g.track.lock l' v) :
    HearTwin g.whole.toBook s (w.checkPos l.1) (g.inc.lock l)
      (w.checkPos l'.1) (g.inc.lock l') := by
  refine ⟨_, _, _, hg.hear hu, hg.hear hv,
    (hg.toValid.cost u (check_sits hg.wiring _)).sub_trans ?_⟩
  change Price _ (g.track.lock l u - _)
  rw [e]
  exact (hg.toValid.cost v (check_sits hg.wiring _)).sub_symm

theorem playlist (x) :
    Playlist g.net s (w.site x) (g.booth x).p where
  lifts := hg.echo.lifts _
  supported := hg.echo.supported _
  mass := hg.echo.mass _
  close := hg.echo.close _
  branch l := by
    by_cases h : l ∈ Set.range (w.lane g.inc x)
    · obtain ⟨j, rfl⟩ := h
      right
      rw [← hg.wiring.scene.row x j.1]
      exact hg.heard (w.row x j.1, j.2)
    · exact .inl (hg.remote_lock x l h)

/-! ### All single experiments -/

theorem booth (x) : (g.booth x).Valid g.net s where
  sits := site_sits hg.wiring x
  cast := hg.probe_cast x
  sounded := by
    change ((g.readout _).score s _).Sounded s
    erw [hg.score]
    exact hg.toValid.sounded (site_sits hg.wiring x) (hg.music.probe x)
  hook := hg.hooked x
  port := hg.port x false
  dummy := hg.buddy_port x
  playlist _ := hg.playlist x

theorem booths (j : g.whole.Probe) :
    ∃ (N : ℕ) (u : Booth g.whole.toBook N), u.p = j ∧ u.Valid g.net s := by
  obtain ⟨x, rfl⟩ := hg.full.probe rfl j
  exact ⟨_, g.booth x, rfl, hg.booth x⟩

end Hall.Valid

end
end

/-!
## Matched Latin squares; tags and full Tanner layout

With the hardware disc in the bigger catalog (`Hall`), we produce the
Tanner layout.

* **Matching.** Consider a batch (ten lines, at variant zero).
  For the powers, the matching is the Latin one: on each principal
  leg, each row has a column at the same cell. On other legs any
  permutation will do. For the expansion terms, we have replicated
  significant lanes. Match each such lane across the experiments.
  This time the matching permutation must take into account which
  boundary leg, if any, the lane uses on the probe. This makes the
  lock scores on our sheet match completely, enough for twin
  precision in actual measurements. The permutation is extended
  across all lock indices with liftability; remaining terms are
  remote.
* **Coverage.** Campaigns and tagging grids for each test and bin,
  from our plan, chirped sheet, and final layout.
-/

section
noncomputable section
open Det Det.Tanner Fab.Code Det.Code Macro ZoomCalc

variable [Zoom] [Request] [Design] [Forecast] {s : Stage} {h : Header s} {t : Ticket h}

-- Avoid expanding the large hardware sizes during unification.

attribute [local irreducible] mass Cab.extra

variable {w : Wiring t} {N : ℕ}
open scoped ZoomCalc.Tablet

/-! ### Index permutations -/

section
omit [Request] [Design] [Forecast]

/-- Extend an involution on the keys to the ambient table. -/
theorem swap_on {A R B S : Type} [Reps A R] [Reps B S] [Tabular A] [DiscreteZ B]
    {e : A → B} {f : A → A} (he : Lifts e) (hi : Function.Injective e)
    (hf : Lifts f) (hinv : Function.Involutive f) :
    ∃ p : Equiv.Perm B, Lifts p ∧ ∀ a, p (e a) = e (f a) := by
  let g := Function.extend e (e ∘ f) id
  have on' (a) : g (e a) = e (f a) := hi.extend_apply _ _ _
  have inv : Function.Involutive g := by
    intro b
    by_cases h : b ∈ Set.range e
    · obtain ⟨a, rfl⟩ := h
      rw [on', on', hinv]
    · have hb : g b = b := Function.extend_apply' _ _ _ h
      rw [hb, hb]
  exact ⟨inv.toPerm g, lifts_extend he hi (hf.post he) .id, on'⟩

omit [Zoom]

def offset : Quire N → Fin 5
  | .inl i => i
  | .inr _ => 0

theorem latin (i : Fin 5) (j : Quire N) :
    Rhymes (false, i) (true, i - offset j) j := by
  cases j
  · simp [Rhymes, Line.cell, offset]
  · trivial

def latinPerm (N) : Equiv.Perm (Fin 5 × Quire N) where
  toFun x := (x.1 - offset x.2, x.2)
  invFun x := (x.1 + offset x.2, x.2)
  left_inv _ := Prod.ext (sub_add_cancel ..) rfl
  right_inv _ := Prod.ext (add_sub_cancel_right ..) rfl

def turn (l : Line) (d : Fin 5) : Line :=
  (!l.1, if l.1 then l.2 + d else l.2 - d)

theorem turn_turn (l : Line) (d : Fin 5) : turn (turn l d) d = l := by
  rcases l with ⟨_ | _, _⟩ <;> simp [turn]

end

/-- Offset for matching at a particular panel leg (if a pod). -/
def dial (c : Cab s) : Panel s → Fin 5 :=
  Function.extend (c.seat false) offset (fun _ => 0)

theorem dial_seat (c : Cab s) (i) :
    dial c (c.seat false i) = offset i :=
  (c.seat_injective false).extend_apply ..

/-- Offset for matching a particular lane: account for the lug. -/
def shift (w : Wiring t) (b : t.Batch) (j : w.Slice) : Fin 5 :=
  (w.lug (b, j)).elim 0 fun z => dial (format t b) z.2.2

omit [Request] [Design] [Forecast] in
theorem lifts_elim {A R B S : Type} [Reps A R] [Reps B S] [Tabular A]
    {f : A → B} (b : B) (hf : Lifts f) :
    Lifts (fun x : Option A => x.elim b f) := by
  have hi : Function.Injective (some : A → _) := fun _ _ => Option.some.inj
  refine (lifts_extend (.opt_some .id) hi hf (.const b)).congr ?_
  rintro (_ | x) _
  · exact Function.extend_apply' _ _ _ (by simp)
  · exact hi.extend_apply ..

theorem shift_lifts (hw : w.Valid) (b) : Lifts (shift w b) := by
  have h : Lifts (fun j : w.Slice => w.lug (b, j)) :=
    (LiftsOn.pair (.const b) .id).post hw.scene.lifts_lug
  refine h.post (lifts_elim 0 (f := fun z => dial (format t b) z.2.2) ?_)
  exact lookup (.snd (.snd .id)) (dial (format t b))

abbrev showpiece (b : t.Batch) (l : Line) : t.Ex := (b, l, 0)

/-- Embedding all the lane addresses of the Latin square at once. -/
def address (g : Hall w) (b : t.Batch) (x : Line × w.Slice) : Fin 5 × g.whole.Lock :=
  (x.1.2, w.lane g.inc (showpiece b x.1) x.2)

theorem address_inj (g : Hall w) (b) : Function.Injective (address g b) := by
  rintro ⟨l, k, i⟩ ⟨l', k', i'⟩ e
  cases g.inc.lock.injective (congrArg Prod.snd e)
  rfl

variable [Stencil] [Chime]

namespace Hall.Valid

variable {g : Hall w} (hg : g.Valid)
include hg

theorem permutation (b) :
    ∃ p : Equiv.Perm (Fin 5 × g.whole.Lock), Lifts p ∧ ∀ (l : Line) j,
      p (address g b (l, j)) = address g b (turn l (shift w b j), j) := by
  let f (x : Line × w.Slice) := (turn x.1 (shift w b x.2), x.2)
  have hf : Lifts f := .pair
    (lookup (.pair (.fst .id) ((LiftsOn.snd .id).post (shift_lifts hg.wiring b)))
      (fun z => turn z.1 z.2))
    (.snd .id)
  have hi : Function.Involutive f := fun _ => Prod.ext (turn_turn ..) rfl
  have ae : Lifts (address g b) := by
    have a : Lifts (fun x : Line × w.Slice =>
        (w.row (showpiece b x.1) x.2.1, x.2.2)) :=
      .pair (.inl (.pair (.pair (.const b) (.pair (.fst .id) (.const 0)))
        (.fst (.snd .id)))) (.snd (.snd .id))
    exact .pair (.snd (.fst .id)) (a.post hg.sub.lifts_lock)
  obtain ⟨p, hp, h⟩ := swap_on ae (address_inj g b) hf hi
  exact ⟨p, hp, fun l j => h (l, j)⟩

/-! ### Matching the locks -/

abbrev segment (w : Wiring t) (x : t.Ex) (j : w.Slice) : w.Lock :=
  (w.row x j.1, j.2)

theorem center (x j) :
    w.checkPos (segment w x j).1 = w.site x :=
  hg.wiring.scene.row ..

theorem core {x y : t.Ex} (e : x.1 = y.1) (j) :
    let a := segment w x j
    let b := segment w y j
    g.track.lock a (w.core a) = g.track.lock b (w.core b) := by
  intro a b
  funext i
  exact congrArg (signed _) (hg.music.patch j.1 _ e)

/-- Supplements on the locks exactly match when their boundary
legs do, since they are sounded right at their sites. -/
theorem long {x y : t.Ex} (e : x.1 = y.1) (j) (z : w.Lug)
    (hz : g.track.own (w.arm (w.lit x z.2.1) z.2.2) = g.track.own (w.arm (w.lit y z.2.1) z.2.2)) :
    let a := segment w x j
    let b := segment w y j
    g.track.lock a (w.full a (w.attach x z)) =
      g.track.lock b (w.full b (w.attach y z)) := by
  intro a b
  funext i
  cases i using tailCases with
  | old i =>
    simp only [Track.lock, Track.score, Rack.full, snoc_old]
    exact congrFun (hg.core e j) i
  | last =>
    simp only [Track.lock, Track.score, Rack.full, snoc_last]
    rw [hg.center x j, hg.center y j, ← hg.wiring.scene.lit x z.2.1,
      ← hg.wiring.scene.lit y z.2.1]
    exact congrArg (signed _) hz

theorem leg_copy (b) (i) (k : w.Slot)
    (j : w.LegOf (w.lit (showpiece b (false, i)) k, false)) :
    let x := showpiece b (false, i)
    let u := (w.cab (w.lit x k)).seat false j
    let y := showpiece b (true, i - dial (format t b) u)
    g.track.own (w.arm (w.lit x k) u) = g.track.own (w.arm (w.lit y k) u) := by
  cases k with
  | none =>
    intro x u
    have d : dial (format t b) u = offset j := dial_seat (format t b) _
    rw [d]
    exact (hg.music.pod b _ _ 0 0 j (latin i j)).1
  | some k =>
    intro x u y
    exact hg.music.spill k u rfl (Cab.light_seat _ _)

theorem lug_copy (b i j z) (hz : w.lug (b, j) = some z) :
    let x := showpiece b (false, i)
    let y := showpiece b (true, i - shift w b j)
    g.track.own (w.arm (w.lit x z.2.1) z.2.2) = g.track.own (w.arm (w.lit y z.2.1) z.2.2) := by
  rw [shift, hz, Option.elim_some]
  intro x
  obtain ⟨k, hk⟩ := hg.wiring.scene.head (x := x) (k := j.1) (v := j.2) hz
  rw [hk]
  exact hg.leg_copy b i _ k

theorem edge (b l j) :
    w.edge (segment w (showpiece b l) j) =
      (w.lug (b, j)).map (w.attach (showpiece b l)) :=
  hg.wiring.scene.lug ..

variable [StencilLaw] [ChimeLaw]

theorem copy (b i j) :
    let x := showpiece b (false, i)
    let y := showpiece b (true, i - shift w b j)
    HearTwin g.whole.toBook s (w.site x) (w.lane g.inc x j) (w.site y) (w.lane g.inc y j) := by
  intro x y
  rw [← hg.center x j, ← hg.center y j]
  have a := hg.edge b x.2.1 j
  have d := hg.edge b y.2.1 j
  have e : x.1 = y.1 := rfl
  cases hz : w.lug (b, j) with
  | none =>
    rw [hz] at a d
    exact hg.hear_twin (.short a) (.short d) (hg.core e j)
  | some z =>
    rw [hz] at a d
    exact hg.hear_twin (.long _ a) (.long _ d)
      (hg.long e j z (hg.lug_copy b i j z hz))

theorem pair (b i j) :
    let x := showpiece b (false, i)
    let y := showpiece b (true, i - shift w b j)
    TunePair g.net s (g.booth x) (w.lane g.inc x j) (g.booth y) (w.lane g.inc y j) := by
  intro x y
  obtain ⟨_, a⟩ := hg.echo.uniform
  exact .inr ⟨(a x j).trans (a y j).symm, hg.copy b i j⟩

/-- Match each Latin square. -/
theorem matching (b) :
    Match (N := len t b) g.whole s g.net (fun l => g.booth (showpiece b l)) where
  level := hg.level b
  power := ⟨latinPerm _, fun x =>
    ⟨hg.twin b _ _ _ _ _ (latin x.1 x.2), hg.power_line ..⟩⟩
  tune := by
    obtain ⟨p, hp, he⟩ := hg.permutation b
    refine ⟨p, hp, fun x => ?_⟩
    by_cases h : x.2 ∈ Set.range (w.lane g.inc (showpiece b (false, x.1)))
    · obtain ⟨j, hj⟩ := h
      have e : x = address g b ((false, x.1), j) := Prod.ext rfl hj.symm
      rw [e, he]
      exact hg.pair b x.1 j
    · -- Remote on both sides: a significant target would have
      -- required the corresponding significant source.
      refine .inl ⟨hg.remote_lock _ _ h, hg.remote_lock _ _ ?_⟩
      rintro ⟨j, hj⟩
      let l : Line := (true, (p x).1)
      have d : x = address g b (turn l (shift w b j), j) :=
        p.injective (by rw [he, turn_turn]; exact Prod.ext rfl hj.symm)
      apply h
      rw [d]
      exact ⟨j, rfl⟩

end Hall.Valid

/-! ### Roster and coverage -/

namespace Hall.Valid

variable {g : Hall w} (hg : g.Valid)
include hg

/-- Three versions for tag readout, from the hardware levels. -/
theorem versions (b l) :
    Versions g.whole s (g.booth (b, l, 0)) (g.booth (b, l, 1)) (g.booth (b, l, 2)) := by
  obtain ⟨base, pat⟩ := hg.wiring.levels.pattern
  have power' (v : Fin 3) (i : Quire (len t b)) :
      g.whole.power ((g.booth (b, l, v)).wave i) =
        base (t.layer b) (markSign i) * Wiring.factor v (decide (i = Quire.last)) :=
    (hg.power _).trans (pat (b, l, v) i)
  refine ⟨fun i => hg.twin _ _ _ _ _ i (rhymes_self ..),
    fun i => hg.twin _ _ _ _ _ i (rhymes_self ..), fun i => ?_, fun i => ?_, hg.tilted b l⟩
  · rw [power', power']
    simp [Wiring.factor, mul_comm]
  · rw [power', power', show (g.booth (b, l, 2)).hook = Quire.last from rfl]
    simp [Wiring.factor, mul_comm]

theorem count : Price (headcount s) (tabCard g.whole.Probe) := by
  rw [← tabCard_bij hg.sub.lifts_probe ⟨g.inc.probe.injective, hg.full.probe rfl⟩]
  change Price _ (tabCard t.Ex)
  rw [tabCard_prod]
  simpa only [add_zero] using hg.plan.count.mul (finite_price (Line × Fin 3))

theorem bins : Nonempty g.plan.roster.Bin := by
  by_contra! h
  let : Fintype g.plan.roster.Bin := Fintype.ofIsEmpty
  exact hg.plan.roster.many.low.ne_zero (by rw [tabCard_fintype, Fintype.card_eq_zero, Nat.cast_zero])

def roster (hg : g.Valid) : Roster g.whole.Probe where
  Bin := g.plan.roster.Bin
  assign := Function.extend (g.inc.probe : t.Ex → _)
    (fun x => g.plan.roster.assign x.1) (fun _ => hg.bins.some)

theorem roster_valid : hg.roster.Valid s where
  many := hg.plan.roster.many
  lifts := lifts_extend hg.sub.lifts_probe g.inc.probe.injective
    ((LiftsOn.fst .id).post hg.plan.roster.lifts) (.const _)

theorem roster_eq (x : t.Ex) :
    hg.roster.assign (g.inc.probe x) = g.plan.roster.assign x.1 :=
  g.inc.probe.injective.extend_apply (fun x : t.Ex => g.plan.roster.assign x.1)
    (fun _ => hg.bins.some) x

variable [StencilLaw] [ChimeLaw]

theorem offered (m u i d) (x : t.Ex) (hx : g.plan.For m u i d x.1) :
    Offered g.net s (accept hg.roster m u i) (station s d) (g.booth x) := by
  obtain ⟨l, t, j, rfl⟩ := hx
  have v := hg.wiring.scene.venue x
  rw [mon_neg, div_inv_eq_mul, mul_comm] at v
  exact ⟨hg.booth x, v.mono (show tiny s ≤ _ from by eprice [s.weight_pos]),
    (hg.sub.layer x).trans l, (hg.sub.tone x).trans t, (hg.roster_eq x).trans j⟩

/-- Coverage. -/
theorem program (m u) (need : s.Need m u) (i d) :
    Program g.whole s g.net u (accept hg.roster m u i) (station s d) where
  campaign := by
    refine Panels.mono (hg.music.campaign m u need i d) ?_
    rintro N _ _ _ _ _ ⟨a, c, ha, cost, replay⟩
    refine ⟨a, c, ha, cost, fun v h j => ?_⟩
    obtain ⟨_, e, _, price⟩ := replay v h j
    cases e with
    | batch b hb =>
      let f : Line → Booth g.whole.toBook (len t b) := fun l => g.booth (showpiece b l)
      exact ⟨fun l => (f l).score s,
        ⟨f, fun _ => hg.matching b, fun _ => ⟨hg.offered m u i d _ hb, rfl⟩⟩,
        fun _ => (hg.booth _).sounded.playable,
        fun l => (hg.booth_cost _).sub_trans (price l)⟩
  tags spin _ spinOK := by
    obtain ⟨f, q, I, loaded, rq, rI, labels⟩ := (hg.plan.shows m u need i d).tags spin spinOK
    refine ⟨f, q, fun _ => I, loaded, rq, fun _ => rI, fun j k => ?_⟩
    obtain ⟨b, l, hb, tag⟩ := labels j k
    have h := fun v => hg.offered m u i d (b, l, v) hb
    exact ⟨_, _, _, _, h 0, h 1, h 2, hg.versions b l, hg.tagged _ tag⟩

/-- We have a full Tanner layout on the larger catalog. -/
theorem layout :
    ∃ r, TannerLayout g.whole s g.net r := by
  refine ⟨hg.roster, hg.roster_valid, hg.count, hg.locks, hg.booths, ?_⟩
  intro m u need i
  exact ⟨station s ∘ nodes s,
    (Roomy.real (venue_inj s)).comp (nodes s).injective,
    fun _ => hg.program m u need i _⟩

end Hall.Valid

end
end

/-! ## Issuing a Tanner catalog -/

section
noncomputable section
open Det Det.Tanner Fab.Code Det.Code Macro ZoomCalc

variable [Zoom] [Request] [Design] [Forecast] {s : Stage} {h : Header s} {t : Ticket h}

-- Avoid expanding the large hardware sizes during unification.

attribute [local irreducible] mass Cab.extra

variable {w : Wiring t} {τ : ℝ} {G : Rest}

theorem mill (hw : w.Valid) : Loom.Mill s w.weave where
  crew := rfl
  static := ⟨hw.wired, hw.structural, hw.priced⟩
  weave := hw.weave
  lock _ _ hi _ hj := (hw.lock_near hi).price.sub_trans (hw.lock_near hj).price.sub_symm
  probe x i hi j hj := by
    change Price _ (w.pos i - w.pos j)
    rw [w.probe_here hi, w.probe_here hj, sub_self]
    exact .zero
  location := hw.scene.location

variable [Stencil] [Chime] [StencilLaw]

/-- Produce and validate the disc. -/
theorem vinyl [LoomTheory] [ChoirTheory] [EngineTheory]
    (hs : s.Valid) (ht : 0 < τ) (ht' : Bond.TrueScale s τ) (hG : s.Timber G)
    {p : Plan t} (hp : p.Valid τ) (hw : w.Valid) :
    ∃ d : Disc w, d.Valid ∧ Stock d.album s τ G .tanner ∧ w.shop.Meets d.freq := by
  obtain ⟨f, hf⟩ := canvas hs hp hw
  obtain ⟨a, ha, start⟩ := LoomTheory.weave hs ht (mill hw) hf.art
  obtain ⟨v, lv, step, music⟩ := chirps hs hw hp (prelude hp hw hf ha)
  obtain ⟨x, seed, close⟩ := start v lv step
  obtain ⟨tuning, win⟩ := EngineTheory.win hs ht ht' hG seed
  let book := (a.shop (p.art w f) v).album tuning
  let d : Disc w := ⟨p, τ, (p.track w a).add v, book.freq, book.voice⟩
  refine ⟨d, ⟨hs, hw, hp, music, fun i => ?_, fun _ => rfl⟩, win.stock, win.meets⟩
  exact ((win.reeds i).mono (by eprice [s.weight_pos])).sub_trans (close i)

variable {d : Disc w}

omit [StencilLaw] in
theorem disc_reserve (hd : d.Valid) : d.book.ReserveWF s where
  small i _ ne := by
    apply False.elim (ne _)
    cases i <;> rfl
  high i _ := by
    change ExactPrice _ (d.book.reed s i).2.2
    rw [hd.exact]
    have e : -s.bandN = s.ny (-1) := by eprice [s.weight_pos]
    rw [e]
    exact (hd.music.tall i).level_price
  pair i _ hi := by cases i <;> contradiction

variable [ChimeLaw]

/-- Use inside any larger album. -/
theorem reuse (hd : d.Valid) (service : w.Service)
    (meets : w.shop.Meets d.freq)
    {b : Album} (inc : InAlbum d.album b) (struct : b.Structural s)
    (gap : ∀ i, Price (s.fy (3 * s.e)) ((b.coupon s i).Gap s - mon (s.pole (b.weight i))))
    (resp : inc.Respects) (full : inc.Full .tanner) :
    b.Quarters ∧ ∃ k r, Book.Net.Valid s k ∧ TannerLayout b s k r := by
  obtain ⟨q, k, hk, echo⟩ := service d.freq d.voice _ inc.toInBook
    meets struct resp.toRespects full
  have g : (Hall.mk d b inc k).Valid := ⟨hd, resp, full, echo, gap⟩
  obtain ⟨r, lay⟩ := g.layout
  exact ⟨q, k, r, hk, lay⟩

omit [Zoom] in
public theorem makeLayK [CodeTheory] [DrumTheory] [LoomTheory] [ChoirTheory]
    [EngineTheory] : LayKTheory where
  issue hs ht ht' hG := by
    obtain ⟨h, hh, serves⟩ := CodeTheory.provision _ hs
    obtain ⟨t, p, hp⟩ := order hs hh ht
    obtain ⟨w, hw, service⟩ := serves t hp.ticket
    obtain ⟨d, hd, stock, meets⟩ := vinyl hs ht ht' hG hp hw
    refine ⟨_, stock, disc_reserve hd, hd.wf, fun e hb => ?_⟩
    exact reuse hd service meets e hb.valid.toStructural hb.discrepancy

end
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Fab.LayK.makeLayK

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.LayK
