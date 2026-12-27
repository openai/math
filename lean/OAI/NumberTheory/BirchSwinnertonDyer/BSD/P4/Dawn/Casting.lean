module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Parade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Ratchet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Pulley
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Maneuver.Circuit

/-!
# Casting the show

Wire compatibility and coherence on primitive deck states assemble a balanced circuit.
Low calibration and the constructions of Spotlight and Parade
yield the pair chain maps and the endpoints in the circuit.
Gluing, folding, and pulling back to the lyric terms conclude
the turn on those terms; strictness under obstruction-stage
assumptions follows via both cuts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat

namespace BSD.P4.Dawn.Show.Exposure.Clear
open BSD.P4.Maneuver BSD.P4.Snake

variable {T : Theme} {o : Pit} {D : Show T o} {e : D.Exposure} (h : e.Clear)

/-! ### Grid exteriority -/

abbrev bGrid : (o.merge T .ba).split.GridX D.B D.A D.BA.swap where
  pos := Fork.active T .ba
  neg := Fork.active' T .ba
  calmPos := fun _ hi => e.calm .b (.b hi)
  calmNeg := fun _ ha => e.calm .a (.a ha)
  v hi ha := e.film (.ba hi ha)
  edgePos hi hj lt ha := h.wire (.ba hi ha) (.ba hj ha) (.pos lt) (.baB lt)
  edgeNeg ha hb lt hi := h.wire' (.ba hi hb) (.ba hi ha) (.neg lt) (.baA lt)

abbrev lGrid : (o.merge T .al).split.flip.GridX D.L D.A D.AL where
  pos := Fork.active' T .al
  neg := Fork.active T .al
  calmPos := fun _ hx => e.calm .l (.l hx)
  calmNeg := fun _ ha => e.calm .a (.a ha)
  v hx ha := (e.film (.al ha hx)).flip
  edgePos hx hy lt ha := h.wire' (.al ha hx) (.al ha hy) (.pos lt) (.alL lt)
  edgeNeg ha hb lt hx := h.wire (.al hb hx) (.al ha hx) (.neg lt) (.alA lt)

/-! ### Triple spans

`top` compares the coevaluation span next to the left speaker
with the corresponding span in the triple.
`bottom` compares in the same way the evaluation span next to
the right speaker.
-/

abbrev top : (o.merge T .bal).split.UpX D.co D.L D.triple where
  pos := (Fork.active T .bal).sub T.B_BA
  neg := (Fork.active T .bal).sub T.A_BA
  arms := fun _ _ ha hi => Fork.active T .bal (T.A_BA ha) (T.B_BA hi) (T.trio.ab ha hi)
  calm := h.lGrid.calmPos
  cell hi ha := {
    active := Fork.active' T .bal
    calm := e.calm .ba (.ba' hi ha)
    v := fun hx => (e.film (.bal hi ha hx)).flip
    edge := fun hx hy lt => h.wire' (.bal hi ha hx) (.bal hi ha hy) (.pos lt) (.triL lt)
  }
  vac := {
    active := Fork.active' T .bal
    calm := e.calm .ba .vac
    v := fun hx => (e.film (.l hx)).flip
    edge := fun hx hy lt => h.wire' (.l hx) (.l hy) (.pos lt) (.pos lt)
  }
  edgePos hi hj lt ha hx := h.wire (.bal hi ha hx) (.bal hj ha hx) (.baB lt) (.triB lt)
  edgeNeg ha hb lt hi hx := h.wire (.bal hi hb hx) (.bal hi ha hx) (.baA lt) (.triA lt)
  edgeCo hi ha hx := h.wire (.l hx) (.bal hi ha hx) .eta .etaL

abbrev bottom : (o.merge T .bal').split.DownX D.B D.ev D.triple where
  pos := (Fork.active' T .bal').sub T.L_AL
  neg := (Fork.active' T .bal').sub T.A_AL
  arms := fun _ _ hx ha => Fork.active' T .bal' (T.L_AL hx) (T.A_AL ha) (T.trio.la hx ha)
  calm := h.bGrid.calmPos
  calmRow ha := fun _ hx => e.calm .al (.al' ha hx)
  v hi ha hx := e.film (.bal' hi ha hx)
  vac := {
    active := Fork.active T .bal'
    calm := e.calm .al .vac
    v := fun hi => e.film (.b hi)
    edge := fun hi hj lt => h.wire (.b hi) (.b hj) (.pos lt) (.pos lt)
  }
  edgeOut hi hj lt ha hx := h.wire (.bal' hi ha hx) (.bal' hj ha hx) (.pos lt) (.triB lt)
  edgePos hx hy lt hi ha := h.wire' (.bal' hi ha hx) (.bal' hi ha hy) (.alL lt) (.triL lt)
  edgeNeg ha hb lt hi hx := h.wire' (.bal' hi hb hx) (.bal' hi ha hx) (.alA lt) (.triA lt)
  edgeEv hi ha hx := h.wire' (.bal' hi ha hx) (.b hi) .ev .evB

/-! ### Balanced circuit -/

abbrev cast : (o.hall T).Circuit T.scene T.L T.A T.B where
  left := D.L
  neg := D.A
  right := D.B
  u := D.u
  w := D.w
  d := D.BA
  e := D.AL
  co := D.co
  ev := D.ev
  z := D.triple
  ba := h.bGrid
  ac := h.lGrid
  up := h.top
  dn := h.bottom

lemma balanced : h.cast.Balanced :=
  ⟨o.trail T, o.rigid_b T, o.rigid_a T, o.rigid_l T,
    fun _ _ _ hi ha hx => h.knot hi ha hx⟩

end BSD.P4.Dawn.Show.Exposure.Clear

namespace BSD.P4.Dawn.First
open BSD.P4.Maneuver BSD.P4.Snake
attribute [local instance] Abelian.hasFiniteBiproducts

variable {T : Theme} {o : Pit} {p : ℤ}
  {D : Show T o} {e : D.Exposure} {x : Lyrics T o.key p}
  (c : Calibration e x (Tuning.low T p)) (h : e.Clear)

/-! ### Seats and stamps -/

abbrev left : Seat (o.room .l) D.L p := ⟨x.left, c.wings.left⟩
abbrev right : Seat (o.room .b) D.B p := ⟨x.right, c.wings.right⟩
abbrev joint : Balcony (o.room .joint) D.Y p (d T) := ⟨x.joint, c.ends.joint, even_d T⟩
abbrev u : Ticket (o.room .ba) D.u (d T) := ⟨x.u, c.ends.u⟩
abbrev w : Ticket (o.room .al) D.w (d T) := ⟨x.w, c.ends.w⟩

abbrev back : Spoke (o.room .a) T p where
  Y := D.A
  back := x.back
  off := x.off
  coin a := (c.node a).neg

abbrev coeval :
    Paint (o.merge T .ba).forward (right c) (back c) h.bGrid where
  spot a := (Here.prev a.mem).ba
  coin a := (c.node a).ba
  cross a := (c.node a).right

abbrev eval :
    Paint (o.merge T .al).rev (left c) (back c) h.lGrid where
  spot a := (Here.prev a.mem).al
  coin a := (c.node a).al
  cross a := (c.node a).left

/-! ### Folding shadows and returning to lyrics -/

abbrev retune :
    Retune (o.pair .ba).cmp (o.pair .al).cmp
      x.right.curve x.back x.left.curve x.u x.w
      (right c).scene (fun n => (back c).model.X (d T-n)) (left c).scene
      ((u c).wick.lamp.X (d T)) ((w c).wick.lamp.X (d T)) where
  x := x.right.lamp _
  v := x.left.lamp _
  neg := (back c).key
  ba := (u c).light
  ac := (w c).light

abbrev initial :=
  Door.echo (o.merge T .bal).rev (left c) (u c) (joint c) x.r
abbrev terminal :=
  Door.echo (o.merge T .bal').forward (right c) (w c) (joint c) x.s

lemma opens_left :
    Door.Opens (o.merge T .bal).rev (left c) (u c) (joint c) x.r h.top.vac :=
  c.ends.left

lemma opens_right :
    Door.Opens (o.merge T .bal').forward (right c) (w c) (joint c) x.s h.bottom.vac :=
  c.ends.right

section Factors

variable
  (f : (u c).wick.lamp ⟶ (o.pair .ba).F.box (right c).scene (back c).model)
  (g : (o.pair .al).F.box (back c).model (left c).scene ⟶ (w c).wick.lamp)

abbrev round := fold (even_d T) (u c).wick.thin (w c).wick.thin f g

abbrev pull : x.factors := (retune c).pull (round c f g)

lemma fits : (retune c).Fits (pull c f g) (round c f g) :=
  (retune c).fits_pull _

lemma return_turns (r : (round c f g).Turns o.rot (initial c) (terminal c)) :
    x.Turns (pull c f g) :=
  (fits c f g).reflect_turns (y := x.joint.lamp _) o.coh
    (Door.tracks (o.merge T .bal).rev (left c) (u c) (joint c) x.r)
    (Door.tracks (o.merge T .bal').forward (right c) (w c) (joint c) x.s) r

lemma strict (hf : (coeval c h).Filed (o.merge T .ba) h.bGrid (u c) f)
    (hg : (eval c h).Tiled (o.merge T .al) h.lGrid (w c) g) :
    c.credits.Strict (pull c f g) where
  neg a b := (back c).settled a b ((fits c f g).δ _)
  co a := hf _ a _ ((fits c f g).η _)
  ev a := hg _ a _ ((fits c f g).e _)

end Factors

/-! ### Obstruction cuts -/

include h in
lemma aurora : D.AL.Aurora :=
  fun s _ t => (o.merge T .al).rev.exchange_qi ((h.lGrid.subPos s).subNeg t)

variable (p)

lemma co_cut (k : ∃ a, D.co.Stairs a) :
    UpCut (D.co.fwd.hom.app 0) (D.co.back.hom.app 0) D.BA.base.beam
      (D.BA.eddy (horizon T p) p) (d T) := by
  rw [show d T = horizon T p + p by unfold horizon; omega]
  obtain ⟨_,a⟩ := k
  exact a.up _ _

include h in
lemma ev_cut (k : ∃ b, D.ev.Stairs b) :
    DownCut (D.ev.back.hom.app 0) (D.ev.fwd.hom.app 0) D.AL.song
      (D.AL.swap.eddy (horizon T p) p) (d T) := by
  rw [show d T = horizon T p + p by unfold horizon; omega]
  obtain ⟨_,b⟩ := k
  exact b.down _ _ (aurora h)

variable {p}

/-! ### Assembly -/

include h in
theorem first (sound : D.Sound) :
    ∃ f, x.Turns f ∧
      ((∃ a, D.co.Stairs a) ∧ (∃ b, D.ev.Stairs b) → c.credits.Strict f) := by
  have := sound.co
  obtain ⟨f,f_up,f_strict⟩ := Paint.lift_up
    (G := D.BA.swap) (s := right c) (w := back c)
    (o.merge T .ba) h.bGrid (u c) (coeval c h)
    (D.co.fwd.hom.app 0) (D.co.back.hom.app 0)
  have := sound.ev
  obtain ⟨g,g_down,g_strict⟩ := Paint.lift_down
    (G := D.AL) (s := left c) (w := back c)
    (o.merge T .al) h.lGrid (w c) (eval c h)
    (D.ev.back.hom.app 0) (D.ev.fwd.hom.app 0)
  refine ⟨pull c f g, return_turns c f g ?_, fun k => strict c h f g
    (f_strict (co_cut p k.1)) (g_strict (ev_cut p h k.2))⟩
  refine fold_turns o.rot (even_d T) (u c).wick.thin (w c).wick.thin f g ?_
  have L := Door.left (left c) (u c) (joint c)
    (o.merge T .bal) x.r h.top.vac h.top.calm (opens_left c h)
  have R := Door.right (right c) (w c) (joint c)
    (o.merge T .bal') x.s h.bottom.vac h.bottom.calm (opens_right c h)
  have := loft_upper (d T) (joint c).scene
  have := loft_projective (d T) (joint c).scene
  exact h.cast.glue sound.triple h.balanced
    (b := (right c).rise.tuple) (c := (left c).rise.tuple)
    (a := (back c).ribbon.launch) (y := (joint c).rise.tuple)
    (u := (u c).wick.shine) (w := (w c).wick.shine)
    f_up g_down L R

end BSD.P4.Dawn.First

end OAI.NumberTheory.BirchSwinnertonDyer
