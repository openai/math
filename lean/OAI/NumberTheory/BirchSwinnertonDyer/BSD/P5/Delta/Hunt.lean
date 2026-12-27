module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.LocalSystem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Bell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Setting.SeatTrack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Clock.Dial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Range
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Trial
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Withdrawal

/-!
# Analytic installation

Here is where the two constructions meet. On sharp pinned venues
of any given `Setting`, its actual arithmetic deck installs over
the flag-valued kernel system of every invariant datum.

* Underlying Ban-valued view reads from the archive, with clocks
  twisting steps.
* Deck agrees with the archive on bands between 0 and the venue rim
  (sharp sectors). Clock bits lift to flags via supported deck cuts;
  step lifts are therefore clock-twisted as well.
* Hence on any arithmetic handle extending the deck we get
  `Tempo` and a `Source` for the analytic comparison.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
open _root_.CategoryTheory CategoryTheory P3.Vol Depth FlagBan P4 Invariant Shore OpenPort

namespace Setting
variable (s : Setting)

abbrev harbor := home s.B s.S s.hs
abbrev aboard : Entries s.S := ⟨s.Y,s.hy⟩
abbrev act (a : s.J) : s.aboard ⟶ s.aboard :=
  ObjectProperty.homMk (ObjectProperty.homMk a)

/-- Tag a deck object at depth zero. -/
abbrev tag (X : s.SA) : L s.R :=
  (RCat.core _ _).obj (SWallet.back X).raw

abbrev unflagged : s.SA ⥤ PropCat (Ban ℝ s.R.sat) :=
  s.report ⋙ Wallet.bill s.W ⋙ s.W.bandArch

theorem deck_ink {X Y : s.SA} (f : X ⟶ Y) :
    Ink s.B.toContext (s.tag X) (s.tag Y) (s.unflagged.map f) :=
  ink_band f.hom.raw_over

variable (d : Datum s.B)

theorem deck_pres {X Y : s.SA} (f : X ⟶ Y) :
    PropPres (slot d (s.tag X)) (slot d (s.tag Y)) (s.unflagged.map f) :=
  fun i j => d.raw_pres_of_corner_mem (s.deck_ink f i j)

/-- Actual static installation, in flags. -/
@[instance_reducible]
def G : s.SA ⥤ PropCat (FlagBan ℝ s.R.sat) where
  obj X := slot d (s.tag X)
  map f := (s.deck_pres d f).lift
  map_id X := by
    apply (propU ℝ s.R.sat).map_injective
    rw [(propU ℝ s.R.sat).map_id]
    exact s.unflagged.map_id X
  map_comp f g := by
    apply (propU ℝ s.R.sat).map_injective
    rw [(propU ℝ s.R.sat).map_comp]
    exact s.unflagged.map_comp f g

instance : (s.G d).Additive where
  map_add {X Y f g} := by
    apply (propU ℝ s.R.sat).map_injective
    rw [(propU ℝ s.R.sat).map_add]
    exact s.unflagged.map_add

lemma cast_U {X Y : s.SA} (f : X ⟶ Y) :
    (pmU ℝ s.R.sat).map ((castStatic (s.G d)).map f) =
      (castStatic s.unflagged).map f :=
  (U_preserves ℝ s.R.sat).pmoment_static_map ((s.G d).map f)

abbrev liftK (a) := wetK d s.S s.hs s.p s.aboard a
abbrev liftStep {a b} (e : s.harbor.Step a b) := wetStep d s.S s.hs s.hp s.aboard e
abbrev liftCoeff (i : s.J) (a : s.harbor.Test) : s.liftK d a ⟶ s.liftK d a :=
  ((pmKCoeff_ink s.harbor s.hp (s.act i) a).pres d).lift

end Setting

attribute [local irreducible] FlagBan.instPreadditive

variable {s : Setting} (d : Datum s.B)

namespace Venue

variable {S T : Venue s.k}

abbrev star (S : Venue s.k) := s.seating.star S

/-- Static archival reading from the Shore formula. -/
lemma Sounds.static {f : S.quay ⟶ T.quay} {g : S.star ⟶ T.star} (h : Sounds f (s.report.map g)) :
    archBMap h.lower h.upper = s.unflagged.map g :=
  congrArg s.W.bandArch.map h.eq

lemma Sounds.wet {f : S.quay ⟶ T.quay} {g : S.star ⟶ T.star} (h : Sounds f (s.report.map g)) :
    (mist s.R).map (archBMap h.lower h.upper) = (castStatic s.unflagged).map g :=
  congrArg (mist s.R).map h.static

abbrev Short.gaze (h : S.Short) : s.harbor.Test :=
  ⟨S.toAster,(s.C.stars_valid _).mpr S.live,h⟩

abbrev signal (S : Venue s.k) := (s.G d).obj S.star

abbrev tone (h : S.Short) (b : h.gaze.Socket) : Clock (s.unflagged.obj S.star) :=
  s.harbor.pageClock s.Y (s.harbor.shortAt_of_out s.hp h.gaze) b 0 S.rim

lemma tone_bit (h : S.Short) (b : h.gaze.Socket) (n) :
    ((tone h b).bits.bit n).asHom = s.unflagged.map (s.seating.cut S (b.stripe n)) :=
  (s.harbor.pageClock_bit s.Y (s.harbor.shortAt_of_out s.hp h.gaze) b 0 S.rim n).trans
    (sound_cut h _).static

/-- Clock on the finite-prefix p band, lifted. -/
abbrev dial (h : S.Short) (b : h.gaze.Socket) : Clock (signal d S) :=
  Clock.hoist (tone h b) (fun n => (s.G d).map (s.seating.cut S (b.stripe n))) (tone_bit h b)

private lemma hoist_U {P : BSD.Probe} [P.Saturated] {X : PropCat (FlagBan ℝ P)}
    {y : Clock ((propU ℝ P).obj X)} {f : ℕ → (X ⟶ X)}
    (e : ∀ n, (y.bits.bit n).asHom = (propU ℝ P).map (f n)) :
    (pmU ℝ P).map (Clock.hoist y f e).exp = y.exp :=
  (Clock.exp_U _ _ rfl e).symm

lemma dial_exp (h : S.Short) (b : h.gaze.Socket) :
    (pmU ℝ s.R.sat).map (dial d h b).exp = (tone h b).exp :=
  hoist_U _

abbrev air (S : Venue s.k) := (castStatic (s.G d)).obj S.star
abbrev region (h : S.Short) := s.harbor.region s.hp s.aboard h.gaze

abbrev glimpse (h : S.Short) :
    (s.harbor.pmK s.hp s.aboard).obj h.gaze ⟶ (castStatic s.unflagged).obj S.star :=
  (region h).read S.rim

lemma view_ink (h : S.Short) :
    PMInk s.B.toContext (colK s.harbor s.p s.aboard h.gaze) (s.tag S.star)
      ((region h).read S.rim) :=
  (region_incl_ink s.harbor s.hp s.aboard h.gaze).comp (.staticMap (.litMap
    (bandProj_over s.B.toContext _ (frame_over _ _ _ _) _ _ _)))

lemma write_ink (h : S.Short) :
    PMInk s.B.toContext (s.tag S.star) (colK s.harbor s.p s.aboard h.gaze)
      ((region h).write S.rim) :=
  PMInk.comp (.staticMap (.litMap
    (bandIncl_over s.B.toContext _ (frame_over _ _ _ _) _ _ _)))
    (region_proj_ink s.harbor s.hp s.aboard h.gaze)

abbrev view (h : S.Short) : s.liftK d h.gaze ⟶ air d S :=
  ((view_ink h).pres d).lift

abbrev write (h : S.Short) : air d S ⟶ s.liftK d h.gaze :=
  ((write_ink h).pres d).lift

lemma write_view (h : S.Short) :
    write d h ≫ view d h = 𝟙 _ := by
  apply (pmU ℝ s.R.sat).map_injective
  rw [Functor.map_comp,(pmU ℝ s.R.sat).map_id]
  exact (region h).write_read S.rim

namespace Strike
variable (t : S.Strike T)

/-- Corresponding pond step. -/
abbrev motion : s.harbor.Step t.turn.source.gaze t.turn.target.gaze :=
  .arr t.turn.le

/-- Twisted step of the analytic ledger. -/
def peal : air d S ⟶ air d T :=
  (castStatic (s.G d)).map (s.seating.step t) ≫ (dial d t.turn.target t.motion.socket).exp

lemma square_unflagged :
    (s.harbor.pmK s.hp s.aboard).step t.motion ≫ glimpse t.turn.target =
    glimpse t.turn.source ≫
      (castStatic s.unflagged).map (s.seating.step t) ≫ (tone t.turn.target t.motion.socket).exp := by
  have h : Sounds (S:=S) (T:=T) ((s.harbor.bare s.Y).step t.motion :)
      (s.report.map (s.seating.step t)) := sound_strike t
  exact (s.harbor.region_step s.hp s.aboard (e := t.motion) h.upper t.motion.socket rfl).trans
    (congrArg (fun x : (castStatic s.unflagged).obj S.star ⟶ (castStatic s.unflagged).obj T.star =>
      glimpse t.turn.source ≫ x ≫ (tone t.turn.target t.motion.socket).exp) h.wet)

lemma square :
    s.liftStep d t.motion ≫ view d t.turn.target =
    view d t.turn.source ≫ peal d t := by
  apply (pmU ℝ s.R.sat).map_injective
  rw [peal,Functor.map_comp,Functor.map_comp,Functor.map_comp,dial_exp,s.cast_U]
  exact t.square_unflagged

end Strike

lemma square_coeff (h : S.Short) (i : s.J) :
    s.liftCoeff d i h.gaze ≫ view d h =
    view d h ≫ (castStatic (s.G d)).map (s.seating.coeff i S) := by
  apply (pmU ℝ s.R.sat).map_injective
  rw [Functor.map_comp,Functor.map_comp,s.cast_U]
  have u : Sounds ((s.harbor.bares.map (s.act i).hom).app h.gaze)
      (s.report.map (s.seating.coeff i S)) := sound_coeff S i
  exact (s.harbor.region_coeff s.hp (s.act i) (a := h.gaze) u.upper).trans
    (congrArg ((region h).read S.rim ≫ ·) u.wet)

end Venue

namespace Setting

variable (s) (h : Handle s.seating)

abbrev steps : (h.ledger.map (castStatic (s.G d))).Steps :=
  fun _ _ t => Venue.Strike.peal d t

theorem tempo : Tempo (s.G d) h.ledger (s.steps d h) s.duty where
  budget := by
    refine fun {X Y} {f} e => (U_reflects ℝ s.R.sat).dWt ?_
    change s.W.tameΛ.GoodMap digitParam (fun n => s.rawBill.map (f n)) at e
    exact (s.W.visibleΛ.pwt (.const digitParam Label.basic)
      (.core (TameSys.AllObj.const_obj ..) (TameSys.AllObj.const_obj ..) e) :)
  step {S T} t := by
    change S.Strike T at t
    exact ⟨Venue.dial d t.turn.target t.motion.socket,
      ⟨fun e => t.motion.socket.fits _ e,fun _ => rfl⟩,
      rfl⟩

abbrev localTail := localLift d s.S s.hs s.hp s.aboard

/-- Local kernel system, with the finite-prefix lens. -/
abbrev station : Source (s.localTail d) (twirl (s.G d) h.ledger (s.steps d h)) s.track where
  renewable := local_renewable ..
  lens := {
    span := rfl
    read a n := Venue.view d (s.place_short a n)
    write a n := Venue.write d (s.place_short a n)
    split a n := Venue.write_view d (s.place_short a n)
    square _ _ _ t := (Venue.Strike.square d t).symm
  }
  prefix_eq a n := by
    apply prefix_pmU
    rw [Exposure.mark,Functor.map_comp]
    exact s.harbor.region_prefix s.hp s.aboard (s.place_short a n).gaze n

theorem station_compatible (i : s.J) :
    (s.station d h).Compatible ((h.op i).map (castStatic (s.G d)))
      (localCoeff d s.S s.hs s.hp (s.act i)) where
  respectful := local_respectful d s.S s.hs s.hp s.aboard (s.act i)
  read a n := Venue.square_coeff d (s.place_short a n) i

end Setting

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
