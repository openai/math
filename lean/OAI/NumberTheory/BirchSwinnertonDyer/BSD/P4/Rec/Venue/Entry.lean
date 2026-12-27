module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Yaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Sentry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Venue

/-! # Propagation on primitive star operations -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive


namespace BSD.P4.Rec
open Rect Rope P3.Paired Shore SharedCat

variable {C : Type*} [Category.{1} C] [Abelian C]

namespace Venue

attribute [local instance_reducible] IP.const PIP.const Pro.const Lens.nominal P2.Box.base

variable (E : Venue C)

open P3.Stars

abbrev buoy (a : Test P₀) := E.B.inlet.star a
abbrev mount := E.B.inlet.stars ⋙ E.moon
abbrev pick (a) : Scan (E.blue.sys.obj a) (E.mount.obj a) :=
  E.wakeScan (E.buoy a)
abbrev boil := E.L.ping E.weak E.S
abbrev cup (n) : Scan (E.blue.X.R n) (E.boil n).panel.Germ :=
  E.L.test E.weak E.S 0 n

variable {a b : Test P₀}

lemma boil_ok (n) :
    Calibrated (E.boil n) (E.L.pilot n) :=
  sonar_calibrated _ _ _

lemma exact_give (n i) :
    (E.pick _).Exact (E.cup n) (E.blue.line.give n i) :=
  (E.calibrated (E.buoy _)).exact (E.boil_ok n) (E.B.legal_give D₀ E.Y i)
    (E.B.give_in D₀ E.Y i) 0

lemma exact_take (n i) :
    (E.cup n).Exact (E.pick _) (E.blue.line.take n i) :=
  (E.boil_ok n).exact (E.calibrated (E.buoy _)) (E.B.legal_take D₀ E.Y i)
    (E.B.take_in D₀ E.Y i) 0

lemma exact_arr (h : a ≤ b) (c : a.center = b.center) :
    (E.pick a).Exact (E.pick b) (E.blue.sys.arr h) := by
  apply Flange.exact_of_gain
  have hc := (show Elem (E.buoy a) (E.buoy b) from
    ⟨(E.B.inlet.star_le_star).mpr h, congrArg E.B.axis c⟩)
  have hg := E.through_pass (s:=E.buoy a) (t:=E.buoy b)
    (show (0:ℝ) ≤ 0 from le_rfl) le_rfl hc.le
    (fun i _ => hc.pass (by simp))
  rw [max_self, add_zero] at hg
  exact hg

lemma exact_direct {j} (h : a.Direct b j) :
    (E.pick b).Exact (E.pick a) (E.blue.sys.direct h) :=
  (E.calibrated (E.buoy b)).exact (E.calibrated (E.buoy a))
    (E.B.legal_cRemove E.Y E.B.rudder ((h.cover rfl).rename (E.B.toStars (short P₀))))
    ((E.B.rrope E.p.guard E.y.good).direct h).mem 0

lemma exact_branch {j r k} (h : a.Branch b j r k) :
    (E.pick b).Exact (E.pick a) (E.blue.sys.branch h) :=
  (E.calibrated (E.buoy b)).exact (E.calibrated (E.buoy a))
    (E.B.legal_cRemove E.Y E.B.rudder ((h.cover rfl).rename (E.B.toStars (short P₀))))
    ((E.B.rrope E.p.guard E.y.good).branch h).mem 0


abbrev roamer := E.B.rrope E.p.guard E.y.good
abbrev here (a) := E.B.rim_here (E.buoy a)

abbrev shutter (a : Test P₀) (s : Set (ℕ → ℝ)) (i : Slab) :=
  (E.B.back.stile E.Y (E.here a) i).cut (renameSector E.B.axis s)

/-- Sector action on the interest intervals is just the shutter. -/
lemma through_shutter (a : Test P₀) (s : Set (ℕ → ℝ)) (i) :
    (E.roamer.cut a s).mem.merMap E.weak ≫ E.read (E.buoy a) i =
      E.read (E.buoy a) i ≫ (mist E.weak).map (E.shutter a s i) := by
  rw [E.read_wave]
  let x := E.B.back.radio E.Y (E.here a) i
  exact (x.square x E.weak E.S _ _ (E.B.back.listen_cut E.Y (E.here a) i)).symm

@[reassoc] lemma through_cut (a : Test P₀) (s : Set (ℕ → ℝ)) (i) :
    E.blue.sys.cut a s ≫ (E.horn (E.buoy a)).vRead i =
      (E.horn (E.buoy a)).vRead i ≫ E.ice.map (E.shutter a s i) :=
  (Pro.const.map_comp _ _).symm.trans
    ((congrArg _ (E.through_shutter a s i)).trans (Pro.const.map_comp _ _))

lemma exact_cut {s} (_h : IsSector a.face s) :
    (E.pick a).Exact (E.pick a) (E.blue.sys.cut a s) :=
  (E.horn (E.buoy a)).exact _ (f:=(E.roamer.cut a s).mem.merMap E.weak) _
    fun i => ⟨_, E.through_shutter a s i⟩

lemma exact_inv {s} (h : a.Clip b s) :
    (E.pick b).Exact (E.pick a) (E.blue.sys.inv h) := by
  refine (E.horn (E.buoy b)).exact (E.horn (E.buoy a))
    (f:=(E.roamer.inv h).mem.merMap E.weak) _ (fun i => ?_)
  have k := E.B.rock_clip (h.rename (E.B.toStars (short P₀)))
  refine ⟨(mist E.weak).map (E.B.back.unclipStep E.Y (E.here a) (E.here b) i k), ?_⟩
  change _ ≫ E.read (E.buoy a) i = E.read (E.buoy b) i ≫ _
  rw [E.read_wave, E.read_wave]
  exact ((E.B.back.radio E.Y (E.here b) i).square (E.B.back.radio E.Y (E.here a) i)
    E.weak E.S _ _ (E.B.back.listen_unclip E.Y (E.here a) (E.here b) i k)).symm

lemma exact_step (e : Rope.Step P₀ a b) (c : a.center = b.center) :
    (E.pick a).Exact (E.pick b) (E.blue.sys.step e) := by
  cases e with
  | arr h => exact E.exact_arr h c
  | cut _ h => exact E.exact_cut h
  | inv _ h => exact E.exact_inv h
  | direct _ h => exact E.exact_direct h
  | branch _ _ _ h => exact E.exact_branch h

lemma buoy_thin {z S} (H : ∀ w ∈ S, High w z) (h : a.Windows S) :
    Thin (E.buoy a) z := by
  apply thin_of_high
  intro j hj
  obtain ⟨i,hi,rfl⟩ := a.val.exists_of_rename_leaf E.B.axis hj
  change High ((a.val.rename E.B.axis).wind _ ()) z
  rw [Aster.rename_wind]
  exact H _ (h i hi)

lemma diff_step (e : Rope.Step P₀ a b) (n : a.center ≠ b.center) :
    ∃ h, e = .arr h := by
  cases e with
  | arr h => exact ⟨_,rfl⟩
  | cut _ _ => contradiction
  | inv _ h => exact (n h.center.symm).elim
  | direct _ h => exact (n h.center).elim
  | branch _ _ _ h => exact (n h.center).elim

abbrev gape (s : E.B.Rim) (I) : E.vod.obj s ⟶
    (mist E.weak).obj ((cabinAQ E.B.R).obj (E.B.back.step E.Y s I)) :=
  E.read s I

abbrev rotor (a : Test P₀) (u : Set (ℕ → ℝ)) : E.vod.obj (E.buoy a) ⟶ E.vod.obj (E.buoy a) :=
  (E.roamer.cut a u).mem.merMap E.weak

lemma rotor_gape (a : Test P₀) (u i) :
    E.rotor a u ≫ E.gape (E.buoy a) i =
      E.gape (E.buoy a) i ≫ (mist E.weak).map (E.shutter a u i) :=
  E.through_shutter a u i

lemma wake_turn {s t : E.B.Rim} {I J} (h : Pass s t I J) :
    E.vod.map (homOfLE h.le) ≫ E.gape t J =
      E.gape s I ≫ (mist E.weak).map ((cabinAQ E.B.R).map (E.B.back.turn E.Y h)) :=
  (E.ghost.turn (s:=s) (t:=t) h).symm

lemma wake_self {s : E.B.Rim} {I J} (h : I ≤ J) :
    E.gape s I ≫ (mist E.weak).map ((cabinAQ E.B.R).map (E.B.back.turn E.Y (.self s h))) =
      E.gape s J := by
  rw [← E.wake_turn (s:=s) (t:=s) (.self s h)]
  change E.vod.map (𝟙 s) ≫ E.gape s J = _
  rw [CategoryTheory.Functor.map_id,id_comp]

lemma move_gain (e : Rope.Step P₀ a b)
    (c : a.center ≠ b.center) {z} (hz : 0 ≤ z)
    (ha : Thin (E.buoy a) z) (hb : Thin (E.buoy b) z)
    {u} (hu : IsSector b.face u)
    {d D} (dd : e.lo ≤ d) (hd : d ≤ D) (dh : e.hi ≤ D)
    (sector : ∀ t ∈ u, t a.center - t b.center ∈ e.advances → d ≤ t a.center - t b.center) :
    (E.pick a).Gain (E.pick b) (E.blue.sys.step e ≫ E.blue.sys.cut b u)
      (z + 1 + max 0 D) d D := by
  obtain ⟨l,rfl⟩ := diff_step e c
  let e := Rope.Step.arr l
  have w := (E.B.inlet.star_le_star).mpr l
  have x : E.blue.sys.step e = E.rimMap (s:=E.buoy a) (t:=E.buoy b) w := rfl
  have y : E.blue.sys.cut b u = Pro.const.map (E.rotor b u) := rfl
  rewrite [x,y,rimMap,← Functor.map_comp]
  refine Flange.gain (E.horn (E.buoy a)) (E.horn (E.buoy b)) hd
    (by linarith [le_max_right (0:ℝ) D]) (by linarith [le_max_left (0:ℝ) D]) _
    (fun i hi _ => ?_)
  let K : Slab := ⟨i.lo - D - 1, i.hi - e.lo + 1⟩
  have n : (E.buoy a).val.root ≠ (E.buoy b).val.root := E.B.axis.injective.ne c
  have h : Pass (E.buoy a) (E.buoy b) K i := by
    refine ⟨w,fun x => (n x).elim, fun _ => ⟨ha.mono ?_,hb.mono ?_,?_⟩⟩
    · dsimp [K]; linarith [le_max_right (0:ℝ) D]
    · linarith [le_max_left (0:ℝ) D]
    · change Room ((b.val.rename E.B.axis).wind (E.B.axis a.center) ()) _ _
      rw [Aster.rename_wind]
      intro x hx
      obtain ⟨j,k⟩ := e.closure_advances_subset (show x ∈ _ from by rw [e.advances_of_ne c]; exact hx)
      dsimp [K]
      constructor <;> linarith
  have k : K ≤ ⟨i.lo-D,i.hi-d⟩ := by constructor <;> dsimp [K] <;> linarith
  have y := E.B.back.yaw E.Y (E.here a) (E.here b) h n k (hu.rename E.B.axis) (by
    intro t ht m
    obtain ⟨⟨⟩,v⟩ := ht _ ⟨w.1 (E.buoy a).val.root_mem,n⟩
    change 0 < (b.val.rename E.B.axis).wind (E.B.axis a.center) () _ at v
    rw [Aster.rename_wind] at v
    have adv : t (E.B.axis a.center) - t (E.B.axis b.center) ∈ e.advances := by
      rw [e.advances_of_ne c]; exact v.ne'
    exact ⟨sector _ m adv,(e.advances_subset adv).2.trans dh⟩)
  obtain ⟨f,eq⟩ := y
  refine ⟨(mist E.weak).map f,?_⟩
  change (E.vod.map (homOfLE w) ≫ E.rotor b u) ≫ E.gape (E.buoy b) i =
    E.gape (E.buoy a) _ ≫ (mist E.weak).map f
  rewrite [assoc, E.rotor_gape b u, ← assoc,
    E.wake_turn (s:=E.buoy a) (t:=E.buoy b) h, assoc, ← Functor.map_comp]
  unfold shutter
  rw [eq,Functor.map_comp, ← assoc, E.wake_self (s:=E.buoy a) k]

lemma even_gain (e : Rope.Step P₀ a b) {z} (hz : 0 ≤ z)
    (ha : Thin (E.buoy a) z) (hb : Thin (E.buoy b) z) :
    (E.pick a).Gain (E.pick b) (E.blue.sys.step e)
      (z + 1 + max 0 e.hi) e.lo e.hi := by
  by_cases c : a.center = b.center
  · rw [e.lo_eq_zero c,e.hi_eq_zero c]
    exact E.exact_step e c _
  rw [← comp_id (E.blue.sys.step e), ← E.blue.law.cut_univ b]
  exact E.move_gain e c hz ha hb .univ le_rfl e.lo_le_hi le_rfl
    (fun _ _ h => (e.advances_subset h).1)

lemma watched_gain (e : Rope.Step P₀ a b) {z} (hz : 0 ≤ z)
    (ha : Thin (E.buoy a) z) (hb : Thin (E.buoy b) z) :
    (E.pick a).Gain (E.pick b) (E.blue.sys.step e ≫ E.blue.sys.watch b)
      (z + 1 + max 0 e.hi) (max 0 e.lo) (max 0 e.hi) := by
  have sec : IsSector b.face b.watch := Relay.sector_chamber ..
  by_cases c : a.center = b.center
  · rw [e.lo_eq_zero c,e.hi_eq_zero c,max_self]
    exact (E.exact_step e c _).comp_exact (E.exact_cut sec)
  obtain ⟨l,_⟩ := diff_step e c
  have z := E.move_gain e c hz ha hb sec (le_max_right 0 _)
    (max_le_max le_rfl e.lo_le_hi) (le_max_right ..)
    (fun _ t h => max_le (sub_nonneg.mpr (t.2 _ (l.1 a.mem)).le) (e.advances_subset h).1)
  rwa [← max_assoc, max_self] at z

lemma sentinel {z S} (hz : 0 ≤ z) (H : ∀ w ∈ S, High w z) :
    Sentinel E.pick S (z+1) where
  post := Rope.step_watch E.blue.F (E.B.pipe_epic E.weak _ _)
  step e ha hb := E.even_gain e hz (E.buoy_thin H ha) (E.buoy_thin H hb)
  watch e ha hb := E.watched_gain e hz (E.buoy_thin H ha) (E.buoy_thin H hb)

open Filter in
lemma mobile (e : Rope.Step P₀ a b) :
    (E.pick a).Mobile (E.pick b) (E.blue.sys.step e) := by
  obtain ⟨z,h,m,n⟩ :=
    ((eventually_ge_atTop 0).and ((eventually_thin (E.buoy a)).and
      (eventually_thin (E.buoy b)))).exists
  exact ⟨_,_,_,E.even_gain e h m n⟩

@[instance_reducible] def kit : Kit E.blue.sys E.mount.obj where
  arr h := E.mount.map (homOfLE h)
  star := E.pick
  arr_link {a b} h :=
    E.link_rim (s:=E.buoy a) (t:=E.buoy b) ((E.B.inlet.star_le_star).mpr h)
      (E.mobile (.arr h))
  step := E.mobile

@[instance_reducible] def plan : E.kit.transfer.Plan E.blue.line
    (fun n => (E.boil n).panel.Germ) where
  lane := E.cup
  give _ _ := (E.exact_give _ _).mobile
  take _ _ := (E.exact_take _ _).mobile

lemma germ_law : E.kit.germSys.Laws :=
  E.kit.transfer.laws E.blue.law

@[instance_reducible] def pier : Renaming (short P₀) E.p.cfg.Ok where
  e := E.B.inlet.e
  valid _ h := E.B.rim_le E.p _ (E.B.inlet.valid h)

lemma pier_axes : Rope.base.axes = E.pier.e ⁻¹' Rect.base.axes := rfl

/-- Germ face complex, restricted to the recurrence windows. -/
@[instance_reducible] def white : Expansion E.germ_law where
  diagram := E.B.along ⋙ E.raw.K.diagram
  proj a h := E.raw.K.proj (E.pier.star a) (Finset.map_subset_map.mpr h)
  __ := E.raw.K.rename E.pier (domain _) E.p.cfg.stage.domain E.pier_axes
    E.raw.k_tests.toSubdivision

lemma white_epic : E.white.Epic := by
  apply Expansion.epic_of_epic
  intro a b h
  exact E.raw.k_tests.regular.epic (E.pier.stars.map (homOfLE h.le))
    (congrArg (Finset.map E.pier.e) h.face) (congrArg E.pier.e h.center)

lemma white_ok : (program P₀).Correct E.white := program_correct E.white E.white_epic

/-- Applying Rope to Step germs. -/
@[instance_reducible] def silver : World (program P₀) (PIP C) where
  sys := E.kit.germSys
  law := E.germ_law
  F := E.white
  X := E.white_ok.sound.pair (E.plan.route.fits E.blue.realizes.fits)
  line := E.plan.lines
  realizes := E.white_ok.sound.realizes (E.plan.route.fits E.blue.realizes.fits)
  x := std _
  ok := E.white_ok

@[instance_reducible] def scope : Scope r₀ E.blue E.silver where
  tr := E.kit.transfer
  route := E.plan.route
  sums := std _
  high _ := IdemSplit.choose (Trim.tail_tail _ le_rfl)
  clear := by
    obtain ⟨S,c,_,f,h⟩ := raised.quality
    exact ⟨S, jetty, ⟨⟨c,f⟩, E.sentinel jetty_pos.le h, E.blue.law,
      E.blue.ok.sound.supports, E.exact_give, E.exact_take⟩, by radii₀⟩
  base := P₀.T_eq
  shrink := E.exact_arr _ (P₀.cellShrink (Nat.zero_le 1) 1 first).center

end Venue
end BSD.P4.Rec

end OAI.NumberTheory.BirchSwinnertonDyer
