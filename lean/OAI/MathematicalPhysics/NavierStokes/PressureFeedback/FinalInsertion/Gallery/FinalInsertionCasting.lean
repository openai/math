module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Gallery.Lamp
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Cast.Floor
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.Helm.Roster
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Premium
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Gallery.Views
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VR.Sound


open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

namespace PressureFeedback.FinalInsertion.Gallery

open Analysis.AsymptoticField Set Filter MovingDomain Cadence NonlinearStack
open ChamberPackets.Cast (snapshot snapshot_jac snapshot_apply)
open BufferedCylinder (Day Hall)
open LaunchLabels (Address)
open ChamberPackets Inventory LayerGeneration View Cage
open scoped FastCol Matrix Matrix.Norms.Elementwise Topology

noncomputable section

/-!
## Still frames

Velocity agreement through any snapshot implies strain agreement
on the overlap — even without prior information on relabeling.
-/

section
variable [Scale] {T T' : Set 𝓡} {U : Set AsymptoticVector3}
  {Y Z : SupplementaryPaths.Motion} {t : 𝓡} {x : AsymptoticVector3}

/-- Transfer Eulerian quantities to the corresponding label. -/
theorem still_strain (m : MovingDomain.Move (T ×ˢ U) Y) (n : MovingDomain.Move (T' ×ˢ U) Z)
    (ht : t ∈ T) (ht' : t ∈ T') (sub : still U Y t ⊆ still U Z t) (hx : x ∈ U) :
    ∃ a ∈ U, MovingDomain.strainY Y (t, x) = MovingDomain.strainY Z (t, a) := by
  have reads : ∀ b ∈ U, MovingDomain.dot Y (t, b) = snapshot U Z t (Y (t, b)) := by
    intro b hb
    obtain ⟨a, ha, e⟩ := sub ⟨b, hb, rfl⟩
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    rw [← e₂, ← e₁, snapshot_apply n ht' ha]
  obtain ⟨a, ha, e⟩ := sub ⟨x, hx, rfl⟩
  refine ⟨a, ha, ?_⟩
  rw [← snapshot_jac m ht reads hx, ← (Prod.mk.inj e).1]
  exact snapshot_jac n ht' (fun _ hb => (snapshot_apply n ht' hb).symm) ha

/-- Positions through a static relabeling. Gives equal graphs. -/
theorem still_eq (m : MovingDomain.Move (T ×ˢ U) Y) (n : MovingDomain.Move (T' ×ˢ U) Z)
    (ht : t ∈ T) (ht' : t ∈ T') {f : AsymptoticVector3 → AsymptoticVector3} (perm : f '' U = U)
    (e : ∀ a ∈ U, ∀ᶠ s in 𝓝 t, Y (s, a) = Z (s, f a)) :
    still U Y t = still U Z t := by
  unfold still
  conv_rhs => rw [← perm, ← image_comp]
  apply image_congr
  intro a ha
  have hf : f a ∈ U := perm ▸ mem_image_of_mem f ha
  refine Prod.ext (e a ha).self_of_nhds ?_
  exact ((m.regAt (p := (t, a)) ⟨ht, ha⟩).dirDerivWithin_left 1).symm.trans
    ((MovingDomain.dirDerivWithin_congr (e a ha) 1).trans
      ((n.regAt (p := (t, f a)) ⟨ht', hf⟩).dirDerivWithin_left 1))

end

/-! ## Physical equations through the whole screen -/

section
variable [Scale]

section

variable {T : Set 𝓡} {U K : Set AsymptoticVector3} {τ : 𝓡} {g : AsymptoticVector3 → AsymptoticVector3}
  {P : AsymptoticVector3 → 𝓡} {Y : SupplementaryPaths.Motion}
    {H ω : 𝓡 → AsymptoticVector3 → AsymptoticVector3}

/-- Compact run vorticity and its physical transport equation. -/
theorem physical (h : SupplementaryPaths.LaunchedMotion T U K τ g P Y H 0)
    (shade : ∀ t ∈ T, ω t = MovingDomain.freeze
      (MovingDomain.bodyCurl (T ×ˢ U) Y (MovingDomain.dot Y)) t) :
    RegularOn (Function.uncurry ω) (T ×ˢ univ) ∧
    ∀ t ∈ T, ∀ v, (∀ x ∈ U, MovingDomain.dot Y (t, x) = v (Y (t, x))) → Driven ω t v := by
  let w := Function.uncurry ω
  have m := h.euler.move
  have inset := Inlage.prod h.time h.op h.inset
  have agrees : EqOn w (MovingDomain.bodyCurl (T ×ˢ U) Y (MovingDomain.dot Y)) (T ×ˢ univ) :=
    fun p hp => congrFun (shade p.1 hp.1) p.2
  have reg : RegularOn w (T ×ˢ univ) :=
    (h.euler.lading_body inset).reg.congr agrees
  refine ⟨reg, ?_⟩
  intro t ht v hv
  constructor
  · rw [shade t ht]
    exact h.euler.div_body t
  intro x
  have op := (h.time.isOpen.prod isOpen_univ).mem_nhds (x := (t, x)) ⟨ht, trivial⟩
  have r := reg.regAt op
  have split : dirDerivWithin univ 1 (ω · x) t + dirDerivWithin univ (v x) (ω t) x =
      dirDerivWithin univ (1, v x) w (t, x) :=
    (congrArg₂ _ (r.dirDerivWithin_left 1) (r.dirDerivWithin_right (v x))).trans
      (by rw [← dirDerivWithin_add_dir]; simp)
  rw [split, ← jacobianWithin_mulVec]
  by_cases mem : (t, x) ∈ MovingDomain.along Y '' (T ×ˢ U)
  · obtain ⟨⟨s, a⟩, ha, e⟩ := mem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have path : (fun q => w (MovingDomain.along Y q)) =ᶠ[𝓝 (s, a)] MovingDomain.curlY Y
      (MovingDomain.dot Y) := by
      filter_upwards [m.nhds ha] with q hq
      exact (agrees (show MovingDomain.along Y q ∈ _ from ⟨hq.1, trivial⟩)).trans (m.put_apply hq)
    have field : ω s (Y (s, a)) = MovingDomain.curlY Y (MovingDomain.dot Y) (s, a) := path.eq_of_nhds
    have d := MovingDomain.dirDerivWithin_congr path (1, 0)
    have rr : RegularAt w (MovingDomain.along Y (s, a)) := r
    rw [rr.cdr.dirDerivWithin_after (m.regAt ha).along.cdr,
      MovingDomain.dirDerivWithin_along (m.regAt ha)] at d
    rw [← hv a ha.2, snapshot_jac m ht hv ha.2, field]
    exact d.trans ((h.euler.vorticity ha).trans (by
      rw [show MovingDomain.curlY Y 0 (s, a) = 0 from MovingDomain.curlY_const 0, add_zero]))
  · have e : w =ᶠ[𝓝 (t, x)] 0 :=
      (agrees.eventuallyEq_of_mem op).trans (m.eventually_put_off inset h.euler.inside ht mem)
    rw [MovingDomain.dirDerivWithin_congr e, show ω t x = 0 from e.eq_of_nhds, Matrix.mulVec_zero]
    exact dirDerivWithin_const ..

end

open Nominal Projector

section
wvariable Playing Review

theorem run (β : Ang) :
    SupplementaryPaths.Tour t2 0 arena pen tour.depart (picture.start β)
      (sleeve β) picture.pack 0 := by
  rw [sleeve_eq]
  exact (Playing.travel 0 β).journey.tour (Nat.zero_le _)

theorem dancers : Dancers where
  times := (run 0).time.isOpen
  place β := (run β).euler.move
  size ht hx β := (run β).size _ ⟨ht, hx⟩
  spin ht hx β := by
    rw [carried, Review.flux]
    exact (run β).cauchy ord_show _ ⟨ht, hx⟩

wvariable Footage

omit [Inventory] [Review] in
theorem ambient {t} (ht : t ∈ showTime) : weather t = picture.pack.shorter t2 0 t := by
  rw [weather, Footage.ideal]
  exact ((Playing.travel 0 0).journey.wake.zero ht).symm

theorem lead [GridOK] [Routes] : LeadIn where
  anchor := by
    intro x hx
    have ha := active_arena hx
    have self := (Playing.rolls 0).here (Nat.zero_le _) (show x ∈ _ from ⟨ha, hx.2⟩)
    rw [VV.Tour.rotor, ite_eq_left GridOK.v.pos] at self
    rw [← GridOK.timed₂.laws.start_zero]
    exact ((run 0).anchor ha).trans (congrArg (WindingPlacement.gate₂ 0) self)
  ambient ht he := by
    rw [ambient ht, (Playing.travel 0 0).journey.wake.prog (Nat.zero_le _) ⟨ht.2, he⟩,
      Routes.routes₂.play_zero]
    rfl

wvariable StageSet Sight Dancers

theorem sound : LiveSound := by
  have sh (t) (ht : t ∈ showTime) :
      Basin.ω t = MovingDomain.freeze
        (MovingDomain.bodyCurl (showTime ×ˢ arena) action (MovingDomain.dot action)) t := by
    rw [Sight.vortex_eq, vortex, StageSet.arena_eq, MovingDomain.freeze_bodyCurl,
      MovingDomain.fibre_prod_of_mem ht]
  obtain ⟨reg, st⟩ := physical (run 0) sh
  refine ⟨reg, ?_, ?_, ?_, st _⟩
  · intro t ht
    rw [Sight.vortex_eq, vortex, StageSet.arena_eq]
    exact fun _ nz => by_contra fun h => nz (MovingDomain.put_off h)
  · intro t x ht hx
    rw [sh t ht]
    exact ((Dancers.place 0).put_apply (p := (t, x)) ⟨ht, hx⟩).trans (Dancers.spin ht hx 0)
  · intro t x ht hx
    rw [Pi.add_apply, Pi.add_apply, ambient ht, Basin.wind, sh t ht,
      MovingDomain.freeze_bodyCurl]
    exact (run 0).euler.velo _ ⟨ht, hx⟩

end
end

public theorem perform : WStep
    (GridOK Routes Footage Playing StageSet Review Sight)
    (Dancers LiveSound : LeadIn) := by
  filter_upwards
  intros
  have : Dancers := dancers
  exact ⟨this, sound, lead⟩

/-! ## Prices unchanged by the last relabeling -/

section
open Nominal Cast.Runway
open VR (bill)

section

wvariable GridOK Cast.Runway

/-- Through the pivot one can always choose an extra-leg footprint.
Even on the V gate. -/
theorem early_patch {t} (ht : t ∈ showTime) (he : t ∈ (LaunchDepth.Track.toGate t2) nodeV) :
    ∃ i < nodeV, t ∈ VV.route.patch 0 i := by
  obtain ⟨i, -, hi, here, before⟩ := timed.cover_first (Nat.zero_le _) ht
  refine ⟨i, ?_, here⟩
  rcases hi.eq_or_lt with rfl | h
  · exact (before GridOK.v.pos he).elim
  · exact h

end

section
wvariable Dancers Playing Review Cast.Floor Cast.Runway

structure EncoreAt (β : Ang) (t : 𝓡) (U : Set 𝓡) (Z : SupplementaryPaths.Motion) : Prop where
  graph : still arena (sleeve β) t = still arena Z t
  time : t ∈ U
  prices {x} : x ∈ arena → ∃ a ∈ arena,
    MovingDomain.strainY (sleeve β) (t, x) = MovingDomain.strainY Z (t, a) ∧
      carried β t x = MovingDomain.curlY Z (MovingDomain.dot Z) (t, a)
  frame {x} : x ∈ active → y.F (t, x, β) = MovingDomain.frame Z (t, x)

theorem encore (β) {i} (hi : i ≤ nodeV) {t} (ht : t ∈ VV.route.patch 0 i)
    (p : MovingDomain.Move (VV.route.piece i ×ˢ arena) (picture.piece β i)) :
    EncoreAt β t (VV.route.piece i) (picture.piece β i) := by
  have f : t ∈ showTime := timed.patch_screen (Nat.zero_le _) hi ht
  have g := SupplementaryPaths.Roll.patch_piece ht
  have n := (VV.route.open_patch ..).isOpen.mem_nhds ht
  have graph := still_eq (Dancers.place β) p f g ((Playing.rolls 0).stays hi).image_eq
    fun x hx => mem_of_superset n fun _ hs => sleeve_patch hi hs hx β
  refine ⟨graph, g, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, e⟩ := still_strain (Dancers.place β) p f g graph.subset hx
    exact ⟨a, ha, e, (Dancers.spin f hx β).symm.trans (congrArg axial e)⟩
  · intro x hx
    exact MovingDomain.frame_congr ((sleeve_piece hi β).eventuallyEq_of_mem
      (prod_mem_nhds n (Cast.Floor.box.isOpen.mem_nhds hx)))

wvariable Footage

theorem tail (β) {t} (ht : t ∈ Ports.hours) (hs : t ∈ (LaunchDepth.Track.suffixBand t2) nodeV) :
    EncoreAt β t span (picture.station β) := by
  have e := encore β le_rfl ((Cast.Show.long.end_cut ⟨⟨ht, hs⟩, trivial⟩).1)
  rw [VV.route.station, Picture.piece, ite_eq_right (lt_irrefl _)] at e
  exact e (Footage.shows.run β).euler.move

wvariable Archive GridOK Depth₂ Bright

theorem early (β) {t} (ht : t ∈ showTime)
    (he : t ∈ (LaunchDepth.Track.toGate t2) nodeV) {x} (hx : x ∈ arena) :
    ‖MovingDomain.strainY (sleeve β) (t, x)‖ ≤ bill 305 ∧
    ‖carried β t x‖ ≤ bill 810 / mainDepth t ∧
    (x ∈ active → ‖Geo.bar (mainDepth t) (y.F (t, x, β))‖ ≤ bill 810) := by
  obtain ⟨i, hi, h⟩ := early_patch ht he
  have f := encore β hi.le h
  have u : VV.route.piece i = stint i := by rw [SupplementaryPaths.Roll.leg hi, stint, ite_eq_left hi]
  rw [u, Picture.piece, ite_eq_left hi] at f
  have a := f ((Archive.slices Footage.shows.spool.toRuns).hop hi.le β).euler.move
  have d : mainDepth t = d₂ true i t := by
    rcases (Nat.zero_le i).eq_or_lt with rfl | h0
    · rfl
    exact (Depth₂.line true).same h0.le (hi.le.trans GridOK.v.lt.le)
      (VV.route.patch_suffix h0 h)
  obtain ⟨z, hz, s, c⟩ := a.prices hx
  have pay := (Bright.price hi.le β (t, z) ⟨a.time, hz⟩).2
  rw [d, s, c]
  refine ⟨pay.1, pay.2, fun act => ?_⟩
  rw [a.frame act]
  exact (Bright.price hi.le β (t, x) ⟨a.time, hx⟩).1

wvariable Clear HarmonicTransfer.FarApart

theorem credits : Credits where
  same ht := (tail 0 ht.1 ht.2).graph
  strain {t x} ht hx β := by
    rcases timed.route.split nodeV t with he | hs
    · exact (early β ht he hx).1.trans (by tfast)
    · have e := tail β ht.1 hs
      obtain ⟨z, hz, s, -⟩ := e.prices hx
      rw [s]; exact Clear.speed β (t, z) ⟨e.time, hz⟩
  deep {t x} ht h hx β := by
    rcases timed.route.split nodeV t with he | hs
    · have d : bill 811 ≤ mainDepth t := GridOK.v.lo.trans
        ((Depth₂.line true).toGate (Nat.zero_le _) GridOK.v.lt.le he)
      exact (early β ht he hx).2.1.trans
        ((div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) d).trans (by tfast))
    · have e := tail β ht.1 hs
      obtain ⟨z, hz, -, c⟩ := e.prices hx
      rw [c]; exact Clear.deep β (t, z) ⟨e.time, hz⟩ h
  early ht he hx β := (early β ht he hx).2.1
  frame ht he hx β := (early β ht he (active_arena hx)).2.2 hx

end
end

public theorem reprise : WStep
    (HarmonicTransfer.FarApart GridOK Depth₂ Cast.Floor Cast.Runway Archive Footage Playing Review
      Bright Clear Dancers)
    (: Credits) := by
  filter_upwards
  intros
  exact credits

/-! ## On chamber times -/

open Real (exp)
open Guard (micro)
open VR (bill)

variable [Scale] [p : Params] {t : 𝓡} {x : AsymptoticVector3}

section
wvariable Inventory.OK

lemma sleeve_reg (ht : t ∈ ReelClock.span) (hx : x ∈ Ω) (β : Ang) :
    RegularAt y.Y (t, x, β) :=
  have r := OK.ready
  r.look.Y.reg.regAt ((VR.scope_open r.isOpen r.patch.isOpen).mem_nhds ⟨OK.inside ht, hx, trivial⟩)
end

wvariable GridOK

section
wvariable Hours

lemma systemic (ht : t ∈ late) :
    t ∈ Atlas.J ∧ t ∈ showTime ∧ t ∈ span ∧ t ∈ (LaunchDepth.Track.suffixBand t2) nodeV := by
  have h1 : t1.launch ≤ t := Hours.startB.le.trans ht.1
  have h2 : t2.gate nodeV ≤ t :=
    (V_lt_neck.trans (sub_lt_self _ (by norm_num))).le.trans h1
  have full := all_show ⟨(launch_lt_F.trans F_lt_V).le.trans h2, ht.2⟩
  have lo := (GridOK.timed₂.laws.start_lt GridOK.v.lt.le).le.trans h2
  exact ⟨⟨full.1, subset_thicken (Real.exp_pos _) (GridOK.timed₁.laws.start_zero.trans_le h1)⟩,
    full, ⟨full.1, subset_thicken (Real.exp_pos _) lo⟩, subset_thicken (Real.exp_pos _) h2⟩

section
wvariable Depth₁ HarmonicTransfer.FarApart

omit [Hours] [GridOK] [Act] [Encore] in
lemma slip_moat (t) : slip t ≤ moat t :=
  mul_le_of_le_one_right
    (div_nonneg (Real.exp_pos _).le (zero_le_one.trans (Depth₁.gear.one_le _))) (by tfast)

omit [Hours] in
lemma transit {a b c : AsymptoticVector3}
    (u : ‖a - b‖ ≤ exp (-p.B 823))
    (v : ‖b - c‖ ≤ (bill 305.1)⁻¹ / d₁ 0 t) :
    ‖a - c‖ ≤ slip t := by
  have low : 1 ≤ d₁ 0 t := Depth₁.gear.one_le _
  have high := (Depth₁.line.ceiling (Nat.zero_le _) t).trans_eq GridOK.top₁
  refine um_trans (u.trans ?_) (v.trans ?_) <;> trop [low, high]

wvariable Depth₂ Relay.Helm.Compared Atlas.Premium Candid

/-- Match the late patch before the last relabeling. -/
lemma match_late (ht : t ∈ late) (hx : x ∈ arena) :
    ‖Sites.Y (t, x) - ReferenceMotion.Plate.y 0 (t, x)‖ ≤ slip t ∧
      ‖MovingDomain.dot Sites.Y (t, x) - MovingDomain.dot
        (ReferenceMotion.Plate.y 0) (t, x)‖ ≤ slip t := by
  obtain ⟨j, _, s, _⟩ := systemic ht
  have legacy := Atlas.Premium.rough.legacy
  have d : Atlas.depth nodeV t = d₁ 0 t := Depth₂.late _ GridOK.v.lt.le j.2
  obtain ⟨a, b⟩ := Relay.Helm.Compared.sketch.near 0 (t, x) ⟨s, hx⟩
  rw [Candid.same]
  refine ⟨transit (a.trans (by tfast)) ?_, transit b ?_⟩
  · rw [← d]; exact legacy.close (t, x) ⟨s, hx⟩ j
  · rw [← d]; exact legacy.closeDot (t, x) ⟨s, hx⟩ j

end

wvariable Candid Credits

lemma still_sites (ht : t ∈ late) :
    still arena action t = still arena Sites.Y t := by
  obtain ⟨_, w, _, tail⟩ := systemic ht
  rw [Candid.same]
  exact Credits.same ⟨w.1, tail⟩

section
wvariable Sites.Spans

lemma through_sites (ht : t ∈ late) (hx : x ∈ arena) :
    action (t, x) ∈ hearth t := by
  obtain ⟨a, ha, e⟩ := (still_sites ht).subset ⟨x, hx, rfl⟩
  rw [← Sites.Spans.image ht]
  exact ⟨a, ha, (Prod.mk.inj e).1⟩
end

wvariable Depth₁ HarmonicTransfer.FarApart Depth₂
  Relay.Helm.Compared Atlas.Premium ReferenceMotion.Plate.Room
  Clear LiveSound Cast.Release

lemma spans : Sites.Spans := by
  have m : MovingDomain.Move (span ×ˢ arena) Sites.Y := Candid.same.symm ▸ Cast.Release.station 0
  have sub : late ⊆ span := fun _ h => (systemic h).2.2.1
  constructor
  · exact ⟨_, m.isOpen, prod_mono sub subset_rfl, m.reg⟩
  · intro t ht
    have g := m.slice t
    rw [MovingDomain.fibre_prod_of_mem (sub ht)] at g
    exact ReferenceMotion.Plate.Room.keep (Nat.zero_le _) (systemic ht).1 (by norm_num) _
      g.reg g.det (fun _ hx => (match_late ht hx).1.trans (slip_moat t))
  · rintro ⟨t, x⟩ ⟨ht, hx⟩
    have s := sub ht
    have c := Clear.look.cost (t, x, 0) ⟨s, hx, trivial⟩
    rw [Candid.same]
    exact ⟨ne_zero_of_eq_one c.jac, c.F, c.inverse.trans
      ((mul_le_mul_of_nonneg_left (Clear.look.depth t s).2 (Real.exp_pos _).le).trans (by tfast))⟩
  · rintro ⟨t, x⟩ ⟨ht, hx⟩
    obtain ⟨a, ha, e⟩ := (still_sites ht).symm.subset ⟨x, hx, rfl⟩
    obtain ⟨u, v⟩ := Prod.mk.inj e
    rw [← u, ← v]
    exact LiveSound.rides (systemic ht).2.1 ha
  · exact fun ht hx => ⟨_, hx, match_late ht hx⟩

end

wvariable Dancers StageSet Inventory.OK ReelClock.Scheduled
  Credits LiveSound Hours Candid Sites.Spans

lemma display : Display where
  smooth := ⟨_, Dancers.times, chamber_show, LiveSound.reg⟩
  compact := by
    refine ⟨_, Dancers.times, chamber_show, 1, ?_⟩
    intro t ht z high
    by_contra nz
    obtain ⟨_, hx, rfl⟩ := LiveSound.cover ht nz
    exact high.not_ge (Dancers.size ht hx 0)
  deep {t} ht hi z := by
    by_cases zero : Basin.ω t z = 0
    · rw [zero, norm_zero]
      exact (Real.exp_pos _).le
    have ht' := chamber_show ht
    obtain ⟨_, hx, rfl⟩ := LiveSound.cover ht' zero
    rw [MovingDomain.freeze, LiveSound.flux ht' hx]
    exact Credits.deep ht' hi hx 0
  covered ht := by
    rw [StageSet.arena_eq]
    exact LiveSound.cover (chamber_show ht)
  place {t x} ht hx := by
    have ha := StageSet.arena_eq.subset hx
    rcases le_total t onset with h | h
    · exact Or.inl ⟨h.trans Hours.parking.le, Dancers.size (chamber_show ht) ha 0⟩
    · exact Or.inr ⟨Hours.startB.le.trans h,
        through_sites ⟨h, ht.2.trans_eq ReelClock.Scheduled.finish⟩ ha⟩
  late_place ht hx := through_sites ht (StageSet.arena_eq.subset hx)
  rides ht hx :=
    have ha := StageSet.arena_eq.subset hx
    (seat_dot (sleeve_reg ht hx 0)).trans (LiveSound.rides (chamber_show ht) ha)
  steers ht v hv := LiveSound.steers (chamber_show ht) v fun x hx =>
    have ha := StageSet.arena_eq.symm.subset hx
    (seat_dot (sleeve_reg ht ha 0)).symm.trans (hv x ha)
  omega ht hx := LiveSound.flux (chamber_show ht) (StageSet.arena_eq.subset hx)
  small ht hx β := by
    have ha := StageSet.arena_eq.subset hx
    have h := chamber_show ht
    change ‖carried _ _ _‖ ≤ _
    rw [← Dancers.spin h ha β]
    exact (norm_axial_le _).trans (Credits.strain h ha β)
  speed {t x} ht hx β := by
    have ha := StageSet.arena_eq.subset hx
    rw [seat_frame_dot (sleeve_reg ht hx β)]
    exact Credits.strain (chamber_show ht) ha β

end

public theorem cast : WStep (HarmonicTransfer.FarApart GridOK Hours Depth₁ Depth₂
    ReelClock.Scheduled Clear Candid StageSet Inventory.OK
    Atlas.Premium Relay.Helm.Compared ReferenceMotion.Plate.Room
      Dancers LiveSound Credits Cast.Release)
    (Sites.Spans : Display) := by
  filter_upwards
  intros
  have : Sites.Spans := spans
  exact ⟨this, display⟩

end PressureFeedback.FinalInsertion.Gallery

end OAI.MathematicalPhysics.NavierStokes
