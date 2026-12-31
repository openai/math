module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.RigMOpticGraze
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic

open scoped Names

open_stabilization_methods

/-!
# Basic comparisons

The pair `Pairing` consists of a corrected flight and
a reference flight roughly close; this will also be
used on legs. Comparisons can be established from
either one of the flights, via `Live.launch`.
`Live.direct` handles the short and outer estimates
and the motion estimate on the fake.

Also here, we pay oscillation jet prices, with the
integrated enhancement in one case, and use this
to compare differentials.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.FilterAll
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Optic

open SmoothBranching.Bichar Branching.Billing SmoothBranching.Billing SmoothBranching.Rig.Zoom Branching.Ultra SmoothBranching.Ultra Filter Set SmoothBranching.Cyl SmoothBranching.EAlg Topology
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

section
variable {a t : Hy ℝ} {e : Hy Phase}

lemma Trail.event_cd {cap : Hy ℝ} {g : Hy Met}
    (j : Trail cap g a e t) (h : Arena cap g) (k : ℕ) :
    Ev (ContDiffAt ℝ k (event g a e) t) := by
  filter_upwards [j.cd h k] with i c
  have r := c.comp t (f := fun u => (a,e,u))
    (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
  exact scene.contDiff.contDiffAt.comp t (contDiffAt_id.prodMk r)

lemma Trail.event_deriv {cap : Hy ℝ} {g : Hy Met}
    (j : Trail cap g a e t) :
    Ev (HasDerivAt (event g a e) (tang (g (event g a e t)) (ray g a e t).2) t) := by
  filter_upwards [j.deriv] with i h
  exact scene.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk h)

lemma Station.disp {cap : Hy ℝ} {g : Hy Met}
    (h : Station cap g) (p : Trip cap g a e t) :
    ‖ray g a e t - e‖ ≲[mac] t-a := by
  have j := (p.routes h.arena false).route
  have k : ‖ray g a e t - ray g a e a‖ ≲[mac] t-a :=
    displacement j.derivs j.velocity (settles_unit fun _ hu => (h.easy (p.mark hu) false).val)
  simpa using k

end

section
open scoped SmoothBranching.Ultra.Grow

variable {s t : Hy ℝ} {e f : Hy Phase} {d : Hy Kit} {g : Hy Met} {cap B : Hy ℝ}

lemma Trail.of_window (w : Width B)
    (h : Ev (Through g (window d B) s e t)) : Trail d.cap g s e t :=
  ⟨h.mono (·.1), fun hu => Stage.of_window w (filter_all _ => (¡h).2 _ ¡hu)⟩

lemma Station.of_window (h : Station d.cap g) (w : Width B)
    (he : Ev (rad e.2 ∈ Icc B⁻¹ B)) (i : Ev (Through g (window d B) s e t)) :
    Trip d.cap g s e t :=
  h.trip (.of_window w i) (w.solid he)

lemma Trail.change (h : Trail cap g s e t) (he : Ev (f = e)) : Trail cap g s f t :=
  ⟨filter_all _ => by rw [¡he]; exact ¡(h.lives), fun hu =>
    (h.stage hu).congr (he.mono fun i => by rw [i])⟩

lemma Trip.change (h : Trip cap g s e t) (he : Ev (f = e)) : Trip cap g s f t :=
  ⟨h.toTrail.change he,fun hu => (h.solid hu).congr (he.mono fun i => by rw [i])⟩

variable [Zoom] [Depth] [Early] [Slow] [Deep]

-- Fixed throughout

set_option linter.unusedSectionVars false

lemma clear_rel {x : Hy (V 4)} {D : Hy ℝ}
    (hx : Solid x) (hp : Ev (0 ≤ D)) (hd : D ≲[mac] 1) (hc : Ev (clear d D x)) :
    D ≲[mac] d.rel r x := by
  by_cases m : d.rel r x ≺[mac] 1
  · obtain ⟨i,hi,j⟩ := site_near hx m
    have t : Ev (D ≤ ‖x-(d.vertex i).x‖) := filter_all _ => (¡hc) i ¡hi
    ugrow [hp,t,j]
  · ugrow [m,hd]

lemma clear_width {x : Hy (V 4)} (hx : Solid x) (w : Width B)
    (hc : Ev (clear d B⁻¹ x)) : d.rel r x ≐[mac] 1 := by
  ugrow [clear_rel hx (by ugrow [w.one]) (by ugrow [w.size]) hc, w.size, rel_tick d x]

end

namespace Strong

variable [Zoom] [Depth] [Early] [Slow] [Deep]

-- Fixed throughout

set_option linter.unusedSectionVars false

namespace Show

variable (P : Show)

abbrev start (a : ℝ) (e : Phase) := P.c.undress a e

abbrev path : Optic.Stream := fun a e => ray P.g a (P.start a e)

abbrev corrected : Optic.Stream := cRay P.g P.c

abbrev place (a : ℝ) (e : Phase) := event P.g a (P.start a e)

end Show

abbrev Stock.ref (s : Stock) := ray s.model

/-- A paired flight. On the working metric, start at the
**corrected** state e; on the model station, at f.
`P.path a e` is the resulting uncorrected state path. -/
structure Pairing (n : ℕ) (s : Hy Stock) (P : Hy Show)
    (a : Hy ℝ) (e f : Hy Phase) (t : Hy ℝ) : Prop where
  live : Live n s P
  trip : Trip s.d.cap P.g a (P.start a e) t
  model : Trip s.d.cap s.model a f t
  rough {u : Hy ℝ} : Stop a t u → ‖P.path a e u - s.ref a f u‖ ≺[mac] 1

variable [Geometry.Kernel.API]
variable {n : ℕ} {s : Hy Stock} {P : Hy Show} {a t u v : Hy ℝ}
  {e f : Hy Phase} {A : Hy ℝ} {W : Hy (ℝ → ℝ)}

namespace Pairing

variable (h : Pairing n s P a e f t)
include h

lemma sub (hu : Stop a t u) : Pairing n s P a e f u :=
  ⟨h.live,h.trip.sub hu,h.model.sub hu,fun hv => h.rough (stop_of_left hu hv)⟩

lemma ride : Ride s.d.cap P.g P.c a e (P.start a e) t :=
  ⟨h.trip,.of_forall rfl,fun hu => h.live.seat (h.trip.stage hu)⟩

lemma place : Stage s.d.cap (P.place a e t) := h.trip.finish

lemma start : Stage s.d.cap (tx a e.1) := h.trip.start

lemma voyage : Voyage a t (P.place a e) := h.trip.voyage h.live.arena

lemma slip :
    ‖P.corrected a e t - P.path a e t‖ ≲[subp] fall r b (P.D (P.place a e t)) :=
  h.ride.slip (h.live.slip h.place)

end Pairing

lemma Live.rel (h : Live n s P) {x : Hy (V 4)} (hx : Solid x) :
    s.d.rel r x ≲[mac] P.D x := by
  tune [h.tuneBox.dist hx,h.tuneBox.floor,rel_tick s.d x]

/-- Continuous-cost majorization test. -/
def Funds (a t A : Hy ℝ) (cost : Hy (ℝ → ℝ)) :=
  ∀ p : Hy (ℝ → ℝ), Ev (Rate a t p) →
    (∀ u : Hy ℝ, Stop a t u → p u ≲[subp] cost u) → Bill subp A a t p

lemma funds_by {c p : Hy (ℝ → ℝ)} (h : Bill subp A a t p)
    (i : ∀ u : Hy ℝ, Stop a t u → c u ≲[subp] p u) : Funds a t A c :=
  fun _ j m => h.of_bound j (fun u hu => (m u hu).trans (i u hu))

def fare (P : Show) (r b w : ℝ) (x : V 4) :=
  (1+w/P.D x) * fall r b (P.D x)

namespace Pairing

variable (h : Pairing n s P a e f t)
include h

lemma compare (w : Weight a t W) (hi : price (W a) (e-f) ≲[subp] A)
    (p : Funds a t A (fun u => fare P r b (W u) (P.place a e u))) :
    price (W t) (P.corrected a e t - s.ref a f t) ≲[subp] A :=
  h.ride.compare mac_subp h.live.arena h.live.station h.model (fun _ hu => h.rough hu)
    w hi (fun q => p _ q (fun _ hu => h.live.value (h.sub hu).ride.mark (w.val hu) false))

lemma full (hi : ‖e-f‖ ≲[subp] A)
    (p : Funds a t A (fun u => fare P r b 1 (P.place a e u))) :
    ‖P.corrected a e t - s.ref a f t‖ ≲[subp] A :=
  price_one.mp (h.compare (Weight.one h.trip.length) (price_one.mpr hi) p)

lemma both (hi : ‖e-f‖ ≲[subp] A)
    (p : Funds a t A (fun u => fare P r b 1 (P.place a e u)))
    (end_price : fall r b (P.D (P.place a e t)) ≲[subp] A) :
    ‖P.path a e t - s.ref a f t‖ ≲[subp] A ∧
    ‖P.corrected a e t - s.ref a f t‖ ≲[subp] A :=
  ⟨(h.slip.vsymm.trans end_price).vtrans (h.full hi p),h.full hi p⟩

end Pairing

lemma Live.launch {X Y : Hy ℝ} (h : Live n s P)
    (known : Trail s.d.cap P.g a (P.start a e) t ∨ Trail s.d.cap s.model a f t)
    (he : Solid f.2)
    (w : Gauge X Y) (hi : Ev (Fits X Y (P.start a e) f))
    (hb : ∀ u : Hy ℝ, Stop a t u → Pairing n s P a e f u →
      Tube a u X Y (P.path a e) (s.ref a f) →
      Ev (Loose X Y (P.path a e u) (s.ref a f u))) :
    Pairing n s P a e f t ∧ Tube a t X Y (P.path a e) (s.ref a f) :=
  let ⟨i,j,m⟩ := tandem h.arena h.station known he w hi
    (fun u hu i j m => hb u hu ⟨h,i,j,fun hv => w.near (m hv)⟩ m)
  ⟨⟨h,i,j,fun hu => w.near (m hu)⟩,m⟩

/-! ## Basic direct comparisons -/

/-- Allowing for the sum-of-sites loss over long intervals. -/
structure Loss (a t M : Hy ℝ) : Prop where
  bound : 1 ≲[subp] M
  enough : t-a ≺[poly] 1 ∨ b⁻¹ ≲[subp] M

variable {M : Hy ℝ}

lemma Loss.short (i : t-a ≺[poly] 1) : Loss a t 1 := ⟨.rfl,.inl i⟩
lemma Loss.any : Loss a t b⁻¹ := ⟨by tune [],.inr .rfl⟩

lemma Loss.sub (h : Loss a t M) (hu : Stop a t u) : Loss a u M :=
  ⟨h.bound,h.enough.imp_left (fun i => by tune [stop_bound hu,i])⟩

lemma Pairing.bill (h : Pairing n s P a e f t) (l : Loss a t M) :
    Bill subp M a t (fun u => (s.d.rel r (P.place a e u))⁻¹) := by
  rcases l.enough with i|i
  · exact (h.live.inv_rel_short h.voyage i).mono l.bound
  · exact (h.live.inv_rel h.voyage).mono i

lemma Pairing.simple (h : Pairing n s P a e f t)
    (l : Loss a t M) (i : ‖e-f‖ ≲[subp] A)
    (hp : ∀ u : Hy ℝ, Stop a t u → fall r b (P.D (P.place a e u)) ≲[subp] A/M) :
    ‖P.path a e t - s.ref a f t‖ ≲[subp] A ∧
    ‖P.corrected a e t - s.ref a f t‖ ≲[subp] A := by
  refine h.both i (funds_by ((h.bill l).scale (A/M) (by tune [])) ?_)
    (by tune [hp _ stop_right,l.bound])
  intro u hu
  have x := (h.sub hu).place.solid
  unfold fare
  tune [hp u hu,h.live.rel x,rel_tick s.d (P.place a e u)]

lemma Live.direct (h : Live n s P)
    (known : Trail s.d.cap P.g a (P.start a e) t ∨ Trail s.d.cap s.model a f t)
    (he : Solid f.2) (l : Loss a t M) (ha : A ≺[subp] 1)
    (ir : ‖P.start a e-f‖ ≲[subp] A) (i : ‖e-f‖ ≲[subp] A)
    (hp : ∀ u : Hy ℝ, Stop a t u → Stage s.d.cap (P.place a e u) →
      fall r b (P.D (P.place a e u)) ≲[subp] A/M) :
    Pairing n s P a e f t ∧
      ‖P.path a e t - s.ref a f t‖ ≲[subp] A ∧
      ‖P.corrected a e t - s.ref a f t‖ ≲[subp] A := by
  have g : Gauge (Real.sqrt (|A|+b)) (Real.sqrt (|A|+b)) :=
    ⟨by tune [], by tune [ha]⟩
  have pair := (h.launch known he g (fits_of_loose (g.both (by tune [ir,ha])))
    (fun _ hu p _ => g.both (by
      have j := (p.simple (l.sub hu) i (fun v hv =>
        hp v (stop_of_left hu hv) (p.sub hv).place)).1
      tune [j,ha]))).1
  exact ⟨pair,pair.simple l i (fun u hu => hp u hu (pair.sub hu).place)⟩

lemma Live.initial_dress (h : Live n s P) (p : Stage s.d.cap (tx a f.1)) :
    Ev (P.start a (P.c.dress a f) = f) :=
  (h.seat p).fiber.mono (·.undress_dress)

lemma Live.raw_direct (h : Live n s P)
    (known : Trail s.d.cap P.g a f t ∨ Trail s.d.cap s.model a f t)
    (he : Solid f.2) (l : Loss a t M) (ha : A ≺[subp] 1)
    (hp : ∀ u : Hy ℝ, Stop a t u → Stage s.d.cap (event P.g a f u) →
      fall r b (P.D (event P.g a f u)) ≲[subp] A/M) :
    Trip s.d.cap P.g a f t ∧ Trip s.d.cap s.model a f t ∧
      ‖ray P.g a f t - s.ref a f t‖ ≲[subp] A := by
  have p := known.elim (·.start) (·.start)
  have k := h.initial_dress p
  have pi : fall r b (P.D (tx a f.1)) ≲[subp] A/M := by
    simpa using hp a stop_left (by simpa)
  obtain ⟨j,v,_⟩ := h.direct (known.imp_left (·.change k)) he l ha
    ((show ‖f-f‖ ≲[subp] A by simp; tune []).vleft k)
    (by tune [(h.slip p).dress (h.seat p) he,pi,l.bound])
    (fun u hu st => by
      have e : Ev (P.place a (P.c.dress a f) u = event P.g a f u) :=
        k.mono fun m => by rw [Show.place,m]
      exact (Budget.Bound.of_ev_eq (e.mono fun m => by rw [m])).trans (hp u hu (st.congr e)))
  exact ⟨j.trip.change (k.mono Eq.symm),j.model,v.vleft (k.mono fun m => by rw [Show.path,m])⟩

lemma Live.short (h : Live n s P) (j : Trail s.d.cap P.g a e t)
    (he : Solid e.2) (hl : t-a ≺[poly] 1) :
    Ev (dist (ray P.g a e t) e ≤ b^(0.1:ℝ)) := by
  obtain ⟨_,p,k⟩ := h.raw_direct (A := b^(0.4:ℝ)) (.inl j) he (.short hl) (by tune [])
    (fun _ _ i => by simpa using (fall_tick (h.size i.solid)).2.1)
  have d : ‖s.ref a e t - e‖ ≲[mac] t-a := h.station.disp p
  simp only [dist_eq_norm]
  tune [k.vtrans (by tune [d,hl]) (z := e)]

lemma Live.outer (h : Live n s P) (j : Trail s.d.cap P.g a e t)
    (he : Solid e.2)
    (clearance : Ev (∀ u ∈ uIcc a t, clear s.d (r/b^90000000) (event P.g a e u))) :
    Ev (Through s.model X a e t ∧
      dist (ray P.g a e t) (ray s.model a e t) ≤ b^100000) := by
  obtain ⟨_,p,k⟩ := h.raw_direct (A := b^200000) (.inl j) he .any (by tune [])
    (fun u hu i => by
      have c : Ev (clear s.d (r/b^90000000) (event P.g a e u)) :=
        filter_all _ => (¡clearance) u ¡hu
      have d := (clear_rel i.solid (by tune []) (by tune []) c).trans (h.rel i.solid)
      unfold fall
      tune [d,(h.size i.solid).tick])
  exact p.through.and (by unfold Stock.ref at k; simp only [dist_eq_norm]; tune [k])

lemma fall_plain {D ε : Hy ℝ} (t : Sizing D ε) (d : D ≐[poly] 1) :
    fall r b D ≲[subp] r^(0.29:ℝ) := by
  unfold fall
  tune [d,t.tick]

lemma Live.fake_size (h : Live n s P) (f : P.floor ≐[poly] 1)
    {x : Hy (V 4)} (hx : Solid x) : P.D x ≐[poly] 1 := by
  tune [f,h.tuneBox.dist hx,h.tuneBox.floor,rel_tick s.d x]

lemma Live.fakeFall (h : Live n s P) (f : P.floor ≐[poly] 1)
    {x : Hy (V 4)} (hx : Solid x) : fall r b (P.D x) ≲[subp] r^(0.28:ℝ) / b⁻¹ := by
  tune [fall_plain (h.size hx) (h.fake_size f hx)]

lemma Live.rawFake (h : Live n s P) (f : P.floor ≐[poly] 1)
    (j : Trip s.d.cap s.model a e t) :
    Trip s.d.cap P.g a e t ∧
      ‖ray P.g a e t - s.ref a e t‖ ≺[poly] 1 := by
  obtain ⟨p,_,k⟩ := h.raw_direct (.inr j.toTrail) j.initial.solid .any
    (A := r^(0.28:ℝ)) (by tune []) (fun _ _ i => h.fakeFall f i.solid)
  exact ⟨p,by tune [k]⟩

lemma Live.fakePair (h : Live n s P) (f : P.floor ≐[poly] 1)
    (j : Trip s.d.cap s.model a e t) :
    Pairing n s P a e e t ∧
      ‖P.corrected a e t - s.ref a e t‖ ≺[poly] 1 := by
  obtain ⟨p,_,k⟩ := h.direct (e := e) (.inr j.toTrail) j.initial.solid .any
    (A := r^(0.28:ℝ)) (by tune [])
    (((h.slip j.start).undress j.initial.solid).trans (by tune [h.fakeFall f j.start.solid]))
    (by simp; tune [])
    (fun _ _ i => h.fakeFall f i.solid)
  exact ⟨p,by tune [k]⟩

/-! ## Spraying on an interval of ordinary boxes -/

lemma Live.bg_near (h : Live n s P) {x : Hy (V 4)} (hx : Plain s P x) :
    ‖P.g x-P.bg x‖ ≺[poly] 1 :=
  let j := hx.stage.solid
  show ‖P.diff x‖ ≺[poly] 1 by tune [(h.raw j).value,fall_plain (h.size j) hx.d]

lemma Live.speed (h : Live n s P) (j : Trip s.d.cap P.g a e t)
    (hx : Plain s P (event P.g a e t))
    {p : Hy (V 3)} (near : ‖p-(ray P.g a e t).2‖ ≺[poly] 1) :
    ‖deriv (event P.g a e) t - tang (P.bg (event P.g a e t)) p‖ ≺[poly] 1 :=
  (tang_nudge (mac_subp.trans subp_poly) (h.arena j.finish).sound j.terminal.solid
    (h.bg_near hx).vsymm near).vsymm.vleft (j.event_deriv.mono fun k => k.deriv)

lemma Live.spray (h : Live n s P) (j : Trip s.d.cap P.g a e t)
    (d : ∀ u : Hy ℝ, Stop a t u → Plain s P (event P.g a e u)) :
    Spray n s P a t (event P.g a e) (fun u => (ray P.g a e u).2) :=
  ⟨j.voyage h.arena,h,d _,j.solid,fun hu => (j.sub hu).event_cd h.arena 1,
    fun hu => h.speed (j.sub hu) (d _ hu) (by simp; tune [])⟩

abbrev toll (s : Stock) (P : Show) (a : ℝ) (e : Phase) (proj : Bool) (k : ℕ)
    (r : ℝ) (W : ℝ → ℝ) :=
  Ride.toll proj k r W P.g s.model P.c a e

namespace Pairing

variable (h : Pairing n s P a e f t)
include h

lemma project : Mark s.d.cap t (pcRay P.g P.c a e t) :=
  h.ride.corrected true

lemma velocity (d : Plain s P (P.place a e t)) :
    ‖deriv (P.place a e) t - tang (P.bg (P.place a e t)) (pcRay P.g P.c a e t).2‖ ≺[poly] 1 := by
  have near : ‖(P.corrected a e t).2-(P.path a e t).2‖ ≺[poly] 1 := by
    tune [h.slip.vsnd,fall_plain (h.live.size h.place.solid) d.d]
  change ‖deriv (P.place a e) t - tang (P.bg (P.place a e t)) (dir (P.corrected a e t).2)‖ ≺[poly] 1
  simp only [tang,vel_dir]
  exact h.live.speed h.trip d near

lemma spray (hu : Stop a t u) (hv : Stop a t v)
    (d : ∀ i : Hy ℝ, Stop u v i → P.D (P.place a e i) ≐[poly] 1) :
    Spray n s P u v (P.place a e) (fun i => (pcRay P.g P.c a e i).2) :=
  let p {i : Hy ℝ} (hi : Stop u v i) := h.sub (stop_part hu hv hi)
  ⟨h.voyage.part hu hv,h.live,fun hi => ⟨(p hi).place,d _ hi⟩,
    fun hi => (p hi).project.solid,fun hi => (p hi).trip.event_cd h.live.arena 1,
    fun hi => (p hi).velocity ⟨(p hi).place,d _ hi⟩⟩

lemma response (d : P.D (P.place a e t) ≐[poly] 1)
    (hw : Ev (0 < W t ∧ W t ≤ 1)) (w : W t ≐[poly] 1) (k : ℕ) :
    Responsive s P (P.place a e t) (pcRay P.g P.c a e t).2 r (toll s P a e true k r W t) := by
  let D : Hy ℝ := P.D (P.place a e t)
  have i : D ≲[poly] W t := by unfold D; tune [d,w]
  constructor
  · intro m
    exact (h.live.fee_normal h.project m subp_poly hw i true k).cost.trans
      (show W t / D * (r/D) * b ^ (0.4:ℝ) ≲[poly] r by unfold D; tune [d,w])
  · intro m
    exact (h.live.fee_rare h.project m hw (i.mono poly_far) true k).cost.trans (by tune [])
  · intro m g
    obtain ⟨C,c,j⟩ := h.live.fee_skim h.project m hw w d g k
    have q : toll s P a e true k r W t ≲[poly] C := j.cost
    tune [q,c]

/-- In ordinary boxes, use enhancement for the projective payment.
Any desired ordinary factor. -/
lemma pay_plain (hu : Stop a t u) (hv : Stop a t v)
    (wt : Weight a t W)
    (d : ∀ i : Hy ℝ, Stop u v i → P.D (P.place a e i) ≐[poly] 1 ∧ W i ≐[poly] 1)
    {c : Hy ℝ} (hc : 1 ≲[poly] c) (k : ℕ) :
    Settles subp (r*c) u v (toll s P a e true k r W) := by
  intro q
  have z := h.spray hu hv (fun i hi => (d i hi).1)
  have p := z.negligible r_pos q (fun i hi =>
    let a := stop_part hu hv hi
    (h.sub a).response (d i hi).1 (wt.val a) (d i hi).2 k)
  exact ⟨q,by tune [hc,p.bound]⟩

lemma fair (hw : Ev (0 < W t ∧ W t ≤ 1))
    (d : P.D (P.place a e t) ≐[subp] W t) (proj : Bool) (k : ℕ) :
    toll s P a e proj k r W t ≲[subp] |r*b^(0.4:ℝ)| * (W t)⁻¹ ∨
    (¬ Calm s.w (P.place a e t) ∧
      toll s P a e proj k r W t ≲[far] r^(-0.005:ℝ)*(r*b^(0.4:ℝ))) := by
  let z : Hy Phase := cRun proj P.g P.c a e t
  have hz : Mark s.d.cap t z := h.ride.corrected proj
  have i : P.D (tx t z.1) ≐[subp] W t := by
    simp only [z,cRun,reset_fst]
    exact d
  by_cases m : Nominal s P (tx t z.1)
  · exact .inl ((h.live.fee_normal hz m le_rfl hw i.1 proj k).cost.trans (by tune [i,hw]))
  · have j := (Live.rare m).1
    simp only [z,cRun,reset_fst] at j
    exact .inr ⟨j,(h.live.fee_rare hz m hw (i.1.mono (subp_poly.trans poly_far)) proj k).cost.trans
      (by tune [])⟩

/-- No grazing required when the weight matches the box
width, with gain excelling the targeted small power. -/
lemma pay_fair (hu : Stop a t u) (hv : Stop a t v)
    (wt : Weight a t W)
    (d : ∀ i : Hy ℝ, Stop u v i → P.D (P.place a e i) ≐[subp] W i)
    (proj : Bool) (k : ℕ) :
    Settles subp (r*b^(0.4:ℝ)) u v (toll s P a e proj k r W) :=
  h.live.heavy.exceptional (h.voyage.part hu hv)
    (((wt.bill.part hu hv).mono_budget mac_subp).scale (r*b^(0.4:ℝ)) (by tune []))
    (fun i hi => let g := stop_part hu hv hi; (h.sub g).fair (wt.val g) (d i hi) proj k)

end Pairing

/-! ## First derivatives on the fake -/

namespace Live

variable (h : Live n s P) (fake : P.floor ≐[poly] 1) (j : Trip s.d.cap s.model a e t)
  {z : Hy Phase}
include h fake

lemma fake_value (hz : Mark s.d.cap a z) (proj : Bool) :
    ‖P.drift proj a z - drift proj s.model a z‖ ≺[poly] 1 := by
  have i := price_one.mp (h.value hz light_one proj)
  have d := h.fake_size fake hz.stage.solid
  tune [i,d,h.fakeFall fake hz.stage.solid]

lemma fake_value' (hz : Mark s.d.cap a z) (proj : Bool)
    (he : ‖e-z‖ ≺[poly] 1) :
    ‖P.drift proj a e - drift proj s.model a z‖ ≺[poly] 1 :=
  have d : ‖e-z‖ ≺[mac] 1 := by tune [he]
  (h.fake_value fake (hz.perturb d) proj).vtrans
    (by tune [(h.station.bridge hz d proj).lip,he])

include j

lemma run_near (proj : Bool) :
    ‖cRun proj P.g P.c a e t - run proj s.model a e t‖ ≺[poly] 1 := by
  change ‖reset proj (P.corrected a e t) - reset proj (s.ref a e t)‖ ≺[poly] 1
  have hz : Mark s.d.cap t (s.ref a e t) := j.terminal
  have i := (h.fakePair fake j).2
  have d : ‖P.corrected a e t - s.ref a e t‖ ≺[mac] 1 := by tune [i]
  tune [hz.resetLip d proj,i]

lemma first {c D : Hy ℝ} (proj : Bool)
    (hc : 1 ≲[poly] c) (gap : c ≺[subp] D) (hd : D ≲[subp] 1)
    (pos : Ev (0 < c ∧ 0 < D))
    (pay : Settles subp (r*c) a t (toll s P a e proj 1 r (fun _ => 1))) :
    Ev (First D (cRun proj P.g P.c) (run proj s.model) a e t) := by
  have pair := (h.fakePair fake j).1
  have ride := pair.ride
  let q : Hy (Phase → Phase) := fun y => e + r • y
  have qe : Ev (q 0 = e) := .of_forall (by simp [q])
  have qj : AllOsc mac r q 0 := .affine _ _
  have iq : OJet mac 1 r (fun y => reset proj (q y)) 0 :=
    (qj.chain ((j.initial.resetJet proj).osc.congr_point (qe.mono Eq.symm)) (by tune []) |>.mono
      (by tune [])) 1
  have near (u : Hy ℝ) (hu : Stop a t u) :
      ‖P.corrected a e u - s.ref a e u‖ ≲[subp] c := by
    tune [(h.fakePair fake (j.sub hu)).2,hc]
  have osc := fee_one.mp (ride.oscillation mac_subp h.arena h.station j
    (.one j.length) (fun _ _ => by tune []) (by tune [pos]) (by tune [gap,hd]) near pay
    (fun k => (qj k).cd) qe (fun k => (qj k).cd) qe (iq.mono (by tune []))
    (fee_one.mpr (iq.mono_budget mac_subp))
    (fee_one.mpr (by simp only [sub_self]; exact .const _)))
  have val := h.run_near fake j proj
  have init : ‖P.drift false a e - drift false s.model a e‖ ≲[subp] c := by
    tune [h.fake_value fake j.initial false,hc]
  have last :
      ‖P.drift proj t (cRun proj P.g P.c a e t) - drift proj s.model t (run proj s.model a e t)‖
        ≲[subp] c := by
    tune [h.fake_value' fake (j.mark_run stop_right proj) proj val,hc]
  have d := h.station.all_inputs mac_subp r_pos (by tune [gap,hd]) j (ride.law proj) init last
    ((ride.corrected_cd h.arena proj 1).mono fun k =>
      k.comp e (f := fun y => (a,y,t))
        (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const)))
    osc
  exact filter_all _ => ⟨¡(show Ev (dist (cRun proj P.g P.c a e t) (run proj s.model a e t) ≤ D)
    by simp only [dist_eq_norm]; tune [val,hc,gap,pos]), ¡(show Ev
      (dist (fderiv ℝ (inputs (cRun proj P.g P.c)) (a,e,t))
        (fderiv ℝ (inputs (run proj s.model)) (a,e,t)) ≤ D)
      by simp only [dist_eq_norm]; tune [d,gap,pos])⟩

lemma projective :
    Ev (First (b^1000000) (pcRay P.g P.c) (pRay s.model) a e t) := by
  have pair := (h.fakePair fake j).1
  exact h.first (c := b^1000001) fake j true
    (by tune []) (by tune []) (by tune []) (by tune [])
    (pair.pay_plain stop_left stop_right (.one j.length)
      (fun _ hi => ⟨h.fake_size fake (pair.sub hi).place.solid,.rfl,.rfl⟩)
      (by tune []) 1)

lemma scale_clear {B : Hy ℝ} (w : Width B)
    (cl : Ev (clear s.d B⁻¹ (event s.model a e t))) :
    P.D (P.place a e t) ≐[mac] 1 := by
  have i := h.fakePair fake j
  have dq : P.D (event s.model a e t) ≐[mac] 1 := by
    tune [h.rel j.finish.solid,clear_width j.finish.solid w cl,(h.size j.finish.solid).hi]
  have dy : ‖P.place a e t - event s.model a e t‖ ≺[mac] 1 := by
    change ‖tx t (P.corrected a e t).1 - tx t (s.ref a e t).1‖ ≺[mac] 1
    simp only [tx_dif]
    tune [i.2.vfst]
  tune [dq,h.tuneBox.near (y := P.place a e t) j.finish.solid (by tune [dq,dy])]

lemma away_first {B : Hy ℝ} (w : Width B)
    (cl : Ev (∀ u ∈ uIcc a t, clear s.d B⁻¹ (event s.model a e u))) :
    Ev (First (b^(0.1:ℝ)) (cRay P.g P.c) (ray s.model) a e t) := by
  have pair := (h.fakePair fake j).1
  have d (u : Hy ℝ) (hu : Stop a t u) : P.D (P.place a e u) ≐[subp] 1 :=
    let k := h.scale_clear fake (j.sub hu) w (filter_all _ => (¡cl) u ¡hu)
    by tune [k]
  exact h.first (c := b^(0.4:ℝ)) fake j false (by tune []) (by tune []) (by tune []) (by tune [])
    (pair.pay_fair stop_left stop_right (.one j.length) d false 1)

lemma corrected {B : Hy ℝ} (w : Width B) :
    Ev (CLives P.g P.c a e t ∧
      dist (cRay P.g P.c a e t) (ray s.model a e t) ≤ b ^ 1000000 ∧
      First (b ^ 1000000) (pcRay P.g P.c) (pRay s.model) a e t ∧
      ((∀ u ∈ uIcc a t, clear s.d B⁻¹ (event s.model a e u)) →
        First (b ^ (0.1:ℝ)) (cRay P.g P.c) (ray s.model) a e t)) := by
  have i := h.fakePair fake j
  refine i.1.ride.clives.and (Ev.and ?_ ((h.projective fake j).and
    (ev_imp.mpr (h.away_first fake j w))))
  change Ev (dist (P.corrected a e t) (s.ref a e t) ≤ _)
  simp only [dist_eq_norm]
  tune [i.2]

end Live
end Strong

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic
