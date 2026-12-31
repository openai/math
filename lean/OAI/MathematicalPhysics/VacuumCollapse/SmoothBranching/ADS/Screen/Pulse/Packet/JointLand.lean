module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Packet.JointRound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Translating from a face to an event clock, and wide legs

Under the width hypotheses `Offshore`, we get short pieces by translation
and a radial cutoff. This shared lemma will be used:

* for fresh packets built from glyphs (the cargo),
* on slow coefficients (for multiplication),
* to import part of a long piece into a short piece when re-splitting.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Packet

set_option autoImplicit false

-- Shared ambient assumptions within this installment of the packet lemmas.

set_option linter.unusedSectionVars false

public section
noncomputable section

section
open ZoomCalc Wave Echo Wave.Lab Channel
open Echo.Rays (Dir)
open scoped FastAdd

open scoped KArith

variable [Request] [Design] [Block] [Loom]
variable [ArcTheory] [ElemTheory] [IntegrationTheory] [Channel.Theory]
variable [KmanTheory] [GenericTheory] [TorusAPI.SpaceTheory] [TimeTheory] [TimeTestTheory]
variable [Neck.ExpansionTheory] [Neck.FamilyTheory] [Neck.NeckTheory]
  [ParcelAPI.StaveCalculus] [ParcelAPI.Staves]
variable [GlyphTheory] [ParcelAPI.LongCalculus]
  [ParcelAPI.ShortFields] [ParcelAPI.ShortCalculus] [ParcelAPI.Batches]

variable {S : Stage} {T : BandSpec} {σ : Dir} {d : Dock} {x y : K}
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

/-! ## Geometry of an endpoint -/

lemma cap_end (hs : S.OK) (ht : T.OK) (hx : x ∈ sector) (f : Fits (T.short d x)) :
    x ∉ middle S.P := by
  have h := within_dock ht hx f
  cases d
  · exact ((wid hs).center_of_price (by rw [Dock.home] at h; zprice [h])).not_middle
  · exact ((wid hs).edge_of_price (by rw [Dock.home,wallAngle] at h; zprice [h])).not_middle

lemma Peek.fits (z : Peek S T d) (f : Fits z.x) {t : K} (h : t ∈ delta) :
    Fits (z.r t) := by
  unfold Fits at *
  zprice [show High _ _ from z.near h,f]

lemma Peek.voy (z : Peek S T d) (hs : S.OK) (ht : T.OK) (f : Fits z.x)
    {t} (h : t ∈ delta) : T.toAngle d (z.r t) ∈ voyage S.w T.r :=
  from_reach hs ht (z.step hs h) (z.fits f h)

lemma lift_to (T : BandSpec) (d) : Lifts (T.toAngle d) := by
  have q : Lifts (fun x : K => x / T.N) := by
    simp only [div_eq_mul_inv]; exact LiftsOn.id.mul (.const _)
  cases d
  · exact lifts_angle.comp q (fun _ _ => trivial)
  · exact (LiftsOn.const _).sub q

lemma Peek.bend (z : Peek S T d) (ht : T.OK) : Arc (fun t => T.toAngle d (z.r t)) := by
  have q : Arc (fun t => z.r t / T.N) := by
    simp only [div_eq_mul_inv]; exact z.ar.mul (.const _)
  cases d
  · refine hol_angle (z.x/T.N) q (fun _ h => ?_)
    change High 0 (_ / T.N - _ / T.N)
    rw [← sub_div]
    zprice [show High _ _ from z.near h,T.N_exact,ht.high]
  · exact (Arc.const _).sub q

lemma Peek.step_bend (z : Peek S T d) (hs : S.OK) (ht : T.OK) (f : Fits z.x)
    {t} (h : t ∈ delta) : High T.r (T.toAngle d (z.r t)-T.toAngle d z.x) := by
  have e := short_motion T d (afloat hs ht (from_reach hs ht z.here f)).sector
    (afloat hs ht (z.voy hs ht f h)).sector
  rw [sa_cancel,sa_cancel] at e
  zprice [e,show High _ _ from z.near h,T.N_exact]

lemma peek_cool {p} {g : Channel.Field A} (hg : Cool S.P σ p g) (hs : S.OK) (ht : T.OK)
    (w : Wide S.P p) (le : p ≤ T.r) (θ)
    (z : Peek S T d) (f : Fits z.x) :
    Arc (fun t => g θ (T.toAngle d (z.r t)) (z.l t)) := by
  have hx := track_of hs (from_reach hs ht z.here f)
  have o := cap_end hs ht (sect ht hx) (by rwa [sa_cancel] : Fits (T.short d _))
  refine box_hol hg w θ (kThick_anti le hx) z.n
    (.pair (.const θ) ((z.bend ht).pair z.al)) (fun t h => ?_)
  exact ⟨mem_kBall,(z.step_bend hs ht f h).mono le,
    by rw [cost,ite_eq_right o]; exact z.small hs h⟩

lemma both_shrink {g : K → A} (ht : T.OK)
    (h : Neck.Both neckGap (fun X => g (angle (neckWidth * X)))) :
    Neck.Both T.gap (fun X => g (T.toAngle .center (T.b*X))) := by
  have w : 0 < neckWidth := mon_pos _
  let u := T.b / T.N / neckWidth
  have e : neckGap = u * 1 * T.gap := by
    unfold neckGap BandSpec.gap u
    field_simp [T.N_ne,T.b_pos.ne',w.ne']
  have p : Price 0 u := by
    unfold u neckWidth BandSpec.b
    zprice [ht.high,ht.neck.1,T.N_exact]
  refine (h.scale ht.gap_ok e (div_pos (div_pos T.b_pos T.N_pos) w) p .one).congr ?_
  intro X _
  change g (angle (neckWidth * (u * X))) = g (angle (T.b * X / T.N))
  congr 2
  unfold u
  field_simp [T.N_ne,w.ne']

lemma beltFits (ht : T.OK) (h : x ∈ Neck.belt T.gap) : Fits (T.b*x) := by
  unfold Fits
  zprice [ht.belt_high h]

/-- What is needed at the two ends for translation. -/
structure Offshore (S : Stage) (T : BandSpec) (v : Rail A) : Prop where
  lifts : LiftsOn v.eval (Set.univ ×ˢ belt (voyage S.w T.r))
  bound : ∃ p, ∀ q θ, ∀ x ∈ voyage S.w T.r, ∀ n, Price p (v q θ x n)
  time (θ) (x : K) (hx : x ∈ voyage S.w T.r) (n) :
    TimeHol 0 (fun q => v q θ x n)
  neutral (q θ θ') (x : K) (hx : x ∈ voyage S.w T.r) (d : Dock)
    (h : Fits (T.short d x)) (n) : v q θ x n = v q θ' x n
  peek (q) (d : Dock) (z : Peek S T d) (f : Fits z.x) :
    Arc (fun t => v q 0 (T.toAngle d (z.r t)) (z.l t))
  both (q n) :
    Neck.Both T.gap (fun X => v q 0 (T.toAngle .center (T.b*X)) n)

lemma long_offshore {v : Rail A} (hv : Long S T σ v) (hs : S.OK) (ht : T.OK) :
    Offshore S T v where
  lifts := hv.lifts.mono (fun _ h => ⟨trivial,track_of hs h.2⟩)
  bound :=
    let ⟨p,h⟩ := hv.bound
    ⟨p,fun _ _ _ hx => h _ _ _ (track_of hs hx)⟩
  time θ x hx n := (hv.string θ x (track_of hs hx) n).band.hol.mono (sub_nonpos.mpr ht.freq)
  neutral q θ θ' x hx _ h n :=
    (hv.cool q).neutral x (track_of hs hx) (cap_end hs ht (afloat hs ht hx).sector h) θ θ' n
  peek q _ z f := peek_cool (hv.cool q) hs ht (wide hs ht) le_rfl 0 z f
  both q n := by
    refine (Neck.Both.const ht.gap_ok 0).congr (fun X h => ?_)
    exact (off hv
      (track_of hs (from_reach hs ht (T.reach_belt h) (beltFits ht h)))
      (fun a => by
        have u := a .center
        rw [sa_cancel] at u
        zprice +sign [u,ht.belt_high h]) q _ n).symm

/-! ## The change of clock -/

/-- Amount subtracted from q. -/
@[expose] def shift (S : Stage) (T : BandSpec) (d : Dock) (σ : Dir) (r : K) (n : KS2) :=
  T.N * (S.G.face σ 0 (T.toAngle d r) n - S.G.face σ 0 d.home n)

lemma shift_eq (hs : S.OK) (ht : T.OK) (σ θ)
    (hx : x ∈ voyage S.w T.r) (f : Fits (T.short d x)) (n) :
    shift S T d σ (T.short d x) n =
      T.N * (S.G.face σ θ x n - (S.event d n - K.pi * hop d σ)) := by
  have k := (afloat hs ht hx).sector
  rw [shift,as_cancel _ _ k,(hs.cool σ).neutral x (sub ht (track_of hs hx))
    (cap_end hs ht k f) 0 θ, face_event hs]

lemma shift_approx (hs : S.OK) (ht : T.OK) (d σ) :
    ∃ b, Price 0 b ∧ ∀ r ∈ T.reach S.w d, Fits r → ∀ n, High 0 (shift S T d σ r n-b*r) := by
  cases d
  · refine ⟨σ.val,(val_dir σ).price,fun r h f n => ?_⟩
    rw [shift,Dock.home,hs.start]
    have e := face_center hs ht σ 0 _ (track_of hs (from_reach hs ht h f))
      (by rwa [sa_cancel]) n
    rw [sa_cancel] at e; zprice [e]
  · refine ⟨-σ.val,(val_dir σ).price.neg,fun r h f n => ?_⟩
    rw [shift,Dock.home,neg_mul,sub_neg_eq_add]
    have e := face_wall hs ht σ 0 _ (track_of hs (from_reach hs ht h f))
      (by rwa [sa_cancel]) n
    rw [sa_cancel] at e; zprice [e]

lemma shift_price (hs : S.OK) (ht : T.OK) (σ)
    (hx : x ∈ T.reach S.w d) (p : Price (-T.β) x) (n) :
    Price (-T.β) (shift S T d σ x n) := by
  obtain ⟨_,b,e⟩ := shift_approx hs ht d σ
  zprice [e x hx (fits ht p) n,b,p,ht.β_pos]

lemma home_not (_hs : S.OK) (d : Dock) : d.home ∉ middle S.P := by
  cases d
  · exact (center_zero _).not_middle
  · exact (edge_wall _).not_middle

lemma shift_peek (hs : S.OK) (ht : T.OK) (σ) (z : Peek S T d) (f : Fits z.x) :
    Arc (fun t => shift S T d σ (z.r t) (z.l t)) ∧
      ∀ t ∈ delta, High 0 (shift S T d σ (z.r t) (z.l t) - shift S T d σ z.x z.n) := by
  refine ⟨(Arc.const _).mul ((peek_cool (hs.cool _) hs ht (wid hs)
      (by price [ht.high]) 0 z f).sub
      ((hs.cool _).angle _ (track_home d) (home_not hs d) 0 z.n z.al
        (fun _ h => z.small hs h))),
    fun t h => ?_⟩
  obtain ⟨b,p,e⟩ := shift_approx hs ht d σ
  have step : High 0 (b*z.r t-b*z.x) := by
    rw [← mul_sub]
    zprice [show High _ _ from z.near h,p]
  have a := e _ (z.step hs h) (z.fits f h) (z.l t)
  have b := e _ z.here f z.n
  simpa only [sub_add_sub_cancel,sub_sub_sub_cancel_right] using (a.add step).sub b

lemma shift_both (hs : S.OK) (ht : T.OK) (σ n) :
    Neck.Both T.gap (fun X => shift S T .center σ (T.b*X) n) ∧
      ∀ X ∈ Neck.belt T.gap, High 0 (shift S T .center σ (T.b*X) n) := by
  constructor
  · have a := both_shrink (g:=fun x => S.G.face σ 0 x n) ht
      ((hs.glyph σ).both _ .zero 0 n)
    exact (a.sub (.const ht.gap_ok _)).const_smul T.N
  · intro X h
    obtain ⟨_,p,e⟩ := shift_approx hs ht .center σ
    zprice [e _ (T.reach_belt h) (beltFits ht h) n, p, ht.belt_high h]

/-- A safety stop used far beyond the short region of interest. -/
@[expose] def cap (x : K) := min x (mon (-(s 447 : ℝ)))

lemma cap_ok (hs : S.OK) (ht : T.OK) (hx : x ∈ T.reach S.w d) :
    cap x ∈ T.reach S.w d ∧ Fits (cap x) := by
  unfold cap Fits
  rcases le_total x (mon (-(s 447 : ℝ))) with h|h
  · rw [min_eq_left h]
    refine ⟨hx,?_⟩
    cases d
    · zprice +sign [h,T.reach_pos hs.good.w0 hx]
    · rcases hx with a|a <;> zprice +sign [h,a]
  · rw [min_eq_right h]
    refine ⟨?_,.mon _⟩
    cases d
    · exact .inl (by zprice +sign [T.floor_exact,ht.eps_cost])
    · exact .inl (mon_pos _).le

lemma cap_eq (ht : T.OK) (p : Price (-T.β) x) : cap x = x :=
  min_eq_left (by zprice +sign [p,ht.buffer.2])

/-- The profile in short coordinates. -/
@[expose] def land (S : Stage) (T : BandSpec) (d : Dock) (σ : Dir)
    (u : Rail A) : Slip A :=
  fun q r n => u (q-shift S T d σ (cap r) n) 0 (T.toAngle d (cap r)) n

variable {u : Rail A}

open ZoomCalc.LiftsOn in
lemma land_lifts (hu : Offshore S T u) (hs : S.OK) (ht : T.OK) (d σ) :
    LiftsOn (land S T d σ u).eval (zone S T d) := by
  let Y r := T.toAngle d (cap r)
  have m r (h : r ∈ T.reach S.w d) : Y r ∈ voyage S.w T.r :=
    from_reach hs ht (cap_ok hs ht h).1 (cap_ok hs ht h).2
  have l : LiftsOn (fun z => Y z.2.1) (zone S T d) :=
    (lift_to T d).comp (id.snd.fst.min (const _)) (fun _ _ => trivial)
  exact hu.lifts.comp
    ((id.fst.sub ((const _).mul
      (((hs.cool σ).lifts.comp ((const _).pair (l.pair id.snd.snd))
        (fun _ h => sub ht (track_of hs (m _ h.2.1)))).sub
        ((hs.cool σ).lifts.comp ((const _).pair ((const _).pair id.snd.snd))
          (fun _ _ => track_home d))))).pair ((const _).pair (l.pair id.snd.snd)))
    (fun _ h => ⟨trivial,m _ h.2.1⟩)

lemma land_peek (hu : Offshore S T u) (hs : S.OK) (ht : T.OK) (σ)
    (q) (z : Peek S T d) (p : Price (-T.β) z.x) :
    Arc (fun t => land S T d σ u q (z.r t) (z.l t)) := by
  have f := fits ht p
  obtain ⟨a,m⟩ := shift_peek hs ht σ z f
  refine (arc_diag
    (fun t v => u (q-shift S T d σ (z.r t) (z.l t)) 0 (T.toAngle d (z.r v)) (z.l v))
    (fun _ _ => hu.peek _ _ z f)
    (fun _ h => hu.time _ _ (z.voy hs ht f h) _ (q-shift S T d σ z.x z.n)
      ((Arc.const _).sub a) ?_)).congr ?_
  · intro t h
    change High 0 (q-_- (q-_))
    rw [sub_sub_sub_comm,sub_self,zero_sub]
    exact (m t h).neg
  · intro t h
    simp only [land,cap_eq ht ((z.buffered ht h).mpr p)]

lemma land_both (hu : Offshore S T u) (hs : S.OK) (ht : T.OK) (σ)
    (q n) : Neck.Both T.gap (fun X => land S T .center σ u q (T.b*X) n) := by
  obtain ⟨p,b⟩ := hu.bound
  obtain ⟨s,m⟩ := shift_both hs ht σ n
  have r X h := from_reach hs ht (T.reach_belt (x:=X) h) (beltFits ht h)
  refine (Neck.both_substitute (fun t _ => hu.both (q-t) n)
    (fun _ h => hu.time _ _ (r _ h) _ q ((Arc.const q).sub .id) ?_)
    ⟨p,fun _ _ _ h => b _ _ _ (r _ h) _⟩ s m).congr ?_
  · intro t h
    change High 0 (q-t-q)
    rw [sub_right_comm,sub_self,zero_sub]
    exact High.neg h
  · intro X h
    simp only [land,cap_eq ht (show Price (-T.β) (T.b*X) by zprice [ht.belt_high h,ht.β_pos])]

lemma land_run (hu : Offshore S T u) (hs : S.OK) (ht : T.OK) (σ θ t)
    (hx : x ∈ voyage S.w T.r) (p : Price (-T.β) (T.short d x)) (n) :
    dockStroke S T d (land S T d σ u) 0 t x n =
      faceStroke S T σ u θ (t-K.pi*hop d σ) x n := by
  rw [dockStroke,land,cap_eq ht p,as_cancel _ _ (afloat hs ht hx).sector,
    shift_eq hs ht σ θ hx (fits ht p),hu.neutral _ 0 θ x hx d (fits ht p),faceStroke]
  congr 1; ring

/-! ## The piece landing in a port -/

structure Cutoff (T : BandSpec) (X : K) : Prop where
  one : 1 ≤ X
  fits : Price (-T.β) X

variable {X : K}

lemma Cutoff.pos (h : Cutoff T X) : 0 < X := lt_of_lt_of_le zero_lt_one h.one

lemma Cutoff.off (h : Cutoff T X) (hs : S.OK) (ht : T.OK)
    (hx : x ∈ T.reach S.w d) (p : ¬ Price (-T.β) x) : rise X x = 1 := by
  refine rise_one h.pos ?_
  cases d
  · zprice +sign [h.fits,p,T.reach_pos hs.good.w0 hx]
  · rcases hx with k|k <;> zprice +sign [h.fits,p,k,ht.β_pos]

@[expose] def moor (S : Stage) (T : BandSpec) (X : K) (d : Dock) (σ : Dir)
    (u : Rail A) : Slip A :=
  fun q r n => (1-rise X r) • land S T d σ u q r n

@[expose] def Lines (S : Stage) (T : BandSpec) (u : Rail A) : Prop :=
  ∀ θ, ∀ x ∈ voyage S.w T.r, ∀ n, T.string (fun q => u q θ x n)

lemma lines_rolls (l : Lines S T u) (hs : S.OK) (ht : T.OK) (σ) :
    Rolls S T (lay S T σ u) (fun x => σ.val*x) (faceStroke S T σ u) :=
  reel_rolls hs ht fun _ _ _ hx _ h =>
    by_face hs ht (track_of hs hx) (fits ht ((l _ _ hx _).support _ h))

lemma moored (hu : Offshore S T u) (l : Lines S T u) (hs : S.OK) (ht : T.OK)
    (h : Cutoff T X) (d σ) : Close S T d (moor S T X d σ u) := by
  have c := ParcelAPI.ShortFields.cut (d:=d) hs ht h.one
  apply mk_close hs ht
  · exact ((LiftsOn.const _).sub
      ((lifts_rise _).comp (.fst (.snd .id)) (fun _ _ => trivial))).smul
        (land_lifts hu hs ht d σ)
  · intro x hx n
    by_cases p : Price (-T.β) x
    · simp only [moor,land,cap_eq ht p,sub_eq_add_neg]
      exact ((l _ _ (from_reach hs ht hx (fits ht p)) _).shift
        (shift_price hs ht σ hx p n).neg).const_smul _
    · simp only [moor,h.off hs ht hx p,sub_self,zero_smul]
      exact .zero
  · intro q x hx n p
    simp [moor,h.off hs ht hx p]
  · exact fun q z p => ((Arc.const _).sub (brush c hs z p)).smul (land_peek hu hs ht σ q z p)
  · rintro q rfl n
    exact ((Neck.Both.const ht.gap_ok _).sub (c.both rfl n)).smul (land_both hu hs ht σ q n)

lemma bridge_turn (ht : T.OK) (hx : x ∈ sector) (f : Fits (T.short d x)) (σ) (t) :
    Turn (t-σ.val*x) (clockTurn (t-d.home)+hop d σ) := by
  have a := turn_move (v:=t-σ.val*x-K.pi * hop d σ) (u:=t-d.home) (by
    rw [show t-σ.val*x-K.pi*hop d σ - (t-d.home) = -(σ.val*(x-d.home)) by
      rw [mul_sub,hop_exact]; ring]
    zprice [val_dir σ,within_dock ht hx f])
  refine ⟨a.1.add (int_hop d σ),?_⟩
  rw [mul_add, ← sub_sub,sub_right_comm]
  exact a.2

lemma moor_run (hu : Offshore S T u) (l : Lines S T u) (hs : S.OK) (ht : T.OK)
    (h : Cutoff T X) (d σ θ t) (hx : x ∈ voyage S.w T.r) (n) :
    S.on (pit S T d (moor S T X d σ u)) θ t x n =
      (1-rise X (T.short d x)) • S.on (lay S T σ u) θ t x n := by
  rw [rolls_pit (moored hu l hs ht h d σ) hs ht θ t x hx n _ (chosen _),dockStroke,moor]
  by_cases p : Price (-T.β) (T.short d x)
  · rw [lines_rolls l hs ht σ θ t x hx n _
      (bridge_turn ht (afloat hs ht hx).sector (fits ht p) σ t),
      mul_add,← sub_sub]
    congr 1
    exact land_run hu hs ht σ _ _ hx p n
  · rw [h.off hs ht (reach hs ht d hx) p,sub_self,zero_smul,zero_smul]

/-! ## Re-splitting -/

variable {f : TField A}

/-- Cutting out the piece at an endpoint. -/
lemma cut_out (hf : Parcel S T f) (hs : S.OK) (ht : T.OK)
    (h : Cutoff T X) (d) :
    ∃ v, Close S T d v ∧ ∀ θ t, ∀ x ∈ voyage S.w T.r, ∀ n,
      S.on (pit S T d v) θ t x n = (1-rise X (T.short d x)) • S.on f θ t x n := by
  refine withRaw A ?_
  intros
  apply generate hf.batch
  · rintro _ _ ⟨v,hv,e⟩ i
    exact ⟨v,hv,fun θ t _ hx n => by rw [e θ t _ hx n,i.on' hs ht θ t hx]⟩
  · rintro f g ⟨_,hv,e⟩ ⟨_,hv',e'⟩
    refine ⟨_,hv.add hv' hs ht,fun θ t x hx n => ?_⟩
    change _ = _ • (S.on f θ t x n + S.on g θ t x n)
    rw [smul_add,← e θ t x hx,← e' θ t x hx]
    rfl
  · intro σ u _ hu
    have o := long_offshore hu hs ht
    have l : Lines S T u := fun _ _ hx => hu.string _ _ (track_of hs hx)
    exact ⟨_,moored o l hs ht h d σ,fun _ _ _ hx => moor_run o l hs ht h d σ _ _ hx⟩
  · intro d' v _ hv
    by_cases ne : d = d'
    · subst d'
      have k := hv.sub (hv.smul (ParcelAPI.ShortFields.cut hs ht h.one) hs ht) hs ht
      refine ⟨_,k,fun θ t x hx n => ?_⟩
      rw [rolls_pit k hs ht θ t x hx n _ (chosen _),
        rolls_pit hv hs ht θ t x hx n _ (chosen _),sub_smul,one_smul]
      rfl
    · refine ⟨_,.zero hs ht,fun θ t x hx n => ?_⟩
      by_cases p : Price (-T.β) (T.short d x)
      · rw [pit_other hs ht ne hv hx (fits ht p),smul_zero]
        rfl
      · rw [h.off hs ht (reach hs ht d hx) p,sub_self,zero_smul]
        rfl

lemma current (ht : T.OK) : Cutoff T T.B :=
  ⟨by unfold BandSpec.B; zprice +sign [ht.β_pos,mon_pos (-T.β)],.mon _⟩

lemma cut_split (hf : Parcel S T f) (hs : S.OK) (ht : T.OK) (d) :
    Close S T d (splitClose S T T.β f d) ∧
      ∀ θ t, ∀ x ∈ voyage S.w T.r, ∀ n,
      S.on (pit S T d (splitClose S T T.β f d)) θ t x n =
        (1-rise T.B (T.short d x)) • S.on f θ t x n := by
  obtain ⟨v,hv,e⟩ := cut_out hf hs ht (current ht) d
  have eq q r (hr : r ∈ T.reach S.w d) n :
      v q r n = splitClose S T T.β f d q r n := by
    unfold splitClose; split
    · rename_i p
      change _ = (1-rise T.B _) • _
      by_cases a : Price (-T.β) r
      · let t := S.event d n + q/T.N
        have k : T.N*(t-S.event d n) = q := by simp [t,mul_div_cancel₀ _ T.N_ne]
        have near := by_event hs ht (t:=t) (n:=n) (d:=d) (by rw [k]; exact fits ht p)
        have x := from_reach hs ht hr (fits ht a)
        have i := e 0 t _ x n
        rw [(rolls_pit hv hs ht).at_zero 0 t x (within near),dockStroke,k,sa_cancel] at i
        exact i
      · rw [(current ht).off hs ht hr a,sub_self,zero_smul]
        exact off_short hv hr a q n
    · rename_i p
      exact (hv.string r hr n).off p
  have h := hv.congr hs ht eq
  refine ⟨h,fun θ t x hx n => ?_⟩
  rw [← e θ t x hx, rolls_pit h hs ht θ t x hx n _ (chosen _),
    rolls_pit hv hs ht θ t x hx n _ (chosen _)]
  exact (eq _ _ (reach hs ht d hx) _).symm

lemma short_split (hf : Parcel S T f) (hs : S.OK) (ht : T.OK)
    {c : ℝ} (lt : T.β < c) (le : c ≤ s 446) (d) :
    Close S {T with β := c} d (splitClose S T c f d) ∧
      ∀ θ, ∀ p ∈ sea S.w T.r, pit S T d (splitClose S T c f d) θ p =
        (1-rise (mon (-c)) (T.short d (angleAt p))) • f θ p := by
  let U := {T with β := c}
  have hu : U.OK :=
    ⟨ht.narrow,ht.span,ht.freq,ht.high,ht.top,⟨ht.buffer.1.trans lt.le,le⟩,ht.neck⟩
  have h : Parcel S U f :=
    batch_loosen hf.batch hs ht hu
      ⟨le_rfl,le_rfl,le_rfl,sub_le_sub_right lt.le _,fun g => ⟨g,le_rfl⟩⟩
  obtain ⟨k,e⟩ := cut_split h hs hu d
  refine ⟨k,fun θ p hp => ?_⟩
  rw [on_at (S:=S) (pit S T d _), on_at (S:=S) f]
  exact e _ _ _ (voyage_of hs hu hp) _

lemma long_split (hf : Parcel S T f) (hs : S.OK) (ht : T.OK)
    {c : ℝ} (lt : T.β < c) :
    (∀ σ, Long S T σ (splitLong S T c f σ)) ∧
      ∀ θ, ∀ p ∈ sea S.w T.r,
      lay S T .plus (splitLong S T c f .plus) θ p +
      lay S T .minus (splitLong S T c f .minus) θ p =
      T.keep (mon (-c)) (angleAt p) • f θ p := by
  obtain ⟨u,v,hu,hv,e⟩ := hf
  let k := T.keep (mon (-c))
  have big x (h : k x ≠ 0) d : ¬ Price (-T.β) (T.short d x) := by
    intro z
    apply h
    have r := rise_zero (mon_pos (-c)) (r:=T.short d x) (by zprice +sign [z,lt,mon_pos (-c)])
    cases d <;> simp [k,BandSpec.keep,r]
  let L σ := lay S T σ (u σ)
  have raw θ p (hp : p ∈ sea S.w T.r) (h : k (angleAt p) ≠ 0) :
      f θ p = L .plus θ p + L .minus θ p := by
    have off d : pit S T d (v d) θ p = 0 :=
      off_short (hv d) (reach hs ht d (voyage_of hs ht hp)) (big _ h d) _ _
    rw [e θ hp]
    simp [dispatch,off,L]
  have eq σ q θ x (hx : x ∈ track T.r) n :
      k x • u σ q θ x n = splitLong S T c f σ q θ x n := by
    unfold splitLong
    split
    case isFalse nq => rw [show u σ q θ x n = 0 from ((hu σ).string θ x hx n).off nq,smul_zero]
    rename_i hq
    change _ = k x • _
    by_cases z : k x = 0
    · simp [z]
    have a : x ∈ voyage S.w T.r := of_long ht hx (by zprice [big x z .center,ht.β_pos])
    let t := S.G.face σ θ x n + q/T.N
    have g : T.N*(t-S.G.face σ θ x n) = q := by simp [t,mul_div_cancel₀ _ T.N_ne]
    have p : Price (-T.β) (T.N*(t-S.G.face σ θ x n)) := g.symm ▸ hq
    have r : S.on f θ t x n = S.on (L .plus) θ t x n + S.on (L .minus) θ t x n := by
      have i := afloat hs ht a
      exact raw _ _ (pt_mem_sea hs.good.w0 ht.r_pos.le a t n)
        (by rwa [angleAt_pt t n i.sector i.pos])
    have other τ (ne : τ ≠ σ) : S.on (L τ) θ t x n = 0 :=
      separate hs ht (hu τ) a (big x z) ne p
    have main : S.on (L σ) θ t x n = u σ q θ x n := by
      unfold L
      rw [(rolls_lay (hu σ) hs ht).at_zero θ t a
        (within (by_face hs ht hx (fits ht p))),faceStroke,g]
    rw [r]
    cases σ
    · rw [main,other _ (by decide),add_zero]
    · rw [main,other _ (by decide),zero_add]
  constructor
  · intro σ
    have h d := rise_cool hs ht σ d (X:=mon (-c)) (by zprice [ht.β_pos,lt])
    refine (((hu σ).smul (h .wall) hs ht).smul (h .center) hs ht).congr hs ht ?_
    intro q θ x hx n
    rw [← eq σ q θ x hx,← mul_smul]
    rfl
  · intro θ p hp
    have i σ :
        lay S T σ (splitLong S T c f σ) θ p = k (angleAt p) • L σ θ p :=
      (eq _ _ _ _ (track_of hs (voyage_of hs ht hp)) _).symm
    rw [i,i,← smul_add]
    change _ = k _ • _
    by_cases h : k (angleAt p) = 0
    · simp [h]
    rw [raw θ p hp h]

theorem splitting : ParcelAPI.Splitting where
  split_long hf hs ht _ lt _ := (long_split hf hs ht lt).1
  split_long_eq hf hs ht _ lt _ := (long_split hf hs ht lt).2
  split_close hf hs ht _ lt le d := (short_split hf hs ht lt le d).1
  split_close_eq hf hs ht _ lt le d := (short_split hf hs ht lt le d).2

/-! ## Wide-leg fields

These are like glyphs but run from gate to wall, and we separate off
any temporal requirements. Used to feed legs into both portions of
a packet.
-/

@[expose] def span (S : Stage) := voyage S.w (c 180)

structure Cloth (S : Stage) (σ : Dir) (v : Rail A) : Prop where
  lifts : LiftsOn v.eval (Set.univ ×ˢ belt (span S))
  bound : ∃ p, ∀ q θ, ∀ x ∈ span S, ∀ n, Price p (v q θ x n)
  color (q) : Color S.P σ (Pulse.reach S.P) (v q)
  both (q θ n) : Neck.Both neckGap (fun X => v q θ (angle (neckWidth*X)) n)
  neutral (q θ θ') (x : K) (hx : x ∈ span S) (small : x ∉ far S.P) (n) :
    v q θ x n = v q θ' x n
  yawing (q θ) (x : K) (hx : x ∈ span S) (small : x ∉ far S.P) (n) :
    Hol (fun z => v q θ z.1 (yaw S.Q z.2.1 z.2.2))
      (relBall S.w x ×ˢ kBall S.P.p 0 ×ˢ kBall S.w n)

lemma across (ht : T.OK) : voyage S.w T.r ⊆ span S := voyage_anti le_rfl (by price [ht.high])

lemma along (hs : S.OK) : lane S.w ⊆ span S := lane_voyage hs.good.w0

lemma span_far (hs : S.OK) : far S.P ⊆ span S := hs.good.far_sub.trans (along hs)

lemma afloat_span (hs : S.OK) (hx : x ∈ span S) : Afloat x :=
  voyage_afloat hs.good.w0 (by price []) hx

lemma tiny (hs : S.OK) (hx : x ∈ span S) (h : x ∉ far S.P) :
    Price ((s 800 : ℝ)-s 430) x := by
  have a : ¬ bodyAngle burner ≤ x := fun b => h ⟨.inl b,hx.2⟩
  zprice +sign [lt_of_not_ge a,exact_burn,(afloat_span hs hx).pos]

lemma tiny_s (hs : S.OK) (ht : T.OK) (hx : x ∈ span S) (h : x ∉ far S.P) :
    High 0 (T.short .center x) := by
  rw [BandSpec.short]
  zprice [ht.eps_cost,tiny hs hx h,val_rho (afloat_span hs hx).sector,T.N_exact]

lemma tiny_reach (hs : S.OK) (hx : x ∈ span S) (h : x ∉ far S.P) :
    relBall S.w x ⊆ span S := by
  refine fun _ hy => voyage_stay_rel hs.good.w0 hx hy ?_
  change High _ _
  zprice [mem_relBall.mp hy,tiny hs hx h,(afloat_span hs hx).pos.ne',hs.good.w0]

lemma in_window {r : K} (nz : r ≠ 0) (h : High 0 ((y-x)/r)) : y ∈ window x r :=
  ⟨_,h,by beta_reduce; rw [mul_div_cancel₀ _ nz]; abel⟩

lemma peek_center (hu : Cloth S σ u) (hs : S.OK) (ht : T.OK) (q)
    (z : Peek S T .center) (f : Fits z.x) :
    Arc (fun t => u q 0 (T.toAngle .center (z.r t)) (z.l t)) := by
  let x := T.toAngle .center z.x
  have vx : x ∈ span S := across ht (from_reach hs ht z.here f)
  have a := afloat_span hs vx
  have i : T.short .center x = z.x := sa_cancel ..
  have rel t (h : t ∈ delta) : T.toAngle .center (z.r t) ∈ relBall z.w x := by
    have b := afloat hs ht (z.voy hs ht f h)
    have v := short_motion T .center a.sector b.sector
    rw [sa_cancel,i] at v
    have p : valZ z.x = valZ x + valZ T.N := by
      rw [← i,BandSpec.short]
      zprice [val_rho a.sector]
    rw [mem_relBall]
    zprice [p,v,a.pos.ne',T.N_exact,mem_relBall.mp (z.radial _ h).2]
  by_cases far : x ∈ far S.P
  · have e := within_dock ht a.sector (d:=.center) (by rwa [i])
    rw [Dock.home,sub_zero] at e
    have c := (wid hs).center_of_price (x:=x) (by zprice [e])
    refine (hu.color q).hol_end hs.good.ready x far c.not_middle z.n
      (.pair (.const _) ((z.bend ht).pair z.al))
      (fun t h => ⟨trivial,?_,z.small hs h⟩)
    rw [GlyphOK.window_center c a.pos.ne']
    exact relBall_anti (z.mode.bounds hs).1 (rel t h)
  have big : z.w = S.w := by
    rcases z.mode with g|⟨_,y⟩
    · exact g
    rw [← i,BandSpec.shortY,BandSpec.short] at y
    unfold massUnit burner at y
    exfalso
    zprice [y,tiny hs vx far,a.pos.ne',val_rho a.sector,T.N_exact]
  have b : Arc (fun t => yaw S.Q (-z.φ t) (z.l t)) :=
    Paint.yaw_arc hs.good z.aφ.neg (fun t h => by
      rw [kBall_eq_disc,mem_disc]
      zprice [show High _ _ from z.yawing _ h]) z.al
  have g := hu.yawing q 0 x vx far z.n ((z.bend ht).pair (z.aφ.pair b))
    (fun t h => ⟨by rw [← big]; exact rel t h,z.yawing _ h,by
      simpa only [big,← Yaw.add hs.good.ortho,neg_add_cancel,Yaw.zero hs.good.ortho] using
        Yaw.move hs.good.ortho (z.angular _ h) (-z.φ t)⟩)
  simpa only [← Yaw.add hs.good.ortho,add_neg_cancel,Yaw.zero hs.good.ortho] using g

lemma peek_wall (hu : Cloth S σ u) (hs : S.OK) (ht : T.OK) (q)
    (z : Peek S T .wall) (f : Fits z.x) :
    Arc (fun t => u q 0 (T.toAngle .wall (z.r t)) (z.l t)) := by
  have v := across ht (from_reach hs ht z.here f)
  have a := afloat_span hs v
  have i : Fits (T.short .wall (T.toAngle .wall z.x)) := by rwa [sa_cancel]
  have g : T.toAngle .wall z.x ∈ far S.P := by
    by_contra n
    cases distinct ht a.sector i (d':=.center)
      (by unfold Fits; zprice [tiny_s hs ht v n])
  have e := within_dock ht a.sector i
  rw [Dock.home,wallAngle] at e
  have edge := (wid hs).edge_of_price (x:=T.toAngle .wall z.x) (by zprice [e])
  refine (hu.color q).hol_end hs.good.ready _ g edge.not_middle z.n
    (.pair (.const _) ((z.bend ht).pair z.al))
    (fun t h => ⟨trivial,?_,z.small hs h⟩)
  change T.toAngle .wall (z.r t) ∈ window _ _
  rw [hs.good.radius_edge edge]
  refine in_window ?_ ?_ <;> zprice +sign [ht.high,mon_pos (c 180),z.step_bend hs ht f h]

@[expose] def Clocked (S : Stage) (p : ℝ) (v : Rail A) : Prop :=
  ∀ θ, ∀ x ∈ span S, ∀ n, TimeHol p (fun q => v q θ x n)

lemma cloth_offshore (hu : Cloth S σ u) (hs : S.OK) (ht : T.OK)
    (h : ∀ θ, ∀ x ∈ voyage S.w T.r, ∀ n, TimeHol 0 (fun q => u q θ x n)) :
    Offshore S T u where
  lifts := hu.lifts.mono (fun _ z => ⟨trivial,across ht z.2⟩)
  bound :=
    let ⟨p,e⟩ := hu.bound
    ⟨p,fun _ _ _ hx => e _ _ _ (across ht hx)⟩
  time := h
  both q n := both_shrink (g:=fun x => u q 0 x n) ht (hu.both q 0 n)
  neutral q θ θ' x hx _ f n := by
    by_cases g : x ∈ far S.P
    · exact (hu.color q).neutral x g (cap_end hs ht (afloat hs ht hx).sector f) θ θ' n
    · exact hu.neutral q θ θ' x (across ht hx) g n
  peek q d := by
    cases d
    · exact peek_center hu hs ht q
    · exact peek_wall hu hs ht q

/-! ### Extending after a cutoff -/

@[expose] def liftLeg (T : BandSpec) (X : K) (v : Rail A) : Rail A :=
  fun q θ x n => rise X (T.short .center x) • v q θ x n

lemma liftLeg_tiny (hx : High 0 (T.short .center x)) (hX : Low 0 X) (h : 0 < X) (q θ n) :
    liftLeg T X u q θ x n = 0 := by
  rw [liftLeg,rise_zero h (by zprice +sign [hx,hX,h]),zero_smul]

lemma burn_lt_of_long (ht : T.OK) (hx : x ∈ track T.r) (k : Low 0 (T.short .center x)) :
    bodyAngle burner < x := by
  have v : x ∈ voyage 0 T.r := of_long ht hx k
  have a := voyage_afloat le_rfl ht.r_pos.le v
  rw [BandSpec.short] at k
  zprice +sign [a.pos,val_rho a.sector,k,ht.eps_cost,T.N_exact,exact_burn]

lemma far_of_burn (ht : T.OK) (hx : x ∈ track T.r) (b : bodyAngle burner ≤ x) :
    x ∈ far S.P := by
  have y : x ∈ track (c 180) := kThick_anti (by price [ht.high]) hx
  rw [track_eq] at y
  exact mem_far.mpr ⟨.le b,y.2⟩

lemma far_of_long (ht : T.OK) (hx : x ∈ track T.r) (k : Low 0 (T.short .center x)) :
    x ∈ far S.P :=
  far_of_burn ht hx (burn_lt_of_long ht hx k).le

open ZoomCalc.LiftsOn in
lemma liftLeg_lifts (hu : Cloth S σ u) (hs : S.OK) (ht : T.OK)
    (hX : Low 0 X) (h : 0 < X) :
    LiftsOn (liftLeg T X u).eval (Set.univ ×ˢ belt (track T.r)) := by
  refine (((lifts_rise X).comp
    ((lifts_short T .center).comp id.snd.snd.fst (fun _ k => sect ht k.2))
    (fun _ _ => trivial)).smul (hu.lifts.comp
      (id.fst.pair (id.snd.fst.pair
        (((const (bodyAngle burner)).max id.snd.snd.fst).pair id.snd.snd.snd))) ?_)).congr ?_
  · intro z k
    refine ⟨trivial,span_far hs ?_⟩
    change max _ _ ∈ far S.P
    rcases le_total (bodyAngle burner) z.2.2.1 with b|b
    · rw [max_eq_right b]; exact far_of_burn ht k.2 b
    · rw [max_eq_left b]; exact far_burn
  · rintro ⟨q,θ,x,n⟩ k
    change rise X (T.short .center x) • u q θ (max _ x) n = liftLeg T X u q θ x n
    by_cases a : Low 0 (T.short .center x)
    · rw [max_eq_right (burn_lt_of_long ht k.2 a).le]; rfl
    rw [liftLeg,rise_zero h (by zprice +sign [a,hX,h]),zero_smul,zero_smul]

lemma wide_radial (hu : Cloth S σ u) (hs : S.OK) (ht : T.OK) (q)
    (hx : x ∈ track T.r) (o : x ∉ middle S.P) (k : Low 0 (T.short .center x)) (θ n) :
    Arc (fun t => u q θ (x+(halo S.P T.r).rad x*t) n) := by
  let D := (halo S.P T.r).rad x
  let y t := x+D*t
  have move t (h : t ∈ delta) : y t ∈ sector :=
    sect ht ((wide hs ht).ready.stay x hx o t h).1
  have ay : Arc y := (Arc.const _).add ((Arc.const _).mul .id)
  have far := far_of_long (S:=S) ht hx k
  have useWindow (m : ∀ t ∈ delta, y t ∈ window x ((Pulse.reach S.P).rad x)) :
      Arc (fun t => u q θ (y t) n) :=
    (hu.color q).hol_end hs.good.ready x far o n (.pair (.const _) (ay.pair (.const _)))
      (fun _ h => ⟨trivial,m _ h,mem_kBall⟩)
  have dy t : y t-x = D*t := add_sub_cancel_left ..
  by_cases cen : Center S.P x
  case neg =>
    have e := ((wide hs ht).ready.ends x hx o).resolve_left cen
    have d : D = mon T.r + |depth x| := by simp [D,halo,cen,depth,wallAngle]
    refine useWindow (fun t h => ?_)
    rw [hs.good.radius_edge e]
    refine in_window ?_ ?_ <;>
      zprice +sign [mon_pos (c 180),ht.high,show High 0 t from h,d,dy t]
  have d : D = mon T.r + mon S.P.p * |x| := by simp [D,halo,cen]
  have a := afloat_span hs (span_far hs far)
  have v := val_rho a.sector
  rw [BandSpec.short] at k
  by_cases small : High (c 185) x
  case neg =>
    refine useWindow (fun t h => ?_)
    rw [GlyphOK.window_center cen a.pos.ne',mem_relBall]
    zprice [small,d,dy t,show High 0 t from h,ht.high,hs.good.tier.2]
  have b := neck_of a.pos small (by zprice [k,v,ht.eps_cost,T.N_exact])
  let r t := (rho (y t)-rho x) * (rho x)⁻¹
  refine (((hu.both q θ n).arc b).comp
    (g:=r) (((hol_rho ay move).sub (.const _)).mul (.const _)) ?_).congr ?_
  · intro t h
    change High 0 ((rho (y t)-rho x) * (rho x)⁻¹)
    zprice [k,d,v,dy t,val_rho_sub (move t h) a.sector,T.N_exact,
      show High 0 t from h,hs.good.nonneg]
  · intro t h
    have g : neckWidth*(rho x/neckWidth * (1+r t)) = rho (y t) := by
      unfold r
      field_simp [neckWidth_pos.ne',show rho x ≠ 0 by zprice [k]]
      ring
    beta_reduce
    rw [g,angle_rho (move t h)]

lemma liftLeg_cool (hu : Cloth S σ u) (hs : S.OK) (ht : T.OK)
    (hX : Low 0 X) (h : 0 < X) (q) :
    Cool S.P σ T.r (liftLeg T X u q) := by
  have c := rise_cool hs ht σ .center hX
  apply Color.of_mid
  · have a := Color.smul (c.mid (wide hs ht).ready) ((hu.color q).mid hs.good.ready)
      hs.good.good.ready_bare
    exact a
  · change LiftsOn (fun z => (liftLeg T X u).eval (q,z)) (belt (track T.r))
    exact (liftLeg_lifts hu hs ht hX h).comp (.pair (.const q) .id)
      (fun _ z => ⟨trivial,z⟩)
  · intro x hx o θ φ n
    by_cases k : High 0 (T.short .center x)
    · rw [liftLeg_tiny k hX h,liftLeg_tiny k hX h]
    rw [liftLeg,liftLeg,(hu.color q).neutral x (far_of_long ht hx (by zprice [k])) o θ φ]
  · intro x hx o θ n
    by_cases k : High 0 (T.short .center x)
    · exact (Hol.const _).congr (fun _ _ => (liftLeg_tiny k hX h ..).symm)
    exact (Hol.const _).smul ((hu.color q).angle x (far_of_long ht hx (by zprice [k])) o θ n)
  · intro x hx o θ n
    by_cases k : High 0 (T.short .center x)
    · refine (Arc.const _).congr (fun t g => (liftLeg_tiny ?_ hX h ..).symm)
      have a := short_small_move (σ:=σ) (y:=x+(halo S.P T.r).rad x*t)
        hs ht .center hx (by rw [band,ite_eq_right o]; exact ⟨_,g,rfl⟩)
      zprice [k,a]
    exact (c.radial x hx o θ n).smul (wide_radial hu hs ht q hx o (by zprice [k]) θ n)

lemma half_pos : (0:K) < 1/2 := by karith

lemma half_low : Low 0 ((1:K)/2) := by zprice []

lemma liftLeg_stave (hu : Cloth S σ u) (l : Lines S T u) (hs : S.OK) (ht : T.OK) :
    Stave S T σ (liftLeg T (1/2) u) := by
  refine mk_stave hs ht (liftLeg_lifts hu hs ht half_low half_pos)
    (liftLeg_cool hu hs ht half_low half_pos) (fun θ x hx n => ?_)
  by_cases k : High 0 (T.short .center x)
  · simp only [liftLeg_tiny k half_low half_pos]
    exact .zero
  exact (l θ _ (of_long ht hx (by zprice [k])) n).const_smul _

lemma cloth_keep (hu : Cloth S σ u) (l : Lines S T u) (hs : S.OK) (ht : T.OK) :
    Long S T σ (fun q θ x n => T.keep 1 x • u q θ x n) := by
  refine ((liftLeg_stave hu l hs ht).keep hs ht le_rfl (by zprice [])).congr hs ht ?_
  intro q θ x hx n
  rcases le_total (T.short .center x) 1 with k|k
  · simp [BandSpec.keep,rise_zero zero_lt_one k]
  · rw [liftLeg,rise_one half_pos (by simpa using k),one_smul]

lemma cut_one (ht : T.OK) : Cutoff T 1 := ⟨le_rfl, by zprice [ht.β_pos]⟩

lemma partition (hs : S.OK) (ht : T.OK) (hx : x ∈ voyage S.w T.r) (h : Cutoff T X) :
    T.keep X x + (1-rise X (T.short .center x)) + (1-rise X (T.short .wall x)) = 1 := by
  by_cases p : Price (-T.β) (T.short .center x)
  · have n : ¬ Price (-T.β) (T.short .wall x) := fun q =>
      by cases distinct ht (afloat hs ht hx).sector (fits ht p) (fits ht q)
    rw [BandSpec.keep,h.off hs ht (reach hs ht _ hx) n]; ring
  · rw [BandSpec.keep,h.off hs ht (reach hs ht _ hx) p]; ring

lemma cloth_parcel (hu : Cloth S σ u) (l : Lines S T u) (hs : S.OK) (ht : T.OK) :
    Parcel S T (lay S T σ u) := by
  have o := cloth_offshore hu hs ht
    (fun _ _ hx _ => (l _ _ hx _).band.hol.mono (sub_nonpos.mpr ht.freq))
  have m d := moored o l hs ht (cut_one ht) d σ
  have short d := (parcel_close (m d) hs ht).batch
  have k := cloth_keep hu l hs ht
  refine Parcel.congr
    (batch_add (batch_add (parcel_long k hs ht).batch (short .center) hs ht)
      (short .wall) hs ht)
    (eq_on hs ht (fun θ t x hx n => ?_))
  have plus (a b : TField A) : S.on (a+b) θ t x n = S.on a θ t x n + S.on b θ t x n := rfl
  rw [plus,plus,
    moor_run o l hs ht (cut_one ht) _ _ θ t hx, moor_run o l hs ht (cut_one ht) _ _ θ t hx,
    rolls_lay k hs ht θ t x hx n _ (chosen _), lines_rolls l hs ht σ θ t x hx n _ (chosen _)]
  simp only [faceStroke,← add_smul,partition hs ht hx (cut_one ht),one_smul]

/-! ### Projection -/

lemma cloth_lifts (hu : Cloth S σ u) (θ) (hx : x ∈ span S) (n) :
    Lifts (fun q => u q θ x n) :=
  hu.lifts.comp (.pair .id (.const (θ,x,n))) (fun _ _ => ⟨trivial,hx⟩)

open ZoomCalc.LiftsOn in
lemma cloth_lp (hu : Cloth S σ u) (hs : S.OK) (p) :
    Cloth S σ (fun q θ x n => LP p (fun r => u r θ x n) q) where
  lifts := by
    have h := lifts_act (LPSpool_ok p) hu.lifts
    rw [LPSpool_act] at h
    exact h
  bound :=
    let ⟨v,b⟩ := hu.bound
    ⟨v,fun _ _ _ hx _ => LP_price (cloth_lifts hu _ hx _) (fun _ _ => b _ _ _ hx _)⟩
  color q := by
    rw [← LPSpool_act]
    exact color_act (LPSpool_ok p) hs.good.ready
      (hu.lifts.mono (fun _ h => ⟨trivial,span_far hs h.2⟩)) hu.color q
  both q θ n := by
    have v X h := along hs (neck_lane hs.good.w0 (X:=X) h)
    obtain ⟨_,b⟩ := hu.bound
    rw [← LPSpool_act]
    exact both_act (fun r => hu.both r θ n)
      (hu.lifts.comp (id.fst.pair ((const θ).pair
        ((lifts_angle.comp ((const _).mul id.snd) (fun _ _ => trivial)).pair (const n))))
        (fun _ h => ⟨trivial,v _ h.2⟩))
      (fun _ X h => b _ _ _ (v X h) _) (LPSpool_ok p) q
  neutral q θ θ' x hx sm n := by simp_rw [fun r => hu.neutral r θ θ' x hx sm n]
  yawing q θ x hx sm n _ a m :=
    LP_arc p (fun _ h => cloth_lifts hu θ (tiny_reach hs hx sm (m h).1) _)
      (fun r => hu.yawing r θ x hx sm n a m) q

lemma cloth_sub (hu : Cloth S σ u) {v} (hv : Cloth S σ v) (hs : S.OK) :
    Cloth S σ (fun q θ x n => u q θ x n - v q θ x n) where
  lifts := hu.lifts.sub hv.lifts
  bound :=
    let ⟨a,i⟩ := hu.bound
    let ⟨b,j⟩ := hv.bound
    ⟨min a b,fun _ _ _ hx _ => ((i _ _ _ hx _).mono (min_le_left ..)).sub
      ((j _ _ _ hx _).mono (min_le_right ..))⟩
  color q := (hu.color q).sub (hv.color q) hs.good.ready
  both q θ n := (hu.both q θ n).sub (hv.both q θ n)
  neutral q _ _ _ hx sm _ := congrArg₂ (·-·) (hu.neutral q _ _ _ hx sm _) (hv.neutral q _ _ _ hx sm _)
  yawing _ _ _ hx sm _ := (hu.yawing _ _ _ hx sm _).sub (hv.yawing _ _ _ hx sm _)

lemma cloth_rail (hu : Cloth S σ u) (hs : S.OK) (ht : T.OK) (k : Selector) :
    Cloth S σ (k.rail T u) :=
  k.operations
    (P:=fun F => Cloth S σ (fun q θ x n => F (fun t => u t θ x n) q))
    ht hu (fun p _ => cloth_lp hu hs p) (fun _ _ i j => cloth_sub i j hs)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Screen.Pulse.Packet.splitting

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Packet
