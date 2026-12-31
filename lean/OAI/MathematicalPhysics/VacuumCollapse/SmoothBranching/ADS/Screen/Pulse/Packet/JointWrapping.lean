module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Packet.JointLand
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Outfitting high pulses

ADS qpre: import of long pencil pulses and products by slow coefficients.

Both come originally as fields or profiles controlled geometrically all the
way down to the gate (and through the halos). `Land` lets us convert such
profiles into center and wall patches, or long legs.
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

/-! ## A slow clock for coefficients -/

/-- Smooth clipping well beyond the support. -/
@[expose] def clip (q : K) : K :=
  q * (1-rise 1 (q*mon (s 447))) * (1-rise 1 (-(q*mon (s 447))))

lemma clip_eq (ht : T.OK) (p : Price (-T.β) x) : clip x = x := by
  rw [clip,rise_zero zero_lt_one (by zprice +sign [p,ht.buffer.2]),
    rise_zero zero_lt_one (by zprice +sign [p,ht.buffer.2])]
  simp

lemma clip_price (q) : Price (-(s 447 : ℝ)) (clip q) := by
  unfold clip
  by_cases h : Price (-(s 447 : ℝ)) q
  · zprice [h,rise_price 1 (q*mon (s 447)),rise_price 1 (-(q*mon (s 447)))]
  rcases le_total q 0 with e|e
  · rw [rise_one (r := -_) zero_lt_one (by zprice +sign [e,h])]
    simp
  rw [rise_one zero_lt_one (by zprice +sign [e,h])]
  simp

lemma lifts_clip : Lifts clip := by
  have l : Lifts (fun q => q*mon (s 447)) := LiftsOn.id.mul (.const _)
  exact (LiftsOn.id.mul ((LiftsOn.const _).sub
    ((lifts_rise 1).comp l fun _ _ => trivial))).mul ((LiftsOn.const _).sub
    ((lifts_rise 1).comp l.neg fun _ _ => trivial))

lemma clip_time : TimeHol (-21) clip := by
  intro q g ag hg
  change ∀ ⦃t⦄, t ∈ delta → High (-21) (g t - q) at hg
  have a := ag.mul (Arc.const (mon (s 447)))
  have e (t) (h : t ∈ delta) : High 0 ((g t - g 0)*mon (s 447)) := by
    have h₀ : High (-21) (g 0 - q) := hg zero_mem_delta
    have h₁ : High (-21) (g t - g 0) := by rw [← sub_sub_sub_cancel_right _ _ q]; zprice [hg h,h₀]
    zprice [h₁]
  refine (ag.mul ((Arc.const _).sub (rise_arc (X := 1) (by zprice []) a ?_))).mul
    ((Arc.const _).sub (rise_arc (X := 1) (by zprice []) a.neg ?_))
  · intro t h; rw [← sub_mul]; zprice [e t h]
  · intro t h; rw [neg_sub_neg,← sub_mul]; zprice [e t h]

@[expose] def delay (T : BandSpec) (q : K) : K := clip q / T.N

lemma delay_time (T : BandSpec) : TimeHol (-21) (delay T) := by
  intro q g a h
  simp only [delay,div_eq_mul_inv]
  exact (clip_time q a h).mul (.const _)

lemma delay_price (ht : T.OK) (q) : Price (c 165) (delay T q) := by
  unfold delay
  zprice [ht.high,T.N_exact,clip_price q]

@[expose] def wrap (S : Stage) (T : BandSpec) (σ : Dir) (m : TField A) : Rail A :=
  fun q θ x n => S.on m θ (S.G.face σ θ x n + delay T q) x n

variable {m : TField A}

lemma span_pt (hs : S.OK) (hx : x ∈ span S) (t n) : pt t x n ∈ sea S.w (c 180) :=
  pt_mem_sea hs.good.w0 (by price []) hx _ _

lemma span_track (hs : S.OK) : span S ⊆ track (c 160) :=
  fun _ h => kThick_anti (by price [] : (c 160 : ℝ) ≤ c 180) (voyage_track hs.good.w0 h)

lemma span_time (hm : Linseed S m) (hs : S.OK) (hx : x ∈ span S) (θ n) :
    TimeHol (c 160) (fun t => S.on m θ t x n) :=
  fun t => hm.time _ _ _ (span_pt hs hx t n)

lemma wrap_time (hm : Linseed S m) (hs : S.OK) (ht : T.OK) (σ) :
    Clocked S (-21) (wrap S T σ m) := by
  intro θ x hx n q a g h
  refine span_time hm hs hx θ n (S.G.face σ θ x n)
    ((Arc.const _).add (delay_time T q g h)) (fun t _ => ?_)
  change High _ (_ + delay T (a t) - _)
  rw [add_sub_cancel_left]
  zprice [delay_price ht (a t)]

lemma pulled (T : BandSpec) (m : TField A) (σ q) :
    wrap S T σ m q =
      S.pull m σ (mon (c 165)) (delay T q/mon (c 165)) := by
  funext θ x n
  rw [wrap,Stage.pull,mul_div_cancel₀ _ (mon_pos _).ne']

lemma pulled_ok (ht : T.OK) (q) : Price 0 (delay T q/mon (c 165)) := by
  zprice [delay_price ht q]

open ZoomCalc.LiftsOn in
lemma span_lifts (hm : Linseed S m) (hs : S.OK) :
    LiftsOn (fun z => S.on m z.2.1 z.1 z.2.2.1 z.2.2.2) (Set.univ ×ˢ belt (span S)) := by
  have l : LiftsOn (Function.uncurry m) (Set.univ ×ˢ sea S.w (c 180)) :=
    coord_iff.mpr hm.lifts_coord
  exact l.comp ((id.snd.fst.add (id.fst.smul (const S.ν))).pair
    (lifts_pt.comp (id.fst.pair id.snd.snd)
      (fun _ h => ⟨trivial,(afloat_span hs h.2).sector,trivial⟩)))
      fun _ h => ⟨trivial,span_pt hs h.2 _ _⟩

open ZoomCalc.LiftsOn in
lemma wrap_lifts (hm : Linseed S m) (hs : S.OK) (T σ) :
    LiftsOn (wrap S T σ m).eval (Set.univ ×ˢ belt (span S)) := by
  have l : Lifts (delay T) := by
    unfold delay
    simp only [div_eq_mul_inv]
    exact lifts_clip.mul (const _)
  exact (span_lifts hm hs).comp
    ((((hs.cool σ).lifts.comp id.snd (fun _ h =>
      span_track hs h.2)).add
      (l.comp id.fst (fun _ _ => trivial))).pair id.snd)
      fun _ h => ⟨trivial,h.2⟩

lemma cup_span (hs : S.OK) : cup S.w ⊆ span S := cup_voyage hs.good.w0

lemma cup_edge (hs : S.OK) (hx : x ∈ cup S.w) : x ∉ middle S.P :=
  ((wid hs).center_of_price (by zprice [cup_exact hs.good.w0 hx])).not_middle

lemma cup_wrap (hm : Linseed S m) (hs : S.OK) (T σ q θ) (hx : x ∈ cup S.w) (n) :
    Hol (fun z => wrap S T σ m q θ z.1 (yaw S.Q z.2.1 z.2.2))
      (relBall S.w x ×ˢ kBall S.P.p 0 ×ˢ kBall S.w n) := by
  have H : Hol (fun z => S.on m θ z.1 z.2.1 (yaw S.Q z.2.2.1 z.2.2.2))
      (kBall (c 160) (delay T q) ×ˢ relBall S.w x ×ˢ kBall S.P.p 0 ×ˢ kBall S.w n) :=
    hol_prod (fun _ _ => hm.compact _ _ _ _ hx) (fun z h =>
      span_time hm hs (cup_span hs (cup_stay hs.good.w0 hx h.1)) θ
        (yaw S.Q z.2.1 z.2.2) (delay T q))
  intro f a g
  have b := Paint.yaw_arc hs.good a.snd.fst (fun _ h => (g h).2.1) a.snd.snd
  have v {t} (h : t ∈ delta) := cup_stay hs.good.w0 hx (g h).1
  refine H (((box_hol (hs.cool σ) (wid hs) θ (span_track hs (cup_span hs hx)) n
    (.pair (.const θ) (a.fst.pair b)) ?_).add (.const (delay T q))).pair a) ?_
  · intro t h
    refine ⟨mem_kBall,?_,?_⟩
    · change High _ ((f t).1-x)
      zprice [cup_exact hs.good.w0 hx,cup_exact hs.good.w0 (v h)]
    · rw [cost,ite_eq_right (cup_edge hs hx)]
      exact Yaw.zero hs.good.ortho n ▸ Yaw.ball hs.good.ortho hs.good.nonneg
        (g h).2.1 (kBall_anti hs.good.lt.le (g h).2.2)
  · intro t h
    refine ⟨?_,g h⟩
    change High _ (S.G.face σ θ (f t).1 (yaw S.Q (f t).2.1 (f t).2.2) + _ - _)
    rw [add_sub_cancel_right]
    have p : Price 0 (σ.val : K) := by cases σ <;> simp [Rays.Dir.val, Price.one]
    zprice [hs.price σ θ _ (yaw S.Q (f t).2.1 (f t).2.2)
      (span_track hs (cup_span hs (v h))),p,cup_exact hs.good.w0 (v h)]

lemma cup_near (hs : S.OK) (hx : x ∈ span S) (k : x ∉ far S.P) :
    x ∈ cup S.w ∨ x ∈ near S.w := by
  rw [span,← cup_union_lane (by price [hs.good.width.1])] at hx
  exact hx.imp_right fun h => (far_or_near _ h).resolve_left k

lemma wrap_cloth (hm : Linseed S m) (hs : S.OK) (ht : T.OK) (σ) :
    Cloth S σ (wrap S T σ m) where
  lifts := wrap_lifts hm hs T σ
  bound :=
    let ⟨_,h⟩ := hm.bound
    ⟨_,fun _ _ _ hx _ => h _ _ (span_pt hs hx _ _)⟩
  color q := by rw [pulled]; exact (hm.stretch σ).color _ (pulled_ok ht q)
  both q θ n := by rw [pulled]; exact (hm.stretch σ).both _ (pulled_ok ht q) _ _
  neutral q θ θ' x hx k n := by
    rcases cup_near hs hx k with c|c
    · rw [wrap,wrap,(hs.cool σ).neutral x (span_track hs hx) (cup_edge hs c) θ θ']
      exact hm.neutral _ _ _ _ _ c
    · rw [pulled]; exact (hm.stretch σ).neutral _ (pulled_ok ht q) _ _ _ c _
  yawing q θ x hx k n := by
    rcases cup_near hs hx k with c|c
    · exact cup_wrap hm hs T σ q θ c n
    · rw [pulled]; exact (hm.stretch σ).near_hol _ (pulled_ok ht q) _ _ c _

lemma wrap_run (ht : T.OK) {θ t n} (p : Price (-T.β) (T.N*(t-S.G.face σ θ x n))) :
    faceStroke S T σ (wrap S T σ m) θ t x n = S.on m θ t x n := by
  rw [faceStroke,wrap,delay,clip_eq ht p,mul_div_cancel_left₀ _ T.N_ne,add_sub_cancel]

lemma wrap_shift (hm : Linseed S m) (hs : S.OK) (ht : T.OK)
    (hx : x ∈ voyage S.w T.r) (θ t n) {j} (i : IntK j) :
    S.on m θ t x n = S.on m (S.turnPhase θ j) (t-K.pi*j) x n :=
  Stage.on_shift hm.per hm.deck θ t x n (fun _ => span_pt hs (across ht hx) _ _) i

lemma wrap_off (hm : Linseed S m) (hs : S.OK) (ht : T.OK) (σ) :
    Offshore S T (wrap S T σ m) :=
  cloth_offshore (wrap_cloth hm hs ht σ) hs ht
    fun θ x h n => (wrap_time hm hs ht σ θ x (across ht h) n).mono (by norm_num)

@[expose] def wrapD (S : Stage) (T : BandSpec) (d) (m : TField A) :=
  land S T d .plus (wrap S T .plus m)

@[expose] def wrapF (S : Stage) (T : BandSpec) (σ) (m : TField A) :=
  liftLeg T (1/2) (wrap S T σ m)

lemma wrapF_run (ht : T.OK) {θ t n} (k : 1 ≤ T.short .center x)
    (p : Price (-T.β) (T.N*(t-S.G.face σ θ x n))) :
    faceStroke S T σ (wrapF S T σ m) θ t x n = S.on m θ t x n := by
  rw [faceStroke,wrapF,liftLeg,rise_one half_pos (by simpa),one_smul]
  exact wrap_run ht p

include R in
lemma wrapD_run (hm : Linseed S m) (hs : S.OK) (ht : T.OK)
    (hx : x ∈ voyage S.w T.r) {θ t n} (k : Price (-T.β) (T.short d x))
    (p : Price (-T.β) (T.N*(t-S.event d n))) :
    dockStroke S T d (wrapD S T d m) θ t x n = S.on m θ t x n := by
  have e := land_run (wrap_off hm hs ht .plus) hs ht .plus θ t hx k n
  have s := shift_eq hs ht .plus θ hx (fits ht k) n
  rw [show hop d .plus = 0 by cases d <;> rfl,mul_zero,sub_zero] at e s
  refine e.trans (wrap_run ht ?_)
  rw [← sub_sub_sub_cancel_right t _ (S.event d n),mul_sub,← s]
  exact p.sub (shift_price hs ht _ (reach hs ht d hx) k n)

lemma wrapD_time (hm : Linseed S m) (hs : S.OK) (ht : T.OK)
    (hx : x ∈ T.reach S.w d) (n) :
    TimeHol (-21) (fun q => wrapD S T d m q x n) := by
  obtain ⟨a,b⟩ := cap_ok hs ht hx
  simp only [wrapD,land,sub_eq_add_neg]
  exact (wrap_time hm hs ht _ _ _ (across ht (from_reach hs ht a b)) _).shift _

lemma wrapF_time (hm : Linseed S m) (hs : S.OK) (ht : T.OK)
    (hx : x ∈ track T.r) (θ n) : TimeHol (-21) (fun q => wrapF S T σ m q θ x n) := by
  by_cases k : High 0 (T.short .center x)
  · simp only [wrapF,liftLeg_tiny k half_low half_pos]
    exact .const _
  exact (TimeHol.const _).smul
    (wrap_time hm hs ht _ _ _ (across ht (of_long ht hx (by zprice [k]))) _)

/-! ## Multiplication -/

lemma leg_lifts {f : Rail A}
    (l : LiftsOn f.eval (Set.univ ×ˢ belt (track T.r)))
    (h : x ∈ track T.r) (θ n) : Lifts (fun q => f q θ x n) :=
  l.comp (.pair .id (.const (θ,x,n))) (fun _ _ => ⟨trivial,h⟩)

section
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  {R' : Type} [Reps B R'] [AddCommGroup R'] [Module ℝ R'] [RepsCart B R']
  {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
  {R'' : Type} [Reps C R''] [AddCommGroup R''] [Module ℝ R''] [RepsCart C R'']
variable {v : TField B}

lemma tied (L : A →ₗ[K] B →ₗ[K] C) (ht : T.OK) {f g}
    (s : T.string f) (l : Lifts f) (m : Lifts g) (b : TimeHol (-21) g) :
    T.string (fun q => L (f q) (g q)) :=
  ⟨s.band.slow l b m (by price [ht.narrow,ht.span])
    (fun _ => by price [ht.narrow]) L.flip,fun q z => s.support q (by contrapose! z; simp [z])⟩

include R R' R'' in
lemma leg_product (hv : Linseed S v) (hs : S.OK) (ht : T.OK)
    (L : A →ₗ[K] B →ₗ[K] C) {f} (hf : Long S T σ f) :
    Long S T σ (fun q θ x n => L (f q θ x n) (wrapF S T σ v q θ x n)) := by
  have h := wrap_cloth hv hs ht σ
  have l : LiftsOn (wrapF S T σ v).eval (Set.univ ×ˢ belt (track T.r)) :=
    liftLeg_lifts h hs ht half_low half_pos
  refine ⟨mk_stave hs ht (hf.lifts.bilinear l L) (fun q => (hf.cool q).bilinear
    (liftLeg_cool h hs ht half_low half_pos q) (wide hs ht).ready L) ?_,?_⟩
  · exact fun θ x hx n => tied L ht (hf.string θ _ hx n)
      (leg_lifts hf.lifts hx θ n) (leg_lifts l hx θ n)
      (wrapF_time hv hs ht hx θ n)
  · exact fun q θ x hx n z => hf.support q θ x hx n (by contrapose! z; simp [z])

lemma dock_lifts {f : Slip A} (l : LiftsOn f.eval (zone S T d))
    (h : x ∈ T.reach S.w d) (n) : Lifts (fun q => f q x n) :=
  l.comp (.pair .id (.const (x,n))) fun _ _ => ⟨trivial,h,trivial⟩

include R R' R'' in
lemma dock_product (hv : Linseed S v) (hs : S.OK) (ht : T.OK)
    (L : A →ₗ[K] B →ₗ[K] C) {f} (hf : Close S T d f) :
    Close S T d (fun q x n => L (f q x n) (wrapD S T d v q x n)) := by
  have h := wrap_off hv hs ht .plus
  have l : LiftsOn (wrapD S T d v).eval (zone S T d) := land_lifts h hs ht d .plus
  refine mk_close hs ht (hf.lifts.bilinear l L)
    (fun x hx n => tied L ht (hf.string x hx n)
      (short_lifts hf hx n) (dock_lifts l hx n) (wrapD_time hv hs ht hx n))
    (fun q _ hx _ p => by simp [off_short hf hx p])
    (fun q z p => (see hf hs q z).bilinear (land_peek h hs ht .plus q z p) L) ?_
  rintro q rfl n
  exact (hf.both rfl q n).bilinear (land_both h hs ht .plus q n) L

lemma roll_product (hv : Linseed S v) (hs : S.OK) (ht : T.OK)
    (L : A →ₗ[K] B →ₗ[K] C) {f mark sf g sg}
    (hf : Rolls S T f mark sf) (hg : Rolls S T g mark sg)
    (e : ∀ θ t, ∀ x ∈ voyage S.w T.r, ∀ n, sg θ t x n = L (sf θ t x n) (S.on v θ t x n)) :
    Equal S T g (fun θ p => L (f θ p) (v θ p)) := by
  refine eq_on hs ht (fun θ t x hx n => ?_)
  have i := chosen (t-mark x)
  change _ = L (S.on f θ t x n) (S.on v θ t x n)
  rw [hg _ _ x hx n _ i,hf _ _ x hx n _ i, wrap_shift hv hs ht hx _ _ _ i.1]
  exact e _ _ x hx n

include R R' R'' in
lemma product (hv : Linseed S v) (hs : S.OK) (ht : T.OK)
    (L : A →ₗ[K] B →ₗ[K] C) {o f} (hf : Batch S T o f) :
    Batch S T o (fun θ p => L (f θ p) (v θ p)) := by
  refine generate hf (P := fun g => Batch S T o (fun θ p => L (g θ p) (v θ p))) ?_ ?_ ?_ ?_
  · intro f g h e
    exact h.congr (fun θ _ hp => by rw [e θ hp])
  · intro f g h k
    exact (batch_add h k hs ht).congr (fun _ _ _ => by simp)
  · intro σ u o hu
    have h := leg_product hv hs ht L hu
    refine (for_long h hs ht o).congr
      (roll_product hv hs ht L (rolls_lay hu hs ht) (rolls_lay h hs ht) ?_)
    intro θ t x hx n
    change L (faceStroke S T σ u θ t x n)
      (faceStroke S T σ (wrapF S T σ v) θ t x n) = _
    by_cases z : faceStroke S T σ u θ t x n = 0
    · simp [z]
    rw [wrapF_run ht (hu.support _ _ x (track_of hs hx) _ z _)
      ((hu.string _ _ (track_of hs hx) _).support _ z)]
  · intro d u e hu
    subst e
    have h := dock_product hv hs ht L hu
    refine (parcel_close h hs ht).batch.congr
      (roll_product hv hs ht L (rolls_pit hu hs ht) (rolls_pit h hs ht) ?_)
    intro θ t x hx n
    change L (dockStroke S T d u θ t x n)
      (dockStroke S T d (wrapD S T d v) θ t x n) = _
    by_cases z : dockStroke S T d u θ t x n = 0
    · simp [z]
    rw [wrapD_run hv hs ht hx (hu.support _ _ (reach hs ht d hx) _ z)
      ((hu.string _ (reach hs ht d hx) _).support _ z)]

end

theorem multipliers : ParcelAPI.Multipliers where
  linseed := by
    intro A _ _ _ _ _ B _ _ _ _ _ C _ _ _ _ _ S T o f v hf hv hs ht L
    refine withRaw A ?_
    intro _ _ _ _ _
    refine withRaw B ?_
    intro _ _ _ _ _
    refine withRaw C ?_
    intro _ _ _ _ _
    exact product hv hs ht L hf

/-! ## Cargo through the whole domain -/

@[expose] def valve (S : Stage) (x) := earlyValve S.w (bodyR x)

lemma valve_offside (hx : x ∈ sector) (le : x ≤ bottomAngle S.w) : valve S x = 0 := by
  apply K.smoothTransition.zero_of_nonpos
  have h := (le_bodyAngle hx).mp le
  have : (bodyR x - 3) / mon S.w ≤ 5 := (div_le_iff₀ (mon_pos _)).mpr (by karith [h])
  karith [this]

lemma valve_lane (hs : S.OK) (hx : x ∈ span S) (nz : valve S x ≠ 0) : x ∈ lane S.w :=
  ⟨.inl (le_of_not_ge (fun h => nz (valve_offside (afloat_span hs hx).sector h))),hx.2⟩

lemma valve_far (hs : S.OK) (h : x ∈ far S.P) : valve S x = 1 := by
  have a := afloat_span hs (span_far hs h)
  have p : Low (-(s 430 : ℝ)) (bodyR x) := by
    unfold bodyR
    zprice [far_low hs.good.nonneg h,val_rho a.sector]
  have pos : 0 < bodyR x := div_pos a.rho_pos massUnit_pos
  apply K.smoothTransition.one_of_one_le
  zprice +sign [pos,p,hs.good.w0]

lemma valve_price (S : Stage) (x) : Price 0 (valve S x) :=
  Price.of_le .one (K.smoothTransition.nonneg _) (K.smoothTransition.le_one _)

open ZoomCalc.LiftsOn in
lemma valve_lifts (S : Stage) : LiftsOn (valve S) sector := by
  unfold valve earlyValve bodyR
  simp only [div_eq_mul_inv]
  exact (((const _).mul (((lifts_rho.mul (const _)).sub (const _)).mul (const _))).sub
    (const _)).smoothTransition

lemma valve_hol (hs : S.OK) (hx : x ∈ near S.w) :
    Hol (valve S) (relBall S.w x) := by
  intro f a g
  have ax := near_afloat hs.good.w0 hx
  have b {t} (h : t ∈ delta) := near_afloat hs.good.w0 (near_stay hs.good.w0 hx (g h))
  have r := hol_rho a (fun _ h => (b h).sector)
  simp only [valve,earlyValve,bodyR,div_eq_mul_inv]
  refine step_arc (((Arc.const _).mul (((r.mul (.const _)).sub (.const _)).mul
    (.const _))).sub (.const _)) (fun t h => ?_)
  rw [sub_sub_sub_cancel_right,← mul_sub,← sub_mul,
    sub_sub_sub_cancel_right,← sub_mul]
  have k : f t ∈ relBall S.w (f 0) := by
    rw [relBall_eq hs.good.w0 ax.pos.ne' (g zero_mem_delta)]
    exact g h
  have c := b zero_mem_delta
  zprice [val_rho_sub (b h).sector c.sector,val_rho c.sector,c.pos.ne',
    mem_relBall.mp k,hs.good.w0]

lemma valve_cup (hs : S.OK) (hx : x ∈ cup S.w) (k : x ∉ near S.w) {y}
    (h : y ∈ relBall S.w x) : valve S y = 0 := by
  have hy := cup_stay hs.good.w0 hx h
  by_contra nz
  rcases far_or_near S.P (valve_lane hs (cup_span hs hy) nz) with f|n
  · zprice [cup_exact hs.good.w0 hy,far_low hs.good.nonneg f]
  refine k (near_stay hs.good.w0 n ?_)
  rw [relBall_eq hs.good.w0 (cup_afloat hs.good.w0 hx).pos.ne' h]
  exact self_relBall

variable {v : ℝ} {w : Wagon}
@[expose] def Sent (S : Stage) (v) (w) := Cargo S.P S.Q S.w v w

open Classical in
/-- Full initial profile in dimensionless pitch time. -/
@[expose] def sail (S : Stage) (w : Wagon) (σ : Dir) : Rail (KMat 4 4) :=
  fun q θ x n => if Price 0 q then valve S x • w σ q θ x n else 0

lemma sail_price (hw : Sent S v w) (hs : S.OK) (hx : x ∈ span S) (σ q θ n) :
    Price v (sail S w σ q θ x n) := by
  rw [sail]
  split
  next p =>
    by_cases z : valve S x = 0
    · simp [z]
    zprice [valve_price S x,hw.due σ q p θ x (valve_lane hs hx z) n]
  · simp

lemma sail_support {σ q θ n} (nz : sail S w σ q θ x n ≠ 0) : Price 0 q :=
  by_contradiction fun h => nz (by rw [sail,ite_eq_right h])

lemma sail_zero (z : valve S x = 0) (σ q θ n) : sail S w σ q θ x n = 0 := by
  simp [sail,z]

open ZoomCalc.LiftsOn in
lemma sail_lifts (hw : Sent S v w) (hs : S.OK) (σ) :
    LiftsOn (sail S w σ).eval (Set.univ ×ˢ belt (span S)) := by
  obtain ⟨m,pm,h⟩ := hw.compact
  let M := |m| + 1
  have lt : m < M := (le_abs_self m).trans_lt (lt_add_one _)
  have pos : 0 ≤ M := add_nonneg (abs_nonneg _) zero_le_one
  have p : Price 0 M := by unfold M; zprice [pm]
  let r (q) := max (-M) (min q M)
  have b (q) : Price 0 (r q) :=
    Price.of_abs_le p (by
      rw [abs_of_nonneg pos]
      exact abs_le.mpr ⟨le_max_left ..,max_le ((neg_nonpos.mpr pos).trans pos) (min_le_right ..)⟩)
  have lane {x} (hx : x ∈ span S) : max (bottomAngle S.w) x ∈ lane S.w := by
    rcases le_total x (bottomAngle S.w) with e|e
    · rw [max_eq_left e]; exact lane_bottom hs.good.w0
    · rw [max_eq_right e]; exact ⟨.inl e,hx.2⟩
  refine (((valve_lifts S).comp id.snd.snd.fst (fun _ h =>
    (afloat_span hs h.2).sector)).smul ((hw.glyph σ).lifts.comp
      (((const (-M)).max (id.fst.min (const M))).pair
        (id.snd.fst.pair (((const (bottomAngle S.w)).max id.snd.snd.fst).pair id.snd.snd.snd)))
      (fun _ h => ⟨b _,lane h.2⟩))).congr ?_
  rintro ⟨q,θ,x,n⟩ ⟨_,hx⟩
  change valve S x • w σ (r q) θ (max _ _) n = sail S w σ q θ x n
  rcases le_total x (bottomAngle S.w) with e|e
  · have z := valve_offside (afloat_span hs hx).sector e
    rw [z,zero_smul,sail_zero z]
  rw [max_eq_right e, sail]
  have xok := lane hx
  rw [max_eq_right e] at xok
  by_cases k : |q| ≤ M
  · have u : r q = q := by
      unfold r
      rw [min_eq_left (abs_le.mp k).2,max_eq_right (abs_le.mp k).1]
    rw [u,ite_eq_left (u ▸ b q)]
  push Not at k
  have a : |r q| = M := by
    unfold r
    rcases lt_abs.mp k with i|i
    · rw [min_eq_right i.le,max_eq_right ((neg_nonpos.mpr pos).trans pos),
        abs_of_nonneg pos]
    · rw [max_eq_left ((min_le_left ..).trans (by karith [i])),abs_neg,abs_of_nonneg pos]
  rw [h _ _ (b q) (a.symm ▸ lt) _ _ xok, smul_zero]
  split
  next t => rw [h _ _ t (lt.trans k) _ _ xok, smul_zero]
  · rfl

lemma sail_far (hs : S.OK) (hx : x ∈ far S.P) {q} (p : Price 0 q) (σ θ n) :
    w σ q θ x n = sail S w σ q θ x n := by
  rw [sail,ite_eq_left p,valve_far hs hx,one_smul]

lemma sail_cloth (hw : Sent S v w) (hs : S.OK) (σ) :
    Cloth S σ (sail S w σ) where
  lifts := sail_lifts hw hs σ
  bound := ⟨v,fun _ _ _ hx _ => sail_price hw hs hx σ _ _ _⟩
  color q := by
    by_cases p : Price 0 q
    · exact ((hw.glyph σ).color q p).congr hs.good.ready fun _ _ hx _ => sail_far hs hx p ..
    refine (Color.const σ hs.good.ready 0).congr hs.good.ready fun _ _ _ _ => ?_
    rw [sail,ite_eq_right p]
  both q θ n := by
    by_cases p : Price 0 q
    · exact ((hw.glyph σ).both q p θ n).congr fun _ h =>
        sail_far hs (far_closed (neck_interval h)) p ..
    simp only [sail,ite_eq_right p]
    exact .const neckGap_ok _
  neutral q θ θ' x hx k n := by
    by_cases z : valve S x = 0
    · rw [sail_zero z,sail_zero z]
    have a := (far_or_near _ (valve_lane hs hx z)).resolve_left k
    rw [sail,sail]
    split
    next p => rw [(hw.glyph σ).neutral q p θ θ' x a]
    · rfl
  yawing q θ x hx k n := by
    by_cases a : x ∈ near S.w
    · by_cases p : Price 0 q
      · simp only [sail,ite_eq_left p]
        intro _ g h
        exact (valve_hol hs a g.fst (fun _ i => (h i).1)).smul
          ((hw.glyph σ).near_hol q p θ x a n g h)
      · simp only [sail,ite_eq_right p]
        exact .const _
    · have c := (cup_near hs hx k).resolve_right a
      exact (Hol.const 0).congr fun _ i => (sail_zero (valve_cup hs c a i.1) ..).symm

lemma sail_time (hw : Sent S v w) (hs : S.OK) (σ) :
    Clocked S 0 (sail S w σ) := by
  intro θ x hx n q
  by_cases z : valve S x = 0
  · simp only [sail_zero z]
    exact .const _
  by_cases p : Price 0 q
  · exact ((Hol.const _).smul
      ((hw.glyph σ).qhol q p θ x (valve_lane hs hx z) n)).congr fun _ h => by
      rw [sail,ite_eq_left (by zprice [p,show High _ _ from h])]
  · exact (Hol.const 0).congr fun _ h => by
      rw [sail,ite_eq_right (by zprice [p,show High _ _ from h])]

/-! ## Rolls and projections -/

@[expose] def touch (S : Stage) (w : Wagon) (σ : Dir) : Stroke (KMat 4 4) :=
  fun θ t x n => sail S w σ ((t-S.G.face σ θ x n)/pitch) θ x n

@[expose] def incoming (S : Stage) (w : Wagon) (σ : Dir) : LabTen :=
  reel S.ν (fun x => σ.val*x) (touch S w σ)

lemma touch_eq (S w σ θ t x n) :
    touch S w σ θ t x n = valve S x • arrives S.G σ (w σ) θ t x n := by
  simp only [touch,sail,arrives]
  split
  · rfl
  · rw [smul_zero]

lemma sailor (hs : S.OK) (ht : T.OK) (w σ) :
    Rolls S T (incoming S w σ) (fun x => σ.val*x) (touch S w σ) := by
  refine reel_rolls hs ht fun θ t x hx n nz => ?_
  have p : Price 0 ((t-S.G.face σ θ x n)/pitch) := sail_support nz
  unfold pitch at p
  rw [← sub_add_sub_cancel t (S.G.face σ θ x n)]
  zprice [p,hs.price σ θ x n (span_track hs (across ht hx))]

lemma cloth_time_change {f : Rail A} (hf : Cloth S σ f) {r : K → K} (l : Lifts r) :
    Cloth S σ (fun q => f (r q)) where
  lifts := hf.lifts.comp (.pair (l.comp (.fst .id) (fun _ _ => trivial)) (.snd .id))
    (fun _ h => ⟨trivial,h.2⟩)
  bound := let ⟨_,h⟩ := hf.bound; ⟨_,fun q => h (r q)⟩
  color _ := hf.color _
  both _ := hf.both _
  neutral _ := hf.neutral _
  yawing _ := hf.yawing _

lemma selected (hw : Sent S v w) (hs : S.OK) (ht : T.OK) (σ) (k : Selector)
    (g : k.NeedsGap → T.lower = false) (a : k.NeedsHol → T.h = pitchExp) :
    Parcel S T (k.lab S T (incoming S w σ)) := by
  let r (q : K) := q / T.N / pitch
  let u (q) := sail S w σ (r q)
  have l : Lifts r := by
    unfold r
    simp only [div_eq_mul_inv]; exact (LiftsOn.id.mul (.const _)).mul (.const _)
  have c : Cloth S σ u := cloth_time_change (sail_cloth hw hs σ) l
  have eq : faceStroke S T σ u = touch S w σ := by
    funext θ t x n
    simp only [faceStroke,u,r,touch,mul_div_cancel_left₀ _ T.N_ne]
  refine (cloth_parcel (cloth_rail c hs ht k) ?_ hs ht).congr
    (k.face hs ht (eq.symm ▸ sailor hs ht w σ))
  intro θ x hx n
  refine k.string ht (cloth_lifts c θ (across ht hx) n) ?_ (fun b => by simp [g b]) ?_
  · intro q b
    by_contra nz
    have p : Price 0 (r q) := sail_support nz
    unfold r pitch at p
    have h := ht.top
    unfold pitchExp at h
    zprice [p,b,h,T.N_exact,ht.narrow,ht.span,ht.buffer.1]
  · intro b t f i j
    refine sail_time hw hs σ θ x (across ht hx) n (r t) (g := fun s => r (f s)) ?_ ?_
    · simp only [r,div_eq_mul_inv]; exact (i.mul (.const _)).mul (.const _)
    · intro s h
      change High 0 ((f s)/T.N/pitch-t/T.N/pitch)
      rw [← sub_div,← sub_div]
      unfold pitch
      have e := a b
      unfold pitchExp at e
      zprice [show High _ _ from j h,T.N_exact,e]

/-! ## Matching the delivery -/

variable {f : LabTen}

lemma pair_on (hs : S.OK) (ht : T.OK) (h : Delivers S.ν S.G S.w f w)
    (hd : DeckT f (shell5 S.w)) (hp : PerT f (shell5 S.w))
    (hx : x ∈ Set.Icc (bodyAngle 3) wallAngle) (θ t n) :
    S.on (incoming S w .plus) θ t x n + S.on (incoming S w .minus) θ t x n =
      valve S x • (rho x ^ 2 • S.on f θ t x n) := by
  have y : x ∈ voyage S.w T.r := ⟨.inl hx.1,.inl hx.2⟩
  by_cases l : bottomAngle S.w ≤ x
  swap
  · have o := valve_offside (afloat hs ht y).sector (le_of_not_ge l)
    have e (σ) : S.on (incoming S w σ) θ t x n = 0 := by
      rw [sailor hs ht w σ θ t x y n _ (chosen _),touch_eq,o,zero_smul]
    rw [e,e,o,zero_smul,add_zero]
  have sh (t) : pt t x n ∈ shell5 S.w :=
    pt_mem_shell (by zprice +sign []) ⟨l,hx.2⟩ t n
  rcases le_total x 1 with k|k
  · obtain ⟨j,i,d⟩ : ∃ j, IntK j ∧ |t-K.pi*j| ≤ wallAngle := ⟨_,Gate.spec t⟩
    have e (σ : Dir) : Turn (t-σ.val*x) j := by
      refine ⟨i,abs_le.mpr ?_⟩
      unfold wallAngle at d
      cases σ <;> simp only [Rays.Dir.val] <;> constructor <;>
        karith [pi_bounds, abs_le.mp d,(afloat hs ht y).pos,k]
    rw [sailor hs ht w _ _ _ _ y n _ (e _),sailor hs ht w _ _ _ _ y n _ (e _),
      touch_eq,touch_eq,← smul_add, Stage.on_shift hp hd _ _ _ _ sh i]
    exact congrArg _ (h.center _ _ x n ⟨l,by karith [k]⟩ d).symm
  · obtain ⟨j,i,d⟩ : ∃ j, IntK j ∧ t-K.pi*j ∈ Set.Icc 0 K.pi := by
      refine ⟨_,(Gate.spec (t-wallAngle)).1,?_⟩
      have b := abs_le.mp (Gate.spec (t-wallAngle)).2
      constructor <;> karith [b,show wallAngle = K.pi/2 by rfl]
    have e : Turn (t-(Rays.Dir.plus.val)*x) j := by
      refine ⟨i,abs_le.mpr ?_⟩
      simp only [Rays.Dir.val]
      constructor <;> karith [d.1,d.2,k,hx.2,pi_bounds,show wallAngle = K.pi/2 by rfl]
    have g : Turn (t-(Rays.Dir.minus.val)*x) (j+1) := by
      refine ⟨i.add .one,abs_le.mpr ?_⟩
      rw [mul_add]
      simp only [Rays.Dir.val]
      constructor <;> karith [d.1,d.2,k,hx.2,pi_bounds,show wallAngle = K.pi/2 by rfl]
    rw [sailor hs ht w _ _ _ _ y n _ e,sailor hs ht w _ _ _ _ y n _ g,
      touch_eq,touch_eq,← smul_add, Stage.on_shift hp hd _ _ _ _ sh i,mul_add,mul_one,
      ← sub_sub,show S.turnPhase θ (j+1) = S.turnPhase θ j + K.pi • S.ν + Phase.deck by
        simp only [Stage.turnPhase,add_smul,one_smul,add_assoc]]
    exact congrArg _ (h.wall _ _ x n ⟨by karith [k],hx.2⟩ d).symm

lemma exists_ok : ∃ T : BandSpec, T.OK := by
  refine ⟨⟨s 460,s 460,12,s 445,s 460,false⟩,?_⟩
  exact ⟨by dsimp; price [],le_rfl,le_rfl,le_rfl,by unfold pitchExp; dsimp; price [],
    ⟨le_rfl,by dsimp; price []⟩,⟨le_rfl,by norm_num⟩⟩

lemma small_angle {p : KV 4} (h : p ∈ shell (3/2 * massUnit) 1) :
    angleAt p ∈ Set.Icc (bodyAngle 3) wallAngle := by
  rwa [angleAt_mem_Icc,show massUnit*3/2 = 3/2 * massUnit by ring]

lemma incoming_price (hw : Sent S v w) (hs : S.OK) {p}
    (h : p ∈ shell (3/2 * massUnit) 1) (σ θ) : Price v (incoming S w σ θ p) := by
  have x : angleAt p ∈ span S := ⟨.inl (small_angle h).1,.inl (small_angle h).2⟩
  exact sail_price hw hs x σ _ _ _

lemma both_selected (hw : Sent S v w) (hs : S.OK) (ht : T.OK) (k : Selector)
    (g : k.NeedsGap → T.lower = false) (a : k.NeedsHol → T.h = pitchExp) :
    Parcel S T (k.lab S T (incoming S w .plus + incoming S w .minus)) := by
  rw [k.lab_add]
  exact batch_add (selected hw hs ht _ k g a).batch (selected hw hs ht _ k g a).batch hs ht

theorem receipt : ParcelAPI.Receipt where
  receives {S v f w} hw hs h hd hp := by
    refine ⟨incoming S w .plus + incoming S w .minus, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro θ p a
      obtain ⟨T,ht⟩ := exists_ok
      rw [Pi.add_apply,Pi.add_apply,on_at (S:=S) (incoming S w _),
        on_at (S:=S) (incoming S w _), pair_on hs ht h hd hp (small_angle a),
        ← on_at, valve, bodyR, rho_angleAt, smul_smul,mul_comm]
    · exact fun θ _ a => (incoming_price hw hs a .plus θ).add (incoming_price hw hs a .minus θ)
    · exact fun _ ht b e => both_selected hw hs ht .all (fun _ => b) (fun _ => e)
    · exact fun _ ht b => both_selected hw hs ht .low (fun _ => b) False.elim
    · exact fun _ ht => both_selected hw hs ht .gap False.elim False.elim
    · exact fun _ ht e => both_selected hw hs ht .high False.elim (fun _ => e)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Screen.Pulse.Packet.multipliers
  SmoothBranching.ADS.Screen.Pulse.Packet.receipt

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Packet
