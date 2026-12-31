module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin.Surf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveScreenKinScrew
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spy.Purse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry

/-!
# Intrinsic work on a face

* First variation and regularity of the adjusted work. Includes the
  Green skew comparison on the surface, and also rules for varying
  through smooth families of metrics and knobs.
* Screw and more general covariance. The hypersurface transformation
  fixes the pullback of the calibration term by toricity of the pilot.
* Gauge kernel by varying through exact gauge solutions.
* Schwarzschild evaluation and calibration theorem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc AxK Ext WAction Filter Cal Ext.EE.Spot WAction.Skin
open scoped Matrix

variable [GenericTheory] [ElemTheory] [ArcTheory] [KmanTheory] [ZoomTheory]
variable [AxK.Theory] [Skin.Theory] [IntegrationTheory] [KBridgeTheory]

/- Uniform implementation sections with full contract context. -/

set_option linter.unusedSectionVars false

open Surf Rock

namespace Face

variable [Zoom]

/-! ## Regularity at an instant -/

/-- Regular metric, non-null surface. -/
structure Clear (T : K) (g : Inn) : Prop extends Gentle T g where
  det (n) : (g (face T n)).det ≠ 0
  nonnull (n) : lsq g conormal (face T n) ≠ 0

variable {T : K} {g h k : Inn}

lemma clear (hg : SkinOK T g) : Clear T g :=
  ⟨hg.toGentle, hg.det, fun n => (hg.timelike n).ne'⟩

lemma soft (h : Gentle T g) (n) : Soft g (face T n) :=
  ⟨h.smooth.mono (Set.singleton_subset_iff.mpr ⟨n, rfl⟩), h.symm n⟩

lemma param (T : K) : faceRange {T} = {0} ×ˢ site T := by
  unfold faceRange
  congr 1
  ext
  simp [site, lineSet]

lemma gentle_zero (T : K) : Gentle T 0 :=
  ⟨.const 0, fun _ => .of_forall fun _ => Matrix.isSymm_zero⟩

lemma gentle_add (a : Gentle T g) (b : Gentle T h) : Gentle T (g+h) :=
  ⟨a.smooth.add b.smooth, fun n => ((a.symm n).and (b.symm n)).mono fun _ e => e.1.add e.2⟩

lemma gentle_smul (a : Gentle T g) (c : K) : Gentle T (c • g) :=
  ⟨(SmoothZ.const c).smul a.smooth, fun n => (a.symm n).mono fun _ e => e.smul c⟩

lemma Clear.ripe (m : Clear T g) (n) : Ripe g (face T n) :=
  ⟨soft m.toGentle n, by rw [StageFloor.srad_face]; norm_num, m.det n, m.nonnull n⟩

lemma faces {g : K → Inn} (h : Clear T (g 0))
    (sm : SmoothZ (Function.uncurry g) ({0} ×ˢ site T)) :
    Sheet (faceRange {T}) g conormal := by
  rw [param]
  refine ⟨sm, ?_, ?_, ?_, Wrap.compact ((CompactZ.singleton _).prod (compact_site _))⟩
  · rintro ⟨z, x⟩ ⟨(e : z = 0), n, (d : face T _ = x)⟩
    subst z x; exact h.det n
  · exact (formSm (u := site T) (p := 0) (by rintro _ ⟨n, rfl⟩; exact low_face _ _)).pre_snd (fun _ e => e.2)
  · rintro ⟨z, x⟩ ⟨(e : z = 0), n, (d : face T _ = x)⟩
    subst z x; exact h.nonnull n

lemma Clear.sheet (m : Clear T g) :
    Sheet (faceRange {T}) (fun _ => g) conormal :=
  faces m (m.smooth.pre_snd (fun _ e => e.2))

lemma Clear.line (m : Clear T g) (q : Gentle T h) :
    Sheet (faceRange {T}) (fun z => g+z • h) conormal :=
  faces (by simpa) (.add (m.smooth.pre_snd (fun _ e => e.2))
    (.smul (.fst .id') (q.smooth.pre_snd (fun _ e => e.2))))

lemma Clear.along (m : Clear T g) (q : Gentle T h) :
    ∀ᶠ z in nhdsZ (0 : K), Clear T (g+z • h) := by
  have s := m.line q
  rw [param] at s
  filter_upwards [s.medium.nz, s.nz] with z i j
  exact ⟨gentle_add m.toGentle (gentle_smul q z), fun n => i _ ⟨n, rfl⟩, fun n => j _ ⟨n, rfl⟩⟩

variable {p : Pilot} {n : KS2}

/-! ## Work velocities -/

lemma ddpin_sym (p : Pilot) (a b c : Knob) (n) :
    ddpin p a b c n = ddpin p a c b n := by
  simp only [ddpin]
  rw [add_comm (b.1 n • _) (c.1 n • _), add_comm (_ * dframe b _)]

lemma dpin_has (p : Pilot) {a : K → Knob} {b : Knob} (h : Dial a 0 b) (c : Knob) (n) :
    HasDifZ (fun z => dpin p (a z) c n) 0 1 (ddpin p (a 0) b c n) := by
  simp only [dpin, ddpin]
  rw [add_comm (b.1 n • _), add_assoc]
  let A := h.frameHas n
  let L := dRightMul (dTr A) (p.g (face 0 n))
  exact (dScale _ (L.mul A)).add ((dLeftAdd (1 : K) (h n).fst).smul
    ((dLeftMul _ A).add (dRightMul L _)))

section
variable {g : K → Inn} {a : K → Knob} {b : Knob}

/-- A regular variation at an instant, for one direction n. -/
structure Front (T : K) (n : KS2) (g : K → Inn) (h : Inn) : Prop where
  surface : ∃ s, Sheet s g conormal ∧ (0, face T n) ∈ s
  ripe : Ripe (g 0) (face T n)
  sym : ∀ᶠ z in nhdsZ 0, (g z (face T n)).IsSymm
  velocity : Velocity g h (face T n)

lemma Front.plastic_has (q : Front T n g h) (p : Pilot) :
    HasDifZ (fun z => plastic p (g z) T n) 0 1 (dPlastic p (g 0) h T n) := by
  obtain ⟨_, s, r⟩ := q.surface
  obtain ⟨A, B, C⟩ := s.var r q.ripe.goodAt q.sym q.velocity
  simp only [plastic, dPlastic]
  rw [add_assoc]
  exact A.add ((dScale _ B).smul C)

lemma Front.field_has (q : Front T n g h) (p : Pilot) (r : Dial a 0 b) (c : Knob) :
    HasDifZ (fun z => field p (g z) (a z) c T n) 0 1 (linfield p (g 0) h (a 0) b c T n) :=
  dScale 9 (dPair (q.plastic_has p) (dpin_has p r c n))

end

lemma line_ripe (m : Ripe g (face T n)) (q : Soft h (face T n)) :
    Front T n (fun z => g+z • h) h :=
  ⟨⟨_, m.line q, rfl, rfl⟩, by simpa,
    (m.along q).mono fun _ e => e.goodAt.metric.isSymm,
    .of_forall fun y => (dLine (g y) (h y)).difZ⟩

lemma dfield_has (p : Pilot) (m : Ripe g (face T n)) (q : Soft h (face T n)) (a b c : Knob) :
    HasDifZ (fun z : K => field p (g+z • h) (a+z • b) c T n) 0 1 (linfield p g h a b c T n) := by
  simpa only [zero_smul, add_zero] using (line_ripe m q).field_has p (.line a b) c

lemma dfield_eq (p : Pilot) (m : Clear T g) (q : Gentle T h) (a b c : Knob) (n) :
    dfield p g h a b c T n = linfield p g h a b c T n :=
  (dfield_has p (m.ripe n) (soft q n) a b c).difZ

lemma dmsg_eq (p : Pilot) (m : Clear T g) (q : Gentle T h) (a b : Knob) :
    dmsg p g h a b T = linmsg p g h a b T :=
  congrArg collect (funext fun c => funext (dfield_eq p m q a b c))

section
variable {u : Set K} {g : K → Inn} {a : K → K → Knob} {b : Knob}

lemma field_trace (z : PanelZero p)
    (s : Sheet (faceRange u) g conormal) (r : Wire u a) (t : T ∈ u) {c : Knob} (hc : c.Nice) :
    SmoothZ (fun y => field p (g y.1) (a y.1 T) c T y.2) ({0} ×ˢ Set.univ) :=
  (z.fieldSm s r (Wire.const (c := c) hc)).pre (f := fun y : K × KS2 => (y.1, T, y.2))
    (.pair (.fst .id) (.pair (.const T) (.snd .id)))
    (fun _ e => ⟨e.1, t, trivial⟩)

/-- Variation of the adjustments' work covector, including integrated slots. -/
lemma msg_has (z : PanelZero p)
    (s : Sheet (faceRange u) g conormal) (r : Wire u a) (t : T ∈ u)
    (m : Clear T (g 0)) (q : Gentle T h)
    (hh : ∀ n, Front T n g h)
    (hb : Dial (fun y => a y T) 0 b) :
    Dial (fun y => msg p (g y) (a y T) T) 0 (dmsg p (g 0) h (a 0 T) b T) := by
  rw [dmsg_eq p m q]
  exact Dial.sub_const
    (Dial.of_collect (F := fun y c => field p (g y) (a y T) c T)
      (G := fun c => linfield p (g 0) h (a 0 T) b c T) (fun c => field_trace z s r t (c := c))
      (fun c n => (hh n).field_has p hb c)) _

end

section
variable (z : PanelZero p) (m : Clear T g)
include z m
variable {a b c : Knob}

lemma field_sm (ha : a.Nice) (hc : c.Nice) :
    SmoothZ (field p g a c T) Set.univ :=
  (field_trace z m.sheet (Wire.const (c := a) ha) (Set.mem_singleton T) (c := c) hc).right
    (fun _ _ => ⟨rfl, trivial⟩)

lemma msg_nice (ha : a.Nice) : (msg p g a T).Nice :=
  (z.msgWire m.sheet (Wire.const (c := a) ha)).at_time (Set.mem_singleton T)

lemma dfield_sm (q : Gentle T h) (ha : a.Nice) (hb : b.Nice) (hc : c.Nice) :
    SmoothZ (dfield p g h a b c T) Set.univ :=
  varSm (f := fun y: K × KS2 => field p (g+y.1 • h) (a+y.1 • b) c T y.2)
    (field_trace z (m.line q) ((Wire.const (c := a) ha).linear (Wire.const (c := b) hb))
    (Set.mem_singleton T) (c := c) hc)

lemma dmsg_nice (q : Gentle T h) (ha : a.Nice) (hb : b.Nice) :
    (dmsg p g h a b T).Nice :=
  dfield_sm z m q ha hb (c := (1, 0, 0)) (.const 1)

end

lemma dfield_rows (p : Pilot) (m : Clear T g) (q : Gentle T h) (a b : Knob) :
    Rows (fun c => dfield p g h a b c T) := by
  apply Rows.dif (fun z => field_rows p (g+z • h) (a+z • b) T)
  intro c n
  rw [dfield_eq p m q]
  exact dfield_has p (m.ripe n) (soft q n) _ _ _

/-! ## Linearity and jet-locality -/

open Spy

lemma gentle_jet (h : Gentle T g) (n) : niceM g (face T n) :=
  niceM_zoom.mpr (atZ h.smooth ⟨n, rfl⟩)

lemma Clear.live (m : Clear T g) (n) : live n.1 (g (face T n)) :=
  ⟨m.det n, (normSq_face ..) ▸ m.nonnull n⟩

section
variable (p0 : Clear 0 p.g) (m : Clear T g)
include p0 m

lemma purseIn (a c n) : put p g a c T n ∈ openVault :=
  ⟨p0.live n, m.live n⟩

lemma dfield_map (q : Gentle T h) (a b c n) :
    dfield p g h a b c T n = (difZ purse (put p g a c T n) (dput h b T n)).2 :=
  (congrArg Prod.snd (purse_linear p g h a b c T n (gentle_jet m.toGentle n) (gentle_jet q n)
    (purseIn p0 m a c n))).symm

lemma dmsg_add (q : Gentle T h) (r : Gentle T k) (a b d) :
    dmsg p g (h+k) a (b+d) T = dmsg p g h a b T + dmsg p g k a d T := by
  unfold dmsg; rw [← collect_add]
  apply congrArg collect; funext c n
  have e : dput (h+k) (b+d) T n = dput h b T n + dput k d T n := by
    simp only [dput, Spy.jet, Prod.mk_add_mk, add_zero]
    erw [dm_add (gentle_jet q n) (gentle_jet r n)]
    rfl
  rw [dfield_map p0 m (gentle_add q r), dfield_map p0 m q, dfield_map p0 m r, e,
    (purse_at_open (purseIn p0 m a c n)).difZ_dir_add]
  rfl

lemma dmsg_smul (q : Gentle T h) (a b) (t : K) :
    dmsg p g (t • h) a (t • b) T = t • dmsg p g h a b T := by
  unfold dmsg; rw [← collect_scale]
  apply congrArg collect; funext c n
  have e : dput (t • h) (t • b) T n = t • dput h b T n := by
    simp only [dput, Spy.jet, Prod.smul_mk, smul_zero]
    erw [dm_const_smul t (gentle_jet q n)]
    rfl
  rw [dfield_map p0 m (gentle_smul q t), dfield_map p0 m q, e,
    (purse_at_open (purseIn p0 m a c n)).difZ_dir_smul]
  rfl

end

variable {G H : Inn}

lemma jet_germ (e : ∀ n, g =ᶠ[nhdsZ (face T n)] G) : SameJet T g G :=
  ⟨by rintro _ ⟨n, rfl⟩; exact germ_val (e n),
    by rintro _ ⟨n, rfl⟩; exact dm_germ (e n)⟩

lemma jet_same (e : SameJet T g G) (n) : Spy.jet g (face T n) = Spy.jet G (face T n) :=
  Prod.ext (e.1 ⟨n, rfl⟩) (e.2 ⟨n, rfl⟩)

lemma field_congr (p : Pilot) (e : SameJet T g G) (a c n) :
    field p g a c T n = field p G a c T n := by
  have r := purse_face p g a c T n
  rw [jet_same e n, purse_face] at r
  exact (congrArg Prod.snd r).symm

lemma msg_congr (p : Pilot) (e : SameJet T g G) (a) :
    msg p g a T = msg p G a T := by
  simp only [msg, draft, funext (fun c => funext (field_congr p e a c))]

lemma dmsg_germ (p : Pilot)
    (e : ∀ n, g =ᶠ[nhdsZ (face T n)] G) (f : ∀ n, h =ᶠ[nhdsZ (face T n)] H) (a b) :
    dmsg p g h a b T = dmsg p G H a b T := by
  unfold dmsg; apply congrArg collect; funext c n
  unfold dfield
  apply difZ_congr
  refine .of_forall fun z => field_congr p (jet_germ fun i => ?_) _ c n
  filter_upwards [e i, f i] with x r s
  simp only [Pi.add_apply, Pi.smul_apply, r, s]

lemma dmsg_congr (p0 : Clear 0 p.g) (m : Clear T g) (m' : Clear T G)
    (q : Gentle T h) (q' : Gentle T H) (e : SameJet T g G) (f : SameJet T h H)
    (a b) :
    dmsg p g h a b T = dmsg p G H a b T := by
  unfold dmsg; apply congrArg collect; funext c n
  rw [dfield_map p0 m q, dfield_map p0 m' q']
  simp only [put, dput, jet_same e, jet_same f]

/-! ## Green skew work -/

lemma plastic_both (p : Pilot) (m : Good g conormal (face T n)) :
    Both (normal n) (plastic p g T n) :=
  Both.neg_arg ((conormal_face ..) ▸ ((mom_both m _).add ((tangent_both m).smul _)))

lemma dPlastic_both (p : Pilot) (m : Good g conormal (face T n)) (h) :
    Both (normal n) (dPlastic p g h T n) :=
  Both.neg_arg ((conormal_face ..) ▸ (((dmom_both m _ _).add ((tangent_both m).smul _)).add
    ((dtangent_both m _).smul _)))

lemma dtangent_symm {x} (m : Good g conormal x) (h k : Inn) :
    EE.pair (dTangent g conormal h x) (k x) = EE.pair (dTangent g conormal k x) (h x) := by
  unfold dTangent EE.linInv EE.raise
  rw [← neg_one_smul K, ← neg_one_smul K (_ * k _ * _), Surf.pair_smul, Surf.pair_smul]
  have r := pair_transfer (h x) (tangent g conormal x) (k x)
  rw [tangent_symm m, EE.pair_comm (h x)] at r
  rw [r]

lemma plastic_skew (p : Pilot) (m : Good g conormal (face T n)) (h k : Inn) :
    let x := face T n
    let D := dMom (vol g) g conormal
    EE.pair (dPlastic p g h T n) (k x) - EE.pair (dPlastic p g k T n) (h x) =
      EE.pair (D h x) (k x) - EE.pair (D k x) (h x) := by
  simp only [dPlastic, dArea, Surf.pair_add, Surf.pair_smul, dtangent_symm m h k]
  ring

lemma msg_skew (m : Clear T g) (q : Gentle T h) (r : Gentle T k) {a b c : Knob}
    (qb : ∀ n, cut n (h (face T n)) = dpin p a b n)
    (rc : ∀ n, cut n (k (face T n)) = dpin p a c n) :
    pair (dmsg p g h a b T) c - pair (dmsg p g k a c T) b =
      (∫ᶻ n, 9*EE.pair (dMom (vol g) g conormal h (face T n)) (k (face T n)) ∂kArea2) -
      (∫ᶻ n, 9*EE.pair (dMom (vol g) g conormal k (face T n)) (h (face T n)) ∂kArea2) := by
  rw [dmsg, dmsg, (dfield_rows p m q a b).payment, (dfield_rows p m r a c).payment, ← integralZ_sub, ← integralZ_sub]
  apply integralZ_congr; intro n _
  beta_reduce
  have u := (m.ripe n).goodAt
  rw [dfield_eq p m q, dfield_eq p m r, linfield, linfield, ddpin_sym p a b c, ← qb, ← rc,
    (dPlastic_both p u h).pair_cut, (dPlastic_both p u k).pair_cut]
  rw [← mul_sub, add_sub_add_right_eq_sub, plastic_skew p u, mul_sub]

/-! ## Calibrating at the pilot -/

open StageFloor

variable [AFTheory] [SS.ToolsTheory]
variable {w : ℝ}

lemma face_ext (T n) : face T n ∈ extAF w := Or.inl (srad_face T n).ge

lemma face_disc (T n) : disc w (face T n) ⊆ extAF w := by
  rintro y ⟨q, hq, m⟩
  exact Or.inr ⟨q, hq, by rw [← srad_face T n]; exact price_srad_sub m⟩

lemma near_face (T n) : extAF w ∈ nhdsZ (face T n) :=
  mem_of_superset (disc_mem_nhdsZ w) (face_disc T n)

lemma costs (T n) : ExactPrice (-0) (srad (face T n)) := by rw [srad_face]; zprice []

lemma regular_site {E R : Type} [Reps E R] [Arcs E] {h : KV 4 → E} (q : RegAF w h) (T) :
    RegularZ w h (site T) := by
  constructor
  · apply q.lifts.mono
    rintro x ⟨_, ⟨n, rfl⟩, e⟩
    exact face_disc T n e
  · rintro _ ⟨n, rfl⟩
    have u := q.hol _ (face_ext T n)
    rw [AFTheory.discAF_eq (costs T n), sub_zero] at u; exact u

lemma gentleAF (q : RegAF w h) (r : ∀ x ∈ extAF w, (h x).IsSymm) (T) :
    Gentle T h :=
  ⟨(regular_site q T).smoothZ, fun n => (eventually_mem_set.mpr (near_face T n)).mono r⟩

variable (m : p.Shape)
include m

lemma pilot_skin (T) : SkinOK T p.g := by
  have d (n : KS2) : Tender n.val (p.g (face T n)) := by
    obtain ⟨q, hq, h⟩ := m.close
    refine (Tender.schwarz T n).near (by rw [sub_self]; exact .zero) ⟨q, hq, ?_⟩
    have t := AFTheory.bound_val h (face_ext T n) (costs T n)
    rw [mul_zero, add_zero] at t
    exact t
  exact ⟨gentleAF m.reg m.symm T, fun n => (d n).live.1, fun n => by rw [normSq_face]; exact (d n).pos⟩

lemma pilot_clear (T) : Clear T p.g := clear (pilot_skin m T)

lemma pilot_zero : PanelZero p := (pilot_clear m 0).sheet

lemma pilot_time (T t n) : p.g (face T n) = p.g (face t n) := by
  rw [← (m.toric _ (face_ext t n)).time (T - t), shiftT, face, face, ktx_zero, ksp_ktx]
  rw [add_comm t, sub_add_cancel]

lemma pilot_move {x} (hx : x ∈ extAF p.width) (b φ) :
    p.g (moveM b φ *ᵥ x) = moveM b φ * p.g x * (moveM b φ)ᵀ := by
  have hy : rot φ x ∈ extAF p.width := by simpa [extAF, srad_rot]
  rw [moveM_act, moveM]
  split
  · rw [m.even _ hy, (m.toric _ hx).axial, Matrix.transpose_mul, transpose_parityM]
    simp only [mul_assoc]
  exact (m.toric _ hx).axial _

lemma pilot_center {x} (hx : x ∈ extAF p.width) (b φ) :
    (moveM b φ)ᵀ * p.g (moveM b φ *ᵥ x) * moveM b φ = p.g x := by
  rw [pilot_move m hx, ← mul_assoc, ← mul_assoc, moveM_orth, one_mul, mul_assoc, moveM_orth, mul_one]

lemma screw_self (s : Screw) (x) (hx : x ∈ extAF p.width) :
    s.pull p.g x = (kick s.lapse s.spin x)ᵀ * p.g x * kick s.lapse s.spin x := by
  have hy : moveM s.b (s.phase (x 0)) *ᵥ x ∈ extAF p.width := by simpa [extAF, srad_moveM]
  rw [Screw.pull, s.map_eq, swing_shift, (m.toric _ hy).time, Screw.jac]
  rw [show s.angle x = s.phase (x 0) by rfl, Matrix.transpose_mul,
    ← pilot_center m hx s.b (s.phase (x 0))]
  simp only [mul_assoc]

omit m in
lemma dstand (f : KS2 → K) (n) : dframe (f, 0, 0) n = 0 := by simp [dframe]

omit m in
lemma frame_stand (n) : frame stand n = tang n := by
  rw [frame, sub_self, show dframe 0 n = 0 from dstand 0 _, add_zero]

lemma pin_stand (T n) : pin p stand n = cut n (p.g (face T n)) := by
  rw [pin, frame_stand, transpose_tang, pilot_time m 0 T]
  simp [stand, cut]

lemma gap_self (T n) : gap p p.g stand T n = 0 := by rw [gap, pin_stand m T, sub_self]

lemma draft_zero : (draft p p.g stand 0).1 = 0 := by
  funext n
  have k := ((pilot_clear m 0).ripe n).goodAt
  change field _ _ _ _ _ _ = 0
  have e : dpin p stand (1, 0, 0) n = cut n (p.g (face 0 n)) := by
    simp [dpin, dstand, frame_stand, transpose_tang, cut]
  rw [field, e, (plastic_both p k).pair_cut]
  simp only [plastic, Surf.pair_add, mom_trace k, Surf.pair_smul, tangent_trace k]
  ring

omit m

/-! ## Screw cuts -/

section
open Matrix

lemma fuse (A B C J : KMat 4 4) :
    Jᵀ * (Aᵀ * B * C) * J = (A * J)ᵀ * B * (C * J) := by simp only [transpose_mul, mul_assoc]

variable (s : Screw)

lemma cut_jac {M : KMat 4 4}
    (e : M * tang n = s.jac (face s.T n) * tang n) (A : KMat 4 4) :
    cut n (Mᵀ * A * M) =
      (s.jac (face s.T n))ᵀ * cut (s.turn n) A * s.jac (face s.T n) := by
  have f := fuse M A M (tang n)
  rw [transpose_tang, e, s.jac_tang, ← fuse, transpose_tang] at f
  exact f

include m

lemma sandwich {A B A' B' : KMat 4 4}
    (hA : A * s.jac (face s.T n) = moveM s.b s.φ * A')
    (hB : B * s.jac (face s.T n) = moveM s.b s.φ * B') :
    (s.jac (face s.T n))ᵀ * (Aᵀ * p.g (face 0 (s.turn n)) * B) * s.jac (face s.T n) =
      A'ᵀ * p.g (face 0 n) * B' := by
  rw [fuse, hA, hB, Screw.turn, ← moveM_face,
    ← pilot_center m (face_ext 0 n) s.b s.φ, transpose_mul]
  simp only [mul_assoc]

lemma pin_screw (a n) :
    pin p (s.knob a) n = (s.jac (face s.T n))ᵀ * pin p a (s.turn n) * s.jac (face s.T n) := by
  have A := s.frame_jac a n
  rw [pin, pin, mul_smul_comm, smul_mul_assoc, sandwich m s A A]
  rfl

lemma dpin_screw (a b n) :
    dpin p (s.knob a) (s.dknob b) n =
      (s.jac (face s.T n))ᵀ * dpin p a b (s.turn n) * s.jac (face s.T n) := by
  have A := s.frame_jac a n
  have B := s.dframe_jac b n
  simp only [dpin, add_mul, mul_add, mul_smul_comm, smul_mul_assoc,
    sandwich m s A A, sandwich m s A B, sandwich m s B A]
  rfl

lemma screw_cuts (a b n) :
    let J := s.jac (face s.T n)
    (∀ h : Inn, cut n (s.pull h (face s.T n)) =
      Jᵀ * cut (s.turn n) (h (face s.t (s.turn n))) * J) ∧
    pin p (s.knob a) n = Jᵀ * pin p a (s.turn n) * J ∧
    dpin p (s.knob a) (s.dknob b) n = Jᵀ * dpin p a b (s.turn n) * J :=
  ⟨fun _ => by rw [Screw.pull, s.map_face, cut_jac s rfl], pin_screw m s a n, dpin_screw m s a b n⟩

end

/-! ## Jets of a warp -/

variable {s : Screw} {φ : KV 4 → KV 4}

/-- First jet on a meridian point. The tangential Jacobian is
determined on the surface; normal multiplier equals the ratio
of the full and reference Jacobian determinants. -/
structure Hit (s : Screw) (φ : KV 4 → KV 4) (n : KS2) : Prop where
  hol : HolAt φ (face s.T n)
  addr : φ (face s.T n) = face s.t (s.turn n)
  plane : Jac φ (face s.T n) * tang n = s.jac (face s.T n) * tang n

def liftcon (φ : KV 4 → KV 4) (x) := (Jac φ x)ᵀ *ᵥ conormal (φ x)

def ratio (φ : KV 4 → KV 4) (x) := liftcon φ x ⬝ᵥ conormal x

lemma Hit.ratio_eq (u : Hit s φ n) :
    let x := face s.T n
    (Jac φ x).det = ratio φ x * (s.jac x).det ∧ liftcon φ x = ratio φ x • conormal x := by
  have r := normal_factor u.plane (s.jac_normal n) (s.jac_normal' n)
  simp only [ratio, liftcon, u.addr, conormal_face, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg,
    Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
  exact ⟨r.1, by rw [smul_neg, ← Matrix.mulVec_transpose, r.2]⟩

lemma hit_of_trace {b : Bool} {f α : K → K} (u : HolAt φ (face T n))
    (hf : HolAt f T) (ha : HolAt α T)
    (e : ∀ᶠ t in nhdsZ T, ∀ m, φ (face t m) = face (f t) (move b (α t) m)) :
    Hit (frameAt b f α T) φ n where
  hol := u
  addr := by rw [← hoodAt_zoom] at e; exact (hoodAt_self e) n
  plane := by
    have r := jac_tang_congr u (holAt_swing b (x := face T n) hf ha) (onto_germ_congr
      (e.mono fun t l m => by rw [l m, swing_face]))
    rw [jac_swing b (x := face T n) hf ha] at r
    exact r

lemma hit (u : Warp s φ) (n) : Hit s φ n := by
  obtain ⟨v, _, _, f, α, r, j, e⟩ := u
  exact j ▸ hit_of_trace (atZ v ⟨n, rfl⟩) (atZ r.fst rfl) (atZ r.snd rfl) e

lemma nearby (u : Warp s φ) :
    ∀ᶠ t in nhdsZ s.T, ∀ n, liftcon φ (face t n) = ratio φ (face t n) • conormal (face t n) := by
  obtain ⟨⟨q, v⟩, _, _, f, α, r, j, e⟩ := u
  filter_upwards [(atZ r.fst rfl).eventually, (atZ r.snd rfl).eventually, eventually_eventually_nhdsZ e,
      disc_mem_nhdsZ q] with t hf ha et ht n
  have m : face t n ∈ kBall q (face s.T n) := by
    obtain ⟨a, ha, e⟩ := mem_disc.mp ht
    refine ⟨a, ha, fun i => ?_⟩
    induction i using Fin.cases
    · exact e
    · simp only [Pi.sub_apply, face, ktx_succ, sub_self]; exact .zero
  have h : HolAt φ (face t n) :=
    ⟨q, v.thick.hol _ ⟨face s.T n, ⟨n, rfl⟩, m⟩⟩
  exact (hit_of_trace h hf ha et).ratio_eq.2

lemma face_pos (T n) : 0 < srad (face T n) := by rw [srad_face]; norm_num

lemma touch (u : Warp s φ) (n) :
    Touch conormal conormal φ (ratio φ (face s.T n)) (face s.T n) := by
  have r := hit u n
  refine ⟨r.ratio_eq.2, fun {v w} hv hw => ?_⟩
  let x := face s.T n
  have ew : tang n *ᵥ w = w := by
    rw [conormal_face, neg_dotProduct, neg_eq_zero] at hw
    rw [tang_mulVec, hw, zero_smul, sub_zero]
  have p := niceV_zoom.mpr r.hol
  have q := formNice (face_pos s.T n)
  have k : niceV conormal (φ (face s.T n)) := by rw [r.addr]; exact formNice (face_pos _ _)
  have z : niceV (liftcon φ) x := p.jac.transpose.mulVec (k.comp p)
  have a := niceV_zoom.mp z
  have b : HolAt (ratio φ) x := nice_zoom.mp (z.dot q)
  have c := niceV_zoom.mp q
  have e := difZ_tang_congr a (b.smul c)
    (onto_germ_congr (v := fun y => ratio φ y • conormal y) (nearby u)) w
  rw [ew, a.difZ_eq_JacR, b.difZ_smul c, c.difZ_eq_JacR] at e
  change v ⬝ᵥ Jac (liftcon φ) x *ᵥ w = _
  rw [dotProduct_comm] at hv
  rw [e, dotProduct_add, dotProduct_smul, dotProduct_smul, hv, smul_zero, zero_add]
  rfl

lemma ratio_pos (u : Warp s φ) (n) : 0 < ratio φ (face s.T n) := by
  have d := u.2.2.1 n
  dsimp only at d
  rw [(hit u n).ratio_eq.1, s.det_jac] at d
  split at d
  · simp only [neg_one_mul, mul_neg, neg_lt_zero] at d
    exact pos_of_mul_pos_left d u.2.1.le
  · rw [one_mul] at d
    exact pos_of_mul_pos_left d u.2.1.le

lemma jac_scale (u : Warp s φ) (n) :
    |(Jac φ (face s.T n)).det| / ratio φ (face s.T n) = s.lapse := by
  have h := ratio_pos u n
  rw [(hit u n).ratio_eq.1, s.det_jac, abs_mul, abs_mul, abs_of_pos h, abs_of_pos u.2.1]
  split <;> simp <;> field_simp

/-! ## Density transformation -/

lemma warped_pull (s : Screw) (g : Inn) : Warps s.T s.map g (s.pull g) :=
  fun _ => .of_forall fun y => by rw [Screw.pull, s.jac_map]

lemma warp_det (u : Warp s φ) (n) : (Jac φ (face s.T n)).det ≠ 0 := by
  have r := u.2.2.1 n
  dsimp only at r; split at r
  · exact r.ne
  exact r.ne'

lemma warp_cov (u : Warp s φ) (w : Warps s.T φ g G) (c : Clear s.t g) (n) :
    let x := face s.T n
    Covariance g G conormal conormal x (face s.t (s.turn n)) (Jac φ x) 1 (ratio φ x) := by
  have r := hit u n
  dsimp only
  rw [← r.addr]
  refine covariance (by rw [r.addr];exact (c.ripe _).goodAt) (formNice (face_pos _ _))
    (niceV_zoom.mpr r.hol) (warp_det u n) one_pos (ratio_pos u n) ?_ (touch u n)
  simp only [hood_zoom, one_pow, one_smul]
  exact w n

def glide (T t : K) (b : Bool) (φ : K) : Screw :=
  ⟨T, t, b, φ, 1, 0⟩

include m

lemma glide_pilot (T t b φ) : Warps T (glide T t b φ).map p.g p.g := by
  let s := glide T t b φ
  intro n
  filter_upwards [near_face (w := p.width) T n] with x hx
  rw [s.jac_map, ← Screw.pull, screw_self m s x hx, show kick s.lapse s.spin x = 1 from kick_one x,
    Matrix.transpose_one, one_mul, mul_one]

lemma mean_invariant (T t b φ n) :
    mean p.g conormal (face T n) = mean p.g conormal (face t (move b φ n)) := by
  let s := glide T t b φ
  have r := (warp_cov (s.warp_map one_pos) (glide_pilot m T t b φ) (pilot_clear m t) n).mean_eq
  rw [div_one] at r; exact r

lemma plastic_cov (u : Warp s φ) (w : Warps s.T φ g G) (c : Clear s.t g) (n) :
    let M := Jac φ (face s.T n)
    M * plastic p G s.T n * Mᵀ = s.lapse • plastic p g s.t (s.turn n) := by
  obtain ⟨t, a, _, k⟩ := warp_cov u w c n
  simp only [one_pow, mul_one, one_mul, inv_one, one_smul, jac_scale u] at t a k
  simp only [plastic, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, t, a, k, smul_add, smul_smul]
  rw [mean_invariant m 0 0 s.b s.φ n]
  rw [← Screw.turn, mul_left_comm _ s.lapse]

omit m
open Matrix

lemma unmove {M A : KMat 4 4} {v w : KV 4} {b : K}
    (d : M.det ≠ 0) (hb : b ≠ 0) (e : Mᵀ *ᵥ w = b • v) (h : (M * A * Mᵀ) *ᵥ w = 0) :
    A *ᵥ v = 0 := by
  rw [← mulVec_mulVec, e, mulVec_smul, smul_eq_zero_iff_right hb, ← mulVec_mulVec] at h
  rw [← one_mulVec (A *ᵥ v), ← nonsing_inv_mul _ d.isUnit, ← mulVec_mulVec, h, mulVec_zero]

lemma turn_back {M A J : KMat 4 4} {w : KV 4} {b : K}
    (d : M.det ≠ 0) (hb : b ≠ 0) (e : Mᵀ *ᵥ w = b • normal n)
    (h : Both w (M * A * Mᵀ)) (q : M * tang n = J * tang n) :
    M * A * Mᵀ = J * A * Jᵀ := by
  have z : Both (normal n) A := ⟨unmove d hb e h.right, unmove d hb e
    (by simpa only [transpose_mul, transpose_transpose, mul_assoc] using h.left)⟩
  have t : tang n * A * (tang n)ᵀ = A := by rw [transpose_tang, z.tan_side.2, z.tan_side.1]
  rw [← t]
  calc
    _ = ((M*tang n)*A)*(M*tang n)ᵀ := by simp only [transpose_mul, mul_assoc]
    _ = _ := by rw [q]; simp only [transpose_mul, mul_assoc]

include m

lemma field_cov (u : Warp s φ) (w : Warps s.T φ g G) (c : Clear s.t g) (a b n) :
    field p G (s.knob a) (s.dknob b) s.T n = s.lapse * field p g a b s.t (s.turn n) := by
  have e := plastic_cov m u w c n
  have r := hit u n
  have t := (touch u n).value
  rw [r.addr, conormal_face, conormal_face, mulVec_neg, smul_neg, neg_inj] at t
  rw [field, field, dpin_screw m, pair_transfer]
  rw [← turn_back (warp_det u n) (ratio_pos u n).ne' t _ r.plane, e, Surf.pair_smul, mul_left_comm]
  rw [e]
  exact (plastic_both p (c.ripe _).goodAt).smul _

lemma gap_cov (u : Warp s φ) (w : Warps s.T φ g G) (a n) :
    let J := s.jac (face s.T n)
    gap p G (s.knob a) s.T n = Jᵀ * gap p g a s.t (s.turn n) * J := by
  have r := hit u n
  simp only [gap, pin_screw m, germ_val (w n), r.addr, cut_jac s r.plane,
    Matrix.mul_sub, Matrix.sub_mul]

omit m

lemma collect_cov {F G : Knob → KS2 → K} (h : Rows F) (hp : 0 < s.lapse)
    (l : ∀ b : Knob, b.Nice → SmoothZ (G b) Set.univ)
    (e : ∀ b n, F (s.dknob b) n = s.lapse * G b (s.turn n)) :
    collect F = s.dual (collect G) := by
  have a (b : Knob) (hb : b.Nice) (k : ∀ n, F (s.dknob b) n = F b n * s.lapse) :
      integralZ kArea2 (F b) = integralZ kArea2 (G b) := by
    rw [← kArea_move s.b s.φ (l b hb).liftsOn]
    apply integralZ_congr; intro n _
    apply mul_right_cancel₀ hp.ne'
    rw [← k, e, mul_comm]
    rfl
  refine Prod.ext (funext fun n => ?_) (Prod.ext (a (0, 1, 0) (.const 0) ?_) (a (0, 0, 1) (.const 0) ?_))
  · simpa [collect, Screw.dknob, Screw.dual] using e (1, 0, 0) n
  · simpa only [Screw.dknob, mul_one, mul_zero] using! h.y_cost s.lapse
  · simpa only [Screw.dknob, mul_one, mul_zero] using! h.z_cost s.lapse

include m

lemma draft_cov (u : Warp s φ) (w : Warps s.T φ g G) (c : Clear s.t g) {a : Knob} (ha : a.Nice) :
    draft p G (s.knob a) s.T = s.dual (draft p g a s.t) :=
  collect_cov (G := fun b => field p g a b s.t) (field_rows _ _ _ _) u.2.1
    (fun _ => field_sm (pilot_zero m) c ha) (field_cov m u w c a)

lemma msg_cov (u : Warp s φ) (w : Warps s.T φ g G) (c : Clear s.t g) {a : Knob} (ha : a.Nice) :
    msg p G (s.knob a) s.T = s.dual (msg p g a s.t) := by
  rw [msg, draft_cov m u w c ha, msg]
  refine Prod.ext (funext fun n => ?_) rfl
  simp [Screw.dual, draft_zero m]

lemma screw_msg (s : Screw) (hp : 0 < s.lapse) (c : Clear s.t g) {a : Knob} (ha : a.Nice) :
    msg p (s.pull g) (s.knob a) s.T = s.dual (msg p g a s.t) :=
  msg_cov m (s.warp_map hp) (warped_pull s g) c ha

omit m

/-! ## Affine screws -/

lemma jac_sm {S : Set (K × KV 4)} {f : K → KV 4 → KV 4}
    (q : SmoothZ (Function.uncurry f) S) : SmoothZ (fun z => Jac (f z.1) z.2) S :=
  .matrix fun i j => (q.apply i).difZ_snd (.const (Pi.single j 1))

lemma jac_plain {S : Set (KV 4)} (q : SmoothZ φ S) : SmoothZ (Jac φ) S :=
  (jac_sm (S := {0} ×ˢ S) (f := fun _ => φ) (q.pre_snd (fun _ e => e.2))).right (fun _ e => ⟨rfl, e⟩)

lemma sym_pull (A : KMat 4 4) {B : KMat 4 4} (q : B.IsSymm) : (Aᵀ * B * A).IsSymm := by
  unfold Matrix.IsSymm; rw [transpose_mul, transpose_mul, q.eq, transpose_transpose, mul_assoc]

lemma screw_gentle (s : Screw) (q : Gentle s.t g) : Gentle s.T (s.pull g) := by
  constructor
  · have k := compact_site s.T
    have f := s.smooth_map k
    have j : SmoothZ s.jac (site s.T) := (funext s.jac_map) ▸ jac_plain f
    exact ((trSm j).mul (q.smooth.comp f k (by rintro _ ⟨n, rfl⟩; exact ⟨_, (s.map_face n).symm⟩))).mul j
  intro n
  have t := (s.holAt_map (face s.T n)).contAtZ.tendsto
  rw [s.map_face] at t
  exact (t.eventually (q.symm _)).mono fun _ e => sym_pull _ e

lemma screw_lsq (s : Screw) (hp : 0 < s.lapse) (g n) :
    lsq (s.pull g) conormal (face s.T n) = lsq g conormal (face s.t (s.turn n)) := by
  let x := face s.T n
  have d : (s.jac x).det ≠ 0 := by rw [s.det_jac]; split <;> simp [hp.ne']
  have h : (s.jac x)ᵀ *ᵥ conormal (s.map x) = (1 : K) • conormal x := by
    rw [conormal, conormal, mulVec_neg, s.jac_dr', one_smul]
  have i := lsq_pull (G' := s.pull g) (G := g) (c := 1) d (by simp [Screw.pull]) h
  rw [← s.map_face]
  simpa only [one_pow, inv_one, one_mul] using i

lemma screw_clear (s : Screw) (hp : 0 < s.lapse) (q : Clear s.t g) : Clear s.T (s.pull g) := by
  refine ⟨screw_gentle s q.toGentle, fun n => ?_, fun n => by rw [screw_lsq s hp]; exact q.nonnull _⟩
  have d : (s.jac (face s.T n)).det ≠ 0 := by rw [s.det_jac]; split <;> simp [hp.ne']
  rw [Screw.pull, s.map_face, det_mul, det_mul, det_transpose]
  exact mul_ne_zero (mul_ne_zero d (q.det _)) d

lemma screw_skin (s : Screw) (hp : 0 < s.lapse) (q : SkinOK s.t g) : SkinOK s.T (s.pull g) :=
  let c := screw_clear s hp (clear q)
  ⟨c.toGentle, c.det, fun n => by rw [screw_lsq s hp]; exact q.timelike _⟩

lemma screw_pull_line (s : Screw) (g h) (t : K) : s.pull (g+t • h) = s.pull g + t • s.pull h := by
  funext x
  simp only [Screw.pull, Pi.add_apply, Pi.smul_apply, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]

lemma screw_knob_line (s : Screw) (a b) (t : K) :
    s.knob (a+t • b) = s.knob a + t • s.dknob b := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  all_goals
    simp only [Screw.knob, Screw.dknob, Prod.snd_add, Prod.smul_snd, Prod.fst_add,
      Prod.smul_fst, smul_eq_mul]
    ring

include m

lemma screw_dfield (s : Screw) (hp : 0 < s.lapse) (c : Clear s.t g)
    (r : Gentle s.t h) (a b d n) :
    dfield p (s.pull g) (s.pull h) (s.knob a) (s.dknob b) (s.dknob d) s.T n =
      s.lapse * dfield p g h a b d s.t (s.turn n) := by
  rw [dfield_eq p c r,
    ← smul_eq_mul, ← (dScale _ (dfield_has p (c.ripe (s.turn n)) (soft r _) a b d)).difZ]
  apply difZ_congr
  filter_upwards [c.along r] with z q
  rw [← screw_pull_line, ← screw_knob_line,
    field_cov m (s.warp_map hp) (warped_pull s _) q, smul_eq_mul]

lemma screw_dmsg (s : Screw) (hp : 0 < s.lapse) (c : Clear s.t g)
    (r : Gentle s.t h) {a b : Knob} (ha : a.Nice) (hb : b.Nice) :
    dmsg p (s.pull g) (s.pull h) (s.knob a) (s.dknob b) s.T = s.dual (dmsg p g h a b s.t) :=
  collect_cov (G := fun d => dfield p g h a b d s.t)
    (dfield_rows p (screw_clear s hp c) (screw_gentle s r) _ _) hp
    (fun _ => dfield_sm (pilot_zero m) c r ha hb)
    (screw_dfield m s hp c r a b)

omit m

/-! ## Glides -/

variable (T δ : K) (b : Bool) (u : K)

lemma tumble_map (x) :
    (glide T (T+δ) b u).map x = shiftT δ (moveM b u *ᵥ x) := by
  rw [Screw.map_eq, swing_shift]
  simp only [glide, Screw.clock, Screw.phase, one_mul, zero_mul, add_zero,
    show T+δ+(x 0-T)-x 0 = δ by ring]

lemma glide_jac (t x) : (glide T t b u).jac x = moveM b u := by
  simp [glide, Screw.jac, Screw.angle, kick_one]

lemma tumble_eq (g) : tumble b u δ g = (glide T (T+δ) b u).pull g := by
  funext x; rw [Screw.pull, tumble_map, glide_jac];rfl

lemma glide_knob (t a) : (glide T t b u).knob a = wheel b u a := by
  simp only [Screw.knob, glide, one_mul, add_zero]; rfl

lemma glide_dknob (t a) : (glide T t b u).dknob a = wheel b u a := by
  simp only [Screw.dknob, glide, one_mul]; rfl

lemma glide_dual (t a) : (glide T t b u).dual a = wheel b u a := by
  simp only [Screw.dual, glide, one_mul]; rfl

lemma glide_stand (t) : (glide T t b u).knob stand = stand := by rw [glide_knob]; rfl

lemma stand_nice : stand.Nice := SmoothZ.const 0

include m

lemma clin_tumble (h a n) :
    clin p (tumble b u δ h) (wheel b u a) T n =
      (moveM b u)ᵀ * clin p h a (T+δ) (move b u n) * moveM b u := by
  let s := glide T (T+δ) b u
  obtain ⟨q, _, r⟩ := screw_cuts m s stand a n
  rw [tumble_eq T]
  change clin p (s.pull h) _ s.T n = _
  rw [glide_stand, glide_dknob] at r
  rw [clin, q h, r, glide_jac, clin, Matrix.mul_sub, Matrix.sub_mul]
  rfl

lemma reply_tumble (rh : Gentle (T+δ) h) {a : Knob} (ha : a.Nice) :
    reply p (tumble b u δ h) (wheel b u a) T = wheel b u (reply p h a (T+δ)) := by
  let s := glide T (T+δ) b u
  have r := screw_dmsg m s one_pos (pilot_clear m _) rh stand_nice ha
  rw [glide_stand, glide_dknob, glide_dual] at r
  have e (n) : p.g =ᶠ[nhdsZ (face T n)] s.pull p.g :=
    (glide_pilot m T (T+δ) b u n).mono fun x ex => by rw [Screw.pull, ← s.jac_map, ← ex]
  rw [tumble_eq T, reply, dmsg_germ p e (fun _ => EventuallyEq.rfl)]
  exact r

omit m in
lemma wheel_zero (a) : wheel false 0 a = a :=
  Prod.ext (funext fun n => congrArg a.1 (move_zero n)) rfl

lemma draft_self : draft p p.g stand T = draft p p.g stand 0 := by
  let s := glide T 0 false 0
  have r := draft_cov m (s.warp_map one_pos) (glide_pilot m T 0 false 0) (pilot_clear m 0) stand_nice
  rw [glide_stand, glide_dual] at r
  exact r.trans (wheel_zero _)

lemma msg_self : msg p p.g stand T = 0 := sub_eq_zero.mpr (draft_self m T)

omit m

lemma view_cov (w : Warps T (glide T (T+δ) b u).map g G) (c : Clear (T+δ) g)
    (q : p.Shape) {a : Knob} (ha : a.Nice) :
    msg p G (wheel b u a) T = wheel b u (msg p g a (T+δ)) := by
  let s := glide T (T+δ) b u
  have r := msg_cov q (s.warp_map one_pos) w c ha
  rw [glide_knob, glide_dual] at r; exact r

lemma nice_wheel {a : Knob} (ha : a.Nice) : (wheel b u a).Nice :=
  SmoothZ.pre (f := move b u) (g := a.1) ha (tight_move b u) (fun _ _ => trivial)

lemma calibration : Regularity where
  stand_nice := stand_nice
  nice_unit _ _ := SmoothZ.const 0
  regular_site := regular_site
  gentleAF := gentleAF
  gentle_zero := gentle_zero
  gentle_add := gentle_add
  gentle_smul := gentle_smul
  screw_map s := s.map_face
  screw_jac s := s.jac_map
  screw_skin s _ := screw_skin s
  screw_gentle s _ := screw_gentle s
  screw_nice s _ ha :=
    let k := nice_wheel s.b s.φ ha
    ⟨k, k, (SmoothZ.const s.lapse).mul k⟩
  gentle_tumble t δ _ rh b u := by rw [tumble_eq t]; exact screw_gentle (glide t (t+δ) b u) rh
  nice_wheel ha b u := nice_wheel b u ha

/-! ## Exact gauge kernels -/

variable {T}

lemma dial_zero {a : K → Knob} {c : Knob} (h : Dial a 0 c) (e : ∀ᶠ z in nhdsZ 0, a z = 0) :
    c = 0 := by
  have r (n) : c.point n = 0 := by
    rw [← (h n).difZ]
    rw [difZ_congr (g := fun _ => 0), difZ_const]
    filter_upwards [e] with z q
    rw [q]; rfl
  let n : KS2 := ⟨Pi.single 0 1, by simp⟩
  exact Prod.ext (funext fun i => congrArg Prod.fst (r i)) (congrArg Prod.snd (r n) : (c.point n).2 = _)

lemma gap_has (p : Pilot) {g : K → Inn} {a : K → Knob} {b : Knob} {T n}
    (k : HasDifZ (fun z => g z (face T n)) 0 1 (h (face T n)))
    (d : Dial a 0 b) :
    HasDifZ (fun z => gap p (g z) (a z) T n) 0 1
      (cut n (h (face T n)) - dpin p (a 0) b n) :=
  (dRightMul (dLeftMul _ k) _).sub (d.pinHas p n)

def Born (p : Pilot) (T : K) (g : Inn) (a : Knob) : Prop :=
  ∃ s φ, s.T = T ∧ Warp s φ ∧ Warps T φ p.g g ∧ s.knob stand = a

include m

lemma solves {a : Knob} (e : Born p T g a) :
    msg p g a T = 0 ∧ (∀ n, gap p g a T n = 0) ∧ ∀ n, (g (face T n)).IsSymm := by
  obtain ⟨s, φ, rfl, u, w, rfl⟩ := e
  refine ⟨?_, fun n => by rw [gap_cov m u w, gap_self m, mul_zero, zero_mul], fun n => ?_⟩
  · rw [msg_cov m u w (pilot_clear m _) stand_nice, msg_self m]
    refine Prod.ext (funext fun _ => ?_) rfl; simp [Screw.dual]
  rw [germ_val (w n), (hit u n).addr]
  exact sym_pull _ (m.symm _ (face_ext _ _))

lemma gauge {b : Knob} (hb : b.Nice) (q : Gentle T h)
    (g : K → Inn) (id : g 0 = p.g)
    (sm : SmoothZ (Function.uncurry g) ({0} ×ˢ site T))
    (vel : ∀ n, Velocity g h (face T n))
    (e : ∀ᶠ z in nhdsZ 0, Born p T (g z) (stand + z • b)) :
    Gentle T h ∧ (∀ n, clin p h b T n = 0) ∧ reply p h b T = 0 := by
  have c : Clear T (g 0) := id.symm ▸ pilot_clear m T
  have s := faces c sm
  have r := e.mono fun _ z => solves m z
  refine ⟨q, fun n => ?_, ?_⟩
  · have k := varHas sm (show face T n ∈ site T from ⟨n, rfl⟩)
    dsimp only [Function.uncurry] at k
    rw [germ_val (vel n)] at k
    have d := (gap_has (g := g) p k (Dial.line stand b)).difZ
    rw [zero_smul, add_zero, difZ_congr (g := fun _ => 0), difZ_const] at d
    · exact d.symm
    exact r.mono fun _ z => z.2.1 n
  have f (n) : Front T n g h :=
    ⟨⟨_, s, rfl, line_mem (Set.mem_singleton T) n⟩, c.ripe n, r.mono fun _ z => z.2.2 n, vel n⟩
  have d := dial_zero (msg_has (pilot_zero m) s
    (a := fun z _ => stand + z • b)
    ((Wire.const (c := stand) stand_nice).linear (Wire.const (c := b) hb)) rfl c q f (.line stand b))
    (r.mono fun _ z => z.1)
  simpa only [reply, id, zero_smul, add_zero] using d

omit m

lemma pos_along_one {v : Set (KV 4)} (k : CompactZ v) {f : K × KV 4 → K}
    (sm : SmoothZ f ({0} ×ˢ v)) (h : ∀ x ∈ v, f (0, x) = 1) :
    ∀ᶠ z in nhdsZ 0, ∀ x ∈ v, 0 < f (z, x) := by
  obtain ⟨q, t⟩ := ((Wrap.compact ((CompactZ.singleton _).prod k)).uniform sm 0).exists
  filter_upwards [disc_mem_nhdsZ q] with z hz x hx
  have j : High 0 (f (z, x) - f (0, x)) :=
    t (0, x) ⟨rfl, hx⟩ (mem_kBall_prod.mpr ⟨hz, mem_kBall⟩)
  rw [h x hx] at j
  have r := (abs_lt.mp (j.abs_lt (show Low 0 1 by zprice []))).1
  rwa [abs_one, lt_sub_iff_add_lt, neg_add_cancel] at r

variable {X : KV 4 → KV 4}

lemma lie_gentle (hg : Clear T g) (sm : SmoothZ X (site T)) : Gentle T (lieCov X g) := by
  constructor
  · obtain ⟨r, a⟩ := hg.smooth
    obtain ⟨s, b⟩ := sm
    exact (lie_reg (a.weaken (le_max_left r s)) (b.weaken (le_max_right r s))).smoothZ
  intro n
  have k := (hg.ripe n).goodAt.metric.eventually
  rw [hood_zoom] at k
  exact k.mono fun _ i => lie_symm i

lemma dGraph {f : K → KV 4} {J : K → KMat 4 4} {x}
    (nice : niceM g x) (id : f 0 = x) (one : J 0 = 1)
    (u : HasDifZ f 0 1 (X x)) (v : HasDifZ J 0 1 (Jac X x)) :
    HasDifZ (fun z => (J z)ᵀ * g (f z) * J z) 0 1 (lieCov X g x) := by
  have k := ((dTr v).mul (u.comp (g := g) (by rw [id]; exact niceM_zoom.mp nice))).mul v
  rw [id, one, transpose_one, one_mul, one_mul, mul_one, add_comm (_ᵀ * _)] at k
  rw [lie_eval nice]; exact k

def slide (X : KV 4 → KV 4) (z : K) := fun x => x + z • X x

def stem (X : KV 4 → KV 4) (z : K) := fun x => 1 + z • Jac X x

lemma stem_eq {x} (h : niceV X x) (z : K) : stem X z x = Jac (slide X z) x := by
  change _ = Jac (via (z • X)) x
  rw [jac_via, jac_smul h]
  · rfl
  exact niceV_zoom.mpr ((HolAt.const z).smul (niceV_zoom.mp h))

include m

lemma lie_zero (sm : SmoothZ X (site T)) (van : ∀ t n, X (face t n) = 0) :
    let h := lieCov X p.g
    Gentle T h ∧ (∀ n, clin p h 0 T n = 0) ∧ reply p h 0 T = 0 := by
  have k := compact_site T
  have i : SmoothZ (Function.uncurry (stem X)) ({0} ×ˢ site T) :=
    (.add (.const 1) (.smul (.fst .id') ((jac_plain sm).pre_snd (fun _ e => e.2))))
  have j : SmoothZ (Function.uncurry (slide X)) ({0} ×ˢ site T) :=
    .add (.snd .id') (.smul (.fst .id') (sm.pre_snd (fun _ e => e.2)))
  have c := pilot_clear m T
  apply gauge m (b := 0) (SmoothZ.const 0) (lie_gentle c sm)
    (fun z x => (stem X z x)ᵀ * p.g (slide X z x) * stem X z x)
  · simp [stem, slide]
  · exact ((trSm i).mul (c.smooth.comp j ((CompactZ.singleton _).prod k)
      (by rintro ⟨z, x⟩ ⟨(rfl : z = 0), e⟩; simpa [slide]))).mul i
  · intro n
    filter_upwards [(atZ c.smooth ⟨n, rfl⟩).eventually] with x hx
    exact (dGraph (X := X) (niceM_zoom.mpr hx) (f := fun z => slide X z x)
      (J := fun z => stem X z x) (by simp [slide]) (by simp [stem]) (dLine _ _) (dLine _ _)).difZ
  filter_upwards [pos_along_one k (detSm i) (by simp [stem])] with z hz
  refine ⟨glide T T false 0, slide X z, rfl, ?_, ?_, by rw [glide_stand, smul_zero, add_zero]⟩
  · refine ⟨.add .id' ((SmoothZ.const z).smul sm), one_pos, fun n => ?_, fun t => t, fun _ => 0,
      .pair .id' (.const 0), ?_, ?_⟩
    · change 0 < (Jac (slide X z) (face T n)).det
      rw [← stem_eq (niceV_zoom.mpr (atZ sm ⟨n, rfl⟩))]
      exact hz _ ⟨n, rfl⟩
    · simp [glide, frameAt, difZ_id, difZ_const]
    · exact .of_forall fun t n => by simp [glide, slide, van, move_zero]
  intro n
  filter_upwards [(atZ sm ⟨n, rfl⟩).eventually] with x hx
  rw [stem_eq (niceV_zoom.mpr hx)]

omit m
variable (u v : K)

lemma rate_site (T) : SmoothZ (rate u v) (site T) := by
  have h : SmoothZ axis (site T) := by
    apply SmoothZ.pi; intro i; fin_cases i
    · exact .const _
    · exact (SmoothZ.id'.apply 2).neg
    · exact SmoothZ.id'.apply 1
    · exact .const _
  exact outerSm (.add (.const _) (.smul (.const v) h)) (.const dt)

lemma gentle_heave (q : Gentle T g) : Gentle T (heave g u v) := by
  have j := rate_site u v T
  refine ⟨((trSm j).mul q.smooth).add (q.smooth.mul j), fun n => (q.symm n).mono fun x e => ?_⟩
  rw [heave, Matrix.IsSymm, transpose_add, transpose_mul, transpose_mul, transpose_transpose, e.eq, add_comm]

def shunt (z : K) (x : KV 4) := 1 + z • rate u v x

lemma kick_shunt (z x) : kick (1 + z*u) (z*v) x = shunt u v z x := by
  rw [kick, add_sub_cancel_left, rate, shunt, rate, mul_smul, mul_smul, ←smul_add, smul_vecMulVec]

include m

lemma heave_zero (T) :
    let h := heave p.g u v
    Gentle T h ∧ (∀ n, clin p h (0, u, v) T n = 0) ∧ reply p h (0, u, v) T = 0 := by
  have j : SmoothZ (Function.uncurry (shunt u v)) ({0} ×ˢ site T) :=
    .add (.const _) (.smul (.fst .id') ((rate_site u v T).pre_snd (fun _ e => e.2)))
  have q := (pilot_clear m T).toGentle
  apply gauge m (calibration.nice_unit u v) (gentle_heave u v q)
    (fun z x => (shunt u v z x)ᵀ * p.g x * shunt u v z x)
  · simp [shunt]
  · exact ((trSm j).mul (q.smooth.pre_snd (fun _ e => e.2))).mul j
  · intro n
    refine .of_forall fun x => ?_
    have r := dLine (t := 0) 1 (rate u v x)
    simpa only [zero_smul, add_zero, transpose_one, one_mul, mul_one]
      using! ((dRightMul (dTr r) (p.g x)).mul r).difZ
  filter_upwards [pos_along_one (CompactZ.singleton 0) (f := fun z => 1+z.1*u)
    (.add (.const _) (.mul (.fst .id') (.const u))) (by simp)] with z hz
  let s : Screw := ⟨T, T, false, 0, 1+z*u, z*v⟩
  refine ⟨s, _, rfl, s.warp_map (hz 0 rfl), fun n => ?_, ?_⟩
  · filter_upwards [near_face (w := p.width) T n] with x hx
    rw [s.jac_map, ← Screw.pull, screw_self m s x hx, ← kick_shunt]
  simp [Screw.knob, s, stand]

lemma at_shape : AtPilot p where
  skin := pilot_skin m
  gap_self := gap_self m
  msg_self := msg_self m
  draft_self T := by rw [draft_self m T]; exact draft_zero m
  dfield_eq c := dfield_eq p (clear c)
  dmsg_eq c := dmsg_eq p (clear c)
  msg_nice c := msg_nice (pilot_zero m) (clear c)
  dmsg_nice c := dmsg_nice (pilot_zero m) (clear c)
  dmsg_add c h k _ _ _ := dmsg_add (pilot_clear m _) (clear c) h k _ _ _
  dmsg_smul c h _ _ := dmsg_smul (pilot_clear m _) (clear c) h _ _
  msg_congr := msg_congr p
  dmsg_congr c d := dmsg_congr (pilot_clear m _) (clear c) (clear d)
  screw_cuts := screw_cuts m
  screw_msg s _ _ l c := screw_msg m s l (clear c)
  screw_dmsg s _ _ _ _ l c h := screw_dmsg m s l (clear c) h
  warp u w c a := ⟨gap_cov m u w _, msg_cov m u w (clear c) a⟩
  screw_self := screw_self m
  clin_tumble T h a n b φ δ := clin_tumble m T δ b φ h a n
  reply_tumble T δ _ _ h a b φ := reply_tumble m T δ b φ h a
  lie_zero := lie_zero m
  heave_zero := heave_zero m

end Face

/-!
## Round calculation and calibration theorem

This completes `CovTheory`. We evaluate at the Schwarzschild screen
in Cartesian coordinates. The full (not just cut) second form
is proportional to the metric. Thus the shifted momentum vanishes,
and its variation reduces to a trace adjustment of the variation of
that umbilic relation.
-/

variable [AFTheory] [SS.ToolsTheory] [EE.Theory]

namespace Umbilic

open Spy Matrix

variable [Zoom] (T : K) (n : KS2)

local notation "x" => face T n
local notation "N" => spoke (Subtype.val n)
local notation "g" => schwarz 1
local notation "J" => normalD (Subtype.val n)
local notation "P" => tangent g conormal x
local notation "B" => Skin.second g conormal x

/-! ## Metric on the face -/

lemma shape : schwarzPilot.Shape := (SS.schwarz_okay le_rfl).good.toShape

lemma ripe : Good g conormal x :=
  ((Face.pilot_clear shape T).ripe n).goodAt

lemma sym : (g x).IsSymm := (ripe T n).metric.isSymm

lemma flat : keta 4 = 1 - (2 : K) • vecMulVec dt dt := by
  ext i j
  simp only [keta, diagonal_apply, Matrix.sub_apply, one_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
    dt_eq, Pi.single_apply]
  by_cases e : i = j
  · subst j
    by_cases h : i = 0 <;> simp [h]
    norm_num
  simp only [ite_eq_right e]
  by_cases h : i = 0
  · simp [show j ≠ 0 from fun r => e (h.trans r.symm)]
  simp [h]

lemma expanded : g x = 1 + (-4/3 : K) • vecMulVec dt dt + (2 : K) • vecMulVec N N := by
  rw [schwarz_face, flat, KerrK.square, KerrK.square]
  module

lemma j_sym (i j) : J i j = J j i := by
  have e : Jᵀ = J := by simp [normalD]
  exact congrArg (fun (M : KMat 4 4) => M j i) e

lemma time_dot : dt ⬝ᵥ N = 0 := (dt_dotProduct N)

lemma time_unit : dt ⬝ᵥ dt = 1 := (dt_dotProduct dt)

lemma det : (g x).det = -1 := by
  have e : g x = (1 + (-4/3 : K) • vecMulVec dt dt) * (1 + (2 : K) • vecMulVec N N) := by
    rw [expanded, mul_add, add_mul (_ : KMat 4 4) _ (_ • _), mul_one, one_mul,
      smul_mul_assoc, mul_smul_comm, vecMulVec_mul_vecMulVec, time_dot]
    simp
  rw [e, det_mul, ← smul_vecMulVec, ← smul_vecMulVec, det_one_add_vecMulVec,
    det_one_add_vecMulVec, dotProduct_smul, dotProduct_smul, time_unit, spoke_unit]
  norm_num

lemma vol_one : vol g x = 1 := by
  rw [vol, det]
  have h := rt_sq (-1 : K)
  rw [abs_neg, abs_one] at h
  exact (sq_eq_sq₀ (rt_nonneg _) zero_le_one).mp (by rw [h, one_pow])

lemma con : conormal x = -N := by rw [conormal, face_dr]

lemma w_eq : w g conormal x = -((3 : K)⁻¹ • N) := by
  rw [Skin.w, con, mulVec_neg, inv_schwarz_spoke]

lemma lsq_eq : lsq g conormal x = 3⁻¹ := by
  rw [lsq, con, w_eq, neg_dotProduct_neg, dotProduct_smul, spoke_unit, smul_eq_mul, mul_one]

lemma s_pos : 0 < sRound := inv_pos.mpr (K.sqrt_pos.mpr (by norm_num))

lemma s_sq : sRound^2 = 3⁻¹ := by rw [sRound, inv_pow, K.sq_sqrt (by norm_num)]

lemma length : unitLen g conormal x = sRound := by
  apply (sq_eq_sq₀ (rt_nonneg _) s_pos.le).mp
  rw [rt_sq, lsq_eq, s_sq, abs_of_pos (by norm_num)]

lemma area_eq : area (vol g) g conormal x = sRound := by rw [area, vol_one, length, one_mul]

lemma P_eq : P = (g x)⁻¹ - (3 : K)⁻¹ • vecMulVec N N := by
  simp only [tangent, w_eq, lsq_eq, ← neg_smul, smul_vecMulVec, vecMulVec_smul, inv_inv]
  module

/-! ## Full second form -/

def red (y : KV 4) : K := 2 * 1 * (srad y)⁻¹

lemma red_val : red x = 2/3 := by rw [red, face_srad]; ring

lemma red_jet (i) : nice red x ∧ Cal.D i red x = -(2/9)*N i := by
  have q := Face.face_pos T n
  have r := nice_rad q
  refine ⟨(nice_const _).mul (r.inv q.ne'), ?_⟩
  unfold red
  rw [D_const_mul _ (r.inv q.ne'), D_inv r q.ne', D_srad q, face_srad, face_dr]
  ring

lemma blue_jet (i) :
    let blue := fun y => red y / (1-red y)
    nice blue x ∧ Cal.D i blue x = -2*N i := by
  obtain ⟨r, s⟩ := red_jet T n i
  have d : 1-red x ≠ 0 := by rw [red_val]; norm_num
  refine ⟨r.div ((nice_const _).sub r) d, ?_⟩
  rw [D_div r ((nice_const _).sub r) d, D_sub (nice_const _) r, D_const, s, red_val]
  norm_num; ring

lemma dr_jet (i j) : Cal.D i (fun y => dr y j) x = -J i j := by
  have e := D_neg ((nice_dr (Face.face_pos T n)) j) i
  rw [← face_normalD T, show dv conormal x i j = _ from e, neg_neg]

lemma jet (i j k) :
    dm g x i j k = -(2/9)*N i*(dt j*dt k)
      - 2*N i*(N j*N k) - 2*(J i j*N k + N j*J i k) := by
  change Cal.D i (fun y => keta 4 j k + red y*(dt j*dt k)
    + (red y/(1-red y))*(dr y j*dr y k)) x = _
  obtain ⟨r, s⟩ := red_jet T n i
  obtain ⟨b, t⟩ := blue_jet T n i
  have w := nice_dr (Face.face_pos T n)
  have u := (w j).mul (w k)
  rw [D_add ((nice_const _).add (r.mul (nice_const _))) (b.mul u),
    D_add (nice_const _) (r.mul (nice_const _)), D_const, D_mul r (nice_const _), D_const,
    D_mul b u, D_mul (w j) (w k), s, t, dr_jet, dr_jet, face_dr, red_val]
  rw [show (2/3 : K)/(1-2/3) = 2 by norm_num]
  ring

def raw (d : Fin 4 → KMat 4 4) (i j : Fin 4) : KV 4 :=
  fun k => d i j k + d j i k - d k i j

lemma raw_dot (i j) :
    N ⬝ᵥ raw (dm g x) i j = 2/9*dt i*dt j - 2*N i*N j - 4*J i j := by
  have e : raw (dm g x) i j = (-(2/9)*(N i*dt j + N j*dt i)) • dt
      + (2/9*dt i*dt j - 2*N i*N j - 4*J i j) • N := by
    funext k
    simp only [raw, jet, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [j_sym n j i, j_sym n k i, j_sym n k j]
    ring
  rw [e, dotProduct_add, dotProduct_smul, dotProduct_smul, spoke_unit, dotProduct_comm N dt, time_dot]
  simp

lemma half : (EE.half : K) = 1/2 := by norm_num [EE.half]

lemma contract (d : Fin 4 → KMat 4 4) (i j) :
    -(∑ a, EE.christ (g x)⁻¹ d a i j * conormal x a) = (N ⬝ᵥ raw d i j)/6 := by
  rw [con]
  change -( ((EE.half : K) • ((g x)⁻¹ *ᵥ raw d i j)) ⬝ᵥ -N) = _
  rw [dotProduct_neg, neg_neg, smul_dotProduct, dotProduct_comm, dotProduct_mulVec,
    ← mulVec_transpose, (sym T n).inv.eq, inv_schwarz_spoke, smul_dotProduct, half]
  simp only [smul_eq_mul]; ring

def L : K := -1/9

lemma s_k : sRound * kRound = L := by
  rw [kRound, L]
  linear_combination -s_sq/3

/-- Umbilicity, here even on the full matrix. -/
lemma second_eq : B = L • g x := by
  unfold L
  ext i j
  rw [Skin.second, of_apply, nablaCov, EE.nablaCov, christ, sub_eq_add_neg, contract, raw_dot,
    face_normalD, expanded]
  simp only [normalD, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, vecMulVec_apply, smul_eq_mul]
  ring

lemma PGP : P * g x * P = P :=
  left_project (ripe T n) (tangent_both (ripe T n))

lemma sandwich_trace (A) : EE.pair (P*A*P) (g x) = EE.pair P A := by
  have r := pair_transfer A P (g x)
  rw [tangent_symm (ripe T n), PGP] at r
  rw [← r, EE.pair_comm]

lemma num : meanNum g conormal x = L * 3 := by
  rw [meanNum, second_eq, pair_smul_right, tangent_trace (ripe T n)]

lemma mom_eq (μ) : mom μ g conormal x = (-4*L*μ x) • P := by
  simp only [mom, num, second_eq, mul_smul_comm, smul_mul_assoc, PGP]
  module

lemma coeff : 4/3 * mean schwarzPilot.g conormal (face 0 n) * sRound = 4*L := by
  erw [mean, num, length]
  have := s_pos.ne'
  field_simp

lemma plastic_zero : plastic schwarzPilot g T n = 0 := by
  simp only [plastic, mom_eq, vol_one, area_eq, coeff]
  module

/-! ## Variation of the canceled momentum -/

lemma pair_rank (A : KMat 4 4) (v w : KV 4) :
    EE.pair (vecMulVec v w) A = v ⬝ᵥ A *ᵥ w := by
  rw [EE.pair_eq_trace, transpose_vecMulVec, vecMulVec_mul, trace_vecMulVec, dotProduct_mulVec,
    dotProduct_comm]

variable (h : Inn)

/-- Relative rate of change of the unit normal length. -/
def tilt : K := -(N ⬝ᵥ h x *ᵥ N)/6

local notation "τ" => tilt T n h
local notation "P'" => dTangent g conormal h x
local notation "B'" => dSecond g conormal h x
local notation "μ'" => dVol (vol g) g h x

lemma area_var : dArea (vol g) g conormal h x = sRound * (μ' + τ) := by
  rw [dArea, dVol, EE.linVol, half, area_eq, vol_one, P_eq, pair_sub, pair_smul, pair_rank, tilt]
  ring

/-- Variation of the umbilic discrepancy
`B - kRound * unitLen • metric`. -/
def delta := B' - L • h x - (L*τ) • g x

local notation "Δ" => delta T n h

lemma P_var : P' = (-1 : K) • (P * h x * P) := by
  rw [neg_one_smul]; rfl

lemma num_var : dMeanNum g conormal h x = 3*L*τ + EE.pair P Δ := by
  rw [dMeanNum, second_eq, P_var, pair_smul_right, pair_smul, sandwich_trace]
  rw [EE.pair_comm P Δ, delta, pair_sub, pair_sub, pair_smul, pair_smul,
    EE.pair_comm (g x), tangent_trace (ripe T n), EE.pair_comm (h x), EE.pair_comm B']
  ring

lemma double_var :
    P'*B*P + P*B'*P + P*B*P' = L • P' + (L*τ) • P + P*Δ*P := by
  rw [second_eq, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc]
  have u : P'*g x*P = P' := by
    rw [P_var, smul_mul_assoc, smul_mul_assoc, mul_assoc (P*h x), mul_assoc (P*h x), PGP]
  rw [u, left_project (ripe T n) (dtangent_both (ripe T n) h)]
  simp only [delta, Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc, PGP, P_var]
  module

local notation "Π'" => dPlastic schwarzPilot g h T n

lemma variation :
    Π' = (2 : K) • (P*Δ*P - EE.pair P Δ • P) := by
  simp only [dPlastic, dMom, double_var, num, num_var, mom_eq, vol_one, area_eq, area_var]
  rw [coeff, ← mul_assoc _ sRound, coeff]
  module

lemma variation_trace : EE.pair Π' (g x) = -4 * EE.pair P Δ := by
  rw [variation, pair_smul, pair_sub, sandwich_trace, pair_smul, tangent_trace (ripe T n)]
  ring

/-! ## Compare with round-Q variables -/

local notation "Q" => roundQ h T n

def bends : KMat 4 4 :=
  Matrix.of (fun i j => N ⬝ᵥ raw (EE.Spot.nabla g h x) i j)

variable {T h} (q : Gentle T h)

include q

lemma symAt : IsSymmAt h x :=
  ⟨Face.gentle_jet q n, by rw [hood_zoom]; exact q.symm n⟩

lemma plastic_sym : (Π').IsSymm := by
  have u := symAt n q
  have a := ripe T n
  have v := (Skin.facts a a.metric.isVolumeAt).d_symm (h := h) ⟨u.nice, u.eventually_isSymm⟩
  have d : (P').IsSymm := by
    rw [P_var]
    apply Matrix.IsSymm.smul
    rw [Matrix.IsSymm, transpose_mul, transpose_mul, tangent_symm a, u.isSymm.eq, mul_assoc]
  exact (v.add ((show (P).IsSymm from tangent_symm a).smul _)).add (d.smul _)

lemma bends_eq : B' = (1/6 : K) • bends T n h := by
  ext i j
  rw [dSecond, of_apply, (ripe T n).metric.linChrist_eq (symAt n q), contract,
    Matrix.smul_apply, bends, of_apply, smul_eq_mul]
  ring

lemma cut_delta : cut n Δ = sRound • Q := by
  unfold roundQ
  change cut n Δ = sRound • cut n ((sRound/2) • bends T n h +
    (kRound/6 * (N ⬝ᵥ h x *ᵥ N)) • g x - kRound • h x)
  have cs (M) : sRound • cut n M = cut n (sRound • M) := by
    simp only [cut, mul_smul_comm, smul_mul_assoc]
  rw [cs]; apply congrArg
  have c : sRound * (sRound/2) = 1/6 := by linear_combination s_sq/2
  rw [delta, bends_eq n q, smul_sub, smul_add, smul_smul, c, ← s_k, tilt]
  module

omit q
variable (T)

lemma on_plane : P * g x = tang n := by
  rw [tangent_metric (ripe T n), lsq_eq, w_eq, con, inv_inv]
  simp only [← neg_smul, smul_vecMulVec, vecMulVec_neg, smul_smul]
  change 1- _ = 1-vecMulVec N N
  module

lemma inv_cut : cut n (g x)⁻¹ = P := by
  have e := (congrArg (· * (g x)⁻¹) (on_plane T n))
  rw [mul_assoc, mul_nonsing_inv _ (ripe T n).metric.det_ne.isUnit, mul_one] at e
  rw [cut, ← e]
  have c := tangent_both (ripe T n)
  rw [con] at c
  exact c.neg_arg.tan_side.1

lemma time_raise : P *ᵥ dt = (-3 : K) • dt := by
  have e : g x *ᵥ dt = (-1/3 : K) • dt := by
    simp only [expanded, add_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec]
    rw [time_unit, dotProduct_comm, time_dot]
    simp; module
  have c := tang_dt n
  rw [← on_plane T n, ← mulVec_mulVec, e, mulVec_smul] at c
  apply (smul_right_injective _ (show (-1/3 : K) ≠ 0 by norm_num))
  beta_reduce
  rw [c, smul_smul]; norm_num

variable {T}
include q

lemma price_tag : EE.pair P Δ = sRound * roundTrace h T n := by
  have k := pair_transfer (g x)⁻¹ (tang n) Δ
  rw [transpose_tang, ← cut, cut_delta n q, ← cut, inv_cut] at k
  rw [← k, pair_smul_right]
  rfl

lemma mixed {v} (e : tang n *ᵥ v = v) :
    dt ⬝ᵥ Π' *ᵥ (g x *ᵥ v) =
      (2*sRound) * (-3 * (dt ⬝ᵥ Q *ᵥ v) - (dt ⬝ᵥ v) * roundTrace h T n) := by
  have c := cut_delta n q
  have a : dt ⬝ᵥ Δ *ᵥ v = sRound * (dt ⬝ᵥ Q *ᵥ v) := by
    rw [← smul_eq_mul, ← dotProduct_smul, ← smul_mulVec, ← c, cut,
      ← mulVec_mulVec, e, ← mulVec_mulVec, dotProduct_mulVec dt (tang n),
      ← mulVec_transpose, transpose_tang, tang_dt]
  have i : P *ᵥ (g x *ᵥ v) = v := by rw [mulVec_mulVec, on_plane, e]
  rw [variation, price_tag n q, smul_mulVec, sub_mulVec, smul_mulVec, ← mulVec_mulVec,
    i, ← mulVec_mulVec, dotProduct_smul, dotProduct_sub, dotProduct_mulVec, ← mulVec_transpose,
    tangent_symm (ripe T n), time_raise, smul_dotProduct, a, dotProduct_smul]
  simp only [smul_eq_mul]; ring

/-! ## The three slots -/

lemma field_eq (b c) :
    dfield schwarzPilot g h stand b c T n = 9 * EE.pair Π' (dpin schwarzPilot stand c n) := by
  rw [Face.dfield_eq _ (show Face.Clear T g from Face.pilot_clear shape T) q,
    linfield, plastic_zero]
  simp [EE.pair_eq_trace]

omit q

variable (T h)

lemma tangent_plastic : Both N Π' :=
  Face.dPlastic_both schwarzPilot (ripe T n) h

lemma back : schwarzPilot.g (face 0 n) = g x := Face.pilot_time shape 0 T n

variable {T h}
include q

lemma conformal (b) :
    dfield schwarzPilot g h stand b (1, 0, 0) T n = (36*sRound)*(-roundTrace h T n) := by
  have e : dpin schwarzPilot stand (1, 0, 0) n = cut n (g x) := by
    simp [dpin, Face.dstand, Face.frame_stand, transpose_tang, back T n, cut]
  rw [field_eq n q, e, (tangent_plastic T n h).pair_cut, variation_trace, price_tag n q]
  ring

lemma rate_slot (b) (u w : K) {v}
    (e : tang n *ᵥ v = v)
    (m : u • dt + w • axis x = v) :
    dfield schwarzPilot g h stand b (0, u, w) T n =
      (36*sRound) * (-3 * (dt ⬝ᵥ Q *ᵥ v) - (dt ⬝ᵥ v) * roundTrace h T n) := by
  have d : dframe (0, u, w) n = vecMulVec v dt := by simp [dframe, axis_face 0 T, m]
  have f : dpin schwarzPilot stand (0, u, w) n =
      cut n (vecMulVec dt (g x *ᵥ v) + vecMulVec (g x *ᵥ v) dt) := by
    simp only [dpin, Face.frame_stand, transpose_tang, d, transpose_vecMulVec, back T n]
    simp only [stand, Pi.zero_apply, zero_smul, zero_add, add_zero, one_smul, cut, mul_add, add_mul]
    simp only [vecMulVec_mul, mul_vecMulVec]
    simp only [← mulVec_transpose, transpose_tang, (sym T n).eq, ← mulVec_mulVec, tang_dt]
  rw [field_eq n q, f, (tangent_plastic T n h).pair_cut, EE.pair_comm, pair_add, pair_rank, pair_rank]
  have sw (z) : z ⬝ᵥ Π' *ᵥ dt = dt ⬝ᵥ Π' *ᵥ z := by
    rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, (plastic_sym n q).eq]
  rw [sw, mixed n q e]
  ring

lemma clock_slot (b) :
    dfield schwarzPilot g h stand b (0, 1, 0) T n =
      (36*sRound)*(-3 * (dt ⬝ᵥ Q *ᵥ dt) - roundTrace h T n) := by
  rw [rate_slot n q _ _ _ (tang_dt n) (by simp), time_unit, one_mul]

lemma axial_slot (b) :
    dfield schwarzPilot g h stand b (0, 0, 1) T n =
      (36*sRound)*(-3 * (dt ⬝ᵥ Q *ᵥ axis x)) := by
  have r : dt ⬝ᵥ axis x = 0 := dt_dotProduct _
  rw [rate_slot n q _ _ _ (tang_axis n T) (by simp), r, zero_mul, sub_zero]

lemma answer (b) : reply schwarzPilot h b T = roundReply h T := by
  change dmsg schwarzPilot g h stand b T = _
  simp only [dmsg, collect, roundReply,
    funext (fun n => conformal n q b), funext (fun n => clock_slot n q b),
    funext (fun n => axial_slot n q b), integralZ_const_mul]
  rfl

end Umbilic

theorem makeCovTheory : CovTheory where
  regularity := Face.calibration
  atPilot := Face.at_shape
  plastic_schwarz := Umbilic.plastic_zero
  reply_schwarz := Umbilic.answer
  dmsg_germ p := Face.dmsg_germ p

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.Kin.makeCovTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin
