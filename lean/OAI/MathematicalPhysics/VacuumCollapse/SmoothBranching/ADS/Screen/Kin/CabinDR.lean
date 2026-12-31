module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin.Work
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.CollarTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.ZoomDiff

/-!
# Linearized screen compatibility

* Calculus of bare and controlled residuals in cabin units, including differentiation
  for paths of wide states via through-boundary joint regularity.
* At zero total residual: compatibility for the differential of this residual.
  We integrate tangent vectors polynomially **within** the kinematic constraint,
  retaining panel readiness after shrinking. Thus we can differentiate the exact
  Ward identity (`Work`), without off-constraint error terms.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin.CabinDR

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab Ext Filter
open scoped Matrix

variable [Request] [Design] [Block] [Loom]

/- Uniform implementation sections with full contract context. -/

set_option linter.unusedSectionVars false

open Cal Ext.EE.Spot Surf AxK
open Bridge hiding srad
open Work BaseWork Face Rock Kiosk

variable [GenericTheory] [ElemTheory] [ArcTheory] [KmanTheory] [Cal.ZoomTheory]
  [AxK.Theory] [WAction.Skin.Theory] [IntegrationTheory] [KBridgeTheory]
  [TorusAPI.SpaceTheory] [TorusAPI.HaarTheory]
  [LinearTheory] [EE.Theory] [WAction.Theory] [ADS.Collar.Theory]
  [AFTheory] [SS.ToolsTheory] [WidthTheory] [KShellTheory]
  [Feedback] [RelayTheory]

/-! ## Joint regularity for wide paths -/

variable {P : K} {w : ℝ}

/-- Regular at zero. -/
structure Tape (c : K → Pair) : Prop where
  bulk : SmoothZ (fun r => (c r.1).1 r.2) ({0} ×ˢ cabin)
  knob : SmoothZ (fun r => readK (c r.1).2 r.2) ({0} ×ˢ Set.univ)

/-- Wide path with uniform price. -/
structure Belt (P : K) (w : ℝ) (c : K → Pair) : Prop extends PathPair c where
  pos : 0 < P
  width : 0 ≤ w
  wide : ∀ z ∈ delta, Wide P w (c z)
  cost : ∃ v, ∀ z ∈ delta, Cost v (c z)

variable {c : K → Pair}

namespace Belt
variable (h : Belt P w c)
include h

lemma replay : ∃ v, (Plain.simple h.pos h.width).reel.PairF .base v c :=
  let ⟨v, hv⟩ := h.cost
  ⟨v, (Plain.pair_iff _).mpr ⟨h.toPathPair,
    fun _ hz => Plain.simple_pair h.pos h.width (h.wide _ hz) (hv _ hz)⟩⟩

lemma tape : Tape c := by
  obtain ⟨v, i⟩ := h.replay
  have e {z z' : K} (e : z = 0) (he : z' ∈ kBall w z) : z' ∈ delta := by
    rw [e, kBall_eq_disc, mem_disc, sub_zero] at he
    exact he.mono h.width
  constructor
  · refine ⟨w, (WidthTheory.through i.bulk).joint.mono ?_, ?_⟩
    · rintro _ ⟨x, ⟨hz, hx⟩, d⟩
      obtain ⟨l, r⟩ := mem_kBall_prod.mp d
      exact halo_iff.mpr ⟨⟨_, hx, r⟩, e hz l⟩
    · rintro p ⟨hz, hx⟩
      rw [kBall_prod]
      have j z t := (h.wide z t).bulk.reg.hol _ hx
      exact hol_prod (fun z t => j z (e hz t)) (fun _ d =>
        (h.bulk.through h.width hx j _ d).hol.mono (fun _ => e hz))
  · refine ⟨w, (screen_iff.mp i.screen).joint.mono ?_, ?_⟩
    · rintro _ ⟨x, ⟨hz, -⟩, d⟩
      exact e hz (mem_kBall_prod.mp d).1
    · rintro p ⟨hz, hx⟩
      rw [kBall_prod]
      apply hol_prod (fun z t => (h.wide z (e hz t)).screen.reg.hol _ hx)
      exact fun y _ => (h.screen y).hol.mono (fun _ => e hz)

lemma var : Wide P w (vary c) := by
  obtain ⟨_, i⟩ := h.replay
  refine (Plain.var_pair _ i).wide fun x hx => ?_
  have r := h.toPathPair.runs.bulk hx
  ext j k
  rw [Matrix.transpose_apply, ← (r.entry k j).val]
  exact ((r.entry j k).congr fun _ hz => ((h.wide _ hz).sym x hx).apply ..).val

end Belt

variable {p : Pilot} {a : Pair}

lemma Tape.wire (h : Tape c) : Wire Set.univ (fun z => (c z).2) :=
  h.knob.mono fun _ e => ⟨e.1, trivial⟩

/-- Regular at zero with nondegenerate base. -/
structure Film (p : Pilot) (P : K) (c : K → Pair) : Prop extends Tape c where
  active : Active p P (c 0)
  neat : ∀ᶠ z in nhdsZ 0, Neat P (c z)

/-- Derivative on the working domain. -/
structure Step (c : K → Pair) (a : Pair) : Prop where
  bulk {x} : x ∈ cabin → HasDifZ (fun z => (c z).1 x) 0 1 (a.1 x)
  screen (t) : Dial (fun z => (c z).2 t) 0 (a.2 t)

lemma run_step (h : Runs c a) : Step c a :=
  ⟨fun hx => (h.bulk hx).dif, fun t n => (h.screen (t, n)).dif⟩

namespace Film
variable (h : Film p P c)
include h

lemma strip : Strip P (fun z => (c z).1) :=
  ⟨h.active.pos, h.bulk, h.neat.mono (fun _ j => j.bulk.per), h.active.hold⟩

lemma stays : ∀ᶠ z in nhdsZ 0, Active p P (c z) := by
  filter_upwards [h.neat, h.strip.stays] with z n i using ⟨h.active.shape, h.active.pos, n, i⟩

lemma pilot : PanelZero p := pilot_zero h.active.shape

omit h in
lemma write {g : K → Inn} {b : K → Dials}
    (s : SmoothZ (fun p => g p.1 p.2) ({0} ×ˢ cabin))
    (r : Wire Set.univ b) :
    Tape (fun z => (g z, b z)) :=
  ⟨s, SmoothZ.mono r (fun _ e => ⟨e.1, trivial, trivial⟩)⟩

lemma output (Λ) : Tape (fun z => bare p Λ (c z)) := by
  unfold bare
  apply write
  · have j := bulk_smooth Λ h.strip.medium
    unfold bulkField at j
    exact j
  · exact h.pilot.msgWire h.strip.faces h.toTape.wire

variable (k : Step c a) (j : Neat P a)
include k j

lemma velocity {x} (hx : x ∈ cabin) :
    Velocity (fun z => (c z).1) a.1 x :=
  cabin_spread hx (atZ (varSm h.bulk) hx) (cabin_hol j hx)
    (fun _ hy => (k.bulk hy).difZ)

lemma front (t n) : Front t n (fun z => (c z).1) a.1 where
  surface := ⟨_, h.strip.sheet, rfl, face_rad _ _⟩
  ripe := (h.active.clear t).ripe n
  sym := h.neat.mono fun _ l => l.sym _ (Work.face_mem ..)
  velocity := h.velocity k j (Work.face_mem ..)

lemma variation (Λ) : Step (fun z => bare p Λ (c z)) (dBare p Λ (c 0) a) where
  screen t := msg_has h.pilot h.strip.faces h.toTape.wire trivial
    (h.active.clear t) (mild j t) (h.front k j t) (k.screen t)
  bulk {x} hx := by
    have hm : niceJointM (fun z => (c z).1) 0 x :=
      niceJointM_zoom.mpr (atZ h.bulk ⟨rfl, hx⟩)
    have l := varHas (h.output Λ).bulk hx
    let d y := difZ (fun z => (c z).1 y) 0 1
    have e : a.1 =ᶠ[hood x] d := by rw [hood_zoom]; exact (Filter.EventuallyEq.symm (h.velocity k j hx))
    simp only [bare, difZ_density hm ⟨h.active.neat.sym _ hx, (h.active.hold.1 _ hx).isUnit⟩] at l
    have n := cabin_nice j hx
    simp only [dBare]
    rw [linDensity, hood_self e, dm_congr n e, ddm_congr n e]
    exact l
end Film

namespace Step
variable (h : Step c a)
include h

lemma congr {d : K → Pair} (e : ∀ᶠ z in nhdsZ 0, Same (c z) (d z)) : Step d a where
  bulk hx := (h.bulk hx).congr (e.mono fun _ i => i.1 hx)
  screen t n := (h.screen t n).congr (e.mono fun _ i => by beta_reduce; rw [i.2])

lemma add {d b} (k : Step d b) : Step (fun z => c z + d z) (a+b) :=
  ⟨fun hx => (h.bulk hx).add (k.bulk hx), fun t => dial_add (h.screen t) (k.screen t)⟩

lemma smul (r : K) : Step (fun z => r • c z) (r • a) :=
  ⟨fun hx => (h.bulk hx).const_smul r, fun t n => (h.screen t n).const_smul r⟩

lemma uniq {b} (k : Step c b) : Same a b :=
  ⟨fun _ hx => (h.bulk hx).difZ.symm.trans (k.bulk hx).difZ,
    funext fun t => Shelf.knob_ext fun n => (h.screen t n).difZ.symm.trans (k.screen t n).difZ⟩

lemma silent (e : ∀ᶠ z in nhdsZ 0, Same (c z) 0) : Same a 0 :=
  (h.congr e).uniq (run_step (.const _))

omit h in
lemma tidy {A B R S : Type} [Arcs A] [KClose A] [Reps A R] [AddCommGroup B] [Module K B]
    [Arcs B] [Prices B] [Cart B] [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
    {f : K × A → B} {g : A → B} (s : SmoothZ f ({0} ×ˢ Set.univ))
    (d : ∀ p, HasDifZ (fun z => f (z, p)) 0 1 (g p)) :
    SmoothZ g Set.univ :=
  (funext fun p => (d p).difZ) ▸ varSm s

lemma readout {P : K} (ha : Tape c) (m : ∀ᶠ z in nhdsZ 0, NeatK P (c z).2) :
    NeatK P a.2 := by
  refine ⟨?_, fun t j hj => Shelf.knob_ext fun n => ?_⟩
  · exact tidy ha.knob fun p => h.screen p.1 p.2
  · rw [← (h.screen t n).difZ]
    exact ((h.screen _ n).congr (m.mono fun _ i => by beta_reduce; rw [i.per t j hj])).difZ.symm

lemma reflection (m : ∀ᶠ z in nhdsZ 0, EvenK (c z).2) :
    EvenK a.2 := by
  intro t n
  refine Eq.trans ?_ (h.screen t n).fst.difZ
  exact ((h.screen t (-n)).fst.congr (m.mono fun _ i => i t n)).difZ.symm

end Step

section

variable {u : Pair} (h : Active p P u) (k : Neat P a)
include h k

lemma lineFilm : Film p P (fun z => u + z • a) where
  active := by simpa
  neat := .of_forall fun z => h.neat.add (k.smul z)
  bulk := (strip_line h.pos h.hold h.neat k).sm
  knob := (h.neat.screen.smooth.pre_snd (fun _ _ => trivial)).add
    (.smul (.fst .id') (k.screen.smooth.pre_snd (fun _ _ => trivial)))

lemma lineVar (Λ) :
    Step (fun z => bare p Λ (u + z • a)) (dBare p Λ u a) := by
  have e := (lineFilm h k).variation ⟨fun _ => dLine _ _, fun _ => Dial.line _ _⟩ k Λ
  rwa [zero_smul, add_zero] at e

lemma tidy (Λ) : NeatK P (dBare p Λ u a).2 :=
  (lineVar h k Λ).readout ((lineFilm h k).output Λ)
    ((lineFilm h k).stays.mono fun _ m => (m.bare_neat Λ).screen)

lemma even (Λ) (e : EvenPair u) (f : EvenPair a) : EvenK (dBare p Λ u a).2 :=
  (lineVar h k Λ).reflection
    ((lineFilm h k).stays.mono fun z m => m.sent_even (e.add (f.smul z)))

end

/-! ## Recovering the gap constraint exactly -/

namespace Bend
open Matrix

abbrev U := K × KS2
abbrev M := KMat 4 4
abbrev SheetField := U → M

def bulk (f : SheetField) : Pair :=
  (fun x => f (x 0, pointer x), 0)

def count2 (A B G : M) (e r : K) : M :=
  e • (Bᵀ * G * B) + r • (Bᵀ * G * A + Aᵀ * G * B)

def count3 (B G : M) (r : K) : M :=
  r • (Bᵀ * G * B)

def second (p : Pilot) (u a : Pair) : SheetField := fun y =>
  count2 (frame (u.2 y.1) y.2) (dframe (a.2 y.1) y.2) (p.g (face 0 y.2))
    (1 + (u.2 y.1).1 y.2) ((a.2 y.1).1 y.2)

def third (p : Pilot) (a : Pair) : SheetField := fun y =>
  count3 (dframe (a.2 y.1) y.2) (p.g (face 0 y.2)) ((a.2 y.1).1 y.2)

lemma frame_step (a b : Knob) (z : K) (n) :
    frame (a + z • b) n = frame a n + z • dframe b n := by
  rw [frame, frame, add_sub_right_comm]
  simp only [dframe, Prod.snd_add, Prod.fst_add, Prod.smul_fst, Prod.smul_snd,
    add_smul, smul_assoc]
  rw [add_add_add_comm, add_vecMulVec, ← smul_add, smul_vecMulVec, add_assoc]

lemma twos (A B G : M) (z : K) :
    (A+z • B)ᵀ * G * (A+z • B) =
      Aᵀ * G * A + z • (Bᵀ * G * A + Aᵀ * G * B) + z • z • (Bᵀ * G * B) := by
  simp only [transpose_add, transpose_smul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add]
  abel

lemma threes (S T V : M) (z e r : K) :
    (e+z*r) • (S + z • T + z • z • V) =
      e • S + z • (r • S + e • T) + z^2 • (e • V + r • T) + z^3 • (r • V) := by
  module

lemma pin_step (p : Pilot) (u a : Pair) (z : K) (t n) :
    pin p (u.2 t + z • a.2 t) n =
      pin p (u.2 t) n + z • dpin p (u.2 t) (a.2 t) n +
        z^2 • second p u a (t, n) + z^3 • third p a (t, n) := by
  simp only [pin, frame_step, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [twos, ← add_assoc 1]
  exact threes ..

structure Form (n : KS2) (A : M) : Prop where
  sym : A.IsSymm
  tan : A * tang n = A

namespace Form
variable {A B G : M} {n : KS2}

lemma add (h : Form n A) (k : Form n B) : Form n (A+B) :=
  ⟨h.sym.add k.sym, by rw [add_mul, h.tan, k.tan]⟩

lemma smul (h : Form n A) (z : K) : Form n (z • A) :=
  ⟨h.sym.smul z, by rw [smul_mul_assoc, h.tan]⟩

lemma cut_eq (h : Form n A) : cut n A = A := by
  have e := congrArg Matrix.transpose h.tan
  rw [transpose_mul, transpose_tang, h.sym.eq] at e
  rw [cut, e, h.tan]

lemma quad (a : A * tang n = A) (g : G.IsSymm) :
    Form n (Aᵀ * G * A) := by
  constructor
  · rw [Matrix.IsSymm, transpose_mul, transpose_mul, g.eq, transpose_transpose, mul_assoc]
  · rw [mul_assoc _ A, a]

lemma mixed (a : A * tang n = A) (b : B * tang n = B) (g : G.IsSymm) :
    Form n (Bᵀ * G * A + Aᵀ * G * B) := by
  constructor
  · simp [Matrix.IsSymm, g.eq, mul_assoc, add_comm]
  · rw [add_mul, mul_assoc _ A, a, mul_assoc _ B, b]
end Form

lemma shapes (h : p.Shape) (u a : Pair) (t n) :
    Form n (second p u a (t, n)) ∧ Form n (third p a (t, n)) :=
  let g := h.symm _ (face_ext 0 n)
  let b := dframe_tang (a.2 t) n
  ⟨((Form.quad b g).smul _).add ((Form.mixed (frame_tang ..) b g).smul _), (Form.quad b g).smul _⟩

def cubic (u a b d : Pair) (z : K) :=
  u + z • a + z^2 • b + z^3 • d

lemma cut_add (n) (X Y) : cut n (X+Y) = cut n X+cut n Y := by
  rw [cut, mul_add, add_mul];rfl

lemma cut_smul (n) (z : K) (X) : cut n (z • X) = z • cut n X := by
  rw [cut, mul_smul_comm, smul_mul_assoc];rfl

lemma fits {u} (h : p.Shape) (k : Fits p u) (j : dFits p u a) (z) :
    Fits p (cubic u a (bulk (second p u a)) (bulk (third p a)) z) := by
  intro t n
  have s := shapes h u a t n
  simp only [gap, cubic, bulk, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_zero, add_zero, Pi.zero_apply, Pi.add_apply, Pi.smul_apply, face_zero, pointer_face]
  simp only [cut_add, cut_smul, s.1.cut_eq, s.2.cut_eq, sub_eq_zero.mp (k t n), j t n, pin_step p u a z t n, sub_self]

abbrev R (w : ℝ) {A S : Type} [Reps A S] [Arcs A] (f : U → A) :=
  RegularZ w f Set.univ

lemma fixedFace : TightZ (fun x : U => face 0 x.2) :=
  tightFace.comp_univ (.pair (.const 0) (.snd .id))

lemma radial : R w (fun x => ktx 0 x.2.1) := by
  apply RegularZ.pi; intro i
  induction i using Fin.cases
  · exact .const _
  exact RegularZ.id'.snd.ksph_val.apply _

lemma axisR (l : 0 ≤ w) : R w (fun x => axis (face 0 x.2)) := by
  have f := fixedFace.regularZ l
  apply RegularZ.pi; intro i; fin_cases i
  · exact .const _
  · exact (f.apply 2).neg
  · exact f.apply 1
  · exact .const _

lemma outerR {f g : U → KV 4} (s : R w f) (t : R w g) :
    R w (fun x => vecMulVec (f x) (g x)) :=
  RegularZ.matrix fun i j => (s.apply i).mul (t.apply j)

lemma dframeR {d : Dials} (l : 0 ≤ w) (s : R w (readK d)) :
    R w (fun x => dframe (d x.1) x.2) :=
  outerR ((s.snd.fst.smul (.const _)).add (s.snd.snd.smul (axisR l))) (.const _)

lemma frameR {d : Dials} (l : 0 ≤ w) (s : R w (readK d)) :
    R w (fun x => frame (d x.1) x.2) :=
  ((RegularZ.const 1).sub (outerR radial radial)).add
    (dframeR (d := fun t => d t - stand) l (s.sub (.const (0, 1, 0))))

lemma tr {f : SheetField} (s : R w f) : R w (fun x => (f x)ᵀ) :=
  RegularZ.matrix fun i j => s.entry j i

section
variable {u} (h : p.Shape) (s : Wide P p.width u) (t : Wide P p.width a)
include h s t

lemma regular :
    R p.width (second p u a) ∧ R p.width (third p a) := by
  have g := (regular_site h.reg 0).pre fixedFace h.width (fun _ _ => ⟨_, rfl⟩)
  have A := frameR h.width s.screen.reg
  have B := dframeR h.width t.screen.reg
  have e := (RegularZ.const 1).add s.screen.reg.fst
  have r := t.screen.reg.fst
  have j := ((tr B).mul g).mul B
  exact ⟨(e.smul j).add (r.smul ((((tr B).mul g).mul A).add (((tr A).mul g).mul B))), r.smul j⟩
end

variable {D : Set K} {n : KS2}

lemma trH {f : K → M} (s : Hol f D) : Hol (fun y => (f y)ᵀ) D :=
  fun _ hv m i j => s hv m j i

lemma dframeH {d : Dials} (s : Hol (fun y => readK d (y, n)) D) :
    Hol (fun y => dframe (d y) n) D :=
  let r := (s.snd.fst.smul (.const dt)).add (s.snd.snd.smul (.const (axis (face 0 n))))
  fun _ hv m i _ => (r hv m i).mul (.const _)

lemma frameH {d : Dials} (s : Hol (fun y => readK d (y, n)) D) :
    Hol (fun y => frame (d y) n) D :=
  (Hol.const (tang n)).add (dframeH (d := fun y => d y - stand) (s.sub (.const (0, 1, 0))))

variable {u} (s : Wide P p.width u) (t : Wide P p.width a)
include s t

lemma scan (T n) :
    Hol (fun y => second p u a (y, n)) (disc 0 T) ∧
    Hol (fun y => third p a (y, n)) (disc 0 T) := by
  have x := s.screen.scan T n
  have v := t.screen.scan T n
  have A := frameH x
  have B := dframeH v
  have e := (Hol.const 1).add x.fst
  have r := v.fst
  have g : Hol (fun _ => p.g (face 0 n)) (disc 0 T) := .const _
  have j := ((trH B).mul g).mul B
  exact ⟨(e.smul j).add (r.smul ((((trH B).mul g).mul A).add (((trH A).mul g).mul B))), r.smul j⟩

omit s t in
lemma widen {f} (l : 0 ≤ w) (r : R w f)
    (k : ∀ T n, Hol (fun y => f (y, n)) (disc 0 T))
    (m : ∀ T n, Form n (f (T, n)))
    (q : ∀ T n j, IntK j → f (T+P*j, n) = f (T, n)) :
    Wide P w (bulk f) := by
  refine ⟨⟨r.pre Shelf.ptr_tight l (fun _ _ => trivial), ?_, ?_⟩,
    (Wide.zero (P := P) (w := w)).screen, fun _ _ => (m _ _).sym⟩
  · intro x hx j hj
    simp [bulk, shiftT, pointer, q _ _ _ hj]
  · intro T y _
    simp [bulk, pointer]
    exact k _ _

lemma curves (h : p.Shape) :
    Wide P p.width (bulk (second p u a)) ∧ Wide P p.width (bulk (third p a)) := by
  obtain ⟨r, r'⟩ := regular h s t
  refine ⟨widen h.width r (fun T n => (scan s t T n).1)
    (fun T n => (shapes h u a T n).1) ?_,
    widen h.width r' (fun T n => (scan s t T n).2)
      (fun T n => (shapes h u a T n).2) ?_⟩
  · intro T n j hj
    simp only [second, s.screen.per T j hj, t.screen.per T j hj]
  · intro T n j hj
    simp only [third, t.screen.per T j hj]

end Bend

namespace Belt
variable {g : K → Pair} (h : Belt P w c)

lemma const (hp : 0 < P) (hw : 0 ≤ w) (s : Wide P w a) : Belt P w (fun _ => a) where
  toPathPair := .const a
  pos := hp
  width := hw
  wide _ _ := s
  cost := let ⟨v, k⟩ := Kiosk.exists_cost s.neat hp; ⟨v, fun _ _ => k⟩

include h

lemma add (k : Belt P w g) : Belt P w (fun z => c z + g z) where
  toPathPair := h.toPathPair.add k.toPathPair
  pos := h.pos
  width := h.width
  wide _ hz := (h.wide _ hz).add (k.wide _ hz)
  cost := let ⟨u, m⟩ := h.cost; let ⟨v, n⟩ := k.cost
          ⟨min u v, fun _ hz => ((m _ hz).mono (min_le_left ..)).add ((n _ hz).mono (min_le_right ..))⟩

lemma mulX : Belt P w (fun z => z • c z) where
  toPathPair := h.toPathPair.smul .id
  pos := h.pos
  width := h.width
  wide _ hz := (h.wide _ hz).smul _
  cost := let ⟨v, m⟩ := h.cost; ⟨0+v, fun _ hz => (m _ hz).smul (High.price hz)⟩

omit h in
lemma deltaNear : ∀ᶠ z in nhdsZ (0 : K), z ∈ delta := by
  filter_upwards [disc_mem_nhdsZ 0] with z hz
  rwa [mem_disc, sub_zero] at hz

lemma tiny (q) : ∀ᶠ z in nhdsZ 0, Cost q (c z - c 0) := by
  obtain ⟨v, k⟩ := h.cost
  filter_upwards [deltaNear, disc_mem_nhdsZ (q-v)] with z hz hr
  have e := (mem_disc.mp hr).price
  rw [show q = v + (q-v) by ring]
  exact ⟨fun x hx => (h.bulk x hx).price_sub (fun _ r => (k _ r).bulk x hx) hz zero_mem_delta e,
    fun y => (h.screen y).price_sub (fun _ r => (k _ r).screen y) hz zero_mem_delta e⟩

end Belt

lemma integrate_fit {u : Pair} (h : p.Shape) (hp : 0 < P)
    (s : Wide P p.width u) (t : Wide P p.width a)
    (k : Fits p u) (j : dFits p u a) :
    ∃ c, Belt P p.width c ∧ c 0 = u ∧ (∀ z, Fits p (c z)) ∧ Step c a := by
  obtain ⟨wb, wd⟩ := Bend.curves s t h
  generalize he : Bend.bulk (Bend.second p u a) = b at wb
  generalize hd : Bend.bulk (Bend.third p a) = d at wd
  refine ⟨Bend.cubic u a b d, ?_, by simp [Bend.cubic], he ▸ hd ▸ Bend.fits h k j, ?_⟩
  · have i {x} := Belt.const (a := x) hp h.width
    unfold Bend.cubic
    simp only [pow_succ, pow_zero, one_mul, mul_smul]
    exact (((i s).add (i t).mulX).add (i wb).mulX.mulX).add (i wd).mulX.mulX.mulX
  · have cb := (Runs.const b).smul (Shoots.id.mul Shoots.id)
    have cd := (Runs.const d).smul ((Shoots.id.mul Shoots.id).mul Shoots.id)
    have m := (((Runs.const u).add ((Runs.const a).smul .id)).add cb).add cd
    unfold Bend.cubic
    apply run_step
    simpa [pow_succ] using m

/-! ## Compatible linearized load -/

lemma inc {r} {z : K} (hz : z ∈ delta) : mon r * z ∈ disc r (0 : K) := by
  rw [mem_disc, sub_zero]
  simpa using (Price.mon r).mul_high hz

lemma radius {A B : Type} [AddCommGroup A] [Module K A] [Arcs A] [Prices A] [Cart A] [Reps A B]
    {r} {f : K → A} {x : A} (s : RegularZ r f {0}) (d : HasDifZ f 0 1 x) :
    Shoots (fun z => f (mon r * z)) (mon r • x) := by
  have i := s.hol 0 rfl
  rw [kBall_eq_disc] at i
  refine ⟨i ((Arc.const _).mul .id) (fun _ => inc), ?_⟩
  have h : HolAt f 0 := ⟨_, i⟩
  have l := (HasDifZ.id (x := (0 : K)) (v := 1)).const_smul (mon r)
  have m := l.comp (g := f) (by simpa using h)
  rw [smul_zero, smul_eq_mul, mul_one, h.difZ_eq_smul, d.difZ] at m
  exact m

lemma shrink (h : Tape c) (k : Step c a) :
    ∀ᶠ r in atTop, Runs (fun z => c (mon r * z)) (mon r • a) := by
  filter_upwards [h.bulk.eventually, h.knob.eventually] with r s t
  exact ⟨fun hx => radius (s.left (fun _ i => ⟨i, hx⟩)) (k.bulk hx),
    fun x => radius (t.left (b := x) (fun _ i => ⟨i, trivial⟩)) (k.screen x.1 x.2)⟩

abbrev Extent (N : Panel) := Wide cycle N.q.width

structure Locked (N : Panel) (u : Pair) : Prop where
  active : Active N.q cycle u
  fit : Fits N.q u
  ready : Ready N u

variable {N : Panel} {κ : Signal}

lemma tone_still (h : Tone N κ) : PathTone N (fun _ => κ) :=
  let ⟨v, j⟩ := RelayTheory.tone_cost h
  ⟨fun _ _ => h, ⟨v, fun _ _ => j⟩, fun _ => .const _⟩

lemma variation_still (κ : Signal) : variation (fun _ => κ) = 0 :=
  funext fun _ => difZ_const ..

/-- Runs of the impulse along a wide path, with a specified velocity
(need only agreement in the cabin). -/
lemma send (h : PathReady N c) (v : Extent N (vary c))
    (w : Extent N a) (e : Same (vary c) a) {χ} (t : PathTone N χ) :
    Runs (fun z => impulse N (c z) (χ z))
      (dImpulse N (c 0) (χ 0) a + impulse N (c 0) (variation χ)) :=
  let j := h.ready 0 zero_mem_delta
  (RelayTheory.path_impulse h t).runs.change <|
    (RelayTheory.var_impulse h t).trans <|
      ((console j).dImpulse_congr (t.tone _ zero_mem_delta) j (.refl _) v w e).add (.refl _)

lemma send_fixed (h : PathReady N c) (v : Extent N (vary c)) (w : Extent N a)
    {s : K} (run : Runs c (s • a)) (t : Tone N κ) :
    Runs (fun z => impulse N (c z) κ) (s • dImpulse N (c 0) κ a) := by
  refine (send h v (w.smul s) run.varies (tone_still t)).change ?_
  rw [variation_still]
  have j := console (h.ready _ zero_mem_delta)
  simpa only [add_zero] using (j.dImpulse_smul t w s).add j.impulse_zero

abbrev constantΛ : K := -3*ftn^2

def bill (N : Panel) (σ : Speed) (u : Pair) (κ : Signal) :=
  bare N.q constantΛ u + scale σ • impulse N u κ

def changeBill (N : Panel) (σ : Speed) (u : Pair) (κ : Signal) (a : Pair) :=
  dBare N.q constantΛ u a + scale σ • dImpulse N u κ a

variable {σ : Speed} {u : Pair}

lemma Locked.current (h : Locked N u) (t : Tone N κ) :
    Neat cycle (bill N σ u κ) ∧ Faith cycle u (bill N σ u κ) :=
  let i := (console h.ready).output t
  let j := i.wide.neat
  let r := (faith_iff h.active.pos h.active.neat j h.active.hold.1).mpr i.compat
  ⟨(h.active.bare_neat _).add (j.smul _), (h.active.faith h.fit _).add (r.smul _)⟩

lemma launch (h : Locked N u) (w : Extent N a) (j : dFits N.q u a) :
    ∃ f r, r ≠ (0 : K) ∧ f 0 = u ∧ Belt cycle N.q.width f ∧
      (∀ z ∈ delta, Locked N (f z)) ∧ Runs f (r • a) ∧
      Runs (fun z => bare N.q constantΛ (f z)) (r • dBare N.q constantΛ u a) := by
  obtain ⟨c, m, rfl, k, i⟩ := integrate_fit h.active.shape h.active.pos h.ready.wide w h.fit j
  have fi : Film N.q cycle c := ⟨m.tape, h.active, Belt.deltaNear.mono fun _ hz => (m.wide _ hz).neat⟩
  have e : ∀ᶠ z in nhdsZ 0, z ∈ delta ∧ Locked N (c z) := by
    filter_upwards [Belt.deltaNear, fi.stays, m.tiny postage] with z hz g d
    exact ⟨hz, g, k z, (console h.ready).stable (m.wide _ hz) d⟩
  obtain ⟨r, cell, run, out⟩ := ((discs e).and ((shrink m.tape i).and
    (shrink (fi.output constantΛ) (fi.variation i w.neat _)))).exists
  obtain ⟨v, b⟩ := m.cost
  exact ⟨fun z => c (mon r*z), mon r, (mon_pos _).ne', by simp,
    ⟨run.path, m.pos, m.width, fun _ hz => m.wide _ (cell (inc hz)).1,
      v, fun _ hz => b _ (cell (inc hz)).1⟩,
    fun _ hz => (cell (inc hz)).2, run, out⟩

lemma linearized (h : Locked N u) (t : Tone N κ) (v : Same (bill N σ u κ) 0)
    (w : Extent N a) (j : dFits N.q u a) :
    Faith cycle u (changeBill N σ u κ a) := by
  obtain ⟨c, r, hr, rfl, b, m, run, out⟩ := launch h w j
  have send := send_fixed ⟨fun _ hz => (m _ hz).ready, run.path⟩ b.var w run t
  have l : Runs (fun z => bill N σ (c z) κ) (r • changeBill N σ (c 0) κ a) := by
    rw [changeBill, smul_add, smul_comm r (scale σ)]
    simpa only [bill, zero_smul, zero_add] using out.add (send.smul (Shoots.const (scale σ)))
  have f := faith_var b.pos b.width run.path l b.wide
    (fun _ hz => ((m _ hz).current t).1) v
    (fun _ hz => ((m _ hz).current t).2)
  simpa [smul_smul, hr] using f.smul (r⁻¹)

/-! ## Fixed and moving paths will both use the following inside the cabin -/

structure LockedPath (N : Panel) (c : K → Pair) : Prop extends Belt cycle N.q.width c where
  locked : ∀ z ∈ delta, Locked N (c z)

namespace LockedPath
variable (h : LockedPath N c)
include h

lemma ready : PathReady N c :=
  ⟨fun _ hz => (h.locked _ hz).ready, h.toPathPair⟩

lemma film : Film N.q cycle c :=
  ⟨h.toBelt.tape, (h.locked 0 zero_mem_delta).active,
    Belt.deltaNear.mono fun _ hz => (h.wide _ hz).neat⟩

lemma fits : dFits N.q (c 0) (vary c) := by
  have k := run_step h.toPathPair.runs
  intro t n
  have d := gap_has N.q (g := fun z => (c z).1) (k.bulk (Work.face_mem t n)) (k.screen t)
  have e := (d.congr (g := fun _ => 0) (Belt.deltaNear.mono fun _ hz => (h.locked _ hz).fit t n)).difZ
  rw [difZ_const] at e
  exact sub_eq_zero.mp e.symm

variable (s : Extent N a) (e : Same (vary c) a)
include s e

lemma weight {χ} (t : PathTone N χ) :
    Step (fun z => bill N σ (c z) (χ z))
      (changeBill N σ (c 0) (χ 0) a + scale σ • impulse N (c 0) (variation χ)) := by
  rw [changeBill, add_assoc, ← smul_add]
  exact (h.film.variation (run_step (h.toPathPair.runs.change e)) s.neat _).add
    ((run_step (send h.ready h.toBelt.var s e t)).smul _)

lemma record_step (t : Tone N κ) :
    difZ (fun z => record N (c z) κ) 0 1 = dRecord N (c 0) κ a := by
  have m := (console (h.locked 0 zero_mem_delta).ready).output t
  rw [RelayTheory.var_record h.ready (tone_still t), variation_still,
    (RelayTheory.record_linear N _).map_zero, add_zero,
    ← m.gradient h.toBelt.var, ← m.gradient s]
  exact work_congr _ (.refl _) e

end LockedPath

/-! Through agreement yields all required properties. -/

lemma agree_wide (s : Wide P w a) {b}
    (k : Set.EqOn a.1 b.1 (kThick w cabin)) (e : a.2 = b.2) :
    Same a b ∧ Wide P w b := by
  have j : Set.EqOn a.1 b.1 cabin := fun _ hx => k ⟨_, hx, mem_kBall⟩
  refine ⟨⟨j, e⟩, ⟨s.bulk.reg.congr k, ?_, ?_⟩, e ▸ s.screen,
    fun x hx => j hx ▸ s.sym x hx⟩
  · intro x hx i hi
    rw [← j hx, ← j (shifted _ hx), s.bulk.per x hx i hi]
  · intro T y hy
    have l : (fun t => a.1 (ktx t y)) = (fun t => b.1 (ktx t y)) :=
      funext fun _ => j (tx_cabin.mpr (tx_cabin.mp hy))
    rw [← l]; exact s.bulk.scan T y hy

lemma dFits_agree (s : dFits p u a) {b} (e : Same a b) : dFits p u b := by
  intro t n
  rw [← e.1 (Work.face_mem ..), s, e.2]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin.CabinDR
