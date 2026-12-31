module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide.Polynomial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide.Chime
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.ExteriorEllSSLinear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.Rows

/-!
# The stationary gauge theorem

Application of our stationary gauge estimate to compare the second-order
field to the explicit Schwarzschild responses. The same gauge also gives
the more precise comparison for the latitude-odd part.
See the connection
with ADS. Here we use WindTheory, proved independently of
the conclusion here (see Rest).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc Screen AxK
open Screen.SS hiding D Y
open scoped Matrix

open Model

open Screen.Tip Screen.Kin

variable [Zoom]

namespace Ports

variable [LinearTheory]

lemma rotates [Cal.ZoomTheory] [EarTheory] [AxK.Theory] : Rotates := by
  intro q h z x
  have a : RegAF 0 q := (h.quad.note.ear (tuned le_rfl)).reg
  obtain ⟨y, hy⟩ : (extAF 0).Nonempty := by
    let n : KS2 := ⟨Pi.single 0 1, by simp⟩
    exact ⟨_, Or.inl (Infinity.coords_sphere n (r := 3) (by norm_num)).1.ge⟩
  rw [(h.quad.rotate z).constant x y, AFlat_turn le_rfl a (fun x _ => h.symm x) z hy,
    turnTen, h.vacuum, mul_zero, zero_mul]

lemma A_turn {P : Pilot} {w} {h} (ok : Okay P w) (a : domain w h) (z) :
    Set.EqOn (A P (turnTen z h)) (turnTen z (A P h)) (extAF w) :=
  ok.linear.turn_A a.reg a.symm z

lemma L_half [AFTheory] {P : Pilot} {w} {v v'} (ok : Okay P w) (h : RegAF w v)
    (e : Set.EqOn v' ((2:K)⁻¹ • (v - turnVec K.pi v)) (extAF w)) :
    Set.EqOn (L P v') (minus (L P v)) (extAF w) := by
  have a : 0 ≤ w := ok.good.width.trans ok.width
  have r := (turnVec_linear a K.pi).reg h
  refine (ok.linear.L.congr e).trans ((ok.linear.L.smul (h.sub r) _).trans fun x hx => ?_)
  rw [Pi.smul_apply, ok.linear.L.sub h r hx, Pi.sub_apply, ok.linear.turn_L h _ hx]
  rfl

end Ports
variable {P : Pilot} {w : ℝ}

lemma knob_sub {a b} (ha : KnobOK w a) (hb : KnobOK w b) : KnobOK w (a-b) :=
  ⟨ha.reg.sub hb.reg, fun n => congrArg₂ (· - ·) (ha.even n) (hb.even n)⟩

lemma knob_scale {a} (ha : KnobOK w a) (c : K) : KnobOK w (c • a) :=
  ⟨.smul (.const _) ha.reg, fun n => congrArg (c * ·) (ha.even n)⟩

lemma kin_sub [RowsTheory] [AFTheory] (ok : Okay P w) {h k : Ten} {a b : Knob}
    (hh : RegAF w h) (ha : KnobOK w a) (hk : RegAF w k) (hb : KnobOK w b) :
    clin P (h - k) (a - b) 0 = clin P h a 0 - clin P k b 0 ∧
    reply P (h - k) (a - b) 0 = reply P h a 0 - reply P k b 0 := by
  have r := RowsTheory.kin_add ok (hh.sub hk) (knob_sub ha hb).reg hk hb.reg 0
  rw [sub_add_cancel, sub_add_cancel] at r
  rw [r.1, r.2, add_sub_cancel_right, add_sub_cancel_right]; exact ⟨rfl, rfl⟩

section
variable [AxK.Theory]

lemma tumble_eq (z : K) (h : Ten) : tumble false z 0 h = turnTen z h := by
  funext x; simp [tumble, moveM, rotM_mulVec, shiftT_zero, turnTen]

lemma turn_eq (z : K) (n : KS2) : (turn z n).1 = around z *ᵥ n.1 :=
  (ksp_rot _ _).trans (by rw [ksp_ktx])

lemma turn_neg (z : K) (n : KS2) : turn z (-n) = - turn z n := by
  apply Subtype.ext
  change _ = - (turn _ _).1
  rw [turn_eq, turn_eq, ← Matrix.mulVec_neg]
  rfl

lemma knob_wheel [CovTheory] {a} (ha : KnobOK w a) (z : K) : KnobOK w (wheel false z a) where
  even n := by change a.1 (turn z _) = _; rw [turn_neg]; exact ha.even _
  reg := {
    lifts := by
      obtain ⟨_, r⟩ := regularity.nice_wheel (a := a) ⟨_, ha.reg⟩ false z
      exact r.liftsOn.mono (Set.subset_univ _)
    hol := by
      intro n _
      apply (ha.reg.hol (turn z n) trivial).comp (f := turn z)
      · intro g hg _
        simp only [KSph.arc_iff, turn_eq]
        exact (KSph.arc_iff.mp hg).linear (Matrix.mulVecLin _)
      rintro m ⟨q, hq, h⟩
      refine ⟨q, hq, ?_⟩
      change Price q ((turn z m).1 - (turn z n).1)
      rw [turn_eq, turn_eq, ← Matrix.mulVec_sub]
      have p : Price 0 (around z) :=
        price_matrix_iff.mpr fun i j => (price_rotM _).entry i.succ j.succ
      exact (p.mulVec h).mono (zero_add _).ge }

lemma rot_ext (z : K) {x} (hx : x ∈ extAF w) : rot z x ∈ extAF w := by
  simpa only [extAF, Set.mem_ofPred_eq, srad_rot] using hx

lemma fixed {P : Pilot} (hp : P.Good) (z : K) {x} (hx : x ∈ extAF P.width) :
    conj (rotM z) (P.g (rot z x)) = P.g x := by
  rw [(hp.toric x hx).axial, conj]
  rw [← mul_assoc, ← mul_assoc, (orth_rot z).orth, one_mul, mul_assoc, (orth_rot z).orth, mul_one]

end

open ScreenData (tag)

/-- Approximate equations before subtraction of a response. -/
structure Mist (P : Pilot) (err : ℝ) (a : K) (h : Ten) : Prop where
  pipe : domain P.width h
  eqn : ∀ x ∈ extAF P.width, Price err (A P h x - (3*a) • P.g x)
  screen : ∃ b, KnobOK P.width b ∧ b.2 = 0 ∧
    (∀ n, Price err (clin P h b 0 n)) ∧
    (∀ n, Price err (Knob.point n (reply P h b 0)))

variable {D S l e err cost : ℝ} {U : Ten → Vec}

lemma Foggy.mist {h A} (f : Foggy P l e err cost h A) : Mist P err 1 h where
  pipe := ⟨f.ear, f.symm, f.even⟩
  eqn := by rw [mul_one]; exact f.eqn
  screen := by
    obtain ⟨b, hb, r, s, t⟩ := f.screen
    exact ⟨b, ⟨r, s⟩, hb, t⟩

namespace Mist

variable {h k : Ten} {a : K}

lemma point_sub (a b : Knob) (n : KS2) : Knob.point n (a-b) = a.point n - b.point n := rfl

lemma point_smul (a : Knob) (c : K) (n : KS2) : Knob.point n (c • a) = c • a.point n := rfl

lemma point_wheel (a : Knob) (z : K) (n : KS2) :
    Knob.point n (wheel false z a) = a.point (turn z n) := rfl

lemma rotate [AxK.Theory] [LinearTheory] [CovTheory]
    (m : Mist P err a h) (F : Wind P U) (ok : Okay P P.width) (z : K) :
    Mist P err a (turnTen z h) where
  pipe := F.rotate m.pipe z
  eqn x hx := by
    rw [Ports.A_turn ok m.pipe z hx, ← fixed ok.good z hx, ← conj_smul]
    simpa only [conj, turnTen, mul_sub, sub_mul] using
      conj_price (price_rotM z) (m.eqn _ (rot_ext z hx))
  screen := by
    obtain ⟨b, hb, r, s, t⟩ := m.screen
    refine ⟨_, knob_wheel hb z, r, ?_, ?_⟩
    · intro n
      rw [← tumble_eq, (atPilot ok.good.toShape).clin_tumble, add_zero]
      exact conj_price (price_rotM z) (s (turn z n))
    · intro n
      have g := regularity.gentleAF m.pipe.reg m.pipe.symm
      have d : b.Nice := ⟨_, hb.reg⟩
      rw [← tumble_eq, (atPilot ok.good.toShape).reply_tumble _ _ (g _) d, add_zero, point_wheel]
      exact t (turn z n)

section

variable [RowsTheory] [EarTheory] [AFTheory] [Cal.ZoomTheory]

open EE Cal

lemma diff (m : Mist P err a h) (n : Mist P err a k) (ok : Okay P P.width) :
    Mist P err 0 (h-k) where
  pipe := domain_sub m.pipe n.pipe
  eqn x hx := by
    have lin : Spot.LocalLinear (A P) := Spot.linEinstein_linear _ _
    change Price _ (A P (fun y => h y - k y) x - _)
    rw [lin.sub (niceM_zoom.mpr (m.pipe.reg.holAt hx)) (niceM_zoom.mpr (n.pipe.reg.holAt hx)),
      mul_zero, zero_smul, sub_zero]
    simpa using (m.eqn x hx).sub (n.eqn x hx)
  screen := by
    obtain ⟨b, hb, r, s, t⟩ := m.screen
    obtain ⟨b', hb', r', s', t'⟩ := n.screen
    refine ⟨_, knob_sub hb hb', by simp [r, r'], ?_⟩
    have e := kin_sub ok m.pipe.reg hb n.pipe.reg hb'
    rw [e.1, e.2]
    exact ⟨fun y => (s y).sub (s' y), fun y => by rw [point_sub]; exact (t y).sub (t' y)⟩

lemma half (m : Mist P err 0 h) (ok : Okay P P.width) {c : K} (hc : Price 0 c) :
    Mist P err 0 (c • h) where
  pipe := domain_scale m.pipe _
  eqn x hx := by
    have lin : Spot.LocalLinear (A P) := Spot.linEinstein_linear _ _
    change Price _ (A P (fun y => c • h y) x - _)
    rw [lin.smul _ (niceM_zoom.mpr (m.pipe.reg.holAt hx))]
    simpa using hc.smul (m.eqn x hx)
  screen := by
    obtain ⟨b, hb, r, s, t⟩ := m.screen
    refine ⟨_, knob_scale hb c, by simp [r], ?_⟩
    have e := RowsTheory.kin_smul ok m.pipe.reg hb.reg c 0
    rw [e.1, e.2]
    exact ⟨fun y => (hc.smul (s y)).mono (zero_add _).ge,
      fun y => by rw [point_smul]; exact (hc.smul (t y)).mono (zero_add _).ge⟩

lemma subtract [AxK.Theory] [LinearTheory] [CovTheory]
    (m : Mist P err a h) (F : Wind P U) (ok : Okay P P.width) :
    Mist P err 0 (minus h) :=
  (m.diff (m.rotate F ok K.pi) ok).half ok (exact_inv_num 2).price

end

end Mist

def Mild (P : Pilot) (p : ℝ) (h : Ten) : Prop :=
  ∃ b : Knob, KnobOK P.width b ∧ b.2 = 0 ∧
    BoundS 2 p (clin P h b 0) ∧ BoundK 1 p (reply P h b 0)

variable {p : ℝ}

section
variable [KinToolsTheory]

lemma boundK_sub {a b : Knob} (ha : RegularZ w a.1 Set.univ) (hb : RegularZ w b.1 Set.univ)
    (h : BoundK 1 p a) (g : BoundK 1 p b) : BoundK 1 p (a - b) :=
  ⟨BoundS.sub h.1 g.1 ha hb, h.2.sub g.2⟩

lemma chargeK {b : Knob} (hb : RegularZ w b.1 Set.univ)
    (h : ∀ y, Price err (b.point y)) (hw : 0 ≤ w) (l : p + w ≤ err) :
    BoundK 1 p b := by
  have h₀ : BoundS 0 err b.1 := BoundS.of_val fun y => (h y).fst
  have h₁ := BoundS.more h₀ hb hw 1
  exact ⟨fun y n hn v hv => (h₁ y n hn v hv).mono (by push_cast; linarith),
    (h (KSph.toSph 0)).snd.mono (by linarith)⟩

variable [RowsTheory]

lemma Mist.mild {a h} (m : Mist P err a h) (ok : Okay P P.width)
    (l : p + 2*P.width ≤ err) : Mild P p h := by
  have hw := ok.good.width
  obtain ⟨b, hb, r, s, t⟩ := m.screen
  obtain ⟨f, g⟩ := RowsTheory.kin_reg ok m.pipe.reg hb.reg 0
  refine ⟨b, hb, r, ?_, chargeK g t hw (by linarith)⟩
  have d := BoundS.more (BoundS.of_val s) f hw 2
  exact fun y n hn v hv => (d y n hn v hv).mono (by push_cast; linarith)

lemma Mild.sub [AFTheory] {u v} (h : Mild P p u) (k : Mild P p v)
    (ok : Okay P P.width) (hu : RegAF P.width u) (hv : RegAF P.width v) :
    Mild P p (u-v) := by
  obtain ⟨b, hb, r, s, t⟩ := h
  obtain ⟨b', hb', r', s', t'⟩ := k
  refine ⟨_, knob_sub hb hb', by simp [r, r'], ?_⟩
  have e := kin_sub ok hu hb hv hb'
  have f := RowsTheory.kin_reg ok hu hb.reg 0
  have g := RowsTheory.kin_reg ok hv hb'.reg 0
  rw [e.1, e.2]
  exact ⟨BoundS.sub s s' f.1 g.1, boundK_sub f.2 g.2 t t'⟩

end

namespace Regime

open Chime

variable (r : Regime P D S l e err cost)
include r

lemma okay : Okay P P.width := ⟨r.good, le_rfl⟩

lemma dry : 0 ≤ P.width := r.good.width

def gap : Gap := ⟨D, S, r.nonneg, r.le_spin⟩

lemma season : Season P r.gap := ⟨r.good, r.weather⟩

lemma floor : 0 ≤ l := r.nonneg.trans r.le_top

end Regime

/-- Matching data at price p, in both applications. -/
structure Match (P : Pilot) (err p : ℝ) (a : K) (h u q : Ten) : Prop where
  mist : Mist P err a h
  eqn : u = h - a • static
  hollow : Hollow P.width u q
  charge : Price p a
  field : Price p (extract u)

namespace Match

variable {a : K} {h u q : Ten}

lemma washed (m : Match P err p a h u q) :
    wash u = h - response a (extract u) := by rw [wash, response, ← sub_sub, m.eqn]

section
variable [AxK.Theory] [EarTheory] [Cal.ZoomTheory] [CovTheory] [LinearTheory]

lemma rotate (m : Match P err p a h u q) (ok : Okay P P.width) (F : Wind P U) (z : K) :
    Match P err p a (turnTen z h) (turnTen z u) (turnTen z q) where
  mist := m.mist.rotate F ok z
  eqn := by
    have e : turnTen z (a • static) = a • turnTen z static :=
      funext fun _ => conj_smul _ _ _
    rw [m.eqn, turn_sub, e, rot_static]
  hollow := m.hollow.rotate Ports.rotates z (F.rotate m.hollow.pipe z)
  charge := m.charge
  field := by
    rw [m.hollow.field_turn z (F.rotate m.hollow.pipe z)]
    exact conj_price (price_rotM z) m.field

end

variable [EarTheory] [AxK.Theory] [AFTheory] [Cal.ZoomTheory] [ArcTheory] [ElemTheory]
  [Neck.NeckTheory] [EarOpsTheory] [ToolsTheory]
variable [CovTheory] [KAnnulus] [KinToolsTheory] [RowsTheory]

lemma calm (m : Match P err p a h u q) (r : Regime P D S l e err cost) (hp : p ≤ e) :
    Calm P (p+D) S (wash u) := by
  have err₁ : p+S+D ≤ err := by linarith [r.accurate, r.dry]
  have err₂ : p+D+2*P.width ≤ err := by
    linarith [r.accurate, r.dry, r.nonneg.trans r.le_spin]
  obtain ⟨bulk, torque⟩ := r.season.residual m.charge m.field m.hollow.stf m.mist.pipe.reg
    (fun x hx => (m.mist.eqn x hx).mono err₁)
  have g := (response_reg a (extract u)).mono r.dry
  rw [m.washed]
  refine ⟨?_, bulk, torque, (m.mist.mild r.okay err₂).sub ?_ r.okay m.mist.pipe.reg g⟩
  · rw [← m.washed]
    exact m.hollow.perfect_wash
  · refine ⟨_, tag_ok a, rfl, ?_⟩
    have k := r.okay.kin_diff r.season.ref r.weather.close g (tag_ok a).reg
      ((response_bound m.charge m.field).width r.dry) (tag_bound m.charge) 0
    rw [response_clin, response_reply _ m.hollow.stf, sub_zero, sub_zero] at k
    exact k

lemma estimate [LinearTheory] (m : Match P err p a h u q) (r : Regime P D S l e err cost)
    (F : Wind P U) (hp : p ≤ e) :
    BoundAF P.width 2 (-2) (p+D) (wash u + L P (U (wash u))) := by
  apply F.estimate m.hollow.hollow_wash.pipe r.spin
  intro z
  rw [← m.hollow.wash_turn z (F.rotate m.hollow.pipe z)]
  exact (m.rotate r.okay F z).calm r hp

end Match

lemma minus_add (u v : Ten) : minus (u+v) = minus u + minus v := by
  rw [← sub_add_cancel (minus (u+v)) (minus v), ← minus_sub, add_sub_cancel_right]

lemma Wind.lie_minus [AFTheory] [LinearTheory] [IntegrationTheory] (F : Wind P U)
    (ok : Okay P P.width) {u} (hu : domain P.width u) :
    Set.EqOn (L P (U (minus u))) (minus (L P (U u))) (extAF P.width) := by
  have d := F.friendly.subtract F.space hu (F.rotate hu K.pi) 1
  rw [one_smul, one_smul] at d
  apply Ports.L_half ok (F.ok hu).toRegAF
  refine (F.friendly.map_smul F.space d.1 _).trans fun x hx => ?_
  rw [Pi.smul_apply, d.2 hx, Pi.sub_apply, F.equiv hu _ hx]
  rfl

lemma Wind.correction_reg [AFTheory] [ToolsTheory] (F : Wind P U)
    (ok : Okay P P.width) {u} (hu : domain P.width u) :
    RegAF P.width (u + L P (U u)) :=
  hu.reg.add (ok.facts.L_reg (F.ok hu).toRegAF)

section
variable [EarTheory] [AxK.Theory]

lemma wash_congr (hw : 0 ≤ w) {u v} (hu : domain w u) (e : Set.EqOn u v (extAF w)) :
    Set.EqOn (wash u) (wash v) (extAF w) := by
  have d : extract u = extract v :=
    congrArg snip (polarize_congr (hu.toEar.top_congr (tuned hw) e))
  rw [wash, wash, d]
  intro x hx
  simp only [Pi.sub_apply, e hx]

lemma wash_arc (hw : 0 ≤ w) {u : K → Ten} (hu : ∀ t ∈ delta, domain w (u t))
    (ha : ∀ x ∈ extAF w, Arc (fun t => u t x)) :
    ∀ x ∈ extAF w, Arc (fun t => wash (u t) x) := by
  have f := Ear.arc_top (tuned hw) (fun t ht => (hu t ht).toEar) ha
  have s i j : Arc (fun t => stencil (u t) i j) :=
    .smul (.const _) (((f _ (beans_mem i j)).sub (f _ (bean_mem i))).sub (f _ (bean_mem j)))
  have e : Arc (fun t => extract (u t)) := by
    intro i j
    cases i using Fin.cases
    · exact Arc.const 0
    case succ i =>
      cases j using Fin.cases
      · exact Arc.const 0
      · exact s i _ 0 0
  exact fun x hx => (ha x hx).sub (storm_arc e x)

lemma wash_lifts [AFTheory] [ArcTheory] [ElemTheory] (hw : 0 ≤ w)
    {B R : Type} [Reps B R] {s : Set B} {u : B → Ten}
    (hu : ∀ t ∈ s, domain w (u t))
    (ha : LiftsOn (Function.uncurry u) (s ×ˢ extAF w)) :
    LiftsOn (fun z : B × X4 => wash (u z.1) z.2) (s ×ˢ extAF w) := by
  have top := Ear.lifts_top (tuned hw) (fun t ht => (hu t ht).toEar) ha
  have f x (hx : x ∈ punctured) : LiftsOn (fun t => Ear.top 1 2 (u t) x) s := by
    have c : LiftsOn (fun t => (t, x)) s := .pair .id (.const x)
    have d := top.comp c (fun _ ht => ⟨ht, hx⟩)
    exact d
  have st i j : LiftsOn (fun t => stencil (u t) i j) s :=
    .smul (.const _) (((f _ (beans_mem i j)).sub (f _ (bean_mem i))).sub (f _ (bean_mem j)))
  have e : LiftsOn (fun t => extract (u t)) s := by
    refine .matrix fun i j => ?_
    cases i using Fin.cases
    · exact .const 0
    case succ i =>
      cases j using Fin.cases
      · exact .const 0
      · exact (st i _).entry 0 0
  exact ha.sub (storm_lifts (e.comp (.fst .id) fun _ h => h.1)
    (.snd .id) fun _ h => extAF_mono hw h.2)

end

def spray (U : Ten → Vec) (h : Ten) : Vec := U (wash (h-static))

/-- Data for the liftability, equivariance and arc properties of the field. -/
structure Thin (P : Pilot) (cost : ℝ) (u : Ten) : Prop where
  pipe : domain P.width u
  wash_ok : domain P.width (wash u)
  bound : BoundAF P.width 0 (-2) (-cost) (wash u)
  wash_rotate (z : K) : wash (turnTen z u) = turnTen z (wash u)

namespace Thin

variable {u v : Ten}

lemma equiv (F : Wind P U) (hu : Thin P cost u) (z) :
    Set.EqOn (U (wash (turnTen z u))) (turnVec z (U (wash u))) (extAF P.width) := by
  rw [hu.wash_rotate]
  exact F.equiv hu.wash_ok z

lemma rotate (F : Wind P U) (hu : Thin P cost u) (z) :
    domain P.width (wash (turnTen z u)) := by
  rw [hu.wash_rotate]
  exact F.rotate hu.wash_ok z

variable [EarTheory] [AxK.Theory] [IntegrationTheory] [ArcTheory]

lemma arc (F : Wind P U) (hw : 0 ≤ P.width)
    {h : K → Ten} (hh : ∀ t ∈ delta, Thin P cost (h t - static))
    {z : K → K} (ha : ∀ x ∈ extAF P.width, Arc (fun t => swirl (z t) (h t) x))
    {x} (hx : x ∈ extAF P.width) :
    Arc (fun t => swirlV (z t) (spray U (h t)) x) := by
  let f t := turnTen (z t) (h t - static)
  have fa y (hy : y ∈ extAF P.width) : Arc (fun t => f t y) := by
    simp only [f, turn_sub, rot_static]
    exact (ha y hy).sub (.const _)
  have a := F.friendly.arc F.space hx (F.cont x hx) (fun t => wash (f t))
    (fun t ht => (hh t ht).rotate F _)
    (wash_arc hw (fun t ht => F.rotate (hh t ht).pipe _) fa)
  exact a.congr (fun t ht => (hh t ht).equiv F _ hx)

variable [AFTheory] [ElemTheory]

lemma law (F : Wind P U) (hw : 0 ≤ P.width)
    (h : ∀ {u A}, Foggy P l e err cost u A →
      Thin P cost (u-static) ∧ Clear P D l e cost u A (spray U u)) :
    Law P D l e err cost (spray U) where
  clear f := (h f).2
  equiv {u v _ _ z} f g e := by
    have hu := (h f).1
    have hv := (h g).1
    refine (hu.equiv F z).symm.trans
      (F.friendly.congr F.space (hu.rotate F z) hv.wash_ok ?_)
    apply wash_congr hw (F.rotate hu.pipe z)
    rw [turn_sub, rot_static]
    exact fun x hx => congrArg (· - static x) (e hx)
  lifts {B R _ s u _} f g := by
    have b t (ht : t ∈ s) := (h (f t ht)).1
    have a := wash_lifts hw (fun t ht => (b t ht).pipe)
      (g.sub ((static_reg.mono hw).lifts.comp (.snd .id) fun _ h => h.2))
    exact F.friendly.lifts (fun t ht => (b t ht).wash_ok) (fun t ht => (b t ht).bound) a
  arc f := fun ha _ hx => Thin.arc F hw (fun t ht => (h (f t ht)).1) ha hx

end Thin

/-- Input data enriched by its homogeneous polynomial q. -/
structure Rain (P : Pilot) (l e err cost : ℝ) (h : Ten) (a : KV 3)
    (q : Ten) : Prop where
  fog : Foggy P l e err cost h a
  hollow : Hollow P.width (h-static) q
  soft : Soft l q
  electric : Quadrics (minus q) → beam (minus q) = signalMatrix a

namespace Rain

variable {h q : Ten} {a : KV 3}

lemma price [AxK.Theory] (m : Rain P l e err cost h a q) :
    Price l (extract (h-static)) := by
  rw [m.hollow.field]
  exact m.soft.beam_price

lemma first [AxK.Theory] (m : Rain P l e err cost h a q) (r : Regime P D S l e err cost) :
    Match P err 0 1 h (h-static) q where
  mist := m.fog.mist
  eqn := by rw [one_smul]
  hollow := m.hollow
  charge := .one
  field := m.price.mono r.floor

section
variable [EarTheory] [AxK.Theory] [Cal.ZoomTheory] [AFTheory] [RowsTheory] [LinearTheory] [CovTheory]

lemma second (m : Rain P l e err cost h a q) (ok : Okay P P.width) (F : Wind P U) :
    Match P err e 0 (minus h) (minus (h-static)) (minus q) ∧
    extract (minus (h-static)) = signalMatrix a := by
  have d := m.hollow.half_turn Ports.rotates (F.rotate m.hollow.pipe K.pi)
  have t := d.field.trans (m.electric d.quad)
  refine ⟨⟨m.fog.mist.subtract F ok, ?_, d, .zero, ?_⟩, t⟩
  · rw [minus_sub, minus_static, zero_smul]
  · rw [t]; exact signal_price m.fog.price

end

variable [EarTheory] [AxK.Theory] [AFTheory] [Cal.ZoomTheory] [ArcTheory] [ElemTheory]
  [Neck.NeckTheory] [EarOpsTheory] [ToolsTheory]

lemma thin (m : Rain P l e err cost h a q) (r : Regime P D S l e err cost)
    (F : Wind P U) : Thin P cost (h-static) where
  pipe := m.hollow.pipe
  wash_ok := m.hollow.hollow_wash.pipe
  wash_rotate z := m.hollow.wash_turn z (F.rotate m.hollow.pipe z)
  bound := by
    have s : BoundAF P.width 0 (-2) (-cost) static :=
      ((static_bound.width r.dry).mono (by linarith [r.cost_nn])).order (by decide)
    have b := m.fog.bound.sub s m.fog.ear.reg (static_reg.mono r.dry)
    exact b.sub ((((storm_bound m.price).width r.dry).order (by decide)).mono
      (by linarith [r.cost_nn, r.floor])) m.hollow.pipe.reg ((storm_reg _).mono r.dry)

variable [LinearTheory]

lemma rotated (m : Rain P l e err cost h a q) (F : Wind P U) (z) (i j) :
    Price l (stencil (turnTen z (wash (h-static))) i j) := by
  have d := F.rotate m.hollow.pipe z
  rw [← m.hollow.wash_turn z d]
  exact (m.hollow.rotate Ports.rotates z d).soft_wash (m.soft.rotate z) _ _

variable [CovTheory] [KAnnulus] [KinToolsTheory] [RowsTheory]

lemma total (m : Rain P l e err cost h a q) (r : Regime P D S l e err cost)
    (F : Wind P U) :
    BoundAF P.width 2 (-2) D (adjusted P h (spray U h) - static) := by
  have b := (m.first r).estimate r F r.elec_nn
  rw [zero_add] at b
  have k := b.add (((storm_bound m.price).width r.dry).mono r.le_top)
    (F.correction_reg r.okay m.hollow.hollow_wash.pipe) ((storm_reg _).mono r.dry)
  rw [add_right_comm, wash, sub_add_cancel, sub_add_eq_add_sub] at k
  exact k

variable [IntegrationTheory]

lemma split (m : Rain P l e err cost h a q) (r : Regime P D S l e err cost)
    (F : Wind P U) :
    BoundAF P.width 2 (-2) (e + D) (minus (adjusted P h (spray U h)) - elect a) := by
  obtain ⟨n, d⟩ := m.second r.okay F
  refine (n.estimate r F le_rfl).congr (F.correction_reg r.okay n.hollow.hollow_wash.pipe)
    r.dry ?_
  change Set.EqOn _ (minus (h + L P (U (wash (h-static)))) - elect a) _
  rw [minus_add, ← sub_add_eq_add_sub]
  have w : wash (minus (h-static)) = minus h - elect a := by
    rw [wash, d, minus_sub, minus_static, sub_zero]; rfl
  intro x hx
  rw [Pi.add_apply, m.hollow.wash_minus (F.rotate m.hollow.pipe _),
    F.lie_minus r.okay m.hollow.hollow_wash.pipe hx, ← w,
    m.hollow.wash_minus (F.rotate m.hollow.pipe _)]
  rfl

lemma clear (m : Rain P l e err cost h a q) (r : Regime P D S l e err cost)
    (F : Wind P U) : Clear P D l e cost h a (spray U h) := by
  have t := m.thin r F
  have g := F.ok t.wash_ok
  exact ⟨g.toRegAF, g.sta, g.even, F.face t.wash_ok,
    F.growth t.wash_ok t.bound (m.rotated F),
    m.total r F, m.split r F⟩

end Rain

def correct (P : Pilot) : Ten → Vec :=
  spray (Classical.epsilon (Wind P))

section

variable [EarTheory] [AxK.Theory] [AFTheory] [Cal.ZoomTheory] [ArcTheory] [ElemTheory]
  [Neck.NeckTheory] [EarOpsTheory] [ToolsTheory]
variable [CovTheory] [KAnnulus] [KinToolsTheory] [RowsTheory] [LinearTheory]
variable [IntegrationTheory] [WindTheory]

theorem correct_law (r : Regime P D S l e err cost) :
    Law P D l e err cost (correct P) := by
  have F := Classical.epsilon_spec (WindTheory.exists_wind r.good)
  apply Thin.law F r.dry
  intro h a f
  obtain ⟨q, t, s, d⟩ := f.hollow r.dry
  have m : Rain P l e err cost h a q := ⟨f, t, s, d⟩
  exact ⟨m.thin r F, m.clear r F⟩

end

@[instance_reducible]
def gauge [EarTheory] [AxK.Theory] [AFTheory] [Cal.ZoomTheory] [ArcTheory] [ElemTheory]
    [EarOpsTheory] [ToolsTheory] [CovTheory] [KBridgeTheory] [KinToolsTheory]
    [IntegrationTheory] [WindTheory] [GenericTheory]
    [Neck.NeckTheory] [LinearTheory] [RowsTheory] :
    GaugeTheory where
  X := correct
  law := correct_law
  static_reg := static_reg
  static_bound := static_bound
  static_toric x _ := static_toric x
  static_uniform := static_uniform
  elect_reg _ := storm_reg _
  elect_sta _ x _ := storm_sta _ x
  elect_bound h := storm_bound (signal_price h)
  elect_add := elect_add
  elect_smul := elect_smul
  elect_face _ _ h := Equation.storm₀ h _
  elect_diff _ _ _ h := Equation.storm_diff h _ _
  elect_null := Equation.elect_null
  ν_bounds := ν_bounds

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Tide.gauge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide
