module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide.Sail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide.Clear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.ExteriorEllSSPose
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc

/-!
# Rest gauge

We apply the estimate for decaying perturbations, obtaining a first
version of the gauge operator with sharp bounds.
We then enforce axial equivariance by averaging. This proves
WindTheory (see Gauge for the statement). We use helper lemmas from
Clear but not (of course) the final result there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc Screen AxK
open Screen.SS hiding D
open scoped Matrix

open Screen.Tip

variable [Zoom] {P : Pilot} {w : ℝ}

namespace Center

open Cal EE.Spot

def rotor : T4 := difZ rotM 0 1

variable [AxK.Theory]

lemma mat : HolAt rotM 0 := (hol_rotM 0).atZ ⟨_, Set.Subset.rfl⟩

variable [ArcTheory]

lemma axis_rotor (x) : axis x = rotor *ᵥ x := by
  have d : difZ (fun z => rotM z *ᵥ x) 0 1 = rotor *ᵥ x :=
    mat.difZ_linear ((Matrix.mulVecBilin K K).flip x) _
  simp only [rotM_mulVec, difZ_rot, rot_zero] at d
  exact d

lemma rotation (hp : P.Good) {x} (hx : x ∈ extAF P.width)
    (a : HolAt P.g x) :
    rotorᵀ * P.g x + difZ P.g x (axis x) + P.g x * rotor = 0 := by
  have b : HolAt (fun z => rot z x) 0 := by
    simp_rw [← rotM_mulVec]
    exact mat.linear ((Matrix.mulVecBilin K K).flip x)
  have g : HolAt P.g (rot 0 x) := by rwa [rot_zero]
  let tr := (Matrix.transposeLinearEquiv I4 I4 K K).toLinearMap
  have c : HolAt (fun z => (rotM z)ᵀ) 0 := mat.linear tr
  have d : difZ (fun z => (rotM z)ᵀ) 0 1 = rotorᵀ := mat.difZ_linear tr _
  have e : difZ (fun z => (rotM z)ᵀ * P.g (rot z x) * rotM z) 0 1 = 0 := by
    change difZ (fun z => conj (rotM z) (P.g (rot z x))) 0 1 = _
    rw [funext (fun z => fixed hp z hx), difZ_const]
  rw [(c.mul (g.comp (f := fun z => rot z x) b)).difZ_mul mat,
    c.difZ_mul (g.comp (f := fun z => rot z x) b), g.difZ_comp (f := fun z => rot z x) b,
    difZ_rot, d, rot_zero, rotM_zero] at e
  simpa [rotor] using e

variable [Cal.ZoomTheory]

lemma axis_dv (x : X4) (i j : I4) :
    dv axis x i j = rotor j i := by
  simp only [dv, axis_rotor, Matrix.mulVec, dotProduct]
  rw [D_sum (fun _ => (nice_const _).mul (nice_proj _))]
  simp [D_const_mul _ (nice_proj _), D_proj]

lemma L_axis (hp : P.Good) {x} (hx : x ∈ extAF P.width) (a : HolAt P.g x) :
    L P axis x = 0 := by
  rw [← rotation hp hx a]
  ext i j
  have d : difZ (fun x => P.g x i j) x (axis x) = difZ P.g x (axis x) i j :=
    a.difZ_linear (Matrix.entryLinearMap K K i j) _
  simp only [L, lieCov, EE.lieCov, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, axis_dv, dm, ← d, difZ_eq_sum_D (niceM_zoom.mpr a i j),
    smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [AxK.Theory] [ArcTheory] in
lemma L_dt (hp : P.Good) {x} (hx : x ∈ extAF P.width) :
    L P (fun _ => dt) x = 0 := by
  ext i j
  have d : D 0 (fun y => P.g y i j) x = 0 :=
    D_zero fun t => congrArg (fun m => m i j) ((hp.toric x hx).time t)
  simp [L, lieCov, EE.lieCov, dv, D_const, dt, dm, d, Fin.sum_univ_four]

variable [AFTheory] [LinearTheory]

lemma flat (hp : Okay P P.width) (v : X4) :
    RegAF P.width (kill (shaft v)) ∧
    Set.EqOn (L P (kill (shaft v))) 0 (extAF P.width) := by
  have a : RegAF P.width (fun _ => dt) := ⟨.const _, fun _ _ => .const _⟩
  have b : RegAF P.width axis :=
    ⟨⟨_, model_axis.mono (Set.subset_univ _)⟩, fun _ _ => hol_axis.mono (Set.subset_univ _)⟩
  have e : kill (shaft v) = v 0 • (fun _ => dt) + v 3 • axis :=
    funext (kill_shaft v)
  rw [e]
  refine ⟨(a.const_smul _).add (b.const_smul _), fun x hx => ?_⟩
  rw [hp.linear.L.add (a.const_smul _) (b.const_smul _) hx, Pi.add_apply,
    hp.linear.L.smul a _ hx, hp.linear.L.smul b _ hx, Pi.smul_apply, Pi.smul_apply,
    L_dt hp.good hx, L_axis hp.good hx (hp.good.reg.holAt hx),
    smul_zero, smul_zero, Pi.zero_apply, add_zero]

omit [AxK.Theory] [ArcTheory] [AFTheory] [LinearTheory] in
lemma L_time {x} (sym : (P.g x).IsSymm) {Y} (r : niceV Y x) :
    L P (fun x => x 0 • Y x) x = x 0 • L P Y x + tideway P.g Y x := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, L, lieCov, EE.lieCov, Matrix.of_apply,
    dv_smul (nice_proj _) r, D_proj, tideway_entry, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have d (l : I4) : dt l = if l = 0 then 1 else 0 := by fin_cases l <;> rfl
  rw [d, d, sym.apply k j]; ring

lemma helm_clean (hp : Okay P P.width) (v : X4) :
    Set.EqOn (A P (helm P v)) 0 (extAF P.width) := by
  have time : RegAF P.width (fun x => x 0) :=
    ⟨LiftsOn.id.apply _, fun _ _ => Hol.id.apply _⟩
  obtain ⟨r, k⟩ := flat hp v
  refine (hp.linear.A.congr ?_).trans (hp.linear.A_L_zero (time.smul r))
  intro x hx
  rw [L_time (hp.good.symm x hx) (niceV_zoom.mpr (r.holAt hx)), k hx,
    Pi.zero_apply, smul_zero, zero_add]
  rfl

end Center

lemma gust [AxK.Theory] [ArcTheory] [Cal.ZoomTheory] [AFTheory] [LinearTheory]
    (ok : Okay P P.width) : Gust P where
  good := ok.good
  lie {_ _ Z} hv m :=
    ⟨fun e => (ok.linear.L.congr (m.plus e)).trans
      (ok.linear.L.add (hv _).toRegAF (hv _).toRegAF),
      fun {_ _ _ _ b} t => ok.linear.L.lifts (h := fun x => Z (b x)) (fun _ _ => (hv _).toRegAF) (m.lifts t)⟩
  L_add := ok.linear.L.add
  A_L := ok.linear.A_L_zero
  A_helm := Center.helm_clean ok

open Screen.Kin

variable {f g r : Ten} {a b : Knob} {v t : X4} {X : Vec}

lemma on_face (T : K) (n : KS2) : srad (face T n) = 3 := by
  simpa only [face, srad, ksp_ktx] using ScreenData.rad n

lemma there [AxK.Theory] {x} (hx : srad x = 3) : ∃ n, face (x 0) n = x := by
  have h : ksp x ⬝ᵥ ksp x = 3 ^ 2 := by
    rw [← hx, srad_sq]; simp [dotProduct, Fin.sum_univ_three, ksp_apply, sq]
  refine ⟨⟨(3:K)⁻¹ • ksp x, ?_⟩, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, h, smul_eq_mul, smul_eq_mul]
    norm_num
  · dsimp only [face]
    rw [smul_inv_smul₀ (by norm_num : (3:K) ≠ 0), ktx_ksp]

lemma knob_add (ha : KnobOK w a) (hb : KnobOK w b) : KnobOK w (a+b) :=
  ⟨ha.reg.add hb.reg, fun n => congrArg₂ (·+·) (ha.even n) (hb.even n)⟩

def tagger (v : X4) : Knob := (0, v 0, v 3)

lemma tagger_ok : KnobOK w (tagger v) := ⟨.const _, fun _ => rfl⟩

def rack (P : Pilot) (f : Ten) (a : Knob) :=
  (clin P f a 0, reply P f a 0)

structure Free (P : Pilot) (f : Ten) (a : Knob) : Prop where
  reg : RegAF P.width f
  tag : KnobOK P.width a
  free : rack P f a = 0

lemma rack_add [RowsTheory] (ok : Okay P P.width)
    (hf : RegAF P.width f) (ha : KnobOK P.width a)
    (hg : RegAF P.width g) (hb : KnobOK P.width b) :
    rack P (f+g) (a+b) = rack P f a + rack P g b := by
  have e := RowsTheory.kin_add ok hf ha.reg hg hb.reg 0
  rw [rack, e.1, e.2, rack, rack]
  exact (Prod.mk_add_mk _ _ _ _).symm

lemma Free.add [AFTheory] [RowsTheory] (ok : Okay P P.width)
    (h : Free P f a) (k : Free P g b) : Free P (f+g) (a+b) :=
  ⟨h.reg.add k.reg, knob_add h.tag k.tag, by
    rw [rack_add ok h.reg h.tag k.reg k.tag, h.free, k.free, add_zero]⟩

section

open Filter

variable [CovTheory]

lemma rack_congr (e : ∀ n, f =ᶠ[nhdsZ (face 0 n)] g) :
    rack P f a = rack P g a := by
  rw [rack, rack]
  apply congrArg₂
  · funext n
    have r : f (face 0 n) = g (face 0 n) := mem_of_mem_nhdsZ (S := {x | f x = g x}) (e n)
    rw [clin, clin, r]
  · exact CovTheory.dmsg_germ _ (fun _ => EventuallyEq.refl _ _) e _ _

lemma Free.shift [RowsTheory] (ok : Okay P P.width)
    (h : Free P f a) (hr : RegAF P.width r)
    (e : ∀ n, g =ᶠ[nhdsZ (face 0 n)] f + r) (hb : KnobOK P.width b) :
    rack P g b = rack P r (b - a) := by
  have d := rack_add ok h.reg h.tag hr (knob_sub hb h.tag)
  rw [add_sub_cancel, h.free, zero_add] at d
  exact (rack_congr e).trans d

lemma free_L [LinearTheory] (ok : Okay P P.width)
    (hX : RegAF P.width X) (e : ∀ x, srad x = 3 → X x = 0) :
    Free P (L P X) 0 := by
  refine ⟨ok.linear.L.reg hX, ⟨.const _, fun _ => rfl⟩, ?_⟩
  have d := (CovTheory.atPilot ok.good.toShape).lie_zero (T := 0)
    ⟨_, CovTheory.regularity.regular_site hX 0⟩ (fun T n => e _ (on_face T n))
  refine Prod.ext ?_ ?_
  · exact funext d.2.1
  · exact d.2.2

variable [AFTheory] [EarTheory] [EarOpsTheory] [AxK.Theory]

lemma free_helm (F : Ferry P) {k} (h : slot k v) :
    Free P (helm P v) (tagger v) := by
  refine ⟨(F.helm_ok h).toRegAF, tagger_ok, ?_⟩
  have e (n) : helm P v =ᶠ[nhdsZ (face 0 n)] heave P.g (v 0) (v 3) :=
    mem_of_superset (extAF_mem F.nn (Or.inl (on_face 0 n).ge))
      (fun x hx => tideway_heave (F.good.symm x hx) v)
  rw [rack_congr e]
  have d := (CovTheory.atPilot F.good.toShape).heave_zero (v 0) (v 3) 0
  refine Prod.ext ?_ ?_
  · exact funext d.2.1
  · exact d.2.2

end

variable {p s : ℝ} {u : Ten}

namespace Planks

open Filter

variable [AxK.Theory] [AFTheory] [TiltTheory]

lemma germ (h : Planks P p f X v t u r) (F : Ferry P) (n : KS2) :
    f =ᶠ[nhdsZ (face 0 n)] L P X + helm P v + helm P t + r := by
  have m : face 0 n ∈ extAF P.width := Or.inl (on_face 0 n).ge
  filter_upwards [stays_below F.nn m (r := 7) (by rw [on_face];norm_num),
    h.scrap.away.fades F.nn m (by rw [on_face];norm_num)] with x hx hu
  have z : wing P v x = 0 := F.thrust.vanish _ _ (extAF_mono F.nn hx.1) hx.2
  rw [h.field hx.1]
  simp only [Pi.add_apply, z, hu, Pi.zero_apply, add_zero]

variable [EarTheory] [EarOpsTheory] [LinearTheory] [CovTheory] [RowsTheory]

lemma transfer (h : Planks P p f X v t u r) (F : Ferry P)
    (hX : RegAF P.width X) (e : ∀ x, srad x = 3 → X x = 0)
    (hr : RegAF P.width r) (hb : KnobOK P.width b) :
    rack P f b = rack P r (b - (tagger v + tagger t)) := by
  have a := Free.add F.ok (Free.add F.ok (free_L F.ok hX e) (free_helm F h.angle))
    (free_helm F h.clock)
  rw [zero_add] at a
  exact Free.shift F.ok a hr (h.germ F) hb

end Planks

lemma shaft_price {w : X4} (h : Price p (w 0)) (k : Price p (w 3)) : Price p (shaft w) :=
  h.ktx <| price_pi_iff.mpr (by
    intro i;fin_cases i
    · exact Price.zero
    · exact Price.zero
    · exact k)

lemma tags_price (hv : slot 1 v) (ht : slot 0 t) (e : b.2 = 0)
    (h : BoundK 2 p (b - (tagger v + tagger t))) :
    Price p (shaft v) ∧ Price p (shaft t) := by
  have vz : v 0 = 0 := (hv.resolve_left (fun h => (by decide : (1:ℤ) ≠ 0) h.1)).2
  have tz : t 3 = 0 :=
    congrFun (ht.resolve_right (fun h => (by decide : (0:ℤ) ≠ 1) h.1)).2 2
  have d := h.2.neg
  rw [Prod.snd_sub, Prod.snd_add, e, zero_sub, neg_neg] at d
  change Price p ((v 0, v 3)+(t 0, t 3)) at d
  rw [Prod.mk_add_mk, vz, tz, zero_add, add_zero] at d
  exact ⟨shaft_price (vz.symm ▸ Price.zero) d.snd, shaft_price d.fst (tz.symm ▸ Price.zero)⟩

private def Light (w p : ℝ) (f : Ten) : Prop :=
  RegAF w f ∧ BoundAF w 2 (-2) p f

private lemma Light.add [AFTheory] (h : Light w p f) (k : Light w p g) :
    Light w p (f+g) :=
  ⟨h.1.add k.1, h.2.add k.2 h.1 k.1⟩

lemma sinks (h : Pipe w w 1 (-1) f) : Decays w f := ⟨h.tenOK, h.toEar⟩

section

variable [AxK.Theory] [AFTheory] [TiltTheory] [EarTheory] [EarOpsTheory] [LinearTheory]
  [CovTheory] [RowsTheory] [ArcTheory] [Cal.ZoomTheory] [ToolsTheory] [MarkTheory]
  [PoseOp] [PoseTheory]

/-- The adjusted field is small. Besides tilt, this needs control of the
frame terms: that comes from the rate tags in the screen data. -/
theorem Planks.adjust (h : Planks P p f X v t u r) (F : Ferry P)
    (hX : RegAF P.width X) (e : ∀ x, srad x = 3 → X x = 0)
    (r₀ : Pipe P.width P.width 1 (-1) r)
    (hs : ExactPrice s P.spin) (a : Calm P p s f) :
    BoundAF P.width 2 (-2) p (f + L P (pose P P.width r - X)) := by
  let d := sinks r₀
  obtain ⟨o, k⟩ := h.tilt_price F r₀ hs a
  obtain ⟨b, hb, b₀, clin, reply⟩ := a.screen
  have E := h.transfer F hX e r₀.reg hb
  unfold rack at E
  rw [(Prod.mk.inj E).1] at clin
  rw [(Prod.mk.inj E).2] at reply
  have z := PoseTheory.works F.ok
  have rX := (z.valid d).toRegAF
  obtain ⟨est, tags⟩ :=
    z.estimate d (knob_sub hb (knob_add tagger_ok tagger_ok)) k clin reply
  obtain ⟨vp, tp⟩ := tags_price h.angle h.clock b₀ tags
  have vv : Light P.width p (helm P v) :=
    ⟨(F.helm_ok h.angle).toRegAF, (F.helm_bound h.angle vp).decay F.nn (by norm_num)⟩
  have tt : Light P.width p (helm P t) :=
    ⟨(F.helm_ok h.clock).toRegAF, (F.helm_bound h.clock tp).decay F.nn (by norm_num)⟩
  have wing : Light P.width p (wing P v) :=
    ⟨(F.wing_ok v).toRegAF, (F.wing_bound h.angle o).decay F.nn (by norm_num)⟩
  have scrap : Light P.width p u := ⟨h.scrap.ok.toRegAF, h.scrap.price⟩
  have rem : Light P.width p (r + L P (pose P P.width r)) :=
    ⟨r₀.reg.add (F.ok.linear.L.reg rX), est.decay F.nn (by norm_num)⟩
  have l := (((vv.add tt).add wing).add scrap).add rem
  refine l.2.congr l.1 F.nn fun x hx => ?_
  rw [Pi.add_apply f, F.ok.linear.L.sub rX hX hx, h.field hx]
  simp only [Pi.add_apply, Pi.sub_apply]
  abel

end

/-- Value estimates on a first version of the gauge field. -/
structure Hull (P : Pilot) (f : Ten) (q : ℝ) (X : Vec) : Prop where
  rough : Toll P.width 3 (q - 100*P.width) X
  fine {l} : (∀ i j, Price l (stencil f i j)) →
    ∀ x ∈ extAF P.width, ∀ a, ExactPrice (-a) (srad x) →
      Price (min l (q - 100*P.width + a) - 3*a) (X x)

/-- Other outputs independent of the input bound. -/
structure Trim (P : Pilot) (f : Ten) (X : Vec) : Prop where
  ok : VecOK P.width X
  face : ∀ x, srad x = 3 → X x = 0
  estimate {p s : ℝ} : ExactPrice s P.spin → Calm P p s f →
      BoundAF P.width 2 (-2) p (f + L P X)

/-- Before averaging over rotations. -/
structure Breeze (P : Pilot) (U : Ten → Vec) : Prop where
  friendly : Friendly P.width (domain P.width) U
  trim {f : Ten} : domain P.width f → Trim P f (U f)
  hull {f : Ten} {q} : domain P.width f → BoundAF P.width 0 (-2) q f → Hull P f q (U f)

lemma sea_space [EarTheory] : Space w (domain w) where
  add {f g} h k := by simpa using domain_sub h (domain_scale k (-1))
  smul := domain_scale
  floor h := by simpa using h.bounded
  lift h := h.reg.lifts

variable {I : Type} {τ : Traffic I} {c : ℝ}

lemma vec_sub [AxK.Theory] [AFTheory] {Y} (h : VecOK w X) (b : VecOK w Y) : VecOK w (X-Y) :=
  ⟨h.toRegAF.sub b.toRegAF, fun x hx t => congrArg₂ (· - ·) (h.sta x hx t) (b.sta x hx t),
    fun x hx => by
      rw [Pi.sub_apply, Pi.sub_apply, h.even x hx, b.even x hx]
      simp_rw [← parityM_mulVec, Matrix.mulVec_sub]⟩

lemma Crew.rest [EarTheory] [AxK.Theory] [PoseOp] [AFTheory]
    {g : I → Ten} (h : Crew τ P.width (-1) c g)
    (z : PoseWorks P P.width) :
    Rope τ P.width 1 (c+5*P.width) (fun i => pose P P.width (g i)) := by
  have d i := sinks (h.pipe i)
  have k i : BoundAF P.width 0 1 (τ.rate i - c) (g i) := by simpa [Toll] using h.cost i
  refine ⟨fun i => z.valid (d i), ?_, ?_, ⟨?_, ?_⟩⟩
  · intro i x hx
    obtain ⟨n, e⟩ := there hx
    rw [← e]
    exact z.trace (d i) _ _
  · intro i
    simpa [Toll, sub_add_eq_sub_sub] using z.bound (d i) (k i)
  · intro i j l a
    have m : Decays P.width (g j + g l) :=
      ⟨ten_add (h.ok j) (h.ok l), (h.ear j).add (h.ear l)⟩
    exact (z.congr (d i) m (h.travels.plus a)).trans (z.add (d j) (d l))
  · intro B R _ t b a
    obtain ⟨q, f⟩ := τ.bound a
    exact z.lifts (h := fun x => g (b x)) (q := q-c)
      (fun x hx => ⟨d _, (k _).mono (sub_le_sub (f x hx) le_rfl)⟩)
      (h.travels.lifts a)

lemma hull_cost [AxK.Theory] [AFTheory] [EarTheory]
    (hw : 0 ≤ P.width) {q} {Y Z : Vec}
    (y : Toll P.width 2 (q - 100*P.width) Y)
    (z : Toll P.width 2 (q - 100*P.width) Z)
    (t : Toll P.width 3 q (tug f)) :
    Hull P f q (Y - (tug f + Z)) where
  rough := by
    refine .of_val fun x hx a he => ?_
    rw [Pi.sub_apply, Pi.add_apply]
    exact ((y.decay hw (by norm_num : -(↑(3:ℤ):ℝ) ≤ _)).val hx he).sub
      (((t.mono (by linarith : q - 100*P.width ≤ q)).val hx he).add
        ((z.decay hw (by norm_num)).val hx he))
  fine {l} e x hx a he := by
    have c : min l (q - 100*P.width + a) - 3*a ≤ q - 100*P.width + -(↑(2:ℤ):ℝ)*a := by
      push_cast
      linarith [min_le_right l (q - 100*P.width + a)]
    rw [Pi.sub_apply, Pi.add_apply]
    refine ((y.val hx he).mono c).sub (Price.add (((tug_cost hw e).val hx he).mono ?_)
      ((z.val hx he).mono c))
    push_cast
    linarith [min_le_left l (q - 100*P.width + a)]

variable [AxK.Theory] [AFTheory] [TiltTheory] [EarTheory] [EarOpsTheory] [LinearTheory]
  [CovTheory] [RowsTheory] [ArcTheory] [Cal.ZoomTheory] [ToolsTheory] [MarkTheory]
  [PoseOp] [PoseTheory] [ElemTheory] [PoissonTheory] [NoteElliptic] [TransferTheory]
  [FilterTheory]

private lemma family (hp : P.Good) (τ : Traffic I) (f : I → Ten)
    (hd : ∀ i, domain P.width (f i)) (hc : ∀ i, BoundAF P.width 0 (-2) (τ.rate i) (f i))
    (hm : Travels τ (extAF P.width) f) :
    ∃ V, Travels τ (extAF P.width) V ∧
      ∀ i, Trim P (f i) (V i) ∧ Hull P (f i) (τ.rate i) (V i) := by
  have G := gust (P := P) ⟨hp, le_rfl⟩
  have h : Crew τ P.width 2 0 f :=
    ⟨⟨fun i => (hd i).toEar, fun i => by simpa [Toll] using hc i, hm⟩,
      fun i => (hd i).tenOK⟩
  obtain ⟨X, r, R⟩ := G.rig h
  have pose := R.crew.rest (PoseTheory.works G.ok)
  have y := pose.up G.nn (l := 2) (d := 100*P.width) (by decide) (by linarith [G.nn])
  have z := R.strip.up G.nn (l := 2) (d := 100*P.width) le_rfl (by linarith [G.nn])
  refine ⟨(fun i => SS.pose P P.width (r i) - (tug (f i) + X i)),
    pose.travels.sub (R.cube.travels.add R.strip.travels), ?_⟩
  intro i
  have m := vec_add (R.cube.ok i) (R.strip.ok i)
  have n x (hx : srad x = 3) : (tug (f i) + X i) x = 0 := by
    rw [Pi.add_apply, R.cube.face i x hx, R.strip.face i x hx, zero_add]
  refine ⟨⟨vec_sub (pose.ok i) m, ?_, ?_⟩, hull_cost G.nn (y.cost i) (z.cost i)
    (by simpa using R.cube.cost i)⟩
  · intro x hx
    beta_reduce
    rw [Pi.sub_apply, pose.face i x hx, n x hx, sub_zero]
  · intro p s hs a
    obtain ⟨_, _, _, d⟩ := R.boards i a.top a.bulk
    exact d.adjust G.toFerry m.toRegAF n (R.crew.pipe i) hs a

theorem breeze (hp : P.Good) : ∃ U, Breeze P U := by
  obtain ⟨U, f, g, k⟩ := sea_space.operator
    (fun t q X => Trim P t X ∧ Hull P t q X) (family hp)
  refine ⟨U, f, fun h => (g _ h).choose_spec.1, ?_⟩
  intro t q h d
  obtain ⟨X, ⟨a, b⟩, e⟩ := k t q h d
  exact ⟨b.rough.congr a.ok.toRegAF hp.width e,
    fun tag _ hx _ he => e hx ▸ b.fine tag _ hx _ he⟩

end

/-! ## Axial averaging of the gauge -/

section

open ZoomCalc Screen AxK Screen.Tip
open Screen.SS hiding D
open scoped Matrix

variable [Zoom] {P : Pilot} {w : ℝ}

namespace Average

abbrev μ : MeasureZ K := boxZ 0 1

lemma mass : μ.mass = 1 := (boxZ_mass_k ..).trans (sub_zero _)

section

variable {E R : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
  [Reps E R]

def out (g : K → X4 → E) : X4 → E :=
  fun x => ∫ᶻ t, g t x ∂μ

structure Ribbon (w : ℝ) (f : X4 → E) (g : K → X4 → E) : Prop where
  reg : ∀ t, RegAF w (g t)
  lift : ∀ x ∈ extAF w, LiftsOn (fun t => g t x) μ.set
  eqn : Set.EqOn f (out g) (extAF w)

variable [AddCommGroup R] [Module ℝ R] [RepsCart E R]
  [AFTheory] [IntegrationTheory]
  {f : X4 → E} {g : K → X4 → E}

lemma Ribbon.diff (r : Ribbon w f g) (hw : 0 ≤ w) (v) :
    Ribbon w (fun x => difZ f x v) (fun t x => difZ (g t) x v) where
  reg t := (r.reg t).dif hw v
  lift x hx := (integrableZ_difZ_hol (f := fun y t => g t y)
    (fun t _ => (r.reg t).hol x hx)
    (fun _ hy => (r.lift _ (discAF_subset hw hx hy)).integrableZ)
    (discAF_mem x w) v).lifts
  eqn _ hx := ((hasDifZ_integralZ_finite_hol (f := fun y t => g t y)
    (fun t _ => (r.reg t).hol _ hx)
    (fun _ hy => r.lift _ (discAF_subset hw hx hy))
    (discAF_mem _ w) v).congr (Filter.mem_of_superset (extAF_mem hw hx) r.eqn.symm)).difZ

lemma Ribbon.iter (r : Ribbon w f g) (hw : 0 ≤ w) (n) (v : Fin n → X4) :
    Ribbon w (fun x => iterZ n f x v) (fun t x => iterZ n (g t) x v) := by
  induction n with
  | zero => simpa using r
  | succ n h =>
    simp only [iterZ_succ]
    exact (h _).diff hw _

lemma Ribbon.hol (r : Ribbon w (out g) g) (hw : 0 ≤ w) :
    ∀ x ∈ extAF w, Hol (out g) (discAF w x) := fun x hx =>
  hol_integralZ (fun t _ => (r.reg t).hol x hx)
    (fun _ hy => (r.lift _ (discAF_subset hw hx hy)).integrableZ)

variable [GenericTheory]

omit [AFTheory] in
lemma Ribbon.price (r : Ribbon w f g) {x p} (hx : x ∈ extAF w)
    (b : ∀ t, Price p (g t x)) :
    Price p (f x) := by
  rw [r.eqn hx, ← zero_add p]
  exact price_integralZ_finite (mass.symm ▸ Price.one) (r.lift x hx) (fun t _ => b t)

lemma Ribbon.bound (r : Ribbon w f g) (hw : 0 ≤ w) {k d p}
    (b : ∀ t, BoundAF w k d p (g t)) :
    BoundAF w k d p f :=
  fun x hx a ha n hn v hv => (r.iter hw n v).price hx (fun t => b t x hx a ha n hn v hv)

end

section

open EE.Spot

lemma entry (F : K → T4) (i j : I4) :
    integralZ μ F i j = ∫ᶻ t, F t i j ∂μ :=
  map_integralZ _ _ (Matrix.entryLinearMap K K i j)

lemma Ribbon.at_i {X : Vec} {g : K → Vec} (r : Ribbon w X g) (i : I4) :
    Ribbon w (fun x => X x i) (fun t x => g t x i) where
  reg t := ⟨(r.reg t).lifts.apply i, fun x hx => ((r.reg t).hol x hx).apply i⟩
  lift x hx := (r.lift x hx).apply i
  eqn _ hx := by simp only [r.eqn hx, out, integralZ_apply]

variable [AFTheory] [IntegrationTheory]

lemma Ribbon.lie {X : Vec} {g : K → Vec} (r : Ribbon w X g) (hw : 0 ≤ w) :
    Set.EqOn (L P X) (out (fun t => L P (g t))) (extAF w) := by
  intro x hx
  have d i a : dv X x i a = ∫ᶻ t, dv (g t) x i a ∂μ := by
    simp only [dv, Cal.D_zoom]
    exact ((r.at_i a).diff hw _).eqn hx
  have v a : X x a = ∫ᶻ t, g t x a ∂μ := (r.at_i a).eqn hx
  ext i j
  simp only [out, entry, L, lieCov, EE.lieCov, Matrix.of_apply, d, v, integralZ_sum, integralZ_add,
    integralZ_mul_const]

omit [AFTheory] [IntegrationTheory] in
lemma focus {E R : Type} [Reps E R] {h : K × X4 → E}
    (l : LiftsOn h (Set.univ ×ˢ extAF w)) {x} (hx : x ∈ extAF w) {s} :
    LiftsOn (fun t => h (t, x)) s :=
  l.comp (LiftsOn.id.pair (.const x)) (fun _ _ => ⟨Set.mem_univ _, hx⟩)

lemma Ribbon.adjust [LinearTheory] {X : Vec} {g : K → Vec} (r : Ribbon P.width X g)
    (ok : Okay P P.width) (l : LiftsOn (Function.uncurry g) (Set.univ ×ˢ extAF P.width))
    {f : Ten} (h : RegAF P.width f) :
    Ribbon P.width (f + L P X) (fun t => f + L P (g t)) where
  reg t := h.add (ok.linear.L.reg (r.reg t))
  lift x hx := by
    simp only [Pi.add_apply]
    have d := focus (ok.linear.L.lifts (h := g) (fun t _ => r.reg t) l) hx (s := μ.set)
    exact LiftsOn.add (.const _) d
  eqn _ hx := by
    rw [Pi.add_apply, r.lie ok.good.width hx]
    simp only [out, Pi.add_apply, integralZ_add, integralZ_const, mass, one_smul]

end

def swirl (U : Ten → Vec) (z : K) (f : Ten) :=
  turnVec (-z) (U (turnTen z f))

def r (t : K) : K := 2 * K.pi * t

def stream (U : Ten → Vec) (f : Ten) (t : K) : Vec :=
  swirl U (r t) f

def wind (U : Ten → Vec) (f : Ten) : Vec :=
  out (stream U f)

variable [AxK.Theory] {U : Ten → Vec} {f : Ten}

lemma turn_dom [EarTheory] [LinearTheory] (hw : 0 ≤ w) (h : domain w f) (z) :
    domain w (turnTen z f) := by
  have k := turnTen_ok hw h.tenOK z
  refine ⟨?_, k.symm, k.even⟩
  have d := h.toEar.comp_action ⟨hw, le_rfl, le_rfl⟩ (around_orth z)
  rw [action_rot] at d
  exact d.linear (LinearMap.mulLeftRight K ((rotM z)ᵀ, rotM z))

section

variable {I R : Type} [Reps I R] {z : I → K} {s : Set I}

lemma mat (hz : LiftsOn z s) : LiftsOn (fun i => rotM (z i)) s :=
  LiftsOn.comp ⟨_, model_rotM⟩ hz (Set.mapsTo_univ _ _)

def Joint {E S : Type} [Reps E S] (w : ℝ) (s : Set I) (g : I → X4 → E) : Prop :=
  LiftsOn (Function.uncurry g) (s ×ˢ extAF w)

lemma Joint.rot {E S : Type} [Reps E S] {g : I → X4 → E}
    (h : Joint w s g) (hz : LiftsOn z s) :
    LiftsOn (fun p => g p.1 (rot (z p.1) p.2)) (s ×ˢ extAF w) := by
  have k : LiftsOn (fun p => AxK.rot (z p.1) p.2) (s ×ˢ extAF w) := by
    simp_rw [← rotM_mulVec]
    exact ((mat hz).comp LiftsOn.id.fst (fun _ hp => hp.1)).mulVec LiftsOn.id.snd
  exact LiftsOn.comp h (LiftsOn.id.fst.pair k) (fun _ hp => ⟨hp.1, rot_ext _ hp.2⟩)

lemma Joint.vec {g : I → Vec} (h : Joint w s g) (hz : LiftsOn z s) :
    Joint w s (fun i => turnVec (z i) (g i)) := by
  unfold Joint Function.uncurry
  simp only [turnVec, transpose_rotM]
  exact ((mat hz.neg).comp LiftsOn.id.fst (fun _ hp => hp.1)).mulVec (h.rot hz)

lemma Joint.ten {g : I → Ten} (h : Joint w s g) (hz : LiftsOn z s) :
    Joint w s (fun i => turnTen (z i) (g i)) := by
  unfold Joint Function.uncurry
  simp only [turnTen, transpose_rotM]
  have l : LiftsOn (fun p => z p.1) (s ×ˢ extAF w) :=
    hz.comp LiftsOn.id.fst (fun _ hp => hp.1)
  exact ((mat l.neg).mul (h.rot hz)).mul (mat l)

variable [EarTheory] [LinearTheory]

lemma Joint.swirl {g : I → Ten} {q} (h : Joint w s g) (hz : LiftsOn z s)
    (hw : 0 ≤ w) (a : Friendly w (domain w) U)
    (d : ∀ i ∈ s, domain w (g i)) (b : ∀ i ∈ s, BoundAF w 0 (-2) q (g i)) :
    Joint w s (fun i => swirl U (z i) (g i)) :=
  Joint.vec (a.lifts (fun i hi => turn_dom hw (d i hi) (z i))
    (fun i hi => turnTen_bound hw (d i hi).reg (b i hi) _) (h.ten hz)) hz.neg

lemma joint (a : Friendly w (domain w) U) (hw : 0 ≤ w) (h : domain w f) :
    Joint w Set.univ (stream U f) := by
  obtain ⟨_, b⟩ := sea_space.floor h
  have d : Joint w (Set.univ : Set K) (fun _ => f) :=
    h.reg.lifts.comp LiftsOn.id.snd (fun _ hp => hp.2)
  exact d.swirl (z := r) (.mul (.const _) .id) hw a (fun _ _ => h) (fun _ _ => b)

omit [AxK.Theory] [EarTheory] [LinearTheory] in
lemma Joint.avg [IntegrationTheory] [GenericTheory] {g : I → K → Vec}
    (h : Joint w (s ×ˢ Set.univ) (fun p => g p.1 p.2)) :
    Joint w s (fun i => out (g i)) := by
  unfold Joint Function.uncurry out
  exact LiftsOn.integralZ_finite (μ := μ) (f := fun (p : I × X4) t => g p.1 t p.2)
    (LiftsOn.comp (p := Function.uncurry (Function.uncurry g)) h
      ((LiftsOn.id.fst.fst.pair LiftsOn.id.snd).pair LiftsOn.id.fst.snd)
      (fun _ hp => ⟨⟨hp.1.1, Set.mem_univ _⟩, hp.1.2⟩))

lemma Joint.wind [IntegrationTheory] [GenericTheory] {g : I → Ten} {q}
    (h : Joint w s g) (hw : 0 ≤ w) (a : Friendly w (domain w) U)
    (d : ∀ i ∈ s, domain w (g i)) (b : ∀ i ∈ s, BoundAF w 0 (-2) q (g i)) :
    Joint w s (fun i => wind U (g i)) := by
  have k : Joint w (s ×ˢ (Set.univ : Set K)) (fun p => g p.1) :=
    LiftsOn.comp (p := Function.uncurry g) h (LiftsOn.id.fst.fst.pair LiftsOn.id.snd)
      (fun _ hp => ⟨hp.1.1, hp.2⟩)
  unfold Average.wind
  apply Joint.avg (g := fun i => stream U (g i))
  simp only [stream]
  have m := k.swirl (z := fun p => r p.2) (.mul (f' := Prod.snd) (.const _) LiftsOn.id.snd) hw a
    (fun _ hp => d _ hp.1) (fun _ hp => b _ hp.1)
  exact m

end

lemma friend [EarTheory] [LinearTheory] [IntegrationTheory] [GenericTheory]
    (a : Friendly w (domain w) U) (hw : 0 ≤ w) :
    Friendly w (domain w) (wind U) where
  lifts d b h := Joint.wind h hw a d b
  add {f g h} i j k e := by
    have d z := a.add (turn_dom hw i z) (turn_dom hw j z) (turn_dom hw k z)
      (((turnTen_linear hw z).congr e).trans ((turnTen_linear hw z).add j.reg k.reg))
    intro x hx
    simp only [Pi.add_apply, wind, out, ← integralZ_add]
    refine integralZ_congr fun t _ => ?_
    simp only [stream, swirl, turnVec]
    rw [d _ (rot_ext _ hx), Pi.add_apply, Matrix.mulVec_add]

lemma tt (z y : K) (f : Ten) :
    turnTen y (turnTen z f) = turnTen (z+y) f := by
  funext x
  simp only [turnTen, rot_add, rotM_add, Matrix.transpose_mul, Matrix.mul_assoc]

lemma vv (z y : K) (X : Vec) :
    turnVec y (turnVec z X) = turnVec (z+y) X := by
  funext x
  simp only [turnVec, rot_add, rotM_add, Matrix.transpose_mul, Matrix.mulVec_mulVec]

lemma zero_turn (f : Ten) : turnTen 0 f = f := by
  funext x; simp [turnTen, rot_zero, rotM_zero]

lemma period (U : Ten → Vec) (f : Ten) (t) :
    stream U f (t+1) = stream U f t := by
  have p : rotM (2*K.pi) = 1 := by
    rw [← rotM_zero, two_mul]
    simp [rotM, K.sin_add, K.cos_add, K.sin_pi, K.cos_pi]
  have e : rotM (r (t+1)) = rotM (r t) := by
    rw [r, mul_add, mul_one, rotM_add, p, Matrix.mul_one]; rfl
  have d : turnTen (r (t+1)) f = turnTen (r t) f := by
    funext x; simp only [turnTen, ← rotM_mulVec, e]
  funext x; simp only [stream, swirl, turnVec, d, ← rotM_mulVec, ← transpose_rotM, e]

omit [AxK.Theory] in
lemma move [IntegrationTheory] {g : K → X4} (p : ∀ t, g (t+1) = g t)
    (h : ∀ s, LiftsOn g s) (a : K) :
    ∫ᶻ t, g (t+a) ∂μ = integralZ μ g := by
  have e := boxZ_translate (a := 0) (b := a) (t := 1) (h _)
  simp only [p, zero_add, add_comm a 1] at e
  unfold μ
  rw [boxZ_translate (h _), zero_add]
  apply add_left_cancel (a := integralZ (boxZ 0 a) g)
  rw [boxZ_add_k (h _), e, add_comm _ (integralZ _ _), boxZ_add_k (h _)]

omit [AxK.Theory] in
lemma rotate (M : T4) (g : K → X4) :
    M *ᵥ integralZ μ g = ∫ᶻ t, M *ᵥ g t ∂μ :=
  map_integralZ _ _ (Matrix.mulVecBilin K K M)

lemma equiv [IntegrationTheory] (l : Joint w Set.univ (stream U f)) (z : K) :
    Set.EqOn (wind U (turnTen z f)) (turnVec z (wind U f)) (extAF w) := by
  let a := z / (2*K.pi)
  have e t : stream U (turnTen z f) t = turnVec z (stream U f (t+a)) := by
    have m : r (t+a) = z + r t := by
      rw [add_comm, r, mul_add, mul_div_cancel₀ _ (mul_ne_zero (by norm_num) K.pi_ne_zero)]
      rfl
    rw [stream, stream, swirl, swirl, tt, vv, m, neg_add_rev, neg_add_cancel_right]
  intro x hx
  rw [turnVec, wind, wind, out, out, ← move (g := fun t => stream U f t (rot z x)) (fun t => congrFun (period U f t) _)
    (fun _ => focus l (rot_ext z hx)) a, rotate]
  exact integralZ_congr fun t _ => congrFun (e t) x

lemma out_vec [AFTheory] [IntegrationTheory] [GenericTheory]
    {g : K → Vec} (hw : 0 ≤ w)
    (l : Joint w Set.univ g) (h : ∀ t, VecOK w (g t)) :
    VecOK w (out g) where
  lifts := by
    refine LiftsOn.integralZ_finite (f := fun x t => g t x) ?_
    exact LiftsOn.comp (p := Function.uncurry g) l (LiftsOn.id.snd.pair LiftsOn.id.fst)
      (fun _ hp => ⟨Set.mem_univ _, hp.1⟩)
  hol := Ribbon.hol ⟨fun t => (h t).toRegAF, fun _ hx => focus l hx, fun _ _ => rfl⟩ hw
  sta x hx a := integralZ_congr fun t _ => (h t).sta x hx a
  even x hx := by
    rw [← parityM_mulVec (out g x), out, out, rotate]
    exact integralZ_congr fun t _ => ((h t).even x hx).trans (parityM_mulVec _).symm

variable [AFTheory] [LinearTheory]

lemma unturn {p : ℝ} {z : K} {X : Vec} (ok : Okay P P.width)
    (h : RegAF P.width (turnTen z f)) (k : RegAF P.width X)
    (e : BoundAF P.width 2 (-2) p (turnTen z f + L P X)) :
    BoundAF P.width 2 (-2) p (f + L P (turnVec (-z) X)) := by
  have m := turnTen_linear ok.good.width (-z)
  have a := ok.linear.L.reg k
  refine (turnTen_bound ok.good.width (h.add a) e (-z)).congr (m.reg (h.add a))
    ok.good.width (fun x hx => ?_)
  rw [m.add h a hx, tt, add_neg_cancel, zero_turn, Pi.add_apply, Pi.add_apply,
    ok.linear.turn_L k (-z) hx]

variable [EarTheory] [IntegrationTheory] [GenericTheory]

theorem wind_exists (a : Breeze P U) (hp : P.Good) :
    Wind P (wind U) := by
  have joint' {f} (h : domain P.width f) := joint a.friendly hp.width h
  have vec {f} (h : domain P.width f) (t) : VecOK P.width (stream U f t) :=
    turnVec_ok hp.width (a.trim (turn_dom hp.width h _)).ok _
  have rib {f} (h : domain P.width f) :
      Ribbon P.width (wind U f) (stream U f) :=
    ⟨fun t => (vec h t).toRegAF, fun _ hx => focus (joint' h) hx, fun _ _ => rfl⟩
  refine ⟨sea_space, turn_dom hp.width, friend a.friendly hp.width, ?_,
    fun h => equiv (joint' h), fun h => out_vec hp.width (joint' h) (vec h), ?_, ?_, ?_⟩
  · intro x hx p
    obtain ⟨d, _, e⟩ := exists_cost hp.width hx
    refine ⟨p+100*P.width+3*d, fun f h k => (rib h).price hx (fun t => ?_)⟩
    have b := turn_dom hp.width h (r t)
    have v := (a.hull b (turnTen_bound hp.width h.reg k _)).rough
    exact ((turnVec_bound hp.width (a.trim b).ok.toRegAF v _).val hx e).mono (by push_cast; linarith)
  · intro f h x hx
    have e t : stream U f t x = 0 := by
      rw [stream, swirl, turnVec, (a.trim (turn_dom hp.width h _)).face _ ((srad_rot _ _).trans hx),
        Matrix.mulVec_zero]
    simp only [wind, out, e, integralZ_zero]
  · intro f q l h k j x hx d e
    refine (rib h).price hx fun t => ?_
    have v := a.hull (turn_dom hp.width h (r t)) (turnTen_bound hp.width h.reg k _)
    rw [stream, swirl, turnVec, transpose_rotM]
    exact ((price_rotM _).mulVec (v.fine (j _) _ (rot_ext _ hx) _ (by rwa [srad_rot]))).mono
      (zero_add _).ge
  · intro f p s h hs c
    have ok : Okay P P.width := ⟨hp, le_rfl⟩
    refine ((rib h).adjust ok (joint' h) h.reg).bound hp.width fun t => ?_
    have b := turn_dom hp.width h (r t)
    exact unturn ok b.reg (a.trim b).ok.toRegAF ((a.trim b).estimate hs (c _))

end Average

omit [Zoom] in
theorem windTheory [AxK.Theory] [AFTheory] [TiltTheory] [EarTheory] [EarOpsTheory] [LinearTheory]
    [Kin.CovTheory] [RowsTheory] [ArcTheory] [Cal.ZoomTheory] [ToolsTheory] [MarkTheory]
    [PoseOp] [PoseTheory] [ElemTheory] [PoissonTheory] [NoteElliptic] [TransferTheory]
    [FilterTheory] [IntegrationTheory] [GenericTheory] : WindTheory where
  exists_wind hp := (breeze hp).elim fun _ h => ⟨_, Average.wind_exists h hp⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Tide.windTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide
