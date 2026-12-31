module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineTruncFields

/-!
# Packet moments and actions

* Through dipole order, take real polarized moments of two packets (`ray`)
  and record their duality with operators on packets.
* Then sum over the carrier grid with occupation weights. On plain inputs
  the grid can be cropped to a bounded one, for lift and price arguments,
  and Fubini yields the exact duality with the summed pairing (`bend_pair`).
  We use this to identify a derivative by symmetric bilinearity, without
  further differentiation under an integral.
* For exact width use that moment operators preserve individual tubes,
  including each summand of a blend of two tubes. On the moment side one
  needs the corresponding sharp regularity of field contributions from a
  blend (including cross terms).
* Concludes `Single.Moments` and `Single.Bends`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.TruncAux

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

open scoped ZoomCalc.ZMove ZoomCalc.ZMove.Side
open Pack
open scoped ComplexConjugate

-- This proof-internal module uses a common bundle of lower-level APIs.

set_option linter.unusedSectionVars false

variable [Request] [Design] [Block] [Loom]
variable [ElemTheory] [ArcTheory] [GenericTheory] [IntegrationTheory]
variable [KmanTheory] [KBridgeTheory] [KPolarAPI]
variable [MomentTheory] [TubeTheory] [FitTheory]

section

variable {p q : ℝ} {x y z : Rad} {Y Z : Trio}
variable {P R : Type} [Reps P R] {U : Set P}

/-! ## Moments -/

def ray (x y : Rad) : Trio := fun n =>
  ((mρ x y n).re, (mTime x y n).re, fun i => (mImpact x y n i).re)

theorem ray_symm (hx : RadNice x) (hy : RadNice y) : ray x y = ray y x := by
  unfold ray
  rw [← dens_laws.star_eq hx hy, ← time_laws.star_eq hx hy, ← impact_laws.star_eq hx hy]
  simp

theorem ray_zero_left (hy : RadNice y) : ray 0 y = 0 := by
  unfold ray
  rw [(dens_laws.lin_left hy).zero, (time_laws.lin_left hy).zero,
    (impact_laws.lin_left hy).zero]
  simp
  rfl

theorem ray_add (hx : RadNice x) (hy : RadNice y) (hz : RadNice z) :
    ray (x + y) z = ray x z + ray y z := by
  unfold ray
  rw [(dens_laws.lin_left hz).add hx hy, (time_laws.lin_left hz).add hx hy,
    (impact_laws.lin_left hz).add hx hy]
  simp
  rfl

theorem ray_smul (hx : RadNice x) (hy : RadNice y) (c : K) :
    ray (c • x) y = c • ray x y := by
  unfold ray
  rw [(dens_laws.lin_left hy).smulK hx, (time_laws.lin_left hy).smulK hx,
    (impact_laws.lin_left hy).smulK hx]
  simp
  rfl

theorem ray_scale (hx : RadNice x) (c : K) :
    ray (c • x) (c • x) = c ^ 2 • ray x x := by
  rw [ray_smul hx (hx.smulK c), ray_symm hx (hx.smulK c),
    ray_smul hx hx, sq, mul_smul]

theorem ray_phase (hx : RadNice x) (hy : RadNice y) (c : K) :
    ray (KC.phase c • x) (KC.phase c • y) = ray x y := by
  unfold ray
  have h := hy.smul (KC.phase c)
  rw [(dens_laws.lin_left h).smul hx, (time_laws.lin_left h).smul hx,
    (impact_laws.lin_left h).smul hx, (dens_laws.anti_right hx).smul hy,
    (time_laws.anti_right hx).smul hy, (impact_laws.anti_right hx).smul hy,
    KC.conj_phase]
  simp only [KC.phase_neg, smul_inv_smul₀ (KC.phase_ne_zero c)]

theorem ray_shift (hx : RadNice x) (hy : RadNice y) (t : K) :
    ray (rshift t x) (rshift t y) =
      ray x y + t • Trio.mk 0 (ray x y).first 0 := by
  have m := m_transport hx hy
  apply Trio.ext
  · simp
    funext n
    simp only [ray, Trio.first, m.ρ_rshift]
  · simp
    funext n
    simp [ray, Trio.second, m.time_rshift, Trio.first]
  · simp
    funext n
    simp only [ray, Trio.third, m.impact_rshift]

theorem motion_nice {F : Rad → Rad} (h : TightMotion F) (hx : RadNice x) :
    RadNice (F x) :=
  have ⟨p, hp⟩ := hx
  (h.rad (le_max_left 0 p) (hp.mono (le_max_right ..))).nice

theorem spin_nice (hx : RadNice x) (r : KS3) : RadNice (rspin r x) :=
  motion_nice (TubeTheory.rspin_laws r) hx

theorem ray_dil (hx : RadNice x) {a : K} (ha : Price 100 (a - 1)) :
    ray (amplify a x) (amplify a x) =
      Trio.mk (ray x x).first (a • (ray x x).second) (a • (ray x x).third) := by
  have pos := pos_dil ha
  have m := m_transport hx hx
  rw [amplify, ray_scale (motion_nice (dil_motion ha) hx), K.sq_sqrt pos.le]
  unfold ray
  rw [m.ρ_rdil pos, m.time_rdil pos, m.impact_rdil pos]
  apply Trio.ext
  · simp
    funext n
    simp [Trio.first, pos.ne']
  · rfl
  · rfl

theorem ray_spin (hx : RadNice x) (hy : RadNice y) (r : KS3) :
    ray (rspin r x) (rspin r y) = (ray x y).act r := by
  funext n
  have m := m_transport hx hy
  have eq : KS2.rotate r (KS2.rotate r⁻¹ n) = n := by
    rw [← Trio.rotate_mul, mul_inv_cancel, Trio.rotate_one]
  rw [Trio.act_apply, Trio.turn_apply]
  conv_lhs => rw [← eq]
  simp [ray, m.ρ_rspin, m.time_rspin, m.impact_rspin, rotVec, KC.re_sum]
  rfl

theorem ray_tangent (hx : RadNice x) (hy : RadNice y) :
    (ray x y).Tangent := by
  intro n
  simpa [KC.re_sum, dotProduct, ray, Trio.third] using
    congrArg KC.re (impact_tangent hx hy n)

theorem ray_reg_aux (h₁ : RegularZ p (mρ x y) Set.univ)
    (h₂ : RegularZ p (mTime x y) Set.univ)
    (h₃ : RegularZ p (mImpact x y) Set.univ) :
    RegularZ p (ray x y) Set.univ :=
  h₁.re.pair (h₂.re.pair (.pi fun i => (h₃.apply i).re))

theorem ray_reg (hp : 0 ≤ p) (hx : RadBand p x) (hy : RadBand p y) :
    RegularZ (2 * p) (ray x y) Set.univ :=
  ray_reg_aux (dens_laws.regular hp hx hy) (time_laws.regular hp hx hy)
    (impact_laws.regular hp hx hy)

theorem ray_good (hx : RadNice x) (hy : RadNice y) (fx : rflip x = x) (fy : rflip y = y)
    (hr : RegularZ p (ray x y) Set.univ) :
    (ray x y).Good p := by
  have m := m_transport hx hy
  apply Trio.good_of_reg hr
  · intro n
    simp only [ray, Trio.first]
    rw [← m.ρ_rflip, fx, fy]
  · intro n
    simp only [ray, Trio.second]
    rw [← m.time_rflip, fx, fy]
  · intro n
    have e := m.impact_rflip n
    rw [fx, fy] at e
    replace e : mImpact x y (-n) = -mImpact x y n := by rw [e, neg_neg]
    funext i
    simpa [ray, Trio.third] using congrArg KC.re (congrFun e i)

theorem ray_tight {C : Canopy} {e : Bool} {X Y : Sheaf} (hc : C.Firm e p)
    (hx : X.Tight C e p) (hy : Y.Tight C e p) (w : Word) :
    (ray (X w) (Y w)).Good p := by
  have nx := (hx.rad hc.ready w).nice
  have ny := (hy.rad hc.ready w).nice
  by_cases h : X w = 0
  · rw [h, ray_zero_left ny]
    exact .zero
  have r := hc.ready.rowPair (hx.shot h)
  exact ray_good nx ny (hx.flip w) (hy.flip w) (ray_reg_aux
    (dens_laws.blend r (hx.tube w) (hy.tube w))
    (time_laws.blend r (hx.tube w) (hy.tube w))
    (impact_laws.blend r (hx.tube w) (hy.tube w)))

theorem ray_price (hp : 0 ≤ p) (hx : RadBand p x) (hy : RadBand p y)
    {a b : ℝ} (px : Price a x) (py : Price b y) :
    Price (a + b - 100 * p) (ray x y) :=
  fun n =>
    ⟨(dens_laws.price hp hx hy px py n).re, (time_laws.price hp hx hy px py n).re,
      fun i => (impact_laws.price hp hx hy px py n i).re⟩

theorem ray_joint {x y : P → Rad}
    (hx : ∀ t ∈ U, RadBand p (x t)) (hy : ∀ t ∈ U, RadBand p (y t))
    (lx : LiftPacket x U) (ly : LiftPacket y U) :
    Trio.Joint (fun t => ray (x t) (y t)) U :=
  (dens_laws.lifts hx hy lx ly).re.pair
    ((time_laws.lifts hx hy lx ly).re.pair (.pi
      (fun i => ((impact_laws.lifts hx hy lx ly).apply i).re)))

theorem ray_arc {x y : K → Rad}
    (hx : ∀ t ∈ delta, RadBand p (x t)) (hy : ∀ t ∈ delta, RadBand p (y t))
    (ax : Arc x) (ay : Arc y) :
    Arc (fun t => ray (x t) (y t)) :=
  fun n =>
    ⟨(dens_laws.arc hx hy ax ay n).re, (time_laws.arc hx hy ax ay n).re,
      fun i => (impact_laws.arc hx hy ax ay n i).re⟩

/-! ## Action of moments -/

def c₁ : Trio →ₗ[K] (KS2 → KC) where
  toFun Y n := Y.first n
  map_add' _ _ := by funext; simp
  map_smul' _ _ := by funext; simp [KC.smul_def]

def c₂ : Trio →ₗ[K] (KS2 → KC) where
  toFun Y n := Y.second n
  map_add' _ _ := by funext; simp
  map_smul' _ _ := by funext; simp [KC.smul_def]

def c₃ : Trio →ₗ[K] (KS2 → Fin 3 → KC) where
  toFun Y n i := Y.third n i
  map_add' _ _ := by funext; simp
  map_smul' _ _ := by funext; simp [KC.smul_def]

theorem apply_eq (Y : Trio) (x : Rad) :
    Y.applyRad x = mADens (c₁ Y) x + mATime (c₂ Y) x + mAImpact (c₃ Y) x := rfl

theorem r₁ (hy : Y.Good p) : RegularZ p (c₁ Y) Set.univ := hy.first.reg.ofK
theorem r₂ (hy : Y.Good p) : RegularZ p (c₂ Y) Set.univ := hy.second.reg.ofK
theorem r₃ (hy : Y.Good p) : RegularZ p (c₃ Y) Set.univ :=
  .pi fun i => (hy.third.apply i).ofK

theorem s₁ (hy : Y.Good p) : SmoothZ (c₁ Y) Set.univ := (r₁ hy).smoothZ
theorem s₂ (hy : Y.Good p) : SmoothZ (c₂ Y) Set.univ := (r₂ hy).smoothZ
theorem s₃ (hy : Y.Good p) : SmoothZ (c₃ Y) Set.univ := (r₃ hy).smoothZ

theorem apply_zero (Y : Trio) : Y.applyRad 0 = 0 := by
  have aux (v : Sp → Sp) (w : KS2 → KC) : momAct v w 0 = 0 := by
    funext z
    change momAct v w (fun _ => 0) z = 0
    simp [momAct]
  rw [apply_eq, mATime, mAImpact]
  simp only [aux, add_zero, Finset.sum_const_zero]
  funext z
  simp [mADens]

theorem apply_scalar (f : KS2 → K) (x : Rad) :
    (Trio.scalar f).applyRad x = mADens (fun n => f n) x := by
  have aux (v : Sp → Sp) : momAct v (fun _ => 0) x = 0 := by
    funext z
    simp [momAct]
  simp [Trio.applyRad, mATime, mAImpact, aux]

theorem apply_linear (hy : Y.Good p) : CLinOn RadNice (Y.applyRad) where
  zero := apply_zero Y
  combo hx hz a b := by
    simp only [apply_eq, (dens_laws.act_lin (s₁ hy)).combo hx hz,
      (time_laws.act_lin (s₂ hy)).combo hx hz, (impact_laws.act_lin (s₃ hy)).combo hx hz,
      smul_add]
    rw [add_add_add_comm (a • mADens _ _), add_add_add_comm]

theorem apply_add (hy : Y.Good p) (hz : Z.Good q) (hx : RadNice x) :
    (Y + Z).applyRad x = Y.applyRad x + Z.applyRad x := by
  simp only [apply_eq, map_add, (dens_laws.weight_lin hx).add (s₁ hy) (s₁ hz),
    (time_laws.weight_lin hx).add (s₂ hy) (s₂ hz),
    (impact_laws.weight_lin hx).add (s₃ hy) (s₃ hz)]
  rw [add_add_add_comm (mADens _ _), add_add_add_comm]

theorem apply_smul (hy : Y.Good p) (hx : RadNice x) (a : K) :
    (a • Y).applyRad x = a • Y.applyRad x := by
  simp only [apply_eq, map_smul, (dens_laws.weight_lin hx).smulK (s₁ hy),
    (time_laws.weight_lin hx).smulK (s₂ hy), (impact_laws.weight_lin hx).smulK (s₃ hy),
    smul_add]

theorem re_integral {A : Type} (μ : MeasureZ A) (f : A → KC) :
    (integralZ μ f).re = ∫ᶻ x, (f x).re ∂μ :=
  map_integralZ μ f (show KC →ₗ[K] K from
    { toFun := KC.re, map_add' := by simp, map_smul' := by simp })

theorem apply_dual (hy : Y.Good p) (hx : RadNice x) (hz : RadNice z) :
    (kip2 z (Y.applyRad x)).re = Y.pair (ray x z) := by
  rw [apply_eq, kip2_add_right, kip2_add_right,
    dens_laws.dual (s₁ hy) hx hz, time_laws.dual (s₂ hy) hx hz,
    impact_laws.dual (s₃ hy) hx hz,
    ← integralZ_add, ← integralZ_add, re_integral, Trio.pair]
  refine congrArg (integralZ kProb2) (funext fun n => ?_)
  simp [c₁, c₂, c₃, dotProduct, KC.re_sum, ray, Trio.first, Trio.second, Trio.third]

theorem apply_price (hp : 0 ≤ p) (hy : Y.Good p) (hx : RadBand p x)
    {a b : ℝ} (py : Price a Y) (px : Price b x) :
    Price (a + b - 100 * p) (Y.applyRad x) := by
  have h₁ := dens_laws.act_price hp (r₁ hy) hx (fun n => (py n).1.ofK) px
  have h₂ := time_laws.act_price hp (r₂ hy) hx (fun n => (py n).2.1.ofK) px
  have h₃ := impact_laws.act_price hp (r₃ hy) hx (fun n i => ((py n).2.2 i).ofK) px
  exact (h₁.add h₂).add h₃

theorem apply_joint {Y : P → Trio} {x : P → Rad}
    (hy : ∀ t ∈ U, (Y t).Good p) (hx : ∀ t ∈ U, RadBand p (x t))
    (ly : Trio.Joint Y U) (lx : LiftPacket x U) :
    LiftPacket (fun t => (Y t).applyRad (x t)) U := by
  have h₁ := dens_laws.act_lifts (fun t h => r₁ (hy t h)) hx ly.fst.ofK lx
  have h₂ := time_laws.act_lifts (fun t h => r₂ (hy t h)) hx ly.snd.fst.ofK lx
  have l₃ : LiftPacket (fun t => c₃ (Y t)) U :=
    LiftsOn.pi fun i => (ly.snd.snd.apply i).ofK
  have h₃ := impact_laws.act_lifts (fun t h => r₃ (hy t h)) hx l₃ lx
  exact (h₁.add h₂).add h₃

theorem apply_arc {Y : K → Trio} {x : K → Rad}
    (hy : ∀ t ∈ delta, (Y t).Good p) (hx : ∀ t ∈ delta, RadBand p (x t))
    (ay : Arc Y) (ax : Arc x) :
    Arc (fun t => (Y t).applyRad (x t)) := by
  have h₁ := dens_laws.act_arc (fun t h => r₁ (hy t h)) hx (fun n => (ay n).1.ofK) ax
  have h₂ := time_laws.act_arc (fun t h => r₂ (hy t h)) hx (fun n => (ay n).2.1.ofK) ax
  have h₃ := impact_laws.act_arc (fun t h => r₃ (hy t h)) hx
    (fun n i => ((ay n).2.2 i).ofK) ax
  exact fun z => ((h₁ z).add (h₂ z)).add (h₃ z)

theorem apply_tube (hy : Y.Good p) {s : RayRow} (hs : RowGood p s) (hx : Tube p s x) :
    Tube p s (Y.applyRad x) :=
  ((dens_laws.act_tube hs (r₁ hy) hx).add (time_laws.act_tube hs (r₂ hy) hx)).add
    (impact_laws.act_tube hs (r₃ hy) hx)

theorem apply_flip (hy : Y.Good p) (hx : RadNice x) :
    rflip (Y.applyRad x) = Y.applyRad (rflip x) := by
  have m := act_transport hx
  rw [apply_eq, apply_eq, rflip_linear.map_add, rflip_linear.map_add,
    ← m.dens_rflip (s₁ hy), ← m.time_rflip (s₂ hy), ← m.impact_rflip (s₃ hy)]
  simp [c₁, c₂, c₃, hy.first.even, hy.second.even, hy.odd]
  congr 1
  funext n i
  simp

theorem apply_act (hy : Y.Good p) (hx : RadNice x) (r : KS3) (b : KC) :
    (Y.act r).applyRad (b • rspin r x) = b • rspin r (Y.applyRad x) := by
  have hw := hy.weaken (le_max_right 0 p)
  rw [(apply_linear (hw.act (le_max_left ..) r)).smul (spin_nice hx r)]
  have m := act_transport hx
  have e : c₃ (Y.act r) = rotField r (c₃ Y) := by
    funext n i
    simp [c₃, rotField, rotVec, Trio.act, Matrix.mulVec, dotProduct, KC.smul_def, KC.ofK_sum]
  rw [apply_eq, apply_eq, (rspin_linear r).map_add, (rspin_linear r).map_add,
    ← m.dens_rspin (s₁ hy), ← m.time_rspin (s₂ hy), ← m.impact_rspin (s₃ hy), e]
  rfl

theorem apply_shift (hy : Y.Good p) (hx : RadNice x) (t : K) :
    Y.applyRad (rshift t x) = rshift t ((Y + t • Trio.scalar Y.second).applyRad x) := by
  have m := act_transport hx
  have g := Trio.good_scalar hy.second
  rw [apply_add hy (g.smul t) hx, apply_smul g hx t, apply_scalar, apply_eq, apply_eq,
    m.dens_rshift (s₁ hy), m.time_rshift (s₂ hy), m.impact_rshift (s₃ hy),
    ← (rshift_linear t).map_add, ← (rshift_linear t).map_add, ← add_assoc,
    add_right_comm]
  rfl

theorem apply_dil (hy : Y.Good p) (hx : RadNice x) {a : K} (ha : Price 100 (a - 1)) :
    Y.applyRad (amplify a x) =
      amplify a ((Trio.mk (a⁻¹ • Y.first) Y.second Y.third).applyRad x) := by
  have m := act_transport hx
  have pos := pos_dil ha
  have e : c₁ (Trio.mk (a⁻¹ • Y.first) Y.second Y.third) = a⁻¹ • c₁ Y :=
    c₁.map_smul _ Y
  rw [amplify, amplify, (apply_linear hy).smulK (motion_nice (dil_motion ha) hx),
    apply_eq, apply_eq, m.dens_rdil (s₁ hy) pos, m.time_rdil (s₂ hy) pos,
    m.impact_rdil (s₃ hy) pos, e, (dens_laws.weight_lin hx).smulK (s₁ hy),
    (rdil_linear a).map_add, (rdil_linear a).map_add, map_smulK (rdil_linear a)]
  rfl

end

variable {P R : Type} [Reps P R] {U : Set P} {X Y Z : Sheaf} {l l' : K}
variable {p q r : ℝ} {C : Canopy} {e : Bool}

/-! ## Polarized moments and carrier summation -/

def weight (l : K) (X Y : Sheaf) (w : Word) : Trio :=
  l ^ satDeg w • ray (X w) (Y w)

/-- Real polarization in two inputs. -/
def moments (l : K) (X Y : Sheaf) : Trio :=
  Trio.integral gridZ (weight l X Y)

theorem bud_eq (l : K) (X : Sheaf) : budTrio l X = moments l X X := by
  unfold moments budTrio
  apply Trio.ext
  · funext n; rw [Trio.integral_first]; rfl
  · funext n; rw [Trio.integral_second]; rfl
  · funext n i; rw [Trio.integral_third, integralZ_apply]; rfl

theorem weight_joint {w : P → Word} {l : P → K} {X Y : P → Sheaf}
    (hx : ∀ t ∈ U, (X t).Plain) (hy : ∀ t ∈ U, (Y t).Plain)
    (hw : ∀ t ∈ U, IntWord (w t)) (lw : LiftsOn w U) (ll : LiftsOn l U)
    (lx : Sheaf.Joint X U) (ly : Sheaf.Joint Y U) :
    Trio.Joint (fun t => weight (l t) (X t) (Y t) (w t)) U := by
  have lp := liftsOn_pow_satDeg.comp (ll.pair lw) (fun t ht => hw t ht)
  have lr := ray_joint (fun t h => (hx t h).band (w t)) (fun t h => (hy t h).band (w t))
    (lx.atWord lw hw) (ly.atWord lw hw)
  exact (lp.comp (f := Prod.fst) (by zmove) (fun _ h => h)).smul lr

theorem weight_crop (l : K) (hx : X.Plain) (hy : Y.Plain) {w : Word} (hw : ¬Short w) :
    weight l X Y w = 0 := by
  have h : X w = 0 := by_contradiction fun h => hw (hx.short h)
  rw [weight, h, ray_zero_left (hy.band w).nice, smul_zero]

theorem weight_lifts (l : K) (hx : X.Plain) (hy : Y.Plain) :
    Trio.Joint (weight l X Y) {w | IntWord w} :=
  weight_joint (fun _ _ => hx) (fun _ _ => hy) (fun _ h => h) (by zmove) (.const l)
    hx.lifts.joint hy.lifts.joint

theorem weight_lifts' (l : K) (hx : X.Plain) (hy : Y.Plain) :
    Trio.Joint (weight l X Y) readZ.set :=
  (weight_lifts l hx hy).mono (fun _ h => int_readZ h)

theorem moments_read (l : K) (hx : X.Plain) (hy : Y.Plain) :
    moments l X Y = Trio.integral readZ (weight l X Y) := by
  funext n
  apply gridZ_eq_readZ
  · zmove [weight_lifts l hx hy]; zside
  · intro w _
    contrapose!
    intro hw
    rw [weight_crop l hx hy hw]
    rfl

theorem moments_pair (l : K) (hx : X.Plain) (hy : Y.Plain) {A : Trio} (ha : Lifts A) :
    A.pair (moments l X Y) = ∫ᶻ w, A.pair (weight l X Y w) ∂gridZ := by
  rw [moments_read l hx hy, Trio.pair_integral ha (weight_lifts' l hx hy)]
  symm
  refine gridZ_eq_readZ (Trio.pair_joint ?_ (weight_lifts l hx hy)) ?_
  · zmove [ha]; zside
  · intro w _
    contrapose!
    intro hw
    rw [weight_crop l hx hy hw, Trio.pair_zero]

theorem moments_reg (l : K) (hx : X.Plain) (hy : Y.Plain) :
    RegularZ 20 (moments l X Y) Set.univ := by
  rw [moments_read l hx hy]
  refine Trio.reg_integral (weight_lifts' l hx hy) (fun w _ => ?_)
  have h := ray_reg (by norm_num) (hx.band w) (hy.band w)
  norm_num at h
  exact (RegularZ.const (l ^ satDeg w)).smul h

theorem moments_good (l : K) (hc : C.Firm e p) (hx : X.Tight C e p) (hy : Y.Tight C e p) :
    (moments l X Y).Good p := by
  have x := hx.plain hc.ready
  have y := hy.plain hc.ready
  rw [moments_read l x y]
  exact Trio.good_integral (weight_lifts' l x y)
    (fun w _ => (ray_tight hc hx hy w).smul (l ^ satDeg w))

theorem moments_joint {l : P → K} {X Y : P → Sheaf}
    (hx : ∀ t ∈ U, (X t).Plain) (hy : ∀ t ∈ U, (Y t).Plain)
    (ll : LiftsOn l U) (lx : Sheaf.Joint X U) (ly : Sheaf.Joint Y U) :
    Trio.Joint (fun t => moments (l t) (X t) (Y t)) U := by
  suffices Trio.Joint (fun t => Trio.integral readZ (weight (l t) (X t) (Y t))) U from
    this.congr fun t h => congrFun (moments_read _ (hx _ h) (hy _ h)).symm t.2
  have hw : Trio.Joint (fun p : P × Word => weight (l p.1) (X p.1) (Y p.1) p.2)
      {p | p.1 ∈ U ∧ IntWord p.2} :=
    weight_joint (fun p h => hx _ h.1) (fun p h => hy _ h.1) (fun p h => h.2)
      (by zmove) (first_arg ll)
      (lx.compJ (by zmove) (fun p h => h.1)) (ly.compJ (by zmove) (fun p h => h.1))
  unfold Trio.Joint Trio.integral
  apply GenericAPI.FubiniTheory.integralZ_finite
  exact hw.comp (f := fun p : (P × KS2) × Word => ((p.1.1, p.2), p.1.2)) (by zmove)
    (fun p h => ⟨h.1, int_readZ h.2⟩)

theorem moments_arc {l : K → K} {X Y : K → Sheaf}
    (hx : ∀ t ∈ delta, (X t).Plain) (hy : ∀ t ∈ delta, (Y t).Plain)
    (al : Arc l) (ax : Arc X) (ay : Arc Y) :
    Arc (fun t => moments (l t) (X t) (Y t)) := by
  suffices Arc (fun t => Trio.integral readZ (weight (l t) (X t) (Y t))) from
    this.congr fun t h => (moments_read _ (hx t h) (hy t h)).symm
  intro n
  apply arc_integralZ_finite
  · intro w _
    exact (al.pow (satDeg w)).smul (ray_arc (fun t h => (hx t h).band w)
      (fun t h => (hy t h).band w) (ax w) (ay w) n)
  · intro t h
    zmove [weight_lifts' (l t) (hx t h) (hy t h)]; zside

theorem price_read {A B : Type} [AddCommGroup A] [Module K A]
    [Prices A] [Arcs A] [Cart A] [Reps A B] [AddCommGroup B]
    [Module ℝ B] [RepsCart A B]
    {f : Word → A} (hf : LiftsOn f readZ.set) (pf : ∀ w ∈ readZ.set, Price p (f w)) :
    Price p (integralZ readZ f) := by
  simpa using price_integralZ_finite mass_readZ hf pf

theorem low_pow {n m : ℕ} (hn : n ≤ m) (hp : p ≤ 0) (pl : Price p l) :
    Price (m * p) (l ^ n) :=
  (pl.pow n).mono (mul_le_mul_of_nonpos_right (by exact_mod_cast hn) hp)

theorem moments_price (hx : X.Plain) (hy : Y.Plain)
    (hp : p ≤ 0) (pl : Price p l) (px : Price q X) (py : Price r Y) :
    Price (2 * p + q + r - 1000) (moments l X Y) := by
  rw [moments_read l hx hy]
  intro n
  refine price_read ?_ (fun w _ => ?_)
  · zmove [weight_lifts' l hx hy]; zside
  · have b := low_pow (satDeg_le w) hp pl
    push_cast at b
    exact ((b.smul (ray_price (by norm_num) (hx.band w) (hy.band w)
      (px w) (py w))).mono (by linarith) : Price (2*p + q + r - 1000) _) n

theorem moments_price_l (hx : X.Plain) (hp : p ≤ 0) (pl : Price p l)
    (pl' : Price p l') (dl : Price r (l - l')) (px : Price p X) :
    Price (3 * p + r - 1000) (moments l X X - moments l' X X) := by
  rw [moments_read _ hx hx, moments_read _ hx hx, ← Trio.integral_sub]
  intro n
  refine price_read ?_ (fun w _ => ?_)
  · simp only [Pi.sub_apply]
    zmove [weight_lifts' l hx hx, weight_lifts' l' hx hx]
    all_goals zside
  · simp only [weight, ← sub_smul, Pi.smul_apply]
    have d : Price (p + r) (l ^ satDeg w - l' ^ satDeg w) := by
      have := satDeg_le w
      interval_cases satDeg w
      · simp only [pow_zero, sub_self]; exact .zero
      · simp only [pow_one]; exact dl.mono (by linarith)
      · rw [sq_sub_sq]
        exact (pl.add pl').mul dl
    exact (d.smul (ray_price (by norm_num) (hx.band w) (hx.band w)
      (px w) (px w) n)).mono (by linarith)

theorem moments_symm (l : K) (hx : X.Plain) (hy : Y.Plain) :
    moments l X Y = moments l Y X :=
  congrArg (Trio.integral gridZ) (funext fun w => by
    rw [weight, weight, ray_symm (hx.band w).nice (hy.band w).nice])

theorem moments_add (l : K) (hx : X.Plain) (hy : Y.Plain) (hz : Z.Plain) :
    moments l (X + Y) Z = moments l X Z + moments l Y Z := by
  unfold moments weight
  rw [← Trio.integral_add]
  refine congrArg _ (funext fun w => ?_)
  rw [Pi.add_apply, ray_add (hx.band w).nice (hy.band w).nice (hz.band w).nice, smul_add]

theorem moments_smul (l c : K) (hx : X.Plain) (hy : Y.Plain) :
    moments l (c • X) Y = c • moments l X Y := by
  unfold moments weight
  rw [← Trio.integral_smul]
  refine congrArg _ (funext fun w => ?_)
  rw [Pi.smul_apply, ray_smul (hx.band w).nice (hy.band w).nice, smul_comm]

theorem moments_sub (l : K) (hx : X.Plain) (hy : Y.Plain) (hz : Z.Plain) :
    moments l (X - Y) Z = moments l X Z - moments l Y Z := by
  rw [eq_sub_iff_add_eq, ← moments_add l (hx.sub hy) hy hz, sub_add_cancel]

theorem bud_scale (l a : K) (hx : X.Plain) :
    budTrio l (a • X) = a ^ 2 • budTrio l X := by
  rw [bud_eq, bud_eq, moments_smul l a hx (hx.smul _),
    moments_symm l hx (hx.smul _), moments_smul l a hx hx, sq, mul_smul]

theorem bud_inflate (l a : K) (hx : X.Plain) :
    budTrio l (X.inflate a) = budTrio (l * a^2) X := by
  rw [bud_eq, bud_eq]
  refine congrArg (Trio.integral gridZ) (funext fun w => ?_)
  rw [weight, weight, Sheaf.inflate, ray_scale (hx.band w).nice,
    mul_pow, mul_smul, pow_right_comm a]

theorem bud_act (l : K) (hx : X.Plain) (r : KS3) (α : Word) :
    budTrio l (X.act r α) = (budTrio l X).act r := by
  rw [bud_eq, bud_eq, moments, moments, Trio.act_integral]
  refine congrArg _ (funext fun w => ?_)
  have x := (hx.band w).nice
  have y := spin_nice x r
  rw [weight, weight, Sheaf.act, ray_phase y y, ray_spin x x, Trio.act_smul]

theorem bud_map (l : K) (X Y : Sheaf) (n : KS2) (F : Trio.Fiber →ₗ[K] Trio.Fiber)
    (m : ∀ w, ray (Y w) (Y w) n = F (ray (X w) (X w) n)) :
    budTrio l Y n = F (budTrio l X n) := by
  rw [bud_eq, bud_eq, moments, moments, Trio.integral, Trio.integral, map_integralZ]
  simp only [weight, Pi.smul_apply, m, map_smul]

theorem bud_shift (l t : K) (hx : X.Plain) :
    budTrio l (X.shift t) = budTrio l X + t • Trio.mk 0 (budρ l X) 0 := by
  let F : Trio.Fiber →ₗ[K] Trio.Fiber := {
    toFun := fun u => u + t • (0, u.1, 0)
    map_add' := fun x y => by
      rw [add_add_add_comm x _ y, ← smul_add]
      simp
    map_smul' := fun a x => by
      rw [RingHom.id_apply, smul_add, smul_comm a t]
      simp }
  exact funext fun n => bud_map l X _ n F
    (fun w => congrFun (ray_shift (hx.band w).nice (hx.band w).nice t) n)

theorem bud_dil (l : K) (hx : X.Plain) {a : K} (ha : Price 100 (a - 1)) :
    budTrio l (X.dil a) = Trio.mk (budρ l X) (a • budTime l X) (a • budImpact l X) := by
  let F : Trio.Fiber →ₗ[K] Trio.Fiber := {
    toFun := fun u => (u.1, a • u.2)
    map_add' := fun x y => by simp
    map_smul' := fun b x => by simp [smul_comm a b] }
  exact funext fun n => bud_map l X _ n F
    (fun w => congrFun (ray_dil (hx.band w).nice ha) n)

theorem bud_tangent (l : K) (hx : X.Plain) : (budTrio l X).Tangent := by
  intro n
  let F : Trio.Fiber →ₗ[K] K := {
    toFun := fun u => n.1 ⬝ᵥ u.2.2
    map_add' := fun _ _ => dotProduct_add ..
    map_smul' := fun _ _ => dotProduct_smul .. }
  have z (w : Word) : F (ray (X w) (X w) n) = 0 :=
    ray_tangent (hx.band w).nice (hx.band w).nice n
  change F (budTrio l X n) = 0
  rw [bud_eq, moments, Trio.integral, map_integralZ]
  simp only [weight, Pi.smul_apply, map_smul, z, smul_zero, integralZ_zero]

theorem bud_lifts (l : K) (hx : X.Plain) : Lifts (budTrio l X) := by
  rw [bud_eq]
  exact (moments_reg l hx hx).liftsOn

theorem bud_price (hx : X.Plain) (hp : p ≤ 0) (pl : Price p l) (px : Price q X) :
    Price (2 * p + 2 * q - Single.fee) (budTrio l X) := by
  rw [bud_eq]
  exact (moments_price hx hx hp pl px px).mono (by unfold Single.fee; linarith)

theorem bud_price_sub (hx : X.Plain) (hy : Y.Plain) (hp : p ≤ 0)
    (pl : Price p l) (pl' : Price p l') (px : Price p X) (py : Price p Y)
    (dl : Price r (l - l')) (dx : Price r (X - Y)) :
    Price (3 * p + r - Single.fee) (budTrio l X - budTrio l' Y) := by
  rw [bud_eq, bud_eq]
  refine Price.mono (Price.sub_trans (moments_price_l hx hp pl pl' dl px) ?_)
    (by unfold Single.fee; linarith)
  refine Price.sub_trans (b := moments l' Y X) ?_ ?_
  · rw [← moments_sub _ hx hy hx]
    exact (moments_price (hx.sub hy) hx hp pl' dx px).mono (by linarith)
  · rw [moments_symm _ hy hx, ← moments_sub _ hx hy hy]
    exact (moments_price (hx.sub hy) hy hp pl' dx py).mono (by linarith)

theorem bud_joint {l : P → K} {X : P → Sheaf}
    (hx : ∀ t ∈ U, (X t).Plain) (ll : LiftsOn l U) (lx : Sheaf.Joint X U) :
    Trio.Joint (fun t => budTrio (l t) (X t)) U := by
  simp only [bud_eq]
  exact moments_joint hx hx ll lx lx

theorem bud_arc {l : K → K} {X : K → Sheaf}
    (hx : ∀ t ∈ delta, (X t).Plain) (al : Arc l) (ax : Arc X) :
    Arc (fun t => budTrio (l t) (X t)) := by
  simp only [bud_eq]
  exact moments_arc hx hx al ax ax

/-! ## Mass is testing against the constant density coefficient -/

theorem one_good (p : ℝ) : (Trio.scalar 1).Good p :=
  Trio.good_scalar ⟨fun _ => rfl, .const _⟩

theorem apply_one (x : Rad) : (Trio.scalar 1).applyRad x = mADens 1 x := by
  rw [apply_scalar]
  simp
  rfl

theorem one_lifts : Lifts (Trio.scalar 1) := (one_good 0).lifts

theorem mass (l : K) (hx : X.Plain) :
    budMass l X = (Trio.scalar 1).pair (budTrio l X) := by
  rw [bud_eq, moments_pair l hx hx one_lifts]
  refine congrArg (integralZ gridZ) (funext fun w => ?_)
  have x := (hx.band w).nice
  rw [weight, Trio.pair_smul, ← apply_dual (one_good 0) x x, apply_one]
  rfl

theorem act_one (r : KS3) : (Trio.scalar 1).act r = Trio.scalar 1 := by
  apply Trio.ext
  · rfl
  · rfl
  · funext n
    simp [Trio.act]

theorem bud_good (l : K) (hc : C.Firm e p) (hx : X.Tight C e p) :
    (budTrio l X).Good p := by
  rw [bud_eq]
  exact moments_good l hc hx hx

theorem moments_api : Single.Moments where
  mass_eq l _ hx := by
    rw [mass l hx, Trio.scalar_pair]
    simp [budTrio_first]
  tight hc l _ hx := bud_good l hc hx
  fits hc l hl X hx := by
    by_cases hz : l = 0
    · have e : budTrio l X.unsat = budTrio l X := by
        rw [Sheaf.unsat_eq, hz]
        change budTrio 0 (X.inflate 0) = _
        simpa using bud_inflate 0 0 (hx.plain hc.buffered)
      rw [← e]
      exact bud_good l hc.firmDrop hx.unsat
    · exact bud_good l (hc.wide hc.tier (hl hz)) (hx.tight (hl hz))
  tangent l _ hx := bud_tangent l hx
  reg l _ hx := by
    rw [bud_eq]
    exact (moments_reg l hx hx).weaken (by norm_num [Single.fee])
  zero l := by
    have z : budTrio l 0 = 0 := by simpa using bud_scale l 0 .zero
    exact ⟨z, by rw [mass _ .zero, z, Trio.pair_zero]⟩
  price hx _ _ hp := bud_price hx hp
  price_sub hx hy _ _ hp := bud_price_sub hx hy hp
  arc := bud_arc
  joint := bud_joint
  mass_price hx _ _ hp pl px := by
    rw [mass _ hx]
    have p : Price 0 (Trio.scalar 1) := fun _ => ⟨.one, .zero, .zero⟩
    simpa using Trio.pair_price one_lifts (bud_lifts _ hx) p (bud_price hx hp pl px)
  mass_arc hx al ax :=
    (Trio.pair_arc (fun _ _ => one_lifts) (fun t h => bud_lifts _ (hx t h))
      (by zmove) (bud_arc hx al ax)).congr
      (fun t h => (mass _ (hx t h)).symm)
  mass_joint hx ll lx :=
    (Trio.pair_joint (Y := fun _ => Trio.scalar 1)
      (by zmove [one_lifts]; zside) (bud_joint hx ll lx)).congr
      (fun t h => (mass _ (hx t h)).symm)
  smul a l _ hx := bud_scale l a hx
  inflate a l _ hx := bud_inflate l a hx
  act _ _ l _ hx := bud_act l hx _ _
  shift _ l _ hx := bud_shift l _ hx
  dil ha l _ hx := bud_dil l hx ha
  mass_smul a l _ hx := by
    rw [mass l (hx.smul a), mass l hx, bud_scale l a hx, Trio.pair_smul]
  mass_inflate a l _ hx := by
    rw [mass l (hx.inflate a), mass _ hx, bud_inflate l a hx]
  mass_act r α l _ hx := by
    have e := Trio.act_pair r one_lifts (bud_lifts l hx)
    rw [act_one] at e
    rw [mass l (hx.act r α), mass l hx, bud_act l hx, e]
  mass_shift ht l _ hx := by
    rw [mass l ((shift ht).plain hx), mass l hx, bud_shift _ _ hx,
      Trio.scalar_pair, Trio.scalar_pair]
    simp
  mass_dil ha l _ hx := by
    rw [mass l ((dil ha).plain hx), mass l hx, bud_dil _ hx ha,
      Trio.scalar_pair, Trio.scalar_pair]
    rfl

/-! ## The variational identity -/

theorem diagonal (Q : Sheaf → Sheaf → K)
    (sym : ∀ {x y : Sheaf}, x.Plain → y.Plain → Q x y = Q y x)
    (sub : ∀ {x y z : Sheaf}, x.Plain → y.Plain → z.Plain → Q (x-y) z = Q x z - Q y z)
    (scale : ∀ a : K, ∀ {x y : Sheaf}, x.Plain → y.Plain → Q (a • x) y = a * Q x y)
    (arc : ∀ {x y : K → Sheaf}, (∀ t ∈ delta, (x t).Plain) → (∀ t ∈ delta, (y t).Plain) →
      Arc x → Arc y → Arc (fun t => Q (x t) (y t)))
    {x : K → Sheaf} (hx : ∀ t ∈ delta, (x t).Plain) (ax : Arc x) :
    HasDifZ (fun t => Q (x t) (x t)) 0 1 (2 * Q (difZ x 0 1) (x 0)) := by
  have h0 := hx 0 zero_mem_delta
  have ⟨ay, hy⟩ := secant Sheaf.solid_plain ax hx
  have ag := (arc hy hx ay ax).add (arc hy (fun _ _ => h0) ay (const_arc _))
  rw [two_mul, ← slopeZ_zero]
  refine hasDif_of_slope (g := fun t => Q (shiftZ x t) (x t) + Q (shiftZ x t) (x 0)) ag
    (fun t h => ?_)
  have X := hx t h
  have Y := hy t h
  rw [mul_add, ← scale t Y X, ← scale t Y h0, smul_shiftZ, sub X h0 X, sub X h0 h0,
    sym h0 X, sub_add_sub_cancel]

variable {A : Trio}

theorem bend_pair (l : K) (ha : A.Good p) (hx : X.Plain) (hy : Y.Plain) :
    budPair l (A.bend X) Y = 2 * A.pair (moments l X Y) := by
  rw [moments_pair l hx hy ha.lifts, budPair_comm, ← integralZ_const_mul]
  refine congrArg (integralZ gridZ) (funext fun w => ?_)
  rw [weight, Trio.pair_smul, Trio.bend, apply_dual ha (hx.band w).nice (hy.band w).nice,
    mul_left_comm]

theorem bend_grad (l : K) (ha : A.Good p) {X : K → Sheaf}
    (hx : ∀ t ∈ delta, (X t).Plain) (ax : Arc X) :
    HasDifZ (fun t => A.pair (budTrio l (X t))) 0 1
      (budPair l (A.bend (X 0)) (difZ X 0 1)) := by
  have x := hx 0 zero_mem_delta
  have y := Sheaf.solid_plain.dif ax hx zero_mem_delta
  rw [bend_pair l ha x y, moments_symm l x y]
  simp only [bud_eq]
  refine diagonal (fun x y => A.pair (moments l x y)) ?_ ?_ ?_ ?_ hx ax
  · intro x y h g; rw [moments_symm l h g]
  · intro x y z h g k; rw [moments_sub l h g k, Trio.pair_sub]
  · intro c x y h g; rw [moments_smul l c h g, Trio.pair_smul]
  · exact fun h g a b => Trio.pair_arc (fun _ _ => ha.lifts)
      (fun t k => (moments_reg l (h t k) (g t k)).liftsOn)
      (by zmove) (moments_arc h g (.const l) a b)

/-! ## Width of bend -/

theorem bend_joint {A : P → Trio} {X : P → Sheaf}
    (ha : ∀ t ∈ U, (A t).Good p) (hx : ∀ t ∈ U, (X t).Plain)
    (la : Trio.Joint A U) (lx : Sheaf.Joint X U) :
    Sheaf.Joint (fun t => (A t).bend (X t)) U := by
  have l : Trio.Joint (fun t : P × Word => A t.1) {t | t.1 ∈ U ∧ IntWord t.2} := by
    zmove [la]; zside
  exact joint (apply_joint (fun t h => (ha _ h.1).weaken (le_max_left p 10))
    (fun t h => ((hx _ h.1).band t.2).mono (le_max_right ..)) l lx.uncurryJ)

theorem keeps_apply (ha : A.Good p) : Keeps p (fun _ => A.applyRad) where
  lifts hx := lifts (bend_joint (fun _ _ => ha) (fun _ _ => hx)
    (by zmove [ha.lifts]; zside) hx.lifts.joint)
  linear _ := apply_linear ha
  tube _ _ _ hp _ hs _ hx := apply_tube (ha.weaken hp) hs hx
  flip _ _ hx h := by rw [apply_flip ha hx, h]

theorem bend_price (ha : A.Good p) (hx : X.Plain) (pa : Price q A) (px : Price r X) :
    Price (q + r - max 1 (p / 10) * Single.fee) (A.bend X) := by
  intro w
  have hp : 0 ≤ max 10 p := le_trans (by norm_num) (le_max_left ..)
  refine (apply_price hp (ha.weaken (le_max_right ..))
    ((hx.band w).mono (le_max_left ..)) pa (px w)).mono ?_
  unfold Single.fee
  rcases max_choice 10 p with h | h <;>
    linarith [le_max_left 1 (p/10), le_max_right 1 (p/10)]

theorem bends : Single.Bends where
  tight hc _ ha _ hx := (keeps_apply ha).tight hc le_rfl hx
  fits hc _ ha _ hx := (keeps_apply ha).fits hc le_rfl hx
  price ha _ hx _ _ := bend_price ha hx
  arc {p} _ _ ha hx aa ax w :=
    apply_arc (fun t h => (ha t h).weaken (le_max_left p 10))
      (fun t h => ((hx t h).band w).mono (le_max_right ..)) aa (ax w)
  joint := bend_joint
  scalar f X := funext fun w => apply_scalar f (X w)
  zero A := funext fun _ => apply_zero A
  add_left ha hb _ hx := funext fun w => apply_add ha hb (hx.band w).nice
  smul_left a _ _ ha _ hx := funext fun w => apply_smul ha (hx.band w).nice a
  add_right ha _ _ hx hz :=
    funext fun w => (apply_linear ha).add (hx.band w).nice (hz.band w).nice
  smul_right a _ _ ha _ hx := funext fun w => (apply_linear ha).smulK (hx.band w).nice a
  pair l _ _ ha X Z hx hz := by
    rw [budPair_comm l X, bend_pair l ha hx hz, bend_pair l ha hz hx, moments_symm l hx hz]
  pair_self l _ _ ha _ hx := by rw [bud_eq, bend_pair l ha hx hx]
  grad l _ _ ha _ hx := bend_grad l ha hx
  inflate a _ _ ha _ hx := (keeps_apply ha).inflate a hx
  act r α _ _ ha _ hx := funext fun w => apply_act ha (hx.band w).nice r _
  shift _ _ _ ha _ hx := funext fun w => apply_shift ha (hx.band w).nice _
  dil h _ _ ha _ hx := funext fun w => apply_dil ha (hx.band w).nice h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.TruncAux
