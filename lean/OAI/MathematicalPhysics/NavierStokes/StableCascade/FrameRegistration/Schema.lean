module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Stage
public import OAI.Analysis.Harmonic.SolidHarmonic.Theory
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalRecovery


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.FrameRegistration
open Analysis.AsymptoticField Set Mask
open scoped Matrix Matrix.Norms.Elementwise FastCol FastNormed FastRealJet

abbrev BeatParams (K : Type) := (K × K) × (K × Triple K) × Triple K

structure Sample (T K J : Type) where
  /- reference data, times and fixed operations -/
  t : T
  last : T
  switchWide : T
  age : K
  rise : K → K → K → K
  rise' : K → K → K → K
  reorient : FrameAt K → J → J
  resize : J → J
  drift : Triple K
  H : J
  H' : J
  φ : K
  specimen : J
  Z : Triple K
  Z' : Triple K
  /- run data -/
  k : J
  e : K
  offset : J
  θ : BeatParams K
  TF : Triple K
  TF' : Triple K
  lag : K
  rush : K

section

variable {K : Type} [Field K]

/-- Everywhere-positive size, tangent to `1 + s`. -/
def length (s : K) := 1 + s + s ^ 2

lemma length_ge [LinearOrder K] [IsStrictOrderedRing K] (s : K) :
    3 / 4 ≤ length s := by unfold length; nlinarith [sq_nonneg (s + 1 / 2)]

def viscosity (s : K) := (length s)⁻¹ ^ 2

/-- Duration division. Cut off to keep formulas continuous on bad messages. -/
def period [LinearOrder K] (r : K) := (max (1 + r) (1 / 2))⁻¹

def origin : Sim K := (0, 1, 0)

/-- A path from identity to a moving similarity. Its arguments
are the blending fraction and speed (`χ`, `χ'`), target position
and (translational) velocity. Length and rotation of target
are stationary. Rates here are per slot time, not boosts. -/
def blend (χ χ' : K) (target : Sim K) (v : Triple K) : Sim K × Sim K :=
  (origin + χ • (target - origin), χ' • (target - origin) + (0, 0, χ • v))

end

def patch {T X : Type} [LinearOrder T] (a b t : T) (x y : X) :=
  if a ≤ t ∧ t < b then x else y

namespace Sample

variable {T K J : Type} [Field T] [LinearOrder T] [Field K] [LinearOrder K]
variable [AddCommGroup J] [SMul K J]
variable (s : Sample T K J)

abbrev lam := s.θ.1.1
abbrev beta := s.θ.1.2
abbrev sigma := s.θ.2.1.1
abbrev spin := s.θ.2.1.2

/-! ### Slot clock

During age zero the affine clock excess is switched on at .126,
fully on by .128. In cavity add the clock change determined by rate
messages. Thus during Main (from .13), with `l` the length of F,
the slot speed is

`l^2 * (1 + rush)`.
-/

def l := length s.lam

def step := s.rise 0.126 0.002 s.age
def step' := s.rise' 0.126 0.002 s.age

def gain := s.l ^ 2 - 1
def q := s.gain * s.age + s.beta

def warp := s.step * s.q + s.l ^ 2 * s.lag
def excess := s.step * s.gain + s.step' * s.q + s.l ^ 2 * s.rush

/-! ### Frames

F uses TF translation (registration minus similarity companion).
Cavity drift is held fixed in current time.
M is controlled by beacon sigma with an offset entering at the dark cut.
The boost divisions are intended in Main; for actual kinematics,
no jump in M (offset zero).
-/

def boost := ((s.l⁻¹) ^ 2 * period s.rush) • s.TF'
def F : FrameAt K := (s.spin, s.l, s.TF, s.boost)

def Cpos := (s.age - 1 + s.lag) • s.drift

def after := if 0.145 ≤ s.t then s.e else 0
def similarity := s.sigma + s.after
def m := length s.similarity
def z := s.similarity • s.Z
def z' := s.similarity • s.Z'
def zBoost := period s.rush • s.z'
def M := (s.m, s.z, s.zBoost)

def Ppos := s.TF + s.l • (cay s.spin *ᵥ s.z)
def Pvel := s.TF' + s.l • (cay s.spin *ᵥ s.z')
def P : Sim K := (s.spin, s.l * s.m, s.Ppos)

/-! ### Field data -/

def regular := s.H + s.k + s.warp • s.H'

def current := s.l • s.reorient s.F s.regular

def wide :=
  s.m⁻¹ • s.reorient (0, s.M) s.current +
    (s.φ * s.after) • s.specimen

def narrow :=
  s.resize s.wide + cut 0.144 s.switchWide s.t s.offset

/-! ### Gears -/

def slotting : SlottingAt K J :=
  cut 0 s.last s.t (s.regular, s.excess, s.warp)

def feed (j : J) : FeedAt K J :=
  Mask.feed s.last s.switchWide s.t s.narrow s.wide s.rush
    (viscosity s.sigma) (viscosity (s.sigma + s.e)) (s.Cpos - s.z)
    j (length (s.sigma + s.e))

def one : K := cut 0 s.last s.t 1

def note : NoteAt K J :=
  (patch 0.129 s.last s.t (s.current, s.F) (0, 0, s.one, 0, 0),
   patch 0.129 s.last s.t s.M (s.one, 0, 0),
   cut 1 s.last s.t (s.Cpos, s.drift))

def landing :=
  blend (s.rise 0.129 0.001 s.age) (s.rise' 0.129 0.001 s.age) s.P s.Pvel

def side :=
  blend (s.rise 0.35 0.05 s.age) (s.rise' 0.35 0.05 s.age)
    (s.spin, s.l, s.TF) s.TF'

def home : Sim K := (0, s.one, 0)

def travel : TravelAt K :=
  (patch 0.129 0.13 s.t s.landing (s.home, 0),
   patch 0.35 1 s.t s.side (s.home, 0),
   patch 0.129 s.last s.t s.P s.home)

def gear (j : J) : GearAt K J :=
  ((s.slotting, s.feed j), (s.note, s.travel))

def print (j : J) : BundleAt K J := Mask.bundle s.t (s.gear j)

end Sample

variable [Scale] [pr : Params]

/-! ### Model -/

/-- Velocity in turned axes, after boost subtraction. First parameter
`r` is inverse normalization radius. -/
def reorient (r : 𝓡) (p : FrameAt 𝓡) (j : FieldsAt) : FieldsAt :=
  VJet.crotate (cay p.1)ᵀ
    (VJet.cscale p.2.1 (VJet.ctranslate (r • p.2.2.1) j) - VJet.cconstant (pr.K 1070) p.2.2.2)

variable [Score] [Registry] [Beacon]

def shoot (x : Input.X) (t : Tm) : Sample Tm 𝓡 FieldsAt where
  t := t
  last := Age.last
  switchWide := Tests.right
  age := cut 0 Age.last t t.col
  rise := cramp
  rise' := Ramp.rise'
  reorient := reorient HarmonicTransfer.Rc⁻¹
  resize := resize
  drift := -HarmonicTransfer.Slot.boost
  H := Score.H t
  H' := Score.H' t
  φ := Tests.φ t
  specimen := Registry.specimen t
  Z := cut 0.102 Age.last t (Registry.Z t)
  Z' := cut 0.102 Age.last t (Registry.Z' t)
  k := x.1 t
  e := x.2.2.2.1
  offset := x.2.2.2.2 t
  θ := Beacon.beat x.1
  TF := cut 0.102 Age.last t (Registry.TF x.1 t)
  TF' := cut 0.102 Age.last t (Registry.TF' x.1 t)
  lag := cut 1 Age.last t (lag x.2.1 t)
  rush := cut 1 Age.last t (x.2.1 (Age.up t))

def foreign (x : Input.X) (t : Tm) :=
  cut 1 Age.last t (Score.J (Age.up t) + x.2.2.1 (Age.up t))

def display (x : Input.X) (t : Tm) : BundleAt 𝓡 FieldsAt :=
  (shoot x t).print (foreign x t)

end StableCascade.FrameRegistration

/-!
## Turning and boosting a velocity

The operation `reorient` of the pose rule (`Schema`), used for both
current and intrinsic velocities. The final section treats this operation
on its own.

* Hardware operation and geometry (real coordinates)
* Compatibility with model. As a bonus this implies raw continuity
  (for oscillation estimates); no separate raw analysis needed.
* Model estimates
* The contribution to the gauge calculation (differential at identity)
-/

namespace StableCascade.FrameRegistration
open Analysis.AsymptoticField Set VJet
open scoped Matrix Matrix.Norms.Elementwise FastCol FastVector FastNormed FastRealJet

variable [pr : Params]

/-- Hardware reorientation of a normalized regular jet.
The argument `r` is inverse normalization radius. -/
def Raw.reorient (r : ℝ) (p : FrameAt ℝ) (j : HighJet) : HighJet :=
  let (ω, l, c, u) := p
  rotate (cay ω)ᵀ
    (scale l (translate (WithLp.toLp 2 (r • c)) j) -
      constantVec (pr.K 1070) u)

omit pr in
private theorem cay_orth' {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ω : Triple K) : (cay ω)ᵀᵀ * (cay ω)ᵀ = 1 := by
  rw [mul_eq_one_comm, Matrix.transpose_transpose, cay_orth]

theorem eval_reorient [HarmTheory] [HarmColAlgebra]
    (r ω l c u j x) :
    (Raw.reorient r (ω, l, c, u) j).eval (r • x) =
      transp (Raw.rot ω)
        (j.eval (r • (WithLp.toLp 2 c + l • Raw.rot ω x)) - WithLp.toLp 2 u) := by
  have sub (j k : HighJet) (y) : (j - k).eval y = j.eval y - k.eval y := map_sub (evalL y) j k
  simp only [Raw.reorient, eval_rotate (cay_orth' _), sub, Matrix.transpose_transpose,
    eval_scale, eval_translate, constantVec, ContinuousLinearMap.comp_apply, eval_constant]
  have e : transp (Raw.rot ω) = matEquiv (cay ω)ᵀ :=
    matEquiv.symm.injective (by simp [Raw.rot])
  rw [e, smul_add, map_smul, smul_comm l r]
  rfl

variable [Scale] [HarmColAlgebra] [HarmColShift]

theorem represents_reorient {r₀ p₀ j₀} {r : 𝓡} {p : FrameAt 𝓡} {j : FieldsAt}
    (hr : Represents r₀ r) (hp : Represents p₀ p) (hj : Represents j₀ j) :
    Represents (fun i => Raw.reorient (r₀ i) (p₀ i) (j₀ i)) (reorient r p j) := by
  unfold Raw.reorient reorient
  exact represents_crotate (fun a b => represents_cay hp.fst b a) ((represents_cscale hp.snd.fst
    (represents_ctranslate (hr.smul hp.snd.snd.fst) hj)).sub (represents_cconstant _ hp.snd.snd.snd))

omit pr [HarmColAlgebra] [HarmColShift] in
/-- If a stationary family of operations respects representatives
then the operation is continuous. -/
private theorem continuous_of_represents {X Y E F : Type}
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Model X (fun _ => E)] [ModelNorm X (fun _ => E)]
    [Model Y (fun _ => F)] [ModelNorm Y (fun _ => F)]
    {f : E → F} (g : X → Y)
    (h : ∀ {x₀ x}, Represents x₀ x → Represents (fun i => f (x₀ i)) (g x)) :
    Continuous f := by
  rw [Metric.continuous_iff]
  simp only [dist_eq_norm_sub]
  intro b ε hε
  by_contra! hn
  obtain ⟨d, hd, hr⟩ := exists_pos_rapid
  choose z hz hbad using fun i => hn (d i) (hd i)
  obtain ⟨a, ha⟩ := (poly_iff_represents (X := X)).mp (PolyGrowth.const b)
  have hr' : Represents z a :=
    ha.congr_rapid (hr.mono (.of_forall fun i => (hz i).le.trans (le_abs_self _)))
  have hsmall := ((h hr').eq_iff (h ha)).mp rfl
  have he : fixed ε = 0 :=
    (represents_fixed ε).zero_iff.mpr (hsmall.mono (.of_forall fun i =>
      (abs_of_pos hε).le.trans (hbad i)))
  simpa [he] using norm_fixed hε.ne'

theorem continuous_reorient (r : ℝ) :
    Continuous (Function.uncurry (Raw.reorient r)) :=
  continuous_of_represents (Function.uncurry (reorient (fixed r)))
    fun h => represents_reorient (represents_fixed r) h.fst h.snd

/-! ## Estimates and gauge -/

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]

section Composition
omit pr [HarmColAlgebra] [HarmColShift]
variable {Y Z W : Type} {Y₀ Z₀ W₀ : ℕ → Type} [Model Y Y₀] [Model Z Z₀] [Model W W₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]
  [NormedAddCommGroup W] [NormedSpace 𝓡 W] {S : Set X} {y : X → Y} {z : X → Z}

lemma reg₂ (f : Y → Z → W)
    (h : Regular (Function.uncurry f)) (a : RegularOn y S) (b : RegularOn z S) :
    RegularOn (fun x => f (y x) (z x)) S :=
  h.after (a.prod b)

lemma jet₂ [ModelVectorSpace (Y × Z) (fun i => Y₀ i × Z₀ i)]
    [ModelVectorSpace W W₀] {x : X} {a b c : ℝ}
    (f : Y → Z → W)
    (hy : JetBound S y x a) (hz : JetBound S z x b)
    (h : ‖y x‖ ≤ a → ‖z x‖ ≤ b →
      JetBound ({u | ‖u‖ ≤ a} ×ˢ {u | ‖u‖ ≤ b}) (Function.uncurry f) (y x, z x) c) :
    JetBound S (fun x => f (y x) (z x)) x c :=
  (h hy.norm hz.norm).comp (f := fun x => (y x, z x)) (hy.map.prod hz.map)

end Composition

theorem regular_reorient (r) : Regular (Function.uncurry (reorient r)) := by
  have hp : Regular (fun z : FrameAt 𝓡 × FieldsAt => z.1) := RegularOn.id.fst
  have hj : Regular (fun z : FrameAt 𝓡 × FieldsAt => z.2) := RegularOn.id.snd
  have hT := reg₂ (fun p j => ctranslate p j) (regular_ctranslate _)
    ((RegularOn.const r).smul hp.snd.snd.fst) hj
  have hS := reg₂ (fun l j => cscale l j) (regular_cscale _) hp.snd.fst hT
  have hC := hp.snd.snd.snd.clm (cconstant (pr.K 1070))
  exact reg₂ (fun Q j => crotate Q j) (regular_crotate _)
    (regular_cay.after hp.fst).transpose (hS.sub hC)

variable {x v : X} {p : X → FrameAt 𝓡} {j : X → FieldsAt}

theorem jet_reorient {S} {B : ℝ} (hB : 1 ≤ B)
    {r : 𝓡} (hr : ‖r‖ ≤ 1) (hp : JetBound S p x 1) (hj : JetBound S j x B) :
    JetBound S (fun x => reorient r (p x) (j x)) x B := by
  have hc := ((JetBound.const r).smul hp.snd.snd.fst).mono (by simpa using hr)
  have hT := jet₂ (fun q k => ctranslate q k) hc hj (c := B)
    fun a b => (cjet_ctranslate (max_le le_rfl a) b).mono (by simp)
  have hS := jet₂ (fun l k => cscale l k) hp.snd.fst hT (c := B)
    fun a b => (cjet_cscale (max_le le_rfl a) b).mono (by simp)
  have hC := hp.snd.snd.snd.clm (cconstant (pr.K 1070))
  have hK := (hS.sub hC).mono (max_le le_rfl (by rw [mul_one]; exact (norm_cconstant _).trans hB))
  exact jet₂ (fun Q k => crotate Q k) (cjet_cay hp.fst).transpose hK
    fun a b => cjet_crotate a b

variable [HarmCol]

omit [HarmColAlgebra] [HarmColShift] in
private theorem diff_eval {y : X → AsymptoticVector3} {dj dy}
    (hj : HasRegularDerivAlongAt x v j dj) (hy : HasRegularDerivAlongAt x v y dy) :
    HasRegularDerivAlongAt x v (fun z => ceval (j z) (y z))
      (ceval dj (y x) + jacobianWithin univ (ceval (j x)) (y x) *ᵥ dy) := by
  have h := (regular_ceval _).regAt (x := (j x, y x)) Filter.univ_mem
  refine ((hj.prod hy).after _ h).of_eq ?_
  rw [show (dj, dy) = (dj, 0) + (0, dy)
    by simp, dirDerivWithin_add_dir, ← h.dirDerivWithin_left, ← h.dirDerivWithin_right, jacobianWithin_mulVec]
  exact congrArg₂ (· + ·) (HasRegularDerivAlongAt.id.clm (cevalL _)).eqn rfl

theorem ceval_reorient (r p j y) :
    ceval (reorient r p j) y =
      (cay p.1)ᵀ *ᵥ
        (ceval j (r • p.2.2.1 + p.2.1 • (cay p.1 *ᵥ y)) - p.2.2.2) := by
  rw [reorient, ceval_crotate (cay_orth' _), Matrix.transpose_transpose, ceval_sub,
    ceval_cconstant, ceval_cscale, ceval_ctranslate]

variable [HarmColRecovery]

theorem reorient_id (r j) : reorient r (0, 1, 0, 0) j = j :=
  ceval_injective _ (funext fun y => by simp [ceval_reorient])

theorem diff_reorient [HarmGauge] {ω l c u dj}
    (hp : HasRegularDerivAlongAt x v p (ω, l, c, u))
      (hj : HasRegularDerivAlongAt x v j dj) (h : p x = (0, 1, 0, 0)) (r) :
    HasRegularDerivAlongAt x v (fun z => reorient r (p z) (j z))
      (dj + l • j x - cgen (l, ω, r • c) (j x) - cconstant (pr.K 1070) u) := by
  have hd := (hp.prod hj).after _ ((regular_reorient r).regAt Filter.univ_mem)
  refine hd.of_eq (ceval_injective _ (funext fun y => ?_))
  have ha := hd.clm (cevalL y)
  change HasRegularDerivAlongAt _ _ (fun z => ceval (reorient r (p z) (j z)) y) _ at ha
  have hR := cda_cay hp.fst
  have hY := ((HasRegularDerivAlongAt.const r).smul hp.snd.snd.fst).add
    (hp.snd.fst.smul (hR.mulVec (HasRegularDerivAlongAt.const y)))
  have hb := hR.transpose.mulVec ((diff_eval hj hY).sub hp.snd.snd.snd)
  simp only [ceval_reorient] at ha
  refine (ha.eqn.symm.trans hb.eqn).trans ?_
  rw [h, ceval_sub, ceval_sub, ceval_add, ceval_smul, ceval_cgen, ceval_cconstant]
  simp only [cay_zero, dcay_at_zero, transpose_crossHat, Matrix.transpose_one, smul_zero,
    one_smul, Matrix.one_mulVec, zero_add, add_zero, sub_zero, Matrix.neg_mulVec, crossHat_mulVec]
  rw [add_comm (r • c)]
  abel

end StableCascade.FrameRegistration

end

end OAI.MathematicalPhysics.NavierStokes
