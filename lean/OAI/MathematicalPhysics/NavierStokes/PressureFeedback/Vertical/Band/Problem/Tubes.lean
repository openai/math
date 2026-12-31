module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Vertical.Band.Algebra
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Principal.Packet
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RunOps


open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.Analysis.NormEstimates
open scoped Hyperfinite MovingDomain

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Vertical.Band

open PressureFeedback Analysis.AsymptoticField Set PolarPhase MovingDomain NonlinearStack Principal
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise Principal.Fast

/-! ## Primitives and tubes -/

namespace Problem

variable [Scale] [par : Params] [Separated par]

/-- Our ledger is a product with constant spatial cap,
so primitive estimates for `Run` apply as is. -/
private def run (r : Problem) : Orr.Run Bus.Space where
  time := r.w.c
  land := MovingDomain.plate (r.w.W ×ˢ univ) {v | ‖r.Ledger.cap r.w.anchor v‖ < 1}

def primitive (r : Problem) (f : Signal) : Signal :=
  fun ξ p => intervalIntegral r.w.anchor p.1 (fun t => f ξ (t, p.2))

variable {r : Problem} {f g : Signal}

private theorem good (r : Problem) : r.run.Good where
  time := r.rig.clock.sheet
  land := by
    have e : r.run.land = r.Ledger.slice r.w.anchor := by
      unfold run MovingDomain.plate Ledger.slice
      dsimp only
      congr 1
      exact Set.ext fun _ => ⟨fun hx => ⟨r.rig.anchor, hx⟩, fun hx => hx.2⟩
    rw [e]
    exact r.ok.slice r.rig.anchor
  ord := r.rig.ord
  diameter t ht u hu := um_trans' (r.rig.short _ hu) (r.rig.short _ ht)
  widths t ht v hv := (r.rig.clock.norm_le ht hv).trans (r.rig.span t ht)

theorem IsAmp.primitive (hf : r.IsAmp f) : r.IsAmp (r.primitive f) := by
  have m {p} (hp : p ∈ r.w.sky) {t} (ht : t ∈ uIcc r.w.anchor p.1) :
      (t, p.2) ∈ r.w.sky := ⟨r.rig.ord.uIcc_subset r.rig.anchor hp.1 ht, hp.2⟩
  refine ⟨?_, ⟨_, fun ξ hx => r.good.prim r.rig.anchor (hf.ledger.choose_spec ξ hx)⟩, ?_, ?_⟩
  · exact NearlyInternalOn.ci (hf.ni.comp (.prod NearlyInternalOn.id.fst.fst
      (.prod NearlyInternalOn.id.snd NearlyInternalOn.id.fst.snd.snd))
      (fun _ hp => ⟨hp.1.1, m hp.1.2 hp.2⟩)) (.const _) NearlyInternalOn.id.snd.fst
  · intro ξ hx p hp i
    simp only [Problem.primitive, Prod.fst_add, add_zero]
    exact intervalIntegral_congr fun t ht => by simpa using hf.cycle ξ hx _ (m hp ht) i
  · intro ξ hx p hp u hu
    simp only [Problem.primitive, Prod.fst_add, add_zero]
    exact intervalIntegral_congr fun t ht => by simpa using hf.gate ξ hx _ (m hp ht) u hu

theorem IsAmp.dirDerivWithin_primitive (hf : r.IsAmp f)
    {ξ} (hx : ξ ∈ r.I) {p} (hp : p ∈ r.w.sky) (v) :
    dirDerivWithin univ (0, v) (r.primitive f ξ) p = r.primitive (Problem.diff v f) ξ p :=
  r.good.prim_place r.rig.anchor hp (hf.filed hx).loan v

/-- Time derivative relation on real times. -/
def Deriv (r : Problem) (f g : Signal) : Prop :=
  ∀ ξ ∈ r.I, ∀ p ∈ r.w.sky, dirDerivWithin univ (1, 0) (f ξ) p = g ξ p

private theorem deriv_primitive (hf : r.IsAmp f) : r.Deriv (r.primitive f) f :=
  fun _ hx _ hp => r.good.prim_tick r.rig.anchor hp (hf.filed hx).loan

/-! Fix a goal point. Our tube follows a smooth real leg
from the anchor to its disk base, then a smooth disk leg. -/

section Legs
open Filter
variable (y : r.Point) {s : 𝓡}

def leg (s : 𝓡) := y.t + cstep (-s) * (r.w.anchor - y.t)
def tail (s : 𝓡) := y.z * (cstep s : 𝓒)

theorem leg_segment (s) : leg y s ∈ uIcc r.w.anchor y.t := by
  rw [uIcc_comm]
  exact (convex_Icc (𝕜 := 𝓡) _ _).add_smul_sub_mem left_mem_uIcc right_mem_uIcc
    ⟨cstep_nonneg (-s), cstep_le_one _⟩

theorem tail_disk (s) : tail y s ∈ MovingDomain.disk := by
  refine MovingDomain.disk_mul y.disk ?_
  rw [cabs_ofReal, abs_of_nonneg (cstep_nonneg _)]
  exact cstep_le_one _

theorem leg_stop (hs : 0 ≤ s) : leg y s = y.t := by
  simp [leg, cstep_zero_of_nonpos (neg_nonpos.mpr hs)]

theorem tail_stop (hs : s ≤ 0) : tail y s = 0 := by simp [tail, cstep_zero_of_nonpos hs]

def path (s : 𝓡) : r.Point :=
  have ht := r.rig.ord.uIcc_subset r.rig.anchor y.time (leg_segment y s)
  ⟨y.port, leg y s, if 0 ≤ s then y.v else 0, tail y s, ht,
    by split; next hs => rw [leg_stop y hs]; exact y.width
       next => exact r.rig.clock.zero ht,
    tail_disk y s⟩

def legDot (s : 𝓡) := dirDerivWithin univ (-1) cstep (-s) * (r.w.anchor - y.t)
def tailDot (s : 𝓡) := y.z * ((dirDerivWithin univ 1 cstep s : 𝓡) : 𝓒)

theorem leg_cd : HasRegularDerivAlongAt s 1 (leg y) (legDot y s) := by
  have d := ((regular_cstep.regAt univ_mem).cdat _).comp (x := s)
    (v := 1) HasRegularDerivAlongAt.id.neg
  unfold leg legDot; simpa using (HasRegularDerivAlongAt.const y.t).add
    (d.mul (.const (r.w.anchor - y.t)))

theorem tail_cd : HasRegularDerivAlongAt s 1 (tail y) (tailDot y s) := by
  unfold tail tailDot; simpa using
    (HasRegularDerivAlongAt.const y.z).mul (((regular_cstep.regAt univ_mem).cdat (x := s) 1).ofReal)

omit par [Separated par] in
private theorem halt {v} (hs : s ≤ 0) : dirDerivWithin univ v cstep s = 0 := by
  have e : cstep =ᶠ[nhds s] fun _ => 0 := flat_cstep_left hs
  rw [dirDerivWithin_univ, e.fderiv_eq, ← dirDerivWithin_univ, dirDerivWithin_const]

theorem leg_halt (hs : 0 ≤ s) : legDot y s = 0 := by
  rw [legDot, halt (neg_nonpos.mpr hs), zero_mul]

theorem tail_halt (hs : s ≤ 0) : tailDot y s = 0 := by
  rw [tailDot, halt hs, map_zero, mul_zero]

def speed (s : 𝓡) : 𝓒 := (legDot y s : 𝓒) + tailDot y s * y.v

theorem speed_ni : NearlyInternal (speed y) := by
  have n v : NearlyInternal (dirDerivWithin univ v cstep) :=
    (regular_cstep.cds_univ isOpen_univ [v]).ni
  exact (((n _).after NearlyInternalOn.id.neg).mul (.const _)).ofReal.add
    (.mul (.mul (.const _) (n _).ofReal) (.const _))

theorem speed_le (s) : ‖speed y s‖ ≤ 1 := by
  apply (IsUltrametricDist.norm_add_le_max ..).trans
  simp only [legDot, tailDot, max_le_iff, norm_mul, norm_algebraMap, norm_one, mul_one]
  constructor
  · apply ProductBound.le_one _ (norm_nonneg _) ?_
    · exact (cjet_cstep _).bound [-1] (by simp)
    rw [norm_sub_rev]
    exact r.rig.short _ y.time
  · refine ProductBound.le_one
      (ProductBound.le_one (MovingDomain.norm_le_of_disk y.disk) (norm_nonneg _)
      ((cjet_cstep _).bound [1] (by simp))) (norm_nonneg _) ?_
    exact (r.rig.clock.norm_le y.time y.width).trans (r.rig.span _ y.time)

/-- Tube from anchor to disk point. -/
def tube : Tube r.Point where
  I := Icc (-1) 1
  o := -1
  path := path y
  start := left_mem_Icc.mpr (by norm_num)
  interval _ hs := ⟨hs.1, fun _ hk => ⟨hk.1, hk.2.trans hs.2⟩⟩
  length s hs := by
    rw [sub_neg_eq_add]
    exact um_add (by simpa [norm_abs_eq_norm] using norm_mono (abs_nonneg s) (abs_le.mpr hs))
      (by simp)
  speed := speed y
  speed_ni := (speed_ni y).mono (subset_univ _)
  speed_le s _ := speed_le y s
  δ _ _ := 1
  δ_ni _ _ := .const _
  δ_le _ _ _ _ := by simp
  chain _ _ _ _ _ _ := by simp

theorem tube_end : (tube y).path 1 = y := by
  change path y 1 = y
  simp [path, leg_stop, tail]

theorem one_tube : 1 ∈ (tube y).I :=
  right_mem_Icc.mpr (by norm_num)

end Legs

variable (y : r.Point)

/-- Real evaluations. -/
def atTime (y : r.Point) (f : Signal) (θ) (t) := f y.ξ (t, y.x, θ)
def onDisk (y : r.Point) (f : Signal) (θ) := MovingDomain.carc (fun s => f y.ξ (y.read θ s))

theorem leg_mem (s) (θ : Θ KP) : (leg y s, y.x, θ) ∈ r.w.sky :=
  ⟨r.rig.ord.uIcc_subset r.rig.anchor y.time (leg_segment y s), y.site, trivial⟩

private theorem disk_zero (hf : r.IsAmp f) (θ) : onDisk y f θ 0 = atTime y f θ y.t :=
  hf.real { y with z := 0, disk := MovingDomain.zero_mem_disk } θ rfl

-- Evaluate on a tube as an increment from each leg of the path.
theorem glow_path (hf : r.IsAmp f) (s) (θ) :
    glow f (path y s) θ = atTime y f θ (leg y s) - atTime y f θ y.t +
      onDisk y f θ (tail y s) := by
  rcases le_total s 0 with hs | hs
  · rw [hf.real _ _ (tail_stop y hs),
        tail_stop y hs, disk_zero y hf, sub_add_cancel]
    rfl
  · rw [leg_stop y hs, sub_self, zero_add]
    simp only [glow, path, Point.read, ite_eq_left hs, leg_stop y hs]
    rfl

theorem ni_path (hf : r.IsAmp f) :
    NearlyInternal (fun p : 𝓡 × Θ KP => glow f (path y p.1) p.2) := by
  have fn := (hf.filed y.mem).ni
  have a : NearlyInternal (fun p : 𝓡 × Θ KP => atTime y f p.2 (leg y p.1)) :=
    fn.comp (.prod (.add (.const _) (.mul NearlyInternalOn.id.fst.neg.cstep (.const _)))
      (.prod (.const _) NearlyInternalOn.id.snd)) (fun _ _ => leg_mem y _ _)
  have b : NearlyInternal (fun p : 𝓡 × Θ KP => atTime y f p.2 y.t) :=
    fn.comp (.prod (.const _) (.prod (.const _) NearlyInternalOn.id.snd))
      (fun _ _ => ⟨y.time, y.site, trivial⟩)
  exact ((a.sub b).add ((hf.scan y).comp
    (.prod NearlyInternalOn.id.snd (.mul (.const _) NearlyInternalOn.id.fst.cstep.ofReal))
    (fun _ _ => ⟨trivial, tail_disk y _⟩))).congr fun _ _ => glow_path y hf _ _

private theorem real_dot (hf : r.IsAmp f) (d : r.Deriv f g)
    {u : 𝓡 → 𝓡} {s v : 𝓡} (du : HasRegularDerivAlongAt s 1 u v) (hu : u s ∈ r.w.c.dom) (θ) :
    HasRegularDerivAlongAt s 1 (fun t => atTime y f θ (u t)) ((v : 𝓒) * atTime y g θ (u s)) := by
  have m : (u s, y.x, θ) ∈ r.w.sky := ⟨hu, y.site, trivial⟩
  unfold atTime
  rw [← Algebra.smul_def, ← d _ y.mem _ m, ← dirDerivWithin_smul_dir]
  rw [show v • ((1, 0) : Pt KP) = (v, 0) by simp]
  exact ((((hf.filed y.mem).reg r.ok.sheet).regAt (r.rig.sky_open.mem_nhds m)).cdat _).comp
    (f := fun t => (u t, y.x, θ)) (du.prod (.const _))

private theorem arc_dot (hf : r.IsAmp f) (hg : r.IsAmp g) (d : r.Deriv f g)
    (θ) (s) :
    MovingDomain.cz (onDisk y f θ) (tail y s) = y.v * onDisk y g θ (tail y s) := by
  rw [onDisk, onDisk, (hf.arc y θ).carc_deriv (tail_disk y s)]
  rw [← MovingDomain.carc_const (y.v : 𝓒) (tail_disk y s),
    ← (LineExtensionBound.const MovingDomain.solo _).carc_mul
      (hg.arc y θ) (tail_disk y s)]
  apply ((LineExtensionBound.const MovingDomain.solo _).mul
    (hg.arc y θ)).carc_congr _ (tail_disk y s)
  intro t ht
  have du : HasRegularDerivAlongAt t 1 (fun x => y.t + x * y.v) y.v := by
    simpa using (HasRegularDerivAlongAt.const y.t).add
      ((HasRegularDerivAlongAt.id (x := t) (v := 1)).mul (.const y.v))
  exact (real_dot y hf d du (y.read_mem θ ht).1 θ).eqn

/-- Chain rule along a tube. Real-time derivative accompanies speed
even during the complex leg, by uniqueness. -/
private theorem path_dot (hf : r.IsAmp f) (hg : r.IsAmp g) (d : r.Deriv f g)
    (s) (θ) :
    HasDerivAt (fun s => glow f (path y s) θ)
      (speed y s * glow g (path y s) θ) s := by
  have a := real_dot y hf d (leg_cd y) (leg_mem y s θ).1 θ
  have ho : MovingDomain.Hol (onDisk y f θ) MovingDomain.disk := (hf.arc y θ).chol
  have b := (ho.cdat MovingDomain.isOpen_disk (tail_disk y s) _).comp (f := tail y) (tail_cd y)
  rw [arc_dot y hf hg d] at b
  have ab := ((a.sub (HasRegularDerivAlongAt.const (atTime y f θ y.t))).add b).hasDerivAt
  simp only [glow_path y hf, glow_path y hg, speed]
  apply ab.congr_deriv
  rcases le_total s 0 with hs | hs
  · rw [tail_stop y hs, disk_zero y hg, tail_halt y hs]; ring
  · rw [leg_stop y hs, leg_halt y hs, map_zero]; ring

theorem moves_amp (hf : r.IsAmp f) (hg : r.IsAmp g) (d : r.Deriv f g)
    (s) (θ) :
    glow f (path y s) θ - glow f (path y (-1)) θ =
    intervalIntegral (-1) s (fun t => speed y t * glow g (path y t) θ) :=
  (intervalIntegral_eq_sub ((ni_path y hf).after (NearlyInternalOn.id.prod (.const θ)))
    (fun _ _ => (path_dot y hf hg d _ θ).hasDerivWithinAt)).symm

theorem tube_primitive (hf : r.IsAmp f) (s) (θ) :
    glow (r.primitive f) (path y s) θ =
    (tube y).prim (fun t => glow f (path y t) θ) s := by
  change _ = intervalIntegral (-1) s (fun t => 1 * speed y t * _)
  simp only [one_mul]
  rw [← moves_amp y hf.primitive hf (deriv_primitive hf)]
  have anchor : (path y (-1)).t = r.w.anchor := by simp [path, leg]
  rw [hf.primitive.real (path y (-1)) _ (tail_stop y (by norm_num)), anchor]
  simp [Problem.primitive]

/-! ## The realm and its calculus -/

/-- The `Realm` with disk evaluations. -/
def R (r : Problem) : Realm r.Point KP where
  n := 8
  lev := r.lev
  lt _ := Nat.add_lt_add_right (Fin.isLt _) _
  rate := rate
  one_le_rate _ := Real.one_le_exp (by unfold Wind.aLog; separate)
  alg := r.algebra
  reg := by
    rintro _ ⟨f, hf, rfl⟩ y
    exact hf.regular_glow y
  periodic _ := periodic
  jet := by
    rintro _ ⟨f, hf, rfl⟩
    exact hf.jet
  closed_dirDerivWithin := by
    rintro _ ⟨f, hf, rfl⟩ i
    exact ⟨_, hf.diff _, funext fun y => (hf.dirDerivWithin_glow y (axis i)).symm⟩
  closed_shift _ := closed_shift
  closed_intervalIntegral := closed_intervalIntegral
  tubes := range tube
  tests := by
    rintro _ ⟨y, rfl⟩ _ ⟨f, hf, rfl⟩
    exact (ni_path y hf).mono (subset_univ _)
  cover y := ⟨_, ⟨y, rfl⟩, 1, one_tube y, tube_end y⟩
  primitive := by
    rintro _ ⟨f, hf, rfl⟩
    refine ⟨_, ⟨_, hf.primitive, rfl⟩, ?_⟩
    rintro _ ⟨y, rfl⟩ t _ θ
    exact tube_primitive y hf t θ

variable (r)

private theorem representative (a : r.R.A) : ∃ f, r.IsAmp f ∧ glow f = fun y θ => r.R.eval y θ a :=
  Realm.eval_mem a

/-- Amplitude on real parameters; off domain arbitrary. -/
@[no_expose] def amp (a : r.R.A) : Signal := (r.representative a).choose

theorem isAmp (a) : r.IsAmp (r.amp a) :=
  (r.representative a).choose_spec.1

theorem eval (a) (y : r.Point) (θ) : r.R.eval y θ a = glow (r.amp a) y θ :=
  congrFun (congrFun (r.representative a).choose_spec.2.symm y) θ

variable {ξ : 𝓡} {p : Pt KP}

theorem eval_zero (a) (y : r.Point) (hz : y.z = 0) (θ) :
    r.R.eval y θ a = r.amp a y.ξ (y.t, y.x, θ) :=
  (r.eval ..).trans ((r.isAmp a).real y θ hz)

theorem amp_eq (hξ : ξ ∈ r.I) (hp : p ∈ r.w.sky) (a) :
    r.amp a ξ p = r.R.eval (basePoint hξ hp) p.2.2 a :=
  (r.eval_zero a (basePoint hξ hp) rfl p.2.2).symm

theorem amp_ext {a b} (e : ∀ ξ ∈ r.I, ∀ p ∈ r.w.sky, r.amp a ξ p = r.amp b ξ p) :
    a = b := by
  ext y θ
  rw [r.eval, r.eval]
  exact congrFun (congrFun ((r.isAmp b).glow_congr (fun _ hξ _ hp => e _ hξ _ hp)) y) θ

theorem norm_iff (a) {B} (hn : 0 ≤ B) :
    ‖a‖ ≤ B ↔ ∀ ξ ∈ r.I, MovingDomain.LineExtensionBound r.Ledger (r.amp a ξ) B := by
  rw [(r.isAmp a).price hn]
  simp only [← r.eval]
  exact ⟨fun H y θ => (Realm.eval_norm_le ..).trans H, Realm.norm_le hn⟩

theorem price (a) : ∀ ξ ∈ r.I, MovingDomain.LineExtensionBound r.Ledger (r.amp a ξ) ‖a‖ :=
  (r.norm_iff a (norm_nonneg _)).mp le_rfl

theorem reg (a) (hξ : ξ ∈ r.I) : RegularOn (r.amp a ξ) r.w.sky :=
  (r.price a ξ hξ).reg r.ok.sheet

theorem regAt (a) (hξ : ξ ∈ r.I) (hp : p ∈ r.w.sky) : RegularAt (r.amp a ξ) p :=
  (r.reg a hξ).regAt (r.ok.sheet.open_dom.mem_nhds hp)

theorem fare (a) (y : r.Point) (θ) :
    Fare (fun s => r.amp a y.ξ (y.read θ s)) ‖a‖ :=
  read_fare y θ (r.price a _ y.mem)

/-- Symbol from amplitude at real times. -/
def IsAmp.pack {r : Problem} {f} (hf : r.IsAmp f) : r.R.A :=
  Realm.pack (glow f) ⟨_, hf, rfl⟩

theorem IsAmp.amp_pack {r : Problem} {f} (hf : r.IsAmp f) (hξ : ξ ∈ r.I) (hp : p ∈ r.w.sky) :
    r.amp hf.pack ξ p = f ξ p := by
  erw [amp_eq _ hξ hp, IsAmp.pack, Realm.eval_pack]
  exact hf.real (basePoint hξ hp) p.2.2 rfl

open Filter
open scoped Topology

/-- Sup-disk norm completeness. We take limits on real time; closedness
of price balls then gives convergence for the disk norm. -/
instance : CompleteSpace r.R.A := by
  refine Metric.complete_of_cauchySeq_tendsto fun a ha => ?_
  let f n := r.amp (a n)
  have d {ξ} (hx : ξ ∈ r.I) (n m) : MovingDomain.LineExtensionBound r.Ledger
    (f n ξ - f m ξ) (dist (a n) (a m)) := by
    rw [dist_eq_norm]
    apply (r.price _ _ hx).congr
    intro p hp
    simp only [Pi.sub_apply, f, r.amp_eq hx hp, map_sub]
  have cau : UniformCauchySeqOn (fun n => Function.uncurry (f n)) atTop (r.I ×ˢ r.w.sky) := by
    refine Metric.uniformCauchySeqOn_iff.mpr fun ε he => ?_
    obtain ⟨N, u⟩ := Metric.cauchySeq_iff.mp ha ε he
    refine ⟨N, fun n hn m hm p hp => lt_of_le_of_lt ?_ (u n hn m hm)⟩
    rw [dist_eq_norm]; exact (d hp.1 n m).bound hp.2
  let g ξ p := limUnder atTop (fun n => f n ξ p)
  have u := cau.tendstoUniformlyOn_of_tendsto (f := Function.uncurry g)
    (fun _ hp => CauchySeq.tendsto_limUnder (cau.cauchy_map hp))
  have ut {ξ} (hx : ξ ∈ r.I) : TendstoUniformlyOn (fun n => f n ξ) (g ξ) atTop r.w.sky :=
    (u.comp (Prod.mk _)).mono (fun _ hp => ⟨hx, hp⟩)
  have diff ε (he : 0 < ε) : ∀ᶠ n in atTop, ∀ ξ ∈ r.I,
    MovingDomain.LineExtensionBound r.Ledger (f n ξ - g ξ) ε := by
    obtain ⟨N, e⟩ := Metric.cauchySeq_iff.mp ha ε he
    filter_upwards [eventually_ge_atTop N] with n hn ξ hx
    have cst : TendstoUniformlyOn (fun _ : ℕ => f n ξ) (f n ξ) atTop r.w.sky := by
      exact Metric.tendstoUniformlyOn_iff.mpr fun _ he => .of_forall fun _ _ _ => by simpa
    refine LineExtensionBound.close ?_ (cst.sub (ut hx)) tendsto_const_nhds
    filter_upwards [eventually_ge_atTop N] with m hm using (d hx n m).mono (e n hn m hm).le
  have pass {ξ} (hx : ξ ∈ r.I) {p} (hp : p ∈ r.w.sky) {v}
      (eq : ∀ n, f n ξ (p + (0, 0, v)) = f n ξ p) :
      g ξ (p + (0, 0, v)) = g ξ p :=
    tendsto_nhds_unique_of_eventuallyEq ((ut hx).tendsto_at (by
      rw [← turn_eq]; exact (turn_maps r v).maps hp))
      ((ut hx).tendsto_at hp) (.of_forall eq)
  -- A single approximant witnessing ledger membership for the limit
  obtain ⟨n, b⟩ := (diff 1 zero_lt_one).exists
  have hg : r.IsAmp g :=
    ⟨niOn_of_tendstoUniformlyOn (fun n => (r.isAmp (a n)).ni) u,
     ⟨_, fun ξ hx => ((r.price (a n) ξ hx).sub (b ξ hx)).congr fun p _ => (sub_sub_cancel _ _).symm⟩,
     fun _ hx _ hp i => pass hx hp (fun n => (r.isAmp _).cycle _ hx _ hp i),
     fun _ hx _ hp v hv => pass hx hp (fun n => (r.isAmp _).gate _ hx _ hp v hv)⟩
  refine ⟨hg.pack, Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  obtain ⟨η, hη, hlt⟩ := exists_between he
  filter_upwards [diff η hη] with i hi
  rw [dist_eq_norm]
  apply lt_of_le_of_lt ((r.norm_iff _ hη.le).mpr ?_) hlt
  exact fun ξ hξ => (hi ξ hξ).congr fun p hp => by
    simp only [Pi.sub_apply, f, ← hg.amp_pack hξ hp, r.amp_eq hξ hp, map_sub]

/-! ## Primitives and time derivatives -/

theorem tube_mem {r : Problem} (y : r.Point) : tube y ∈ r.R.tubes := mem_range_self y

theorem prim (a) (hx : ξ ∈ r.I) (hp : p ∈ r.w.sky) :
    r.amp (r.R.P a) ξ p = r.primitive (r.amp a) ξ p := by
  let y := basePoint hx hp
  rw [amp_eq _ hx hp, ← tube_end (basePoint hx hp), r.R.eval_P a (tube_mem y) (one_tube y)]
  simp_rw [eval]
  refine (tube_primitive y (r.isAmp a) 1 _).symm.trans ?_
  rw [show path y 1 = y from tube_end y]
  exact (r.isAmp a).primitive.real y _ rfl

theorem moves {a b} (h : r.Deriv (r.amp a) (r.amp b)) : Moves a b := by
  rintro _ ⟨y, rfl⟩ s _ θ
  simp_rw [eval]
  exact moves_amp y (r.isAmp a) (r.isAmp b) h s θ

end Problem
end PressureFeedback.Vertical.Band

end

end OAI.MathematicalPhysics.NavierStokes
