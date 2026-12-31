module

public import OAI.NumberTheory.Langlands.BlochKato.Place
public import OAI.NumberTheory.Langlands.BlochKato.Radar.Deposit
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Voice
public import OAI.NumberTheory.Langlands.BlochKato.Weighs
public import OAI.NumberTheory.Langlands.BlochKato.Kit.Pulpit
import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.Mark.Exists

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab Section Mark _root_.MeasureTheory _root_.Filter _root_.Topology TimeGroup ArithmeticIntersections.Packet
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-!
## Drawing a free trace
-/

section

open HS

namespace Section.Fam

variable {D : DivSys} (F : Fam D)

/-- Dry slate at the free model. -/
@[expose]
noncomputable def dry : Slate F (fun _ => Lottery.unit) := ⟨fun _ => F.free⟩

lemma dry_pair : F.dry.pair = F.free.pair := by
  have h (i : Bool) : F.dry.axis i = F.free.axis i := by
    change (∑ _ : Unit × Unit, ((1:ℝ)*1).toNNReal • F.free.axis i) = _
    simp
  rw [Slate.pair,h,h]
  rfl

lemma dry_decoupled : F.dry.Decoupled := ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩

lemma dry_chi [AxisAPI] [F.Sound] : F.dry.chi = 0 := by simp [Slate.chi,dry,F.ax.chi_free]

end Section.Fam

namespace Cart.Valid

variable {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
  {A : Lab finiteKit} {C : Cart F}

variable [Slate.API] [Fam.SweepAPI] [StabilizeAPI] [FreeAPI] [TraceAPI]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

lemma dry_trace (k : C.Valid) {d : F.Generic → H} (h : F.dry.Records d 0)
    {W : State C.X A → H} (p : Place A)
    (e : ∀ x ∈ (C.free A).dom, W x = F.lift d (C.draw p x)) :
    Trace (C.free A) W 0 := by
  have := k.sound
  have := k.cone
  have s (i) : C.Stamp p (C.free.side i A) (fun _ => F.free.pot i) :=
    ⟨_,k.free.exactOn i p,fun _ => rfl,.refl ..⟩
  have r : (C.run p (k.isometry_draw p)).RecoversPair (C.free A) (fun _ => F.free.pair) 0 0 :=
    stamp_recovers (s false) (s true) _
  have l x (hx : x ∈ (C.free A).dom) :
      (C.run p (k.isometry_draw p)).LiftsPair (C.free A) (fun _ => F.free.pair) 0 0
        (fun _ => C.draw p x) x :=
    ⟨(s false).lifts _ hx.1,(s true).lifts _ hx.2⟩
  obtain ⟨o,ho⟩ := (C.free A).nonempty
  have t := (h.pull F.dry_decoupled).trace
  rw [F.dry_pair] at t
  obtain ⟨w,z,t,f⟩ := r.trace (c := 0) (.of_forall fun _ => t)
    (fun _ hd => .of_forall fun _ => by simpa using hd.le) (l o ho)
  have v x (hx : x ∈ (C.free A).dom) : w x = W x - W o := by
    apply ext_inner_right ℝ
    intro u
    refine tendsto_nhds_unique (f (l x hx) u) ?_
    simp [e x hx,e o ho,run]
  refine TraceAPI.post LinearMap.id t (fun _ => le_rfl) (fun x hx y hy => ?_)
  rw [v x hx,v y hy,sub_sub_sub_cancel_right]
  rfl

end Cart.Valid
end

/-!
## Free ray deposit

Reading darkness at a single ray.
-/

section

variable {B : Surface G} {F : Fam B.D}

namespace Radar

/-- Normalized dark field. -/
@[expose]
def low (R : Radar F) (p : Nat.Primes) (s : ℝ) (y) (z) :=
  (Real.sqrt s)⁻¹ * R.dark p s y z

namespace Valid

variable [F.Sound] [Fam.OrdinaryAPI] [Scope.RoomAPI] [Scope.SunAPI]
  {R : Radar F} (r : R.Valid) {p : Nat.Primes} (hp : p ∈ B.good)
include r hp

lemma free_pull (s z x) : R.pull p s z x F.free = 0 := by
  have h {g : Gauge F} (e : g.Reads) : g.J x F.free = 0 := by
    rw [Gauge.J,e.pt_free,e.valid.sf.J_zero_right]
  simp [pull,Surface.rayPull,h ((r.axis_laws _ hp).reads _),h (r.rel_laws.reads _)]

variable {s : ℝ} (hs : 0 < s)
include hs

lemma free_depth : ∀ᵐ z ∂legMeasure G p, ∀ x, R.depth p s z x F.free = R.dark p s x z := by
  filter_upwards [r.moor_free hp hs] with z hz x
  rw [depth,r.free_pull hp,hz,shade,(r.ray_valid hp hs z).sf.J_zero_right,add_zero,sub_zero]

lemma free_deposit :
    R.Deposit F.free p (R.low p s) 0 := by
  have hm : F.free.Tame := ⟨r.affine.free,0,le_rfl,by rw [map_zero]; exact .zero,.refl _⟩
  refine Deposit.of_fee r.toEnergyLaws hm hp
    (.of_forall fun z => by simp [low,r.dark_bot hp hs])
    (fun hx => aestronglyMeasurable_const.mul (r.dark_integrable hp hs hx).1)
    (integrable_const 0) (by simp) (fun C hc => ?_)
  let M : Mesh := ⟨{s},fun _ hi => (Finset.mem_singleton.mp hi).symm ▸ hs⟩
  let j : M.Index := ⟨s,Finset.mem_singleton.mpr rfl⟩
  filter_upwards [r.depth_strain hm le_rfl M C hc hp, r.free_depth hp hs] with z hz e
  rw [add_zero]
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) hz
  apply div_le_div_of_nonneg_right _ (C.mass_nonneg i)
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
  simp only [Real.norm_eq_abs,low]
  rw [← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hs))]
  apply (inv_mul_le_iff₀ (Real.sqrt_pos.mpr hs)).mpr
  refine le_trans ?_ (Curve.eval_le _ j)
  rw [Curve.eval_sub,depthCurve,depthCurve,Curve.eval_valueEquiv_symm,Curve.eval_valueEquiv_symm]
  change _ ≤ |R.depth p s _ _ _ - R.depth p s _ _ _|
  rw [e,e]

end Valid

@[expose]
def shadow₂ (R : Radar F) (p s x) := wrap₂ (legMeasure G p) (R.low p s x)

namespace Valid

variable [F.Sound] [Fam.OrdinaryAPI] [Scope.RoomAPI] [Scope.SunAPI] [Fam.AxisAPI] [Fam.RRAPI]
  {R : Radar F} (r : R.Valid) {p : Nat.Primes} (hp : p ∈ B.good) {s : ℝ} (hs : 0 < s)
include r hp hs

lemma shadow_records : F.dry.Records (R.shadow₂ p s) 0 := by
  have hm : F.free.Tame := ⟨r.affine.free,0,le_rfl,by rw [map_zero]; exact .zero,.refl _⟩
  refine ⟨fun _ x y => (F.free.chiOn x y).toReal,
    fun _ => Fam.Model.reserve_chi hm.adm.finite, fun _ C hc => ?_⟩
  rw [Lottery.avg_const,zero_add]
  have t := r.defect_cost hm C hc {p}
    (fun _ h => (Finset.mem_singleton.mp h).symm ▸ hp)
  rw [Finset.sum_singleton,F.ax.chi_free,EReal.toReal_zero,sub_zero] at t
  apply le_trans _ t
  apply (div_le_iff₀' (by norm_num : (0:ℝ)<2)).mpr
  simpa only [add_zero] using! (r.free_deposit hp hs).stress_le C hc

omit [Fam.AxisAPI] in
lemma shadow_ae {x} (hx : F.Regular x) :
    ⇑(Real.sqrt s • R.shadow₂ p s x) =ᵐ[legMeasure G p] R.dark p s x := by
  filter_upwards [Lp.coeFn_smul (Real.sqrt s) (R.shadow₂ p s x),
    wrap₂_ae ((r.free_deposit hp hs).mem hx)] with z e k
  rw [e,Pi.smul_apply,shadow₂,k,low,smul_eq_mul,mul_inv_cancel_left₀ (Real.sqrt_pos.mpr hs).ne']

omit [Fam.AxisAPI] in
lemma dusk_shadow {x} (hx : F.Regular x) :
    R.dusk p s x = Real.sqrt s • R.shadow₂ p s x :=
  wrap₂_eq (r.shadow_ae hp hs hx).symm

omit [Fam.AxisAPI] in
lemma dusk_ae {x} (hx : F.Regular x) : ⇑(R.dusk p s x) =ᵐ[legMeasure G p] R.dark p s x := by
  rw [r.dusk_shadow hp hs hx]
  exact r.shadow_ae hp hs hx

end Valid
end Radar
end

/-!
## Shade on scores

Exceptional reading at a slope with phase-dependent ray target.
-/

section

variable {B : Surface G} {F : Fam B.D}

namespace Radar

variable (R : Radar F)

/-- Cut reading at a target. -/
@[expose]
def shadeAt (p) (s) (q : PhasePair G p → Score2 F.Generic) x z :=
  R.shade p s z x ((R.ray p s z).sun (q z))

/-- Score reading at a target. -/
@[expose]
def shadePt (p) (s) (q : PhasePair G p → Score2 F.Generic) x z :=
  F.lift (R.dusk p s) x z + (R.ray p s z).J x ((R.ray p s z).sun (q z))

structure BoundedGoal (p) (q : PhasePair G p → Score2 F.Generic) : Prop where
  meas : StronglyMeasurable q
  bdd : ∃ C, ∀ z, dist (q z) 0 ≤ C

namespace Valid

variable [F.Sound] [Fam.OrdinaryAPI] [Scope.RoomAPI] [Scope.SunAPI] [Fam.AxisAPI] [Fam.RRAPI]
  [Slate.API] {R : Radar F} (r : R.Valid) {p : Nat.Primes} (hp : p ∈ B.good) {s : ℝ} (hs : 0 < s)
include r hp hs

lemma response_shadow :
    F.Response (R.shadow₂ p s) (F.lift (R.shadow₂ p s)) :=
  ((r.shadow_records hp hs).pull F.dry_decoupled).response

lemma response_scaled :
    F.Response (R.dusk p s) (fun x => Real.sqrt s • F.lift (R.shadow₂ p s) x) :=
  ((r.response_shadow hp hs).scale _).congr fun hx => (r.dusk_shadow hp hs hx).symm

lemma voice_dark :
    F.Voice (legMeasure G p) (R.dark p s) (fun x z => F.lift (R.dusk p s) x z) :=
  (r.response_scaled hp hs).lift.voice.congr (fun hx => r.dusk_ae hp hs hx) (fun _ => .rfl)

omit r hp hs [Fam.OrdinaryAPI] [Scope.RoomAPI] [Scope.SunAPI] [Fam.AxisAPI] [Fam.RRAPI] [Slate.API] in
-- As in Eye.Law.Measurable, a Carathéodory-style argument.
private lemma param {T Ω : Type} [TopologicalSpace T] [Nonempty T]
    [MeasurableSpace Ω] {μ : Measure Ω}
    (g : Ω → T → ℝ) (hc : ∀ ω, Continuous (g ω))
    (hm : ∀ x, AEMeasurable (fun ω => g ω x) μ)
    {f : Ω → T} (hf : StronglyMeasurable f) :
    AEMeasurable (fun ω => g ω (f ω)) μ := by
  classical
  induction f, hf using StronglyMeasurable.induction' with
  | const => exact hm _
  | @pcw _ _ s _ _ hs ih jh =>
    obtain ⟨P,m,a⟩ := ih
    obtain ⟨Q,n,b⟩ := jh
    refine ⟨s.piecewise P Q, m.piecewise hs n, ?_⟩
    filter_upwards [a,b] with ω hω hω'
    simp only [Set.piecewise]
    split <;> assumption
  | lim _ _ ih hlim =>
    exact aemeasurable_of_tendsto_metrizable_ae atTop ih
      (Eventually.of_forall fun ω => ((hc ω).tendsto _).comp (hlim ω))

variable [Scope.MeasAPI]

lemma voice_shade {q} (hq : BoundedGoal (F := F) p q) :
    F.Voice (legMeasure G p) (R.shadeAt p s q) (R.shadePt p s q) := by
  have a := r.toCore.recorded_ray hp hs
  obtain ⟨C,b⟩ := hq.bdd
  refine (r.voice_dark hp hs).add (Fam.Voice.of_scope
    (q := fun z => (R.ray p s z).sun (q z)) a.valid
    (.of_forall fun z => ((a.valid z).sf.sun_norm _).le.trans (b z)) (fun x => ?_))
  exact param (fun z y => (R.ray p s z).J x ((R.ray p s z).sun y))
    (fun z => ((a.valid z).sf.lip_J_right x).continuous.comp (a.valid z).sf.lip_sun.continuous)
    (a.obs.J_sun x) hq.meas

end Valid
end Radar
end

/-!
## Free fields at the stage, and the sonar observations including relay
-/

section

variable {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
  {A : Lab finiteKit} {K : Kit F}

namespace Kit.Valid

open Analysis.Langlands
open Boiler HS

variable
  [Fam.AxisAPI] [Fam.RRAPI] [Degree.GridAPI.{0}] [Degree.EnergyAPI.{0}]
  [Slate.API] [Fam.SweepAPI] [StabilizeAPI] [Cart.FreeAPI]
  (k : K.Valid)
include k

section
variable [SecondCountableTopology G] (rich : Age.Rich G) (e : K.Eyes) (c : K.engine.CoreLaw)
include rich e c

lemma visible (v) : K.Audible (K.engine.spectralPing v) := by
  refine ⟨_,⟨_,k.free_spec.inner_const v,?_⟩,?_⟩
  · intro x y h
    rw [← inner_add_left,← inner_add_left,k.affine.diamond k.affine.free h]
  · intro A x a h p
    exact congrArg (inner ℝ · v) (k.w_free rich e c h.mem p)

lemma scan [TraceAPI] (A : Lab finiteKit) :
    Trace (K.free A) (K.w 0) 0 := by
  have := k.cart.sound
  obtain ⟨p⟩ : Nonempty (Place A) := inferInstance
  refine k.cart.dry_trace (d := F.free.spectral) ?_ p
    (fun _ hx => k.w_free rich e c hx p)
  rw [← F.dry_chi]
  exact F.dry.records_spectral k.affine k.score.dense (fun _ => k.affine.free)
    (fun _ _ _ => rfl)

end

variable [Fam.OrdinaryAPI] [Scope.RoomAPI] [Scope.SunAPI]
  {p : Nat.Primes} (hp : p ∈ B.good) {s : ℝ} (hs : 0 < s)
include hp hs

lemma dim_draw {x} (hx : x ∈ (K.free A).dom) (w : Place A) :
    K.dim p s x = F.lift (K.radar.dusk p s) (K.draw w x) := by
  have := k.cart.sound
  have e := k.cart.draw_eq (k.radar.response_scaled hp hs).lift
    (fun c _ hy => congrArg (wrap₂ _) (k.radar.dark_invariant hp hs (k.gate c) hy)) hx w
  exact Classical.epsilon_spec
    (p := fun a => ∀ q, a = F.lift (K.radar.dusk p s) (K.draw q x))
    ⟨_,e⟩ w

lemma solo [TraceAPI] (A : Lab finiteKit) : K.engine.Solo A p s := by
  have := k.cart.sound
  obtain ⟨w⟩ : Nonempty (Place A) := inferInstance
  refine ⟨_, k.cart.dry_trace (k.radar.shadow_records hp hs) w (fun _ _ => rfl),
    ?_, fun x hx => ?_⟩
  · rw [k.cart.draw_zero,(k.radar.response_shadow hp hs).at_zero]
  · change ⇑(K.dim p s x) =ᵐ[_] _
    rw [k.dim_draw hp hs hx w,← (k.radar.response_scaled hp hs).eq_lift
      (k.cart.draw_domain hx w)]

variable [Scope.MeasAPI]

omit [Degree.GridAPI] [Degree.EnergyAPI] [Fam.SweepAPI] [StabilizeAPI] [Cart.FreeAPI] in
lemma favor_shade {t} (ht : MeasurableSet t) (a : Score2 F.Generic) :
    Favor F (fun x => ∫ z in t, K.radar.shadePt p s (fun _ => a) x z ∂legMeasure G p) := by
  have := k.cart.sound
  have v := k.radar.voice_shade hp hs (q := fun _ => a)
    ⟨stronglyMeasurable_const,_,fun _ => le_rfl⟩
  refine ⟨_,v.set_response ht,fun {x y} h => ?_⟩
  have l := (v.pre h.left).integrableOn (s := t)
  have r := (v.pre h.right).integrableOn (s := t)
  have u := (v.pre h.sup).integrableOn (s := t)
  have d := (v.pre h.inf).integrableOn (s := t)
  rw [← integral_add' l r,← integral_add' u d]
  exact integral_mono_ae (l.add r) (u.add d)
    (ae_restrict_of_ae ((k.radar.shade_diamond hp hs h).mono fun _ hz => hz _))

lemma audible {t} (ht : MeasurableSet t) : K.Audible (K.engine.darkPing p s t) := by
  refine ⟨_,k.favor_shade hp hs ht 0,?_⟩
  intro A x a hx w
  apply integral_congr_ae
  refine .of_forall (fun z => ?_)
  change K.dim p s x z = _
  have sf := (k.radar.ray_valid hp hs z).sf
  rw [Radar.shadePt,sf.sun_zero,sf.J_zero_right,add_zero,k.dim_draw hp hs hx.mem w]

lemma relay (e : K.Eyes) {U : Lab finiteKit} (q : Place U) (y) : K.Reverb p s q y := by
  have := k.cart.sound
  refine ⟨_,k.favor_shade hp hs MeasurableSet.univ (K.draw q y),?_⟩
  intro A x a hx r d
  have v := k.radar.voice_shade hp hs (q := fun _ => K.draw q y)
    ⟨stronglyMeasurable_const,_,fun _ => le_rfl⟩
  rw [Engine.darkPing,setIntegral_univ,setIntegral_univ]
  change (∫ z, K.dim p s x z ∂legMeasure G p) + _ = _
  rw [k.dim_draw hp hs hx.mem r,← eq_sub_iff_add_eq',← integral_sub (v.post _)
    ((k.radar.voice_dark hp hs).post _)]
  apply integral_congr_ae
  refine .of_forall (fun z => ?_)
  dsimp only
  rw [Radar.shadePt,add_sub_cancel_left,← (e.sees_ray hp hs).j (r.prod q d),
    k.cart.draw_tens,k.cart.draw_tens,k.cart.draw_zero,k.cart.draw_zero,add_zero,zero_add]

end Kit.Valid
end

end OAI.NumberTheory.Langlands.BlochKato
