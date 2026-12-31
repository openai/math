module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Rays.Cocycle

/-!
# Interpolating a Lyapunov metric

We first set up some linear algebra, keeping track of coercivity with
a prescribed loss budget. Then we give the continuous interpolation
procedure. Section-by-section control for the cocycle of a matrix
transport is turned into a differential inequality, with a
phase-space-dependent metric Lipschitz in the full variables. This
applies also with a growth condition *only* along a marked family,
yielding the differential inequality at all points of that family.
See ADS ysetup on weights.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Rays

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix RealArith Ultra.Grow

open Ultra RM Action Years Matrix WGeo.Ray
open Filter Set
open scoped Matrix.Norms.Elementwise Topology ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {b : Budget} {A B : Hy ℝ}

/-! ## Positive matrices -/

structure Heavy (b : Budget) (a : Hy ℝ) : Prop where
  pos : Ev (0 < a)
  low : 1 ≲[b] a

namespace Heavy

lemma congr (h : Heavy b A) (e : Ev (A = B)) : Heavy b B :=
  ⟨by ugrow [e,h.pos], by ugrow [e,h.low]⟩

lemma mono (h : Heavy b A) (e : Ev (A ≤ B)) : Heavy b B :=
  ⟨(h.pos.and e).mono fun p => p.1.trans_le p.2, by ugrow [h.pos,h.low,e]⟩

lemma of_nonneg (h : Ev (0 ≤ A)) (e : 1 ≲[b] A) : Heavy b A :=
  ⟨by ugrow [h,e],e⟩

lemma const {a : ℝ} (ha : 0 < a) : Heavy b a :=
  ⟨.of_forall ha,by ugrow [ha]⟩

lemma mul (h : Heavy b A) (g : Heavy b B) : Heavy b (A*B) :=
  ⟨(h.pos.and g.pos).mono fun p => mul_pos p.1 p.2, by ugrow [h.low,g.low]⟩

lemma inv (hp : Ev (0 < A)) (h : A ≲[b] 1) : Heavy b A⁻¹ :=
  ⟨hp.mono fun p => inv_pos.mpr p, by ugrow [hp,h]⟩

lemma near (h : Heavy b A) (e : A-B ≺[b] 1) : Heavy b B := by
  have d : Ev (A-B ≤ A/2) := by ugrow [h.low,h.pos,e]
  exact (h.mul (.const (a := 2⁻¹) (by norm_num))).mono (d.mono fun d => by rarith [d])

lemma mix {r : Hy ℝ} (h : Heavy b A) (g : Heavy b B) (hr : Ev (r ∈ Icc (0:ℝ) 1)) :
    Heavy b ((1-r)*A + r*B) := by
  rcases ev_or.mp (show Ev (A ≤ B ∨ B ≤ A) from .of_forall (le_total ..)) with e|e
  · exact h.mono ((e.and hr).mono fun ⟨e,hl,_⟩ => by rarith [hl * e])
  · exact g.mono ((e.and hr).mono fun ⟨e,_,hu⟩ => by rarith [hu * e])

end Heavy

/-- If a condition holds for each budget-infinitesimal positive argument, then
it holds up to some budget-sized threshold. -/
lemma finite_threshold (p : Hy (ℝ → Prop))
    (h : ∀ r : Hy ℝ, Ev (0 < r) → r ≺[b] 1 → Ev (p r)) :
    ∃ δ : Hy ℝ, Ev (0 < δ) ∧ δ ≐[b] 1 ∧ Ev (∀ r, 0 < r → r ≤ δ → p r) := by
  obtain ⟨C,hC,hpos,bd⟩ := b.uniform (fun r => 0 < r ∧ ¬p r) (fun _ => 1) id (by
    intro r hr
    by_contra e
    exact ev_not.mp (ev_and.mp hr).2 (h r (ev_and.mp hr).1 e))
  have c : C ≲[b] 1 := b.bound_one.mpr hC
  refine ⟨(1+C)⁻¹, hpos.mono fun hp => by positivity, by ugrow [hpos,c], ?_⟩
  filter_upwards [hpos,bd] with i hp b
  intro r hr hd
  by_contra e
  specialize b r ⟨hr,e⟩
  rw [abs_one,id_eq,abs_of_pos hr] at b
  rw [← one_div, le_div_iff₀ (by positivity)] at hd
  rarith [hd,b,hr]

section
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def Q (M : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ := v ⬝ᵥ M *ᵥ v

def pull (J : Matrix ι κ ℝ) (M : Matrix ι ι ℝ) : Matrix κ κ ℝ := Jᵀ * M * J

lemma Q_pull (J : Matrix ι κ ℝ) (M : Matrix ι ι ℝ) (v : κ → ℝ) :
    Q (pull J M) v = Q M (J *ᵥ v) := by
  unfold Q pull
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

omit [Fintype κ] in
lemma symm_pull (J : Matrix ι κ ℝ) {M : Matrix ι ι ℝ} (h : M.IsSymm) :
    (pull J M).IsSymm := by
  rw [pull,Matrix.IsSymm,transpose_mul,transpose_mul,h.eq,transpose_transpose,Matrix.mul_assoc]

variable (M N : Matrix ι ι ℝ) (v : ι → ℝ) (r : ℝ)

lemma Q_smul : Q (r • M) v = r * Q M v := by
  rw [Q,Q,smul_mulVec,dotProduct_smul,smul_eq_mul]

lemma Q_add : Q (M+N) v = Q M v + Q N v := by rw [Q,Q,Q,add_mulVec,dotProduct_add]

lemma Q_neg : Q (-M) v = - Q M v := by rw [Q,Q,neg_mulVec,dotProduct_neg]

lemma Q_sub : Q (M-N) v = Q M v - Q N v := by rw [sub_eq_add_neg,Q_add,Q_neg,sub_eq_add_neg]

lemma Q_transpose : Q Mᵀ v = Q M v := transpose_form ..

lemma Q_scale : Q M (r • v) = r^2 * Q M v := by
  rw [Q,Q,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,pow_two,mul_assoc]

lemma Q_one [DecidableEq ι] : Q 1 v = v ⬝ᵥ v := by rw [Q,one_mulVec]

lemma self_dot_nonneg : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)

lemma norm_sq_le_dot : ‖v‖^2 ≤ v ⬝ᵥ v := by
  rw [← Real.le_sqrt (norm_nonneg _) (self_dot_nonneg _), pi_norm_le_iff_of_nonneg
    (Real.sqrt_nonneg _)]
  intro i
  rw [Real.le_sqrt (norm_nonneg _) (self_dot_nonneg _),Real.norm_eq_abs,sq_abs,pow_two]
  exact Finset.single_le_sum (f := fun j => v j * v j) (fun _ _ => mul_self_nonneg _)
    (Finset.mem_univ i)

end

section
variable {ι κ : Type} [Fintype ι] [Fintype κ]

lemma dot_bound (v w : Hy (ι → ℝ)) : v ⬝ᵥ w ≲ ‖v‖ * ‖w‖ := by
  change dotProductB v w ≲ _
  vgrow []

lemma mv_bound (M : Hy (Matrix ι κ ℝ)) (v : Hy (κ → ℝ)) :
    ‖M *ᵥ v‖ ≲ ‖M‖ * ‖v‖ := by
  change ‖mulVecB M v‖ ≲ _
  vgrow []

lemma Q_bound (M : Hy (Matrix ι ι ℝ)) (v : Hy (ι → ℝ)) :
    Q M v ≲ ‖M‖ * ‖v‖ ^ 2 := by
  unfold Q
  ugrow [dot_bound v (M *ᵥ v), mv_bound M v]

lemma dot_heavy {v : Hy (ι → ℝ)} (h : 1 ≲[b] ‖v‖) : Heavy b (v ⬝ᵥ v) :=
  .of_nonneg (.of_forall (self_dot_nonneg _)) (by
    have : Ev (‖v‖^2 ≤ v ⬝ᵥ v) := .of_forall (norm_sq_le_dot _)
    ugrow [h,this])

/-- Budget-coercive. -/
structure Strong (b : Budget) (M : Hy (Matrix ι ι ℝ)) : Prop where
  symm : Ev M.IsSymm
  bound {v : Hy (ι → ℝ)} : ‖v‖ ≐[b] 1 → Heavy b (Q M v)

namespace Strong

variable {M N : Hy (Matrix ι ι ℝ)}

lemma one [DecidableEq ι] : Strong (ι := ι) b 1 where
  symm := .of_forall transpose_one
  bound hv := by simpa only [Q_one] using dot_heavy hv.2

lemma congr (h : Strong b M) (e : Ev (M = N)) : Strong b N where
  symm := by filter_upwards [h.symm,e] with _ h e; exact e ▸ h
  bound hv := (h.bound hv).congr (e.mono fun e => by rw [e])

lemma smul (h : Strong b M) (ha : Heavy b A) : Strong b (A • M) where
  symm := h.symm.mono fun h => h.smul _
  bound hv := by simpa only [Q_smul] using ha.mul (h.bound hv)

lemma pullback [DecidableEq κ] {J : Hy (Matrix ι κ ℝ)} {K : Hy (Matrix κ ι ℝ)}
    (h : Strong b M) (hj : ‖J‖ ≲[b] 1) (hk : ‖K‖ ≲[b] 1) (e : Ev (K*J = 1)) :
    Strong b (pull J M) where
  symm := h.symm.mono fun h => symm_pull _ h
  bound {v} hv := by
    simp only [Q_pull]
    refine h.bound ?_
    have eq : Ev (K *ᵥ J *ᵥ v = v) := e.mono fun e => by rw [mulVec_mulVec,e,one_mulVec]
    vgrow [mv_bound J v,mv_bound K (J *ᵥ v),eq,hj,hk,hv]

lemma mix (h : Strong b M) (g : Strong b N) (ha : Ev (A ∈ Icc (0:ℝ) 1)) :
    Strong b ((1-A) • M + A • N) where
  symm := (h.symm.and g.symm).mono fun h => (h.1.smul _).add (h.2.smul _)
  bound hv := by
    simp only [Q_add,Q_smul]
    exact (h.bound hv).mix (g.bound hv) ha

lemma near (h : Strong b M) (e : Ev N.IsSymm) (d : ‖M-N‖ ≺[b] 1) :
    Strong b N where
  symm := e
  bound {v} hv := (h.bound hv).near (by
    simp only [← Q_sub]; ugrow [Q_bound (M-N) v,d,hv])

lemma of_lower (h : Ev (Lower A M)) (ha : Heavy b A) : Strong b M where
  symm := h.mono fun h => h.symm
  bound hv := (ha.mul (dot_heavy hv.2)).mono (h.mono fun h => h.bound _)

/-- Any sufficiently small ν is a lower bound. -/
lemma lower (h : Strong b M) (ha : A ≺[b] 1) : Ev (Lower A M) := by
  have hu : Ev (∀ v, ‖v‖ = 1 → A * (v ⬝ᵥ v) ≤ Q M v) := by
    refine ev_forall.mpr fun v => ev_imp.mpr fun hv => ?_
    have g := h.bound (v := v) (by ugrow [hv])
    ugrow [g.pos,g.low,hv,dot_bound v v,ha]
  filter_upwards [hu,h.symm] with _ hu hs
  refine ⟨hs,fun v => ?_⟩
  by_cases e : v = 0
  · simp [e]
  have hp := norm_pos_iff.mpr e
  specialize hu (‖v‖⁻¹ • v)
    (by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hp.ne'])
  rw [Q_scale,smul_dotProduct,dotProduct_smul,smul_smul,← sq,smul_eq_mul,
    mul_left_comm] at hu
  exact le_of_mul_le_mul_left hu (by positivity)

lemma uniform {X : Type} [Nonempty X] (p : Hy (X → Prop)) (f : Hy (X → Matrix ι ι ℝ))
    (h : ∀ x : Hy X, Ev (p x) → Strong b (f x)) :
    ∃ δ : Hy ℝ, Ev (0 < δ) ∧ δ ≐[b] 1 ∧ Ev (∀ x, p x → Lower δ (f x)) := by
  obtain ⟨δ,hp,hd,e⟩ := finite_threshold (b := b) (fun r => ∀ x, p x → Lower r (f x))
    (fun _ _ ha => ev_forall.mpr fun x => ev_imp.mpr fun hx => (h x hx).lower ha)
  exact ⟨δ,hp,hd,(e.and hp).mono fun h => h.1 _ h.2 le_rfl⟩

lemma nonneg (h : Strong b M) : Ev (∀ v, 0 ≤ Q M v) := by
  have h := h.lower (A := 0) (by ugrow [])
  exact h.mono fun l v => (zero_mul (v ⬝ᵥ v)) ▸ l.bound v

end Strong
end

/-! ## Continuous interpolation -/

/-- Lyapunov residual of metric `G` with derivative `D`, transport
matrix `R` and target rate `κ`. We want this nonpositive. -/
def residual (κ : ℝ) (R G D : Square) : Square :=
  D + G*R + Rᵀ*G - (2*κ) • G

section
variable [StagePt]

def Lyapunov (s : Sense) (κ : ℝ) (R : Rate) (active : Stop → Prop) (G D : Rate) : Prop :=
  ∀ x : Stop, Valid x →
    (∀ t, HasDerivAt (fun u => G (go s u x)) (D (go s t x)) t) ∧
    (active x → ∀ v, Q (residual κ (R x) (G x) (D x)) v ≤ 0)

/-- Metric step condition. -/
def Step (s : Sense) (κ : ℝ) (R : Rate) (G G' : Rate) (x : Stop) (t : ℝ) : Prop :=
  ∀ v : V 3, Q (G' (go s t x)) (kernel s R x t *ᵥ v) ≤
    Real.exp (2*κ*(t-x.1)) * Q (G x) v

lemma Step.trans [FlowTheory] {s : Sense} {κ : ℝ} {R G G' G'' : Rate} {x : Stop}
    {t u : ℝ} (h : Step s κ R G G' x t) (k : Step s κ R G' G'' (go s t x) u)
    (l : Line R) (hx : Valid x) : Step s κ R G G'' x u := by
  intro v
  specialize k (kernel s R x t *ᵥ v)
  rw [go_comp l.good _ _ _ hx,mulVec_mulVec,l.comp s hx] at k
  refine k.trans ((mul_le_mul_of_nonneg_left (h v) (Real.exp_pos _).le).trans ?_)
  rw [← mul_assoc,← Real.exp_add,← mul_add,show (go s t x).1 = t from rfl,
    sub_add_sub_cancel]

end

structure Pad (b : Budget) (G : Hy Rate) : Prop where
  level : Ev (Level G)
  cord : Cordal b G
  strong {x : Hy Stop} : Loaded x → Strong b (G x)

lemma Pad.symm {G : Hy Rate} (h : Pad b G) : Ev (∀ x, Valid x → (G x).IsSymm) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  filter_upwards [h.level,hx,(h.strong (slim_loaded hx)).symm] with _ hl hx hs
  rwa [hl.slim hx] at hs

structure Crisp [Stage] (b : Budget) (s : Sense) (κ : Hy ℝ) (R : Hy Rate)
    (active : Hy (Stop → Prop)) (G D : Hy Rate) : Prop where
  metric : Pad b G
  deriv : Cordal b D
  ode : Ev (Lyapunov s κ R active G D)

namespace Grid
open SmoothBranching.Extensions

open WGeo.Yard (time)
open scoped Real

abbrev Shelf := ℤ → Rate

def station (j : ℤ) : ℝ := time (2*j)

def index (t : ℝ) : ℤ := ⌊t/(2*π)⌋

def lag (j : ℤ) (t : ℝ) : ℝ := t - station j

lemma station_add (j : ℤ) : station (j+1) = station j + 2*π := by
  rw [station,station,mul_add,mul_one,time_add]
  simp [time]

lemma station_mono : Monotone station := by
  intro i j e
  unfold station time
  gcongr

lemma index_bounds (t : ℝ) : station (index t) ≤ t ∧ t < station (index t+1) := by
  have p : 0 < 2*π := by positivity
  have a := (le_div_iff₀ p).mp (Int.floor_le (t/(2*π)))
  have b := (div_lt_iff₀ p).mp (Int.lt_floor_add_one (t/(2*π)))
  unfold index station time
  push_cast
  constructor
  · rarith [a]
  · rarith [b]

lemma lag_index (t : ℝ) : lag (index t) t ∈ Icc (0:ℝ) (2*π) := by
  obtain ⟨a,b⟩ := index_bounds t
  rw [station_add] at b
  exact ⟨sub_nonneg.mpr a,(sub_lt_iff_lt_add'.mpr b).le⟩

def curve (t : ℝ) := Ramp.step (t-2)
def speed (t : ℝ) := Ramp.root (t-2)^2

lemma curve_mem (t : ℝ) : curve t ∈ Icc (0:ℝ) 1 :=
  ⟨Ramp.step_nonneg _,Ramp.step_le_one _⟩

lemma curve_deriv (j : ℤ) (t : ℝ) :
    HasDerivAt (fun t => curve (lag j t)) (speed (lag j t)) t := by
  simpa only [Function.comp_def,mul_one] using!
    (Ramp.step_deriv _).comp t (((hasDerivAt_id' t).sub_const (station j)).sub_const 2)

lemma curve_low {t : ℝ} (h : t ≤ 2) : curve t = 0 ∧ speed t = 0 := by
  refine ⟨Ramp.step_zero (sub_nonpos.mpr h), ?_⟩
  rw [speed,Ramp.root_zero (.inl (sub_nonpos.mpr h))]
  norm_num

lemma curve_high {t : ℝ} (h : 3 ≤ t) : curve t = 1 ∧ speed t = 0 := by
  have ht : 1 ≤ t-2 := by rarith [h]
  refine ⟨Ramp.step_one ht, ?_⟩
  rw [speed,Ramp.root_zero (.inr ht)]
  norm_num

def mix (j : ℤ) (t : ℝ) (p : ℤ → Square) : Square :=
  (1-curve (lag j t)) • p j + curve (lag j t) • p (j+1)

def jolt (j : ℤ) (t : ℝ) (p : ℤ → Square) : Square :=
  speed (lag j t) • (p (j+1)-p j)

lemma overlap {t : ℝ} {i j : ℤ} (h : i < j)
    (hi : lag i t ≤ 2*π+1) (hj : -1 ≤ lag j t) (p : ℤ → Square) :
    mix i t p = mix j t p ∧ jolt i t p = jolt j t p := by
  have e : j = i+1 := by
    by_contra ne
    have hm := station_mono (show i+1+1 ≤ j from by omega)
    rw [station_add,station_add] at hm
    unfold lag at hi hj
    linarith only [hm,hi,hj,Real.two_le_pi]
  subst j
  have d : lag (i+1) t = lag i t - 2*π := by unfold lag; rw [station_add,sub_add_eq_sub_sub]
  obtain ⟨a,b⟩ := curve_high (show 3 ≤ lag i t by linarith only [hj,d,Real.two_le_pi])
  obtain ⟨c,f⟩ := curve_low (show lag (i+1) t ≤ 2 by linarith only [d,hi])
  simp [mix,jolt,a,b,c,f]

lemma overlap_near {t u : ℝ} (h : |t-u| ≤ 1) (p : ℤ → Square) :
    mix (index t) u p = mix (index u) u p ∧
    jolt (index t) u p = jolt (index u) u p := by
  obtain ⟨a,b⟩ := lag_index t
  obtain ⟨c,d⟩ := lag_index u
  have e : lag (index t) u = lag (index t) t - (t-u) := by unfold lag; ring
  obtain ⟨hl,hr⟩ := abs_le.mp h
  rcases lt_trichotomy (index t) (index u) with l|l|l
  · exact overlap l (by linarith only [e,b,hl]) (by linarith only [c]) p
  · rw [l]; exact ⟨rfl,rfl⟩
  · obtain ⟨m,n⟩ := overlap (t := u) l (by linarith only [d]) (by linarith only [e,a,hr]) p
    exact ⟨m.symm,n.symm⟩

def force (κ : ℝ) (R B : Square) : Square :=
  - (Rᵀ * B) - B * R + (2*κ) • B

lemma residual_force (κ : ℝ) (R B D : Square) :
    residual κ R B (force κ R B + D) = D := by
  rw [residual,force]
  abel

lemma force_mix (κ : ℝ) (R : Square) (j : ℤ) (t : ℝ) (p : ℤ → Square) :
    force κ R (mix j t p) = mix j t (fun i => force κ R (p i)) := by
  simp only [mix,force,Matrix.add_mul,Matrix.mul_add,smul_mul_assoc,mul_smul_comm]
  module

lemma derive_mix (κ : ℝ) (R : Square) {p : ℝ → ℤ → Square} {t : ℝ}
    (dp : ∀ j, HasDerivAt (fun u => p u j) (force κ R (p t j)) t) :
    HasDerivAt (fun u => mix (index u) u (p u))
      (force κ R (mix (index t) t (p t)) + jolt (index t) t (p t)) t := by
  let j := index t
  have c := curve_deriv j t
  suffices HasDerivAt (fun u => mix j u (p u))
      (force κ R (mix j t (p t)) + jolt j t (p t)) t by
    refine this.congr_of_eventuallyEq ((Metric.eventually_nhds_iff.mpr ?_))
    exact ⟨1,zero_lt_one,fun u h => (overlap_near
      (by simpa [Real.dist_eq,abs_sub_comm] using h.le : |t-u| ≤ 1) _).1.symm⟩
  convert! (((c.const_sub 1).smul (dp j)).add (c.smul (dp (j+1)))) using 1
  rw [force_mix]
  simp only [mix,jolt]
  module

lemma derive_pull (κ : ℝ) (R G : Square) (j : ℤ) {t : ℝ} {K : ℝ → Square}
    (d : HasDerivAt K (-(K t * R)) t) :
    HasDerivAt (fun u => Real.exp (2*κ*lag j u) • pull (K u) G)
      (force κ R (Real.exp (2*κ*lag j t) • pull (K t) G)) t := by
  have c := ((((hasDerivAt_id' t).sub_const (station j)).const_mul (2*κ)).exp)
  convert! c.smul ((d.matrix_transpose.matrix_mul (hasDerivAt_const t G)).matrix_mul d)
    using 1
  simp only [force,pull,lag,mul_one,mul_smul_comm,smul_mul_assoc,
    transpose_neg,transpose_mul,Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_zero,
    add_zero,Matrix.mul_assoc]
  module

section
variable [StagePt] (s : Sense) (κ : ℝ) (R : Rate) (W : Shelf)

def target (x : Stop) (j : ℤ) : Square :=
  Real.exp (2*κ*lag j x.1) •
    pull (kernel s R x (station j)) (W j (go s (station j) x))

def blend : Rate :=
  fun x => mix (index x.1) x.1 (target s κ R W x)

def correction : Rate :=
  fun x => jolt (index x.1) x.1 (target s κ R W x)

def rhs : Rate :=
  fun x => force κ (R x) (blend s κ R W x) + correction s κ R W x

/-- Step condition applied to rays through active points. -/
def Proto (active : Stop → Prop) : Prop :=
  ∀ x : Stop, Valid x → active x →
    let j := index x.1
    Step s κ R (W j) (W (j+1)) (go s (station j) x) (station (j+1))

variable {s κ R W} {x : Stop}
  [FlowTheory] (l : Line R)
include l

lemma target_deriv (hx : Valid x) (t : ℝ) (j : ℤ) :
    HasDerivAt (fun u => target s κ R W (go s u x) j)
      (force κ (R (go s t x)) (target s κ R W (go s t x) j)) t := by
  simp only [target,go_comp l.good _ _ _ hx]
  exact derive_pull κ _ _ j (l.deriv_start s hx t _)

lemma level (h : ∀ j, Level (W j)) : Level (blend s κ R W) := by
  intro x hx r hr
  have e : target s κ R W (resize x r) = target s κ R W x := by
    funext j
    rw [target,target,l.resize _ hx hr, go_resize l.good _ _ hx hr,
      h _ _ (go_valid l.good _ _ hx) _ hr]; rfl
  rw [blend,e]
  rfl

lemma comparison (hx : Valid x) {i j : ℤ}
    (h : Step s κ R (W i) (W j) (go s (station i) x) (station j)) (v : V 3) :
    Q (target s κ R W x j) v ≤ Q (target s κ R W x i) v := by
  rw [target,target,Q_smul,Q_smul,Q_pull,Q_pull]
  specialize h (kernel s R x (station i) *ᵥ v)
  rw [go_comp l.good _ _ _ hx,mulVec_mulVec,l.comp s hx] at h
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc,← Real.exp_add,← mul_add,lag,
    show (go s (station i) x).1 = station i from rfl,sub_add_sub_cancel,lag]

lemma proto_blend {active : Stop → Prop} (h : Proto s κ R W active) :
    Lyapunov s κ R active (blend s κ R W) (rhs s κ R W) := by
  intro x hx
  refine ⟨fun t => derive_mix _ _ (target_deriv (W := W) l hx t), ?_⟩
  intro ha v
  rw [rhs,residual_force,correction,jolt,Q_smul,Q_sub]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    (sub_nonpos.mpr (comparison l hx (h _ hx ha) v))

end

end Grid

omit [NormedSpace ℝ E] in
lemma Cordal.lift {f : Hy (Stop → E)} (hf : Cordal .base f) : Cordal b f := by
  intro A x y h
  exact (hf (A := ‖chart x-chart y‖) ⟨h.left,h.right,.refl _⟩).lift.mono h.delta

lemma Couple.smooth {f : E → F} [ProperSpace E] (hf : ContDiff ℝ ∞ f) {x y : Hy E}
    (hx : ‖x‖ ≲ 1) (hy : ‖y‖ ≲ 1) (e : ‖x-y‖ ≲[b] A) :
    Couple b A (f x) (f y) := by
  have h : max ‖x‖ ‖y‖ ≲ 1 :=
    Budget.bound_base.mp ((Budget.bound_base.mpr hx).max (Budget.bound_base.mpr hy))
  obtain ⟨C,hC⟩ := bound_one_iff.mp h
  simp only [abs_of_nonneg (le_max_of_le_left (norm_nonneg _)),max_le_iff] at hC
  exact .ofPair (PairAt.of_compact (k := 0) (isCompact_closedBall (0 : E) C)
    (fun _ _ => (hf.of_le (by simp)).contDiffAt)
    (by simpa using hC.left) (by simpa using hC.right) e)

lemma Couple.tr {x y : Hy Square} (h : Couple b A x y) : Couple b A xᵀ yᵀ :=
  h.map transposeL

lemma heavy_exp (ha : A ≲ 1) : Heavy b (Real.exp A) := by
  have h := (Couple.smooth (f := fun t => Real.exp (-t)) (by fun_prop)
    (x := A) (y := A) (by ugrow [ha]) (by ugrow [ha]) (A := 1) (b := b) (by ugrow [ha])).left
  simp only [Real.exp_neg] at h
  have p : Ev (0 < Real.exp A) := .of_forall (Real.exp_pos _)
  exact ⟨p,by ugrow [h,p]⟩

namespace Grid

lemma lag_here (t : Hy ℝ) : lag (index t) t ≲ 1 := by
  have e : Ev (0 ≤ lag (index t) t ∧ lag (index t) t ≤ 2*Real.pi) :=
    .of_forall (lag_index t)
  ugrow [e]

lemma lag_next {t : Hy ℝ} {j : Hy ℤ} (h : lag j t ≲ 1) : lag (j+1) t ≲ 1 := by
  unfold lag at *
  simp only [station_add,sub_add_eq_sub_sub]
  ugrow [h]

lemma lag_near {t u : Hy ℝ} (h : Ev (|t-u| ≤ 1)) : lag (index t) u ≲ 1 := by
  have e : Ev (lag (index t) u = lag (index t) t - (t-u)) :=
    .of_forall (by intro; unfold lag; ring)
  ugrow [e,h,lag_here t]

lemma lag_short {t : Hy ℝ} {j : Hy ℤ} (h : lag j t ≲ 1) : station j - t ≲ 1 := by
  have e : Ev (station j-t = -lag j t) := .of_forall (neg_sub ..).symm
  ugrow [e,h]

section

variable [Stage] [Cabin] [FlowTheory]
  {κ : Hy ℝ} {R : Hy Rate} {W : Hy Shelf}
  (s : Sense) (m : Motor R) (hk : κ ≲ 1)
  (p : ∀ j : Hy ℤ, Pad b (W j))
  {x y : Hy Stop} {j : Hy ℤ}
include m hk p

lemma target_couple (d : Cord b A x y) (hx : lag j x.1 ≲ 1) (hy : lag j y.1 ≲ 1) :
    Couple b A (target s κ R W x j) (target s κ R W y j) := by
  have dx := lag_short hx
  have dy := lag_short hy
  have e : station j - station j ≲[b] A := by simp only [sub_self]; ugrow []
  have g := m.short s d dx dy e
  have w := (p j).cord (d.cruise s dx dy e)
  have a₁ : Couple b A (lag j x.1) (lag j y.1) :=
    ⟨by ugrow [hx],by ugrow [hy],by
      simp only [lag,sub_sub_sub_cancel_right]; ugrow [d.temporal]⟩
  have a₂ := (Couple.refl (x := 2*κ) (by ugrow [hk])).mul a₁
  exact (Couple.smooth Real.contDiff_exp (by ugrow [hx,hk]) (by ugrow [hy,hk]) a₂.delta).smul
    ((g.tr.mm w).mm g)

lemma target_strong (hx : Loaded x) (hj : lag j x.1 ≲ 1) :
    Strong b (target s κ R W x j) := by
  have d := lag_short hj
  have hy := hx.glide s d
  let K : Hy Square := kernel s R (go s (station j) x) x.1
  refine ((p j).strong hy |>.pullback (K := K) ?_ ?_ ?_).smul (heavy_exp (by ugrow [hk,hj]))
  · ugrow [m.size s hx d]
  · unfold K; ugrow [m.size s hy hj]
  · exact (m.line.and hx.nz).mono fun h => h.1.inverse s h.2 _

lemma local_couple (d : Cord b A x y) (h : Ev (|x.1-y.1| ≤ 1)) :
    Couple b A (blend s κ R W x) (blend s κ R W y) ∧
    Couple b A (correction s κ R W x) (correction s κ R W y) := by
  have hx := lag_here x.1
  have hy := lag_near h
  have e : ‖lag (index x.1) x.1 - lag (index x.1) y.1‖ ≲[b] A := by
    simp only [lag,sub_sub_sub_cancel_right]; ugrow [d.temporal]
  have c := Couple.smooth (f := curve)
    (Ramp.step_smooth.comp (by fun_prop)) (by ugrow [hx]) (by ugrow [hy]) e
  have r := Couple.smooth (f := speed)
    ((Ramp.root_smooth.comp (by fun_prop)).pow 2) (by ugrow [hx]) (by ugrow [hy]) e
  have a := target_couple s m hk p d hx hy
  have t := target_couple s m hk p d (lag_next hx) (lag_next hy)
  exact ⟨((((Couple.const 1).sub c).smul a).add (c.smul t)).congr
      (.of_forall rfl) (h.mono fun e => (overlap_near e _).1),
    (r.smul (t.sub a)).congr (.of_forall rfl) (h.mono fun e => (overlap_near e _).2)⟩

lemma joint_couple (d : Cord b A x y) :
    Couple b A (blend s κ R W x) (blend s κ R W y) ∧
    Couple b A (correction s κ R W x) (correction s κ R W y) := by
  by_cases ha : 1 ≲[b] A
  · obtain ⟨cx,rx⟩ := local_couple s m hk p (.refl (A := 1) d.left) (.of_forall (by simp))
    obtain ⟨cy,ry⟩ := local_couple s m hk p (.refl (A := 1) d.right) (.of_forall (by simp))
    exact ⟨.far cx.left cy.left ha,.far rx.left ry.left ha⟩
  · exact local_couple s m hk p d (by ugrow [d.temporal,(show A ≺[b] 1 from ha)])

theorem interpolate {active : Hy (Stop → Prop)} (h : Ev (Proto s κ R W active)) :
    ∃ G D : Hy Rate, Crisp b s κ R active G D := by
  refine ⟨_,_, ⟨?_,fun _ _ _ d => (joint_couple s m hk p d).1, ?_⟩,
    ?_, (m.line.and h).mono (fun q => proto_blend q.1 q.2)⟩
  · have hw : Ev (∀ j, Level (W j)) := ev_forall.mpr fun j => (p j).level
    exact (m.line.and hw).mono fun q => level q.1 q.2
  · intro x hx
    exact (target_strong s m hk p hx (lag_here _)).mix
      (target_strong s m hk p hx (lag_next (lag_here _))) (.of_forall (curve_mem _))
  · intro A x y d
    obtain ⟨c,r⟩ := joint_couple s m hk p d
    have e := m.cordal.lift d
    exact (((e.tr.mm c).neg.sub (c.mm e)).add ((Couple.refl (by ugrow [hk])).smul c)).add r

end
end Grid

/-! ## Section metrics -/

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M N : Matrix ι ι ℝ} {δ : ℝ}

lemma Lower.unit (h : Lower δ M) (hd : 0 < δ) : IsUnit M.det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  intro v w e
  have b := h.bound (v-w)
  rw [mulVec_sub,e,sub_self,dotProduct_zero] at b
  by_contra ne
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  exact (mul_pos hd ((pow_pos hp 2).trans_le (norm_sq_le_dot _))).not_ge b

lemma Lower.inv_norm (h : Lower δ M) (hd : 0 < δ) : ‖M⁻¹‖ ≤ δ⁻¹ := by
  refine (Matrix.norm_le_iff (by positivity)).mpr fun i j => ?_
  let v := M⁻¹ *ᵥ Pi.single j 1
  have e : M *ᵥ v = Pi.single j 1 := by
    unfold v
    rw [mulVec_mulVec,mul_nonsing_inv _ (h.unit hd),one_mulVec]
  have b := (mul_le_mul_of_nonneg_left (norm_sq_le_dot v) hd.le).trans (h.bound v)
  rw [e,dotProduct_single,mul_one] at b
  have a := b.trans ((le_abs_self _).trans (norm_le_pi_norm v j))
  have hv : ‖v‖ ≤ δ⁻¹ := by
    rw [← one_div,le_div_iff₀ hd]
    by_contra! hx
    have hp := pos_of_mul_pos_left (zero_lt_one.trans hx) hd.le
    rarith [a,hp * hx]
  simpa only [v,mulVec_single_one] using! (norm_le_pi_norm v i).trans hv

lemma dual_completion (h : Lower δ M) (hd : 0 < δ) (v w : ι → ℝ) :
    0 ≤ Q M⁻¹ v - 2*(w ⬝ᵥ v) + Q M w := by
  let u := M⁻¹ *ᵥ v
  have e : M *ᵥ u = v := by
    unfold u; rw [mulVec_mulVec,mul_nonsing_inv _ (h.unit hd),one_mulVec]
  have c : u ⬝ᵥ M *ᵥ w = w ⬝ᵥ v := by
    conv_lhs => rw [← h.symm, transpose_form,e]
  have b := (mul_nonneg hd.le (self_dot_nonneg (u-w))).trans (h.bound _)
  rw [mulVec_sub,e,dotProduct_sub,sub_dotProduct,sub_dotProduct,c,dotProduct_comm u v] at b
  change 0 ≤ v ⬝ᵥ u - 2*(w ⬝ᵥ v) + w ⬝ᵥ M *ᵥ w
  rarith [b]

lemma dual_step {J : Matrix ι ι ℝ} {a : ℝ} (ha : 0 < a)
    (h : Lower δ M) (k : Lower δ N) (hd : 0 < δ)
    (tilt : ∀ w, Q M (Jᵀ *ᵥ w) ≤ a * Q N w)
    (v : ι → ℝ) :
    Q N⁻¹ (J *ᵥ v) ≤ a * Q M⁻¹ v := by
  let w := N⁻¹ *ᵥ (J *ᵥ v)
  have e : N *ᵥ w = J *ᵥ v := by
    unfold w; rw [mulVec_mulVec,mul_nonsing_inv _ (k.unit hd),one_mulVec]
  have b := dual_completion h hd (a • v) (Jᵀ *ᵥ w)
  specialize tilt w
  rw [Q_scale,dotProduct_smul,smul_eq_mul,mulVec_transpose,
    ← dotProduct_mulVec,dotProduct_comm w] at b
  rw [mulVec_transpose,show Q N w = (J *ᵥ v) ⬝ᵥ w by rw [Q,e,dotProduct_comm]] at tilt
  change (J *ᵥ v) ⬝ᵥ w ≤ _
  apply le_of_mul_le_mul_left _ ha
  rarith [tilt,b]

lemma pull_inv (h : Lower δ M) (hd : 0 < δ) : pull M⁻¹ M = M⁻¹ := by
  rw [pull,transpose_nonsing_inv,h.symm,nonsing_inv_mul _ (h.unit hd),Matrix.one_mul]

end

open Grid
open WGeo.Yard (time)
open scoped Real

/-- Region for the ray growth condition. `radial` means only on the
marked family (the boost zero set). -/
def Lane [StagePt] (s : Sense) (T : ℝ) (radial : Bool) (x : Stop) : Prop :=
  |x.1| + 2*π ≤ T ∧ (radial = true → badge (cover s x) = 0)

lemma station_ok {t T : ℝ} (h : |t| + 2*π ≤ T) :
    let i := index t
    |station i| ≤ T ∧ |station (i+1)| ≤ T ∧ |time (2*i+1)| ≤ T := by
  obtain ⟨a,b⟩ := index_bounds t
  intro i
  change station i ≤ _ at a
  change _ < station (i+1) at b
  rw [time_step, ← station,abs_le,abs_le,abs_le]
  have c := station_add i
  have ⟨l,r⟩ := abs_le.mp (le_refl |t|)
  constructor
  · exact ⟨by linarith,by linarith⟩
  · exact ⟨⟨by linarith,by linarith⟩,by constructor <;> linarith⟩

lemma focus_pole [StagePt] [Period] [DispersionAPI] {s : Sense} (w : World s)
    (j : ℤ) {p : Point} (hp : p.2 ≠ 0) (h : Focused s (time j) p) :
    Pole p.1 := by
  obtain ⟨n,_,a⟩ := w.focus _ _ hp h
  have b : Pole (S3.polar (time j) n) := by
    have e := Real.sin_sq_add_cos_sq (time j)
    rw [sin_time] at e
    have c : Real.cos (time j)^2 = 1^2 := by rarith [e]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp c with c|c
    · left
      apply Subtype.ext
      change packQ (Real.sin _ • _) (Real.cos _) = _
      rw [sin_time,c,zero_smul]; rfl
    · right
      apply Subtype.ext
      change packQ (Real.sin _ • _) (Real.cos _) = -packQ 0 1
      rw [sin_time,c,zero_smul]
      apply Qext
      · rw [imQ_packQ]
        exact ((congrArg Neg.neg (imQ_packQ ..)).trans (neg_zero)).symm
      · rw [reQ_packQ]
        rfl
  exact a.elim (fun e => e.symm ▸ b) (fun e => e.symm ▸ b.swap)

lemma pole_go [StagePt] [Period] [FlowTheory] [DispersionAPI]
    {s : Sense} (w : World s) (p : Preserves s)
    {T : ℝ} {x : Stop} (hx : Valid x) (h : Lane s T true x) (j : ℤ) :
    Pole (go s (time j) x).2.1 :=
  focus_pole w _ (go_valid w.good s _ hx) (p _ _ _ hx (h.2 rfl))

variable [Request] [Design]

def quiet [Tempo] : ℝ := sigma / (c 9 : ℝ)
def rapid [Tempo] : ℝ := -1.001 * sigma

abbrev FrameWeight := V 3 → Square
abbrev EnergyWeight := ℤ → Point → ℝ

def platen (s : Sense) (f : FrameWeight) : Rate :=
  fun x => (f (label s x.2))⁻¹

def scale (s : Sense) (f : EnergyWeight) (i : ℤ) (x : Stop) : ℝ :=
  f (2*i) (inlight s x.2) / heft x

def spool (s : Sense) (f : EnergyWeight) : Shelf :=
  fun i x => scale s f i x ^ 2 • (1 : Square)

section

variable [Tempo] [StagePt]
  {T L : ℝ} {s : Sense} {R : Rate} {f : FrameWeight}

/-- Normal (angular) return estimate, using the dual stretch criterion. -/
lemma frame_lower (h : FrameBound bothMetric T L f) (p : V 3) :
    Lower L⁻¹ (f p) :=
  ⟨h.symm _, fun v => by
    rw [← rad_sq,mul_comm,← div_eq_mul_inv]
    exact h.lower _ _⟩

lemma platen_level (h : FrameBound bothMetric T L f) : Level (platen s f) := by
  intro x hx a ha
  simp only [platen,label,resize,smul_comm s.val a,h.degree _ a ha]

variable [FlowTheory] [Period] [DispersionAPI]
  (hb : FrameBound bothMetric T L f) (pos : 0 < L) (r : Returns bothMetric T)
  (w : World s) (l : Line R) (h : Carries s R)
  (ct : ∀ x : Stop, Valid x → ContinuousAt (fun y : Stop => kernel s R y (y.1 + -π)) x)
include hb pos r w l h ct

lemma platen_step {j : ℤ} (hj : |time j| ≤ T) (hk : |time (j+1)| ≤ T)
    {p : Point} (hp : p.2 ≠ 0) (ap : Pole p.1) :
    Step s quiet R (platen s f) (platen s f) (time j,p) (time (j+1)) := by
  let q := flight s (time j) (time (j+1)) p
  have hq : q.2 ≠ 0 := w.good.flow_ne s _ _ hp
  obtain ⟨eq,d⟩ := h.dual_step w l ct r hj hk hp ap
  let K := kernel s R (time j,p) (time (j+1))
  refine dual_step (J := K) (a := Real.exp (2*quiet*(time (j+1)-time j))) (Real.exp_pos _)
    (frame_lower hb (label s p)) (frame_lower hb (label s q)) (inv_pos.mpr pos) ?_
  intro v
  have b := hb.future j hj hk (label s q) (label_ne _ hq) v
  change mark _ _ _ (label s q) = _ at eq
  rw [eq,rad_label,rad_label] at b
  unfold K
  rw [d,Q_scale]
  refine (mul_le_mul_of_nonneg_left b (sq_nonneg _)).trans ?_
  let e := π * sigma / (c 9 : ℝ)
  have a : 2*quiet*(time (j+1)-time j) = e+e := by
    rw [time_step]; unfold quiet e; ring
  have m : rad q.2 / rad p.2 * (Real.exp e * rad p.2 / rad q.2) = Real.exp e := by
    field_simp [(rad_pos_iff.mpr hq).ne',(rad_pos_iff.mpr hp).ne']
  rw [a,Real.exp_add,← mul_assoc,← mul_pow,m,← sq]
  exact le_rfl

lemma platen_proto :
    Proto s quiet R (fun _ => platen s f) (Lane s T true) := by
  intro x hx ha i
  obtain ⟨a,b,c⟩ := station_ok ha.1
  let j := 2*i
  have e : station (i+1) = time (j+1+1) := congrArg time (by dsimp only [j]; ring)
  change |station (i+1)| ≤ T at b
  rw [e] at b ⊢
  have a₁ := platen_step hb pos r w l h ct (j := j) a c
    (go_valid l.good s _ hx) (pole_go w h.preserves hx ha j)
  have a₂ := platen_step hb pos r w l h ct (j := j+1) c b
    (go_valid l.good s _ hx) (pole_go w h.preserves hx ha (j+1))
  refine Step.trans (x := go s (station i) x) a₁ ?_ l (go_valid l.good s _ hx)
  rw [go_comp l.good _ _ _ hx]
  exact a₂

end

section

variable [Tempo] [StagePt] {T L : ℝ} {s : Sense} {f : EnergyWeight}

omit [Request] [Design] [Tempo] [StagePt] in
lemma rad_light (s : Sense) (x : Stop) : rad (inlight s x.2).2 = heft x :=
  rad_label ..

lemma scale_bounds (h : WGeo.Ray.Weight bothMetric T L f)
    (s : Sense) (i : ℤ) {x : Stop} (hx : Valid x) :
    scale s f i x ∈ Icc L⁻¹ L := by
  refine ⟨(le_div_iff₀ hx.pos).mpr ((le_of_eq ?_).trans (h.lower ..)),
    (div_le_iff₀ hx.pos).mpr ((h.upper ..).trans (le_of_eq ?_))⟩
  · rw [rad_light,div_eq_mul_inv,mul_comm]
  · rw [rad_light,mul_comm]

lemma scale_level (h : WGeo.Ray.Weight bothMetric T L f) (s : Sense) (i : ℤ) :
    Level (scale s f i) := by
  intro x hx a ha
  rw [scale,scale,resize_heft _ ha]
  simp only [resize,inlight,label,smul_comm s.val a]
  rw [h.degree _ (x.2.1,s.val • x.2.2) a ha,mul_div_mul_left _ _ ha.ne']

variable [FlowTheory] (l : Line (zoom s))
include l

lemma spool_step (h : WGeo.Ray.Weight bothMetric T L f) (pos : 0 < L)
    {i : ℤ} (ha : |station i| ≤ T) (hb : |station (i+1)| ≤ T)
    {p : Point} (hp : p.2 ≠ 0) :
    Step s quiet (zoom s) (spool s f i) (spool s f (i+1)) (station i,p) (station (i+1)) := by
  let x := (station i,p)
  have hx : Valid x := hp
  let t := station (i+1)
  let y := go s t x
  have hy : Valid y := go_valid l.good s t hx
  have e : 2*(i+1) = 2*i+2 := by ring
  have b : f (2*(i+1)) (inlight s y.2) ≤
      Real.exp (quiet * (t-x.1)) * f (2*i) (inlight s x.2) := by
    have d : quiet * (t-x.1) = 2*π*sigma / (c 9 : ℝ) := by
      change quiet * (station (i+1) - station i) = _
      rw [station_add]; unfold quiet; ring
    have a : inlight s y.2 = flow bothMetric .pos (station i) (station (i+1)) (inlight s p) :=
      inlight_flight l.good s _ _ hp
    rw [d,a]
    simpa only [← e] using! h.step _ ha (by rw [← e]; exact hb) (by omega)
      (inlight s p) (label_ne s hp)
  have k : scale s f (i+1) y * (heft y / heft x) ≤
      Real.exp (quiet * (t-x.1)) * scale s f i x := by
    rw [scale,scale,← mul_div_assoc,div_mul_cancel₀ _ hy.pos.ne',← mul_div_assoc]
    exact div_le_div_of_nonneg_right b hx.pos.le
  have n := (inv_pos.mpr pos).le.trans (scale_bounds h s (i+1) hy).1
  have k' := pow_le_pow_left₀ (mul_nonneg n (div_pos hy.pos hx.pos).le) k 2
  intro v
  change Q (spool _ _ _ y) (kernel _ _ x t *ᵥ v) ≤ Real.exp (2*quiet*(t-x.1)) * _
  rw [spool,Q_smul,l.zoom_kernel hx,smul_mulVec,one_mulVec,Q_scale,
    ← mul_assoc, ← mul_pow, spool,Q_smul,
    mul_assoc (2:ℝ), two_mul, Real.exp_add,← sq,← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right k' (by rw [Q_one]; exact self_dot_nonneg _)

lemma spool_proto (h : WGeo.Ray.Weight bothMetric T L f) (pos : 0 < L) :
    Proto s quiet (zoom s) (spool s f) (Lane s T false) := by
  intro x hx ha i
  obtain ⟨a,b,_⟩ := station_ok ha.1
  exact spool_step l h pos a b (go_valid l.good s _ hx)

lemma rapid_step (r : Rates bothMetric T L)
    {i : ℤ} (ha : |station i| ≤ T) (hb : |station (i+1)| ≤ T)
    {p : Point} (hp : p.2 ≠ 0) (ap : Pole p.1) :
    Step s rapid (zoom s) (fun _ => 1) (fun _ => 1) (station i,p) (station (i+1)) := by
  let x := (station i,p)
  have hx : Valid x := hp
  let t := station (i+1)
  let y := go s t x
  have a := (land l.good s r.toReturns ha hb hp ap).1
  have b := r.energy ha hb (by omega) _ (label_ne s hp)
  rw [← a,rad_label,rad_label] at b
  have k : heft y / heft x ≤ Real.exp (rapid*(t-x.1)) := by
    rw [div_le_iff₀ hx.pos,mul_comm]; exact b
  intro v
  change Q 1 (kernel _ _ x t *ᵥ v) ≤ Real.exp (2*rapid*(t-x.1)) * Q 1 v
  rw [l.zoom_kernel hx,smul_mulVec,one_mulVec,Q_scale,
    mul_assoc (2:ℝ),two_mul, Real.exp_add,← sq,Q_one]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (div_nonneg (rad_nonneg _) hx.pos.le) k _) (self_dot_nonneg _)

lemma rapid_proto [Period] [DispersionAPI] (r : Rates bothMetric T L) (w : World s)
    (p : Preserves s) :
    Proto s rapid (zoom s) (fun _ _ => 1) (Lane s T true) := by
  intro x hx ha i
  obtain ⟨a,b,_⟩ := station_ok ha.1
  exact rapid_step l r a b (go_valid l.good s _ hx) (pole_go w p hx ha _)

end

omit [Request] [Design] in
lemma Cord.label {x y : Hy Stop} (d : Cord b A x y) (s : Sense) :
    Couple b A (label s x.2) (label s y.2) :=
  (Couple.const _).smul d.spatial.snd

omit [Request] [Design] in
lemma Valid.label_slim {x : Stop} (hx : Valid x) (s : Sense) : InBand (label s (Rays.slim x).2) := by
  rw [InBand,rad_label, ← heft,hx.slim_heft]; norm_num

variable [Scene] [Pace] [Stage] {T L : Hy ℝ}

lemma scale_heavy {f : Hy EnergyWeight} (h : Ev (Weight bothMetric T L f))
    (pos : Ev (0 < L)) (hl : L ≲[b] 1)
    (s : Sense) (i : Hy ℤ) {x : Hy Stop} (hx : Ev (Valid x)) :
    Heavy b (scale s f i x) ∧ ‖scale s f i x‖ ≲[b] 1 := by
  have e : Ev (L⁻¹ ≤ scale s f i x ∧ scale s f i x ≤ L) :=
    (h.and hx).mono fun h => scale_bounds h.1 _ _ h.2
  exact ⟨(Heavy.inv pos hl).mono e.left,by ugrow [e,pos,hl]⟩

lemma spool_pad {f : Hy EnergyWeight} (h : Ev (Weight bothMetric T L f))
    (pos : Ev (0 < L)) (hl : L ≲[b] 1) (s : Sense) (i : Hy ℤ) :
    Pad b (spool s f i) where
  level := h.mono fun h x hx a ha => by simp only [spool,scale_level h _ _ _ hx a ha]
  strong hx :=
    .smul .one (by
      have p := (scale_heavy h pos hl s i hx.nz).1
      simp only [sq]; exact p.mul p)
  cord {A x y} d := by
    have e : Ev (|scale s f i x-scale s f i y| ≤
        L * ‖pack (inlight s (slim x).2)-pack (inlight s (slim y).2)‖) := by
      filter_upwards [h,d.left.nz,d.right.nz] with _ h hx hy
      change Valid _ at hx hy
      rw [← (scale_level h s i).slim hx, ← (scale_level h s i).slim hy,
        scale,scale, hx.slim_heft,hy.slim_heft,div_one,div_one]
      exact h.lip _ _ _ (hx.label_slim _) (hy.label_slim _)
    have v : Couple b A (pack (inlight s (slim x).2)) (pack (inlight s (slim y).2)) :=
      d.slim.spatial.fst.prod (d.slim.label s)
    have c : Couple b A (scale s f i x) (scale s f i y) :=
      ⟨(scale_heavy h pos hl s i d.left.nz).2,(scale_heavy h pos hl s i d.right.nz).2,
        by ugrow [e,hl,v.delta]⟩
    simp only [spool,sq]
    exact (c.mul c).smul (.const _)

lemma platen_size {f : Hy FrameWeight} (h : Ev (FrameBound bothMetric T L f))
    (pos : Ev (0 < L)) (hl : L ≲[b] 1) (s : Sense) (x : Hy Stop) :
    ‖platen s f x‖ ≲[b] 1 := by
  have e : Ev (‖platen s f x‖ ≤ L) := by
    filter_upwards [h,pos] with _ h pos
    exact ((frame_lower h _).inv_norm (inv_pos.mpr pos)).trans (inv_inv _).le
  ugrow [e,hl]

lemma platen_pad {f : Hy FrameWeight} (h : Ev (FrameBound bothMetric T L f))
    (pos : Ev (0 < L)) (hl : L ≲[b] 1) (s : Sense) :
    Pad b (platen s f) where
  level := h.mono fun h => platen_level h
  strong {x} _ := by
    let M : Hy Square := f (label s x.2)
    have lo : Ev (Lower L⁻¹ M) := h.mono fun h => frame_lower h _
    have up : Ev (‖M‖ ≤ L) := h.mono fun h => h.upper _
    have hm := Strong.of_lower lo (Heavy.inv pos hl)
    have sq := hm.pullback (K := M) (platen_size h pos hl s x) (by ugrow [up,hl])
      ((lo.and pos).mono fun h => mul_nonsing_inv _ (h.1.unit (inv_pos.mpr h.2)))
    exact sq.congr ((lo.and pos).mono fun h => pull_inv h.1 (inv_pos.mpr h.2))
  cord {A x y} d := by
    let P : Hy Square := platen s f (slim x)
    let S : Hy Square := platen s f (slim y)
    let D : Hy Square := f (label s (slim y).2) - f (label s (slim x).2)
    have a : Ev (platen s f x-platen s f y = P * D * S) := by
      filter_upwards [h,pos,d.left.nz,d.right.nz] with _ h pos hx hy
      rw [← (platen_level h).slim hx,← (platen_level h).slim hy]
      unfold P S D platen
      have hm := fun p => (frame_lower h p).unit (inv_pos.mpr pos)
      rw [Matrix.mul_sub, nonsing_inv_mul _ (hm _), Matrix.sub_mul,
        Matrix.mul_assoc, mul_nonsing_inv _ (hm _),Matrix.mul_one,Matrix.one_mul]
    have e : Ev (‖D‖ ≤ L * ‖label s (slim y).2 - label s (slim x).2‖) := by
      filter_upwards [h,d.left.nz,d.right.nz] with _ h hx hy
      exact h.lip _ _ (Valid.label_slim hy _) (Valid.label_slim hx _)
    refine ⟨platen_size h pos hl s x, platen_size h pos hl s y, ?_⟩
    have bd : ‖P * D * S‖ ≲[b] A := by
      ugrow [mm_bound P D,mm_bound (P * D) S,hl,e,(d.slim.label s).symm.delta,
        show ‖P‖ ≲[b] 1 from platen_size h pos hl s _,
        show ‖S‖ ≲[b] 1 from platen_size h pos hl s _]
    vgrow [a,bd]

/-- Rate assumptions used in the interpolation. -/
structure Ticket (b : Budget) (T L : Hy ℝ) : Prop where
  speed : sigma ≲ 1
  rates : Ev (Rates bothMetric T L)
  pos : Ev (0 < L)
  cost : L ≲[b] 1

namespace Ticket

variable (t : Ticket b T L)
include t

lemma quiet_bound : quiet ≲ 1 := by unfold quiet; ugrow [t.speed]
lemma rapid_bound : rapid ≲ 1 := by unfold rapid; ugrow [t.speed]

variable [Cabin] [FlowTheory]

lemma global_zoom (s : Sense) :
    ∃ G D : Hy Rate, Crisp b s quiet (zoom s) (Lane s T false) G D := by
  obtain ⟨f,h⟩ := ev_exists.mp (t.rates.mono fun r => r.has_weight)
  refine interpolate s (zoom_motor s) t.quiet_bound
    (spool_pad h t.pos t.cost s) ?_
  filter_upwards [h,t.pos,(zoom_motor s).line] with _ h p l
  exact spool_proto l h p

variable [DispersionAPI] [Studio]

lemma radial_zoom (s : Sense) :
    ∃ G D : Hy Rate, Crisp b s rapid (zoom s) (Lane s T true) G D := by
  refine interpolate s (zoom_motor s) t.rapid_bound (W := fun _ _ => 1) ?_ ?_
  · exact fun _ => ⟨.of_forall (fun _ _ _ _ => rfl), fun _ _ _ _ => .const _,fun _ => .one⟩
  · filter_upwards [t.rates,(zoom_motor s).line,world s,preserves s] with _ r l w p
    exact rapid_proto l r w p

lemma boost {s : Sense} {F : Hy (Panel Square)}
    (hf : Ink .base 1 0 F) (e : Ev (Leads s F)) :
    ∃ G D : Hy Rate, Crisp b s quiet (covered s F) (Lane s T true) G D := by
  obtain ⟨f,h⟩ := ev_exists.mp (t.rates.mono fun r => r.has_frame)
  have m := hf.motor s
  refine interpolate s m t.quiet_bound (W := fun _ => platen s f)
    (fun _ => platen_pad h t.pos t.cost s) ?_
  filter_upwards [h,t.pos,t.rates,world s,m.line,carries hf e,
    m.continuous_lag s (τ := -π) (by ugrow [])] with _ h p r w l c ct
  exact platen_proto h p r.toReturns w l c ct

end Ticket

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Rays
