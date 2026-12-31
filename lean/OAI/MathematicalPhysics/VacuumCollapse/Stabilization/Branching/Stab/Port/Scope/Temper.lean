module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Calibration
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope

/-!
# Interpolating at a deformation

For the stability/low regularity analysis through the remote corner,
we'll use smooth two-parameter local interpolations on a given square of a
grid, in **rescaled parameters**. (Polynomial rescaling to make low
derivatives modest, even small.)

Here: the basic input to that analysis. `Film` interpolates geometry,
frame and modal fields. `Gentle` gives low-order estimates including under
remote translation.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open _root_.Set _root_.Filter Topology SmoothBranching.Ultra Cal SmoothBranching.Geometry SmoothBranching.Bichar Branching.EAlg SmoothBranching.EAlg SmoothBranching.Generic
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {e : Env} {n : ℕ} {b : Scope e n}

abbrev Param := ℝ × ℝ

structure Film (θ : Turf) where
  rates : Frame.Rates
  g : Param → Met
  s : Param → ℝ → Frame.Slot θ.a
  voice : Param → Body θ

namespace Film

abbrev u {θ} (f : Film θ) (p : Param) : V 4 → Ten ℝ := (f.voice p).u.uncurry
abbrev w {θ} (f : Film θ) (p : Param) (t : ℝ) := ((f.voice p).slots t).frame

end Film

def still [Tracks] (b : Scope e n) (v : V n) : Film e.θ :=
  ⟨b.τ.rates,fun _ => b.g,fun _ => b.slots,fun _ => (b.mode v).body⟩

def dimRate (b : Scope e n) : ℝ := 0.1 * b.glowRate

abbrev level (θ : Turf) : ℕ := θ.a + 30

open scoped _root_.ContDiff

section
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]

abbrev TC (k : ℕ∞ω) (f : Hy (E → F)) := TendsCAt k uf (@f)

lemma tc_pad {k} {x : E} {f : Hy (E → F)} {g} (h : TC k f g x) :
    TC k (fun y : Param × E => f y.2) (fun y => g y.2) (0,x) :=
  contDiffAt_snd.tendsCAt.andThen (x := ((0 : Param),x)) h

end

/-- Geometry interpolation, including symmetry. -/
structure Plain (b : Scope e n) (f : Hy (Film e.θ)) : Prop where
  rates : Near (𝓝 b.τ.rates) f.rates
  g {x} : x ∈ room → TC (level e.θ) (Function.uncurry f.g) (fun y => b.g y.2) (0,x)
  s (t) : TC (level e.θ) (Function.uncurry f.s) (fun y => b.slots y.2) (0,t)
  periodic : Ev (∀ p (k : ℤ), Function.Periodic (f.g p) (tx (k * b.P) 0) ∧
    Function.Periodic (f.s p) (k * b.P))
  symm : Ev (∀ p x, x ∈ room → (f.g p x).IsSymm)

def narrow (P : ℝ) := Ioo (-P) (2 * P)

section
variable [Tracks]

/-- Low regularity convergence before `T`, also remotely with mode weight. -/
structure Gentle (b : Scope e n) (v : V n) (T : ℝ) (f : Hy (Film e.θ)) : Prop
    extends b.Plain f where
  u {x : V 4} : x 0 < T →
    TC (level e.θ) (Function.uncurry f.u) (fun y => (b.mode v).u.uncurry y.2) (0,x)
  w {t} : t < T →
    TC (level e.θ) (Function.uncurry f.w) (fun y => tilt (b.mode v) y.2) (0,t)
  far_u {k : Hy ℤ} {x : V 4} : Near atBot (k*b.P) → x 0 ∈ narrow b.P →
    TC (level e.θ) (fun y : Param × V 4 =>
      Real.exp (b.dimRate * (k*b.P)) • f.u y.1 (y.2 + tx (k*b.P) 0)) 0 (0,x)
  far_w {k : Hy ℤ} {t} : Near atBot (k*b.P) → t ∈ narrow b.P →
    TC (level e.θ) (fun y : Param × ℝ =>
      Real.exp (b.dimRate * (k*b.P)) • f.w y.1 (y.2 + k*b.P)) 0 (0,t)

end

/-! ## From past control of the voice -/

section
open scoped SmoothBranching.Ultra.UPar
open SmoothBranching.Gauge

variable {θ : Turf}

section
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F]
    {k j : ℕ} {f : Hy (E → F)} {x : E}

lemma tc_zero (h : ∀ y : Hy E, Near (𝓝 x) y →
    Ev (ContDiffAt ℝ k f y) ∧ jnorm k f y ≺ 1) : TC k f 0 x := by
  refine .of_near_jet contDiffAt_const fun y hy => ⟨(h y hy).1,fun i hi => ?_⟩
  rw [iteratedFDeriv_zero]
  exact squeeze_zero_norm (fun _ => jnorm_le_iff.mp le_rfl i (Nat.cast_le.mp hi))
    (near_zero_iff.mpr (h y hy).2)

lemma tc_cube [CompleteSpace F] {g : E → F} {s : Set E}
    (ls : k < j) (ho : IsOpen s) (hx : x ∈ s)
    (mg : (ofNorm.cube j s).mem g) (h : f - g ≺₀g[ofNorm.cube j s] 1) : TC k f g x := by
  obtain ⟨_,a⟩ := mg
  have cd := (Ground.cube_contDiffOn (cube_of_le a ls) ho).contDiffAt (ho.mem_nhds hx)
  have sub : TC k (f - g) 0 x := by
    obtain ⟨_,b,h⟩ := h
    refine tc_zero fun y hy => ?_
    have d := hy.ev (ho.mem_nhds hx)
    exact ⟨(b.and d).mono (fun e =>
      (Ground.cube_contDiffOn (cube_of_le e.1 ls) ho).contDiffAt (ho.mem_nhds e.2)),
      Bound.trans_strict (.of_le (.of_forall (jnorm_nonneg ..)) ((b.and d).mono
        (fun e => Ground.cube_jnorm (cube_of_le e.1 ls) ho e.2)))
        ((Budget.little_base.mp h).strict (.of_forall one_ne_zero))⟩
  simpa using sub.add cd.tendsCAt

end

def back (θ : Turf) (P r : ℝ) (N : ℤ) : Gauge (Body θ) :=
  (Body.pastSound θ P r).pull (Body.shift P N)

variable {P r : ℝ} {N : ℤ} {a : Body θ} {A : Hy (Body θ)}

lemma back_valid : (back θ P r N).Valid :=
  Body.pastSound_valid.pull (map_add _) (map_smul _)

lemma back_at {M} (h : back θ P r N a M) {k : ℤ} (le : k ≤ N) :
    Body.volume θ (wide P) (Body.shift P k a) (M * Green.weight (r*P) (k-N)) := by
  change Body.pastSound θ P r (Body.shift P N a) M at h
  simpa [Body.shift_shift] using Body.pastSound_at h (sub_nonpos.mpr le)

structure Approximates {E : Type} [AddCommGroup E] (g : Gauge E) (a : E) (A : Hy E) : Prop where
  mem : g.mem a
  tiny : A - a ≺₀g[g] 1

lemma approx_refl {E : Type} [AddCommGroup E] [Module ℝ E] {g : Gauge E} {a : E}
    (ok : g.Valid) (m : g.mem a) : Approximates g a a :=
  ⟨m,by simp only [sub_self]; exact ok.evValid.zero⟩

lemma Approximates.bound {E : Type} [AddCommGroup E] [Module ℝ E] {g : Gauge E}
    {v : E} {V : Hy E} (h : Approximates g v V) (ok : g.Valid) :
    V ≲g[g] 1 := by
  simpa using ok.evValid.add h.tiny.bound (ok.bound_const h.mem)

lemma Approximates.year (h : Approximates (back θ P r N) a A)
    {k : ℤ} (le : k ≤ N) :
    Approximates (Body.volume θ (wide P)) (Body.shift P k a) (Body.shift P k A) where
  mem := let ⟨_,m⟩ := h.mem; ⟨_,back_at m le⟩
  tiny := by
    simp only [← map_sub]
    obtain ⟨_,m,h⟩ := h.tiny
    refine ⟨_,m.mono (fun d => back_at d le), ?_⟩
    rw [Budget.little_base] at *
    simpa only [mul_one] using h.mul_bound (.const (Green.weight (r*P) (k-N)))

lemma Approximates.distant (h : Approximates (back θ P r N) a A)
    (pos : 0 < P) {s} (lt : 0 < s + r)
    {k : Hy ℤ} (far : Near atBot (k*P)) :
    Approximates (Body.volume θ (wide P)) 0 (Real.exp (s*(k*P)) • Body.shift P k A) where
  mem := ⟨_,Body.volume_valid.zero⟩
  tiny := by
    simp only [sub_zero]
    obtain ⟨M,m,h⟩ := h.bound back_valid
    refine ⟨Real.exp ((s+r)*(k*P) - r*P*N) * M, ?_, ?_⟩
    · filter_upwards [m,far.ev (eventually_le_atBot (N*P))] with i m d
      have z := Body.volume_valid.smul (Real.exp (s*(k*P))) (back_at m (k := k)
        (by exact_mod_cast le_of_mul_le_mul_right d pos))
      rw [abs_of_pos (Real.exp_pos _), mul_comm M, ← mul_assoc _ _ M, Green.weight,
        ← Real.exp_add, Int.cast_sub] at z
      convert z using 3
      ring
    · have a : Real.exp ((s+r)*(k*P) - r*P*N) ≺ 1 := near_zero_iff.mp
        (Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right _ _ (far.tendsto.const_mul_atBot lt)))
      refine Budget.little_base.mpr ?_
      simpa only [mul_one] using a.little.mul_bound (Budget.bound_base.mp h)

lemma Approximates.tc (h : Approximates (Body.volume θ (wide P)) a A)
    (valid : θ.Valid) :
    (∀ (x : V 4), x 0 ∈ narrow P → TC (level θ) A.u.uncurry a.u.uncurry x) ∧
    (∀ t ∈ narrow P, TC (level θ) (fun y => (A.slots y).frame) (fun y => (a.slots y).frame) t) := by
  have sub : narrow P ⊆ wide P := Ioo_subset_Icc_self
  have : 100 * (θ.a + 30) ≤ θ.S := by upar at valid.tower
  obtain ⟨_,m⟩ := h.mem
  have w := Body.volume_restrict m sub
  constructor
  · intro x hx
    refine tc_cube ?_ (isOpen_Ioo.preimage (continuous_apply 0)) hx
      ⟨_,w.1⟩ (h.tiny.map (.of_forall fun _ d => (Body.volume_restrict d sub).1))
    unfold level; omega
  · intro t ht
    refine TendsCAt.fst (tc_cube ?_ isOpen_Ioo ht ⟨_,w.2⟩ (f := A.slots)
      (h.tiny.map (.of_forall fun _ d => (Body.volume_restrict d sub).2)))
    unfold level; omega

/-- Testing principle for low interpolation. -/
def Vocal {E : Type} [AddCommGroup E] [Module ℝ E] (k : ℕ) (g : Gauge E)
    (a : E) (f : Hy (Param → E)) : Prop :=
  ∀ {F X : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L : Hy (E →ₗ[ℝ] (X → F))) (l : E →ₗ[ℝ] (X → F)) {x : X},
  (∀ {a} {A : Hy E}, Approximates g a A → TC k (L A) (l a) x) →
    TC k (fun y : Param × X => L (f y.1) y.2) (fun y => l a y.2) (0,x)

def traceU : Body θ →ₗ[ℝ] (V 4 → Ten ℝ) where
  toFun a := a.u.uncurry
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def traceW : Body θ →ₗ[ℝ] (ℝ → Frame.Slot θ.a) where
  toFun a := fun t => (a.slots t).frame
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma year_lt (hp : 0 < P) {t} (ht : t < N*P) : ∃ k ≤ N, t - k*P ∈ narrow P := by
  obtain ⟨k,⟨h,g⟩,_⟩ := existsUnique_add_zsmul_mem_Ico hp t 0
  simp only [zsmul_eq_mul] at h g
  have : ↑(-k : ℤ) ≤ (N:ℝ) := le_of_mul_le_mul_right (by push_cast; linarith) hp
  exact ⟨_,Int.cast_le.mp this,by push_cast; exact ⟨by linarith,by linarith⟩⟩

lemma u_shift (P : ℝ) (k : ℤ) (a : Body θ) (x : V 4) :
    (Body.shift P k a).u.uncurry x = a.u.uncurry (x + tx (k*P) 0) := by
  simp [sp_add, Ground.uncurry_apply]

lemma Plain.gentle [Tracks] {f : Hy (Film e.θ)} {v : V n} {T : ℝ}
    (hp : 0 < b.P) (lt : 0 < b.dimRate + b.r) (valid : e.θ.Valid)
    (h : Plain b f) (le : T ≤ N*b.P)
    (vc : Vocal (level e.θ) (back _ b.P b.r N) (b.mode v).body f.voice) :
    Gentle b v T f where
  toPlain := h
  u {x} ht := by
    obtain ⟨k,hk,m⟩ := year_lt hp (ht.trans_le le)
    refine vc traceU traceU (fun {a A} ha => ?_)
    let d := tx (k*b.P) (0 : V 3)
    have hx : (x-d) 0 ∈ narrow b.P := by simpa [d]
    have t := ((ha.year hk).tc valid).1 (x-d) hx
    simpa only [u_shift, d, sub_add_cancel] using!
      (contDiffAt_id.sub (contDiffAt_const (c := d))).tendsCAt.andThen t
  w {x} ht := by
    obtain ⟨k,hk,m⟩ := year_lt hp (ht.trans_le le)
    refine vc traceW traceW (fun {a A} ha => ?_)
    have t := ((ha.year hk).tc valid).2 _ m
    simpa only [Body.slots_shift, sub_add_cancel] using!
      (contDiffAt_id.sub (contDiffAt_const (c := k*b.P))).tendsCAt.andThen t
  far_u {k x} far hx := by
    simp only [Film.u, ← u_shift]
    exact vc (traceU.comp (Real.exp (b.dimRate*(k*b.P)) • Body.shift b.P k)) 0
      (fun ha => ((ha.distant hp lt far).tc valid).1 x hx)
  far_w {k x} far hx := vc (traceW.comp (Real.exp (b.dimRate*(k*b.P)) • Body.shift b.P k)) 0
    (fun ha => ((ha.distant hp lt far).tc valid).2 x hx)

end

attribute [local irreducible] Body.pastSound

/-! ## Unparameterized nudges -/

section

open SmoothBranching.Gauge
variable [SiteCore] [Tracks] [Cusp.Engine]

lemma Pod.quick (p : b.Pod) : 0 < b.dimRate + b.r := by
  unfold dimRate glowRate
  linarith only [p.slow,p.neg]

lemma Pod.basis (p : b.Pod) :
    (∀ k : ℤ, Function.Periodic b.g (tx (k*b.P) 0) ∧ Function.Periodic b.slots (k*b.P)) ∧
    (∀ x ∈ room, (b.g x).IsSymm) :=
  ⟨fun k => ⟨p.per_g k,fun _ => congrArg Cusp.Slots.frame (p.per_slots k _)⟩,
    fun _ hx => (p.hut.regular hx).sliced.isSymm⟩

lemma Pod.plain (p : b.Pod) (s : b.Spire) (v) : Plain b (b.still v) where
  rates := tendsto_const_nhds
  g _ := (((p.hut.high.of_le (Nat.cast_le.mpr (le_trans (by unfold level; omega) (ample p.valid)))).comp
    contDiff_snd).contDiffAt).tendsCAt
  s _ := ((s.frame.of_le (WithTop.coe_le_coe.mpr le_top)).comp contDiff_snd).contDiffAt.tendsCAt
  symm := .of_forall (fun _ => p.basis.2)
  periodic := .of_forall (fun _ => p.basis.1)

variable [StateAPI] [Green.Cold] [Green.Dichotomy]

lemma Pod.shift_body (p : b.Pod) (N : ℤ) (v) :
    Body.shift b.P N (b.mode v).body = (b.mode ((b.A ^ N) v)).body :=
  congrArg Song.body (p.mode_shift N v)

variable [TransportAPI]

lemma Pod.mem (p : b.Pod) (N : ℤ) (v) :
    (back _ b.P b.r N).mem (b.mode v).body := by
  obtain ⟨_,w⟩ := p.deck.cost p.ready
  change ∃ _, Body.pastSound _ _ _ (Body.shift _ _ _) _
  rw [p.shift_body]
  exact ⟨_,w.body.2 (x := (b.A ^ N) v) le_rfl⟩

lemma Pod.still (p : b.Pod) (s : b.Spire) (v T) : Gentle b v T (b.still v) := by
  obtain ⟨N,h⟩ := exists_int_gt (T / b.P)
  refine (p.plain s v).gentle p.pos p.quick p.valid ((div_lt_iff₀ p.pos).mp h).le ?_
  intro F X _ _ _ _ L l x e
  exact tc_pad (e (approx_refl back_valid (p.mem N v)))

variable [Stage] {c : Hy (Scope e n)}

lemma Adjust.approx (h : Adjust b c) (N : ℤ) (v) :
    Approximates (back _ b.P b.r N) (b.mode v).body (c.mode v).body := by
  let w : Hy (V n) := (c.A ^ N) v
  let z := (b.A ^ N) v
  have norm (u : V n) : u ≲g[ofNorm] 1 := ofNorm_valid.bound_const ⟨_,le_rfl⟩
  have d : w - z ≺₀g[ofNorm] 1 := by simpa using (h.deck.action N).apply (norm v)
  have wb : w ≲g[ofNorm] 1 := by simpa using ofNorm_valid.evValid.add d.bound (norm z)
  obtain ⟨_,cost⟩ := h.pod.deck.cost h.pod.ready
  let g := Body.pastSound e.θ b.P b.r
  have op : (fun v => (b.mode v).body) ≲g[ofNorm.op g] 1 :=
    (ofNorm_valid.op Body.pastSound_valid).bound_const ⟨_,cost.body⟩
  have a := Body.pastSound_valid.evValid.add (h.deck.body.apply wb) (op.apply_right d)
  rw [mul_one] at a
  refine ⟨h.pod.mem N v,?_⟩
  change Body.shift b.P N ((c.mode v).body - (b.mode v).body) ≺₀g[g] 1
  apply a.congr
  filter_upwards [h.period,h.pod'] with i e p
  change ((c.τ.slow b.r c.f) w).body - (b.mode w).body + (b.mode (w-z)).body = _
  rw [map_sub, map_sub, sub_add_sub_cancel, map_sub, h.pod.shift_body,
    ← h.rate, ← e, p.shift_body]
  rfl

lemma Adjust.still (h : Adjust b c) (v T) : Gentle b v T (c.still v) := by
  have m : Plain b (c.still v) := {
    rates := h.nudge.rates
    g := fun {_} hx => tc_pad (h.nudge.west _ hx)
    s := fun _ => tc_pad (h.nudge.frame _ (mem_univ _))
    symm := h.pod'.mono (fun p _ => p.basis.2)
    periodic := by
      filter_upwards [h.pod', h.period] with i p eq
      rw [← eq]
      exact fun _ => p.basis.1
  }
  obtain ⟨N,k⟩ := exists_int_gt (T / b.P)
  refine m.gentle h.pod.pos h.pod.quick h.pod.valid ((div_lt_iff₀ h.pod.pos).mp k).le ?_
  intro F X _ _ _ _ L l x d
  exact tc_pad (d (h.approx N v))

end

/-! ## Interpolation

The nodes of one square in parameter space are 0 and `K^m step` in
each coordinate. Work for sufficiently large standard `m`.
-/

open SmoothBranching.Stab.Port.Grid (axes)

lemma K_one [UIdx] : 1 ≤ K :=
  le_trans (by norm_num) (le_max_left (2 : ℝ) _)

lemma K_pos [UIdx] : 0 < K := one_pos.trans_le K_one

def mark (m : ℕ) (i : ℕ) : HC ℝ := if i ∈ bits then K^m * step else 0

def node (m : ℕ) : HC Param := (mark m 0, mark m 1)

def dirs := axes.powerset.erase ∅

def tone (d : Finset ℕ) (p : Param) := ∏ i ∈ d, if i = 0 then p.1 else p.2

lemma tone_cd (d) : ContDiff ℝ ∞ (tone d) := by
  apply contDiff_prod
  intro i _
  split_ifs
  · exact contDiff_fst
  · exact contDiff_snd

section
variable {E : Type} [AddCommGroup E] [Module ℝ E] [UIdx]

def pen (m : ℕ) (d : Finset ℕ) (x : Cu E) :=
  ((K^m)^d.card)⁻¹ • coef d x

def paint (m : ℕ) (x : Cu E) (p : Param) : E :=
  vertex ∅ x + ∑ d ∈ dirs, tone d p • pen m d x

lemma paint_map {F : Type} [AddCommGroup F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) (m : ℕ) (x : Cu E) (p) :
    L (paint m x p) = paint m (L x) p := by
  simp only [paint,map_add,map_sum,map_smul,pen,coef_map]
  rfl

lemma painted (m : ℕ) (x : Cu E) : OnCube axes (paint m x (node m) = x) := by
  intro _ hs
  let y d := tone d (node m) • pen m d x
  have coord (i) (hi : i ∈ axes) :
      (if i = 0 then (node m).1 else (node m).2) = mark m i := by
    simp [axes] at hi
    rcases hi with rfl|rfl <;> rfl
  calc
    _ = ∑ d ∈ axes.powerset, y d := by
      rw [← Finset.add_sum_erase _ y (show ∅ ∈ axes.powerset by simp)]
      unfold paint
      congr 1
      simp [y,tone,pen]
    _ = ∑ d ∈ bits.powerset, y d := by
      symm
      refine Finset.sum_subset (Finset.powerset_mono.mpr hs) ?_
      intro d hd hz
      simp at hz
      obtain ⟨i,id,ib⟩ := Finset.not_subset.mp hz
      have z : tone d (node m) = 0 := Finset.prod_eq_zero id (by
        rw [coord _ (Finset.mem_powerset.mp hd id)]; exact ite_eq_right ib)
      simp [y,z]
    _ = ∑ d ∈ bits.powerset, cdif d x := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have w : tone d (node m) = (K^m*step)^d.card := by
        rw [← Finset.prod_const]
        exact Finset.prod_congr rfl fun i h =>
          let g := Finset.mem_powerset.mp hd h
          (coord i (hs g)).trans (ite_eq_left g)
      dsimp [y,pen]
      rw [w,mul_pow,coef_eq,smul_smul,smul_smul]
      field_simp [step_pos.ne',K_pos.ne']
      simp
    _ = _ := sum_cdif _ _

end

lemma dirs_spec {d} (h : d ∈ dirs) : d ⊆ axes ∧ d.Nonempty :=
  ⟨Finset.mem_powerset.mp (Finset.mem_erase.mp h).2,
    Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp h).1⟩

lemma huge_inv : K⁻¹ ≺ 1 := near_zero_iff.mp
  (tendsto_inv_atTop_zero.comp (tendsto_atTop.2 fun c => (huge_K.const_lt c).mono fun h => h.le))

lemma wash {x : Hy ℝ} (hx : poly.ok x) {k : ℕ} (hk : 0 < k) :
    ∀ᶠ m : ℕ in atTop, ((K^m)^k)⁻¹ * x ≺ 1 := by
  obtain ⟨d,s,h⟩ := huge_K.poly_ok_iff.mp hx
  obtain ⟨r,e⟩ := std_zero_iff.mp s
  obtain ⟨n,lt⟩ := exists_nat_gt r
  filter_upwards [eventually_ge_atTop (n+1)] with m g
  refine Bound.trans_strict (.of_abs_le ?_) huge_inv
  filter_upwards [h,e] with i h e
  rw [abs_mul, abs_of_pos (inv_pos.mpr K_pos), abs_of_pos (by have := K_pos; positivity)]
  rw [e] at h
  have t : |x| ≤ K^n := by
    rw [← Real.rpow_natCast]
    exact h.trans (Real.rpow_le_rpow_of_exponent_le K_one lt.le)
  rw [inv_mul_le_iff₀ (pow_pos (pow_pos K_pos _) _), ← div_eq_mul_inv, le_div_iff₀ K_pos, ← pow_mul]
  exact (mul_le_mul_of_nonneg_right t K_pos.le).trans (by
    rw [← pow_succ]
    exact pow_le_pow_right₀ K_one (g.trans (Nat.le_mul_of_pos_right _ hk)))

section
variable {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma paint_tc {x : HC (X → F)} {k : ℕ} {b : X → F} {z m}
    (base : TC k (vertex ∅ x) b z)
    (top : ∀ d ∈ dirs, TC k (pen m d x) 0 z) :
    TC k (Function.uncurry (paint m x)) (fun y => b y.2) (0,z) := by
  have wt (d) : TC k (fun y : Param × X => tone d y.1) (fun y => tone d y.1) (0,z) :=
    (contDiff_fst.contDiffAt.tendsCAt.andThen
      ((tone_cd d).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt.tendsCAt)
  simpa only [Function.uncurry,paint,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,
    Pi.zero_apply,smul_zero,Finset.sum_const_zero,add_zero] using!
    (tc_pad base).add (TendsCAt.sum fun d h => (wt d).smul (tc_pad (top d h)))

end

lemma paint_vocal {E : Type} [AddCommGroup E] [Module ℝ E] {g : Gauge E} {x : HC E} {a : E}
    (k) (ok : g.Valid) (base : Approximates g a (vertex ∅ x))
    (high : ∀ d ∈ dirs, coef d x ≲g[poly,g] 1) :
    ∀ᶠ m in atTop, Vocal k g a (paint m x) := by
  have e (d) (h : d ∈ dirs) : ∀ᶠ m in atTop, Approximates g 0 (pen m d x) := by
    obtain ⟨_,b,c⟩ := high d h
    filter_upwards [wash (poly.bound_one.mp c) (Finset.card_pos.mpr (dirs_spec h).2)] with m mlt
    refine ⟨⟨_,ok.zero⟩, ?_⟩
    simp only [sub_zero]
    refine ⟨_,?_,Budget.little_base.mpr mlt.little⟩
    filter_upwards [b] with i b
    have q := inv_pos.mpr (pow_pos (pow_pos K_pos m) d.card)
    simpa only [abs_of_pos q] using! ok.smul (((K^m)^d.card)⁻¹) b
  filter_upwards [(eventually_all_finset dirs).mpr e] with m mlt
  intro F X _ _ _ _ L l z test
  simp only [paint_map]
  apply paint_tc (test base)
  intro d h
  simpa only [pen,coef_map,map_smul,map_zero] using test (mlt d h)

section
variable {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : HC (X → F)} {k : ℕ} {s : Set X} {b : X → F}

lemma paint_mural (ho : IsOpen s)
    (base : ∀ z ∈ s, TC k (vertex ∅ x) b z)
    (cd : Ev (∀ d ∈ dirs, ∀ z ∈ s, ContDiffAt ℝ k (coef d x) z))
    (high : ∀ d ∈ dirs, ∀ z : Hy X, Ev (z ∈ s) → jnorm k (coef d x) z ≲[poly] 1) :
    ∀ᶠ m in atTop, ∀ z ∈ s,
      TC k (Function.uncurry (paint m x)) (fun y => b y.2) (0,z) := by
  have e (d) (h : d ∈ dirs) : ∀ᶠ m in atTop, ∀ z ∈ s, TC k (pen m d x) 0 z := by
    obtain ⟨_,p,-,b⟩ := poly.uniform (· ∈ s) (jnorm k (coef d x)) (fun _ => 1) (high d h)
    filter_upwards [wash p (Finset.card_pos.mpr (dirs_spec h).2)] with m mlt
    intro z hz
    refine tc_zero fun y hy => ?_
    have ys := hy.ev (ho.mem_nhds hz)
    have yc := (cd.and ys).mono (fun a => a.1 d h _ a.2)
    refine ⟨yc.mono (fun c => c.const_smul (((K^m)^d.card)⁻¹)),
      Bound.trans_strict (.of_le (.of_forall (jnorm_nonneg ..)) ?_) mlt⟩
    filter_upwards [ys,yc,b] with i ys c b
    have pos := inv_pos.mpr (pow_pos (pow_pos K_pos m) d.card)
    rw [pen,jnorm_const_smul _ c,Real.norm_of_nonneg pos.le]
    refine mul_le_mul_of_nonneg_left ?_ pos.le
    simpa [abs_of_nonneg (jnorm_nonneg ..)] using b _ ys
  filter_upwards [(eventually_all_finset dirs).mpr e] with m mlt
  exact fun z h => paint_tc (base z h) (fun d hd => mlt d hd z h)

end

section
variable {E : Type} [AddCommGroup E] [Module ℝ E] [UIdx] {x : Cu E}

/-- Any linear property. -/
lemma painted_all (p : E → Prop)
    (add : ∀ {a b}, p a → p b → p (a+b)) (smul : ∀ (c : ℝ) {a}, p a → p (c • a))
    (h : OnCube axes (p x)) :
    (∀ d ∈ dirs, p (coef d x)) ∧ ∀ m y, p (paint m x y) := by
  let S : Submodule ℝ E :=
    { carrier := {a | p a}, add_mem' := add, smul_mem' := fun c _ => smul c,
      zero_mem' := by
        change p 0
        simpa using smul (0:ℝ) (h.vertex (Finset.empty_subset axes)) }
  have c d (hd : d ∈ dirs) : coef d x ∈ S := by
    rw [coef_eq]
    exact S.smul_mem _ (S.sum_mem (fun i hi => zsmul_mem
      (h.vertex ((Finset.mem_powerset.mp hi).trans (dirs_spec hd).1)) _))
  exact ⟨c, fun _ _ => S.add_mem (h.vertex (Finset.empty_subset axes))
    (S.sum_mem (fun i hi => S.smul_mem _ (S.smul_mem _ (c i hi))))⟩

end

/-! ## Deformations -/

variable [Tracks]

structure Match (c : Scope e n) (v : V n) (f : Film e.θ) (p : Param) : Prop where
  rates : f.rates = c.τ.rates
  g : f.g p = c.g
  s : f.s p = c.slots
  voice : f.voice p = (c.mode v).body

def spool (b : Scope e n) [UIdx] (c : Cu (Scope e n)) (v : Cu (V n)) (m : ℕ) : Film e.θ where
  rates := b.τ.rates
  g := paint m c.g
  s := paint m c.slots
  voice := paint m (c.mode v).body

attribute [local irreducible] paint

lemma spool_match [UIdx] {c : Cu (Scope e n)} {v : Cu (V n)} {m}
    (r : OnCube axes (c.τ.rates = b.τ.rates)) :
    OnCube axes (Match c v (spool b c v m) (node m)) :=
  fun _ h => ⟨(r h).symm, painted m c.g h, painted m c.slots h, painted m (c.mode v).body h⟩

variable [SiteCore] [Stage] [Cusp.Engine]

namespace Weave

variable {σ : Hy (Grid (Scope e n))} (h : Weave b σ)
include h

lemma legs (i j) :
    Ev (OnCube axes (
      (Grid.cube i j σ).Spire ∧
      (Grid.cube i j σ).τ.rates = b.τ.rates ∧
      (Grid.cube i j σ).P = b.P ∧
      (Grid.cube i j σ).r = b.r)) := by
  have e : Ev (∀ i j, (σ i j).Spire ∧ (σ i j).τ.rates = b.τ.rates ∧
      (σ i j).P = b.P ∧ (σ i j).r = b.r) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      let a := h.refit i j
      a.spire'.and <| (h.deform.fixed.mono (fun r => r i j)).and <|
        a.period.and (.of_forall a.rate)
  exact e.mono (fun d _ _ => d _ _)

lemma cd (i j) :
    let c : HC (Scope e n) := Grid.cube i j σ
    Ev (∀ d ∈ dirs, ContDiff ℝ (level e.θ) (coef d c.g) ∧
      ContDiff ℝ (level e.θ) (coef d c.slots)) := by
    intro c
    filter_upwards [h.legs i j] with _ l
    intro d hd
    exact ⟨(painted_all _ ContDiff.add (fun c _ a => a.const_smul c)
      (x := c.g) (fun _ e => (l e).1.pod.hut.high.of_le (Nat.cast_le.mpr <|
        le_trans (by unfold level; omega) (ample (l e).1.pod.valid)))).1 d hd,
      (painted_all _ ContDiff.add (fun c _ a => a.const_smul c) (x := c.slots)
        (fun _ e => (l e).1.frame.of_le (WithTop.coe_le_coe.mpr le_top))).1 d hd⟩

lemma plain (i j) (v : HC (V n)) :
    ∀ᶠ m in atTop, Plain b (spool b (Grid.cube i j σ) v m) := by
  let c : HC (Scope e n) := Grid.cube i j σ
  have cd := h.cd i j
  have ng := (h.refit none none).nudge
  have g := paint_mural (k := level e.θ) (x := c.g) room_open ng.west
    (cd.mono fun a d hd _ _ => (a d hd).1.contDiffAt)
    (fun d hd z hz => h.deform.low z hz d (dirs_spec hd).1 (dirs_spec hd).2 i j)
  have s := paint_mural (k := level e.θ) (x := c.slots) isOpen_univ ng.frame
    (cd.mono fun a d hd _ _ => (a d hd).2.contDiffAt)
    (fun d hd z _ => h.deform.frame z d (dirs_spec hd).1 (dirs_spec hd).2 i j)
  filter_upwards [g,s] with m g s
  refine ⟨tendsto_const_nhds,fun {_} => g _,fun _ => s _ (mem_univ _),?_,?_⟩
  · filter_upwards [h.legs i j] with _ l
    intro p k
    exact ⟨(painted_all (fun g => Function.Periodic g _) Function.Periodic.add
      (fun r _ a x => congrArg (r • ·) (a x)) (x := c.g) (fun _ e => by
        rw [← (l e).2.2.1]; exact ((l e).1.pod.basis.1 k).1)).2 m p,
      (painted_all (fun g => Function.Periodic g _) Function.Periodic.add
        (fun r _ a x => congrArg (r • ·) (a x)) (x := c.slots) (fun _ e => by
          rw [← (l e).2.2.1]; exact ((l e).1.pod.basis.1 k).2)).2 m p⟩
  · filter_upwards [h.legs i j] with _ l
    exact fun p x hx => (painted_all (fun g : Met => (g x).IsSymm)
      (fun a b => a.add b) (fun r _ a => a.smul r) (x := c.g)
      (fun _ e => (l e).1.pod.basis.2 _ hx)).2 m p

variable [StateAPI] [Green.Cold] [Green.Dichotomy] {v : HC (V n)}

lemma box_voice (i j N) (hv : SmoothBranching.Generic.Regular axes v) :
    ((Grid.cube i j σ).mode v).body ≲g[poly,(back _ b.P b.r N).box (box axes)] 1 := by
  have d := h.deck i j
  have w := d.action (gbound_box_of_N (regular_iff_N.mp hv)) N
  refine (gbound_box_pull_iff (Body.shift b.P N)).mpr ((d.slowBox w).2.2.box_congr ?_)
  filter_upwards [h.legs i j] with _ l
  intro _ e
  rw [← (l e).2.2.1, ← (l e).2.2.2]
  exact ((l e).1.pod.shift_body N v).symm

lemma gentle [TransportAPI] (i j) {z : V n}
    (hv : SmoothBranching.Generic.Regular axes v) (hz : Ev (vertex ∅ v = z)) (T) :
    ∀ᶠ m in atTop, Gentle b z T (spool b (Grid.cube i j σ) v m) := by
  let p := (h.refit none none).pod
  obtain ⟨N,k⟩ := exists_int_gt (T / b.P)
  let x : HC (Body e.θ) := ((Grid.cube i j σ).mode v).body
  have base : Approximates (back _ b.P b.r N) (b.mode z).body (vertex ∅ x) := by
    have a := approx_refl back_valid (p.mem N z)
    refine ⟨a.mem,a.tiny.congr ?_⟩
    filter_upwards [h.base,hz] with _ s q
    change _ = ((Grid.base σ).mode (vertex ∅ v)).body - _
    rw [s,q]
  have voc := paint_vocal (x := x) (level e.θ) back_valid base
    (fun _ hd => (h.box_voice i j N hv).coeff (.of_forall (fun e => (dirs_spec hd).1 e)))
  filter_upwards [h.plain i j v,voc] with m a w
  exact a.gentle p.pos p.quick p.valid ((div_lt_iff₀ p.pos).mp k).le w

end Weave

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope
