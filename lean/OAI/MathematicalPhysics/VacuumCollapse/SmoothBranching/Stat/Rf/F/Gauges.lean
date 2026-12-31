module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Stencil
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Image

/-!
# Input gauges and the Maxwell addition

At symbol level we take a weighted spatial state to the full
Low and HighFields: divide through, add in temporal components by
linear feedback. In the U gauge this includes a wave-mode correction,
so that the temporal component is exactly right on the waves without
disturbing damping on the complement.

The kinetic-block feedback and corresponding output addition are taken
at imaginary temporal frequency for damping. We compute with probes
and a split over the reals.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix PolyFamily VRing

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Micro
open scoped FastFD

open CEFE.Wave
local notation "ii" => Complex.I

section
variable {X Y E : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Build a complex matrix by specifying the probe of its output
as a real-linear function of two probes a quarter turn apart. -/
def blend (f : X × X → Y) : MatC X Y :=
  mtx (fun x => f (x,0)) + ii • mtx (fun x => f (0,x))

lemma probe_blend {f : X × X → Y} (h : Lin f) (c) (v) :
    probe c (blend f *ᵥ v) = f (probe c v, probe (c*ii) v) := by
  rw [blend, Matrix.add_mulVec, Matrix.smul_mulVec, probe_add, probe_csmul,
    probe_mtx (h.comp (lin_id.pair lin_zero)), probe_mtx (h.comp (lin_zero.pair lin_id)),
    ← h.map_add, Prod.mk_add_mk, add_zero, zero_add]

lemma cd_blend {f : E → X × X → Y} {z : E}
    (h : ∀ v, ContDiffAt ℝ ∞ (fun y => f y v) z) :
    ContDiffAt ℝ ∞ (fun y => blend (f y)) z :=
  (cd_mtx fun _ => h _).add ((cd_mtx fun _ => h _).const_smul _)

local notation "cc" => starRingEnd ℂ

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
lemma conj_mat_vec (a : MatC X Y) (v) :
    a.map cc *ᵥ v = star (a *ᵥ star v) :=
  (Matrix.mulVec_transpose aᴴ v).trans (Matrix.vecMul_conjTranspose a v)

lemma conj_mat {a b : MatC X Y} (h : ∀ v, b *ᵥ star v = star (a *ᵥ v)) :
    b = a.map cc :=
  mtxn_ext fun v => by rw [conj_mat_vec, ← h, star_star]

end

lemma cci (c : ℂ) : star (c*ii) = -(star c * ii) := by
  rw [star_mul', show star ii = -ii from Complex.conj_I, mul_neg]

namespace Pixel
variable (p : Pixel)

/-! ## Feedback at imaginary time -/

/-- Seal the feedback formula for defeq cost. -/
opaque sealedT : {g : ℝ → MaxA → LorAlg // g = Tfb p.m (p.t true) (p.n true)} :=
  ⟨_,rfl⟩

def T := p.sealedT.val

lemma T_def : p.T = Tfb p.m (p.t true) (p.n true) := p.sealedT.property

def Ti (x y : MaxA) := p.T 0 (x-y) + p.T p.r y

section T
variable [FeedbackAPI]

lemma lin_T (s) : Lin (p.T s) := by rw [T_def]; exact FeedbackAPI.linear_Tfb ..

lemma lin_Ti : Lin (fun x : MaxA × MaxA => p.Ti x.1 x.2) :=
  ((p.lin_T 0).comp (lin_fst.sub lin_snd)).add ((p.lin_T p.r).comp lin_snd)

lemma Ti_zero : p.Ti 0 0 = 0 := p.lin_Ti.zero
lemma Ti_neg (x y) : p.Ti (-x) (-y) = -p.Ti x y := p.lin_Ti.map_neg (x,y)

lemma Valid.T_eq {p : Pixel} (hp : p.Valid) (σ) (s x) :
    p.T s x = Tfb p.m (p.t σ) (p.n σ) s x := by
  rw [T_def]
  cases σ
  · rw [show false = !true by rfl, hp.other_t, hp.other_n, FeedbackAPI.Tfb_flip]
  · rfl

lemma scale_T {s : ℝ} (hs : 0 < s) (z x) :
    (p.scale s).T (s*z) x = p.T z x := by
  rw [T_def, T_def, p.scale_t _ hs, p.scale_n _ hs, FeedbackAPI.Tfb_scale _ hs.ne']
  rfl

lemma scale_Ti {s : ℝ} (hs : 0 < s) (x y) :
    (p.scale s).Ti x y = p.Ti x y := by
  rw [Ti, p.scale_r hs, ← mul_zero s, p.scale_T hs, p.scale_T hs]
  rfl

lemma Valid.rev_T {p : Pixel} (hp : p.Valid) (s x) :
    p.rev.T s x = p.T (-s) x := by
  rw [hp.rev.T_eq (!true), rev_t, rev_n, T_def]
  simpa only [neg_one_mul, neg_neg] using!
    FeedbackAPI.Tfb_scale p.m (neg_ne_zero.mpr one_ne_zero) (p.t true) (p.n true) (-s) x

lemma Valid.rev_Ti {p : Pixel} (hp : p.Valid) (x y) :
    p.rev.Ti x (-y) = p.Ti x y := by
  rw [Ti, p.rev_r, hp.rev_T, hp.rev_T, neg_zero, Ti, sub_neg_eq_add,
    (p.lin_T _).map_neg, (p.lin_T 0).map_add, (p.lin_T 0).map_sub]
  simp only [T_def]
  rw [FeedbackAPI.Tfb_affine _ _ _ (-p.r), FeedbackAPI.Tfb_affine _ _ _ p.r, neg_smul]
  abel

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f : X → Pixel} {x : X} (df : ContDiffAt ℝ ∞ f x) (h : (f x).Ok)
include df h

lemma cd_T {g : X → ℝ} (dg : ContDiffAt ℝ ∞ g x) (u) :
    ContDiffAt ℝ ∞ (fun y => (f y).T (g y) u) x := by
  have := (FeedbackAPI.cd_Tfb ∞ ((f x).m,(f x).t true,(f x).n true,g x,u)
    h.frame.det (h.size _)).comp x
      ((lin_m.cd df).prodMk ((cd_t df h _).prodMk ((cd_n df h _).prodMk
        (dg.prodMk contDiffAt_const))))
  rw [Function.comp_def] at this
  simp only [T_def]
  exact this

lemma cd_Ti (u v) : ContDiffAt ℝ ∞ (fun y => (f y).Ti u v) x :=
  (cd_T df h contDiffAt_const _).add (cd_T df h (cd_r df h) _)

end T

/-- Seal the feedback formula for defeq cost. -/
opaque sealedA : {g : ℝ → HP → MaxA // g = Afb p.m (p.t true) (p.n true)} :=
  ⟨_,rfl⟩

def A := p.sealedA.val

lemma A_def : p.A = Afb p.m (p.t true) (p.n true) := p.sealedA.property

def Ai (x y : HP) := p.A 0 (x-y) + p.A p.r y

section A
variable [FeedbackAPI]

lemma lin_A (s) : Lin (p.A s) := by rw [A_def]; exact FeedbackAPI.linear_Afb ..

lemma lin_Ai : Lin (fun x : HP × HP => p.Ai x.1 x.2) :=
  ((p.lin_A 0).comp (lin_fst.sub lin_snd)).add ((p.lin_A p.r).comp lin_snd)

lemma Ai_zero : p.Ai 0 0 = 0 := p.lin_Ai.zero
lemma Ai_neg (x y) : p.Ai (-x) (-y) = -p.Ai x y := p.lin_Ai.map_neg (x,y)

lemma Valid.A_eq {p : Pixel} (hp : p.Valid) (σ) (s x) :
    p.A s x = Afb p.m (p.t σ) (p.n σ) s x := by
  rw [A_def]
  cases σ
  · rw [show false = !true by rfl, hp.other_t, hp.other_n, FeedbackAPI.Afb_flip]
  · rfl

lemma scale_A {s : ℝ} (hs : 0 < s) (z x) :
    (p.scale s).A (s*z) x = p.A z x := by
  rw [A_def, A_def, p.scale_t _ hs, p.scale_n _ hs, FeedbackAPI.Afb_scale _ hs.ne']
  rfl

lemma scale_Ai {s : ℝ} (hs : 0 < s) (x y) :
    (p.scale s).Ai x y = p.Ai x y := by
  rw [Ai, p.scale_r hs, ← mul_zero s, p.scale_A hs, p.scale_A hs]
  rfl

lemma Valid.rev_A {p : Pixel} (hp : p.Valid) (s x) :
    p.rev.A s x = p.A (-s) x := by
  rw [hp.rev.A_eq (!true), rev_t, rev_n, A_def]
  simpa only [neg_one_mul, neg_neg] using!
    FeedbackAPI.Afb_scale p.m (neg_ne_zero.mpr one_ne_zero) (p.t true) (p.n true) (-s) x

lemma Valid.rev_Ai {p : Pixel} (hp : p.Valid) (x y) :
    p.rev.Ai x (-y) = p.Ai x y := by
  rw [Ai, p.rev_r, hp.rev_A, hp.rev_A, neg_zero, Ai, sub_neg_eq_add,
    (p.lin_A _).map_neg, (p.lin_A 0).map_add, (p.lin_A 0).map_sub]
  simp only [A_def]
  rw [FeedbackAPI.Afb_affine _ _ _ (-p.r), FeedbackAPI.Afb_affine _ _ _ p.r, neg_smul]
  abel

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f : X → Pixel} {x : X} (df : ContDiffAt ℝ ∞ f x) (h : (f x).Ok)
include df h

lemma cd_A {g : X → ℝ} (dg : ContDiffAt ℝ ∞ g x) (u) :
    ContDiffAt ℝ ∞ (fun y => (f y).A (g y) u) x := by
  have := (FeedbackAPI.cd_Afb ∞ ((f x).m,(f x).t true,(f x).n true,g x,u)
    h.frame (h.size _)).comp x
      ((lin_m.cd df).prodMk ((cd_t df h _).prodMk ((cd_n df h _).prodMk
        (dg.prodMk contDiffAt_const))))
  rw [Function.comp_def] at this
  simp only [A_def]
  exact this

lemma cd_Ai (u v) : ContDiffAt ℝ ∞ (fun y => (f y).Ai u v) x :=
  (cd_A df h contDiffAt_const _).add (cd_A df h (cd_r df h) _)

end A

/-! ## Maxwell addition -/

def addition : MatC HP MaxA := blend (fun x : HP × HP => p.Ai x.1 x.2)

section
variable [FeedbackAPI]

lemma probe_addition (c v) :
    probe c (p.addition *ᵥ v) = p.Ai (probe c v) (probe (c*ii) v) :=
  probe_blend p.lin_Ai _ _

lemma scale_addition {s : ℝ} (hs : 0 < s) :
    (p.scale s).addition = p.addition := by
  refine mtxn_ext fun v => probe_ext fun c => ?_
  rw [probe_addition, probe_addition, p.scale_Ai hs]

lemma cd_addition {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → Pixel} {x : X} (df : ContDiffAt ℝ ∞ f x) (h : (f x).Ok) :
    ContDiffAt ℝ ∞ (fun y => (f y).addition) x :=
  cd_blend fun _ => cd_Ai df h _ _

namespace Valid
variable {p} (h : p.Valid)
include h

lemma rev_addition :
    p.rev.addition = p.addition.map (starRingEnd ℂ) := by
  refine conj_mat fun v => probe_ext fun c => ?_
  rw [probe_addition, probe_star, probe_star, probe_star, probe_addition, cci, probe_minus, h.rev_Ai]

lemma left_A (σ s x) : p.left σ (p.A s x) = 0 := by
  rw [h.A_eq σ]
  exact FeedbackAPI.left_Afb h.adapt (h.ok.size σ) (h.ok.normal σ) _ _

lemma left_Ai (σ x y) : p.left σ (p.Ai x y) = 0 := by
  rw [Ai, (p.lin_left _).map_add, h.left_A, h.left_A, add_zero]

lemma subsidiary (s x) :
    ∑ i, p.ξ i • (restoreCharge p.m i x + restoreAdd p.m i (p.A s x)) =
      -(s • x) := by
  simp only [restore_sum, Fin.sum_univ_three]
  have := FeedbackAPI.subsidiary h.adapt (h.ok.size true) (h.ok.normal true) s x
  rw [h.ok.tail_freq] at this
  rw [A_def]
  exact neg_eq_iff_eq_neg.mp this

lemma subsidiary_i (x y) :
    ∑ i, p.ξ i • (restoreCharge p.m i x + restoreAdd p.m i (p.Ai x y)) =
      -(p.r • y) := by
  calc _ = ∑ i, p.ξ i • (restoreCharge p.m i (x-y) + restoreAdd p.m i (p.A 0 (x-y))) +
             ∑ i, p.ξ i • (restoreCharge p.m i y + restoreAdd p.m i (p.A p.r y)) := by
           rw [← Finset.sum_add_distrib]
           refine Finset.sum_congr rfl fun i _ => ?_
           rw [← smul_add, Ai, (lin_restoreAdd _ _).map_add,
             (lin_restoreCharge _ _).map_sub]
           congr 1
           abel
       _ = _ := by rw [h.subsidiary, h.subsidiary, zero_smul, neg_zero, zero_add]

lemma damps : Damps p.m p.ξ p.addition := by
  have he : eucl p.ξ = p.r := by simp only [eucl,r,rad,dotProduct,sq]
  refine mtxn_ext fun v => probe_ext fun c => ?_
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
    mul_smul, probe_sum, probe_csmul, Complex.coe_smul, probe_smul, probe_add,
    probe_mtx (lin_restoreCharge _ _), probe_mtx (lin_restoreAdd _ _), probe_addition]
  rw [h.subsidiary_i, probe_ii, smul_neg, neg_neg, Matrix.one_mulVec, he]

lemma T_wave (σ s v) : p.T s (tail (p.a σ v)) = p.a σ v 0 := by
  rw [h.T_eq σ]
  exact FeedbackAPI.Tfb_wave h.adapt _ (h.ok.normal σ) _ _

lemma Ti_wave (σ u v) : p.Ti (tail (p.a σ u)) (tail (p.a σ v)) = p.a σ u 0 := by
  rw [Ti, (p.lin_T _).map_sub, h.T_wave, h.T_wave, h.T_wave, sub_add_cancel]

lemma T_long (s b) : p.T s (long3 p.ξ b) = s • b := by
  have := FeedbackAPI.Tfb_long h.adapt (h.ok.size true) (h.ok.normal true) s b
  rw [h.ok.tail_freq] at this
  rw [T_def]
  exact this

lemma Ti_long (a b) : p.Ti (long3 p.ξ a) (long3 p.ξ b) = p.r • b := by
  rw [Ti, (p.lin_T _).map_sub, h.T_long, h.T_long, h.T_long, zero_smul, zero_smul,
    sub_self, zero_add]

/-- Maxwell symbol on the silent subspace (real feedback). -/
lemma silent_a [LiftAPI] {x} (hx : ∀ σ, p.left σ x = 0) (s) :
    p.A s (KA p.m p.ξ x) -
        EA p.m (kin p.m (join 0 p.ξ) (join (p.T s x) x)) = s • x := by
  have hp (σ) : Wave.proj p.m (p.t σ) (p.n σ) x = 0 := by
    change tail (p.a σ (p.left σ x)) = 0
    rw [hx, (p.lin_a _).zero]
    rfl
  have hn := hp (!true)
  rw [h.other_t, h.other_n] at hn
  have := FeedbackAPI.spatialGen_eq h.adapt (h.ok.size true) (h.ok.normal true) s x
  simp only [spatialGen, h.ok.tail_freq, hn, hp, smul_zero, zero_add, sub_zero] at this
  rw [A_def, T_def]
  exact this

lemma silent_ai [LiftAPI] {x y} (hx : ∀ σ, p.left σ x = 0) (hy : ∀ σ, p.left σ y = 0) :
    p.Ai (KA p.m p.ξ x) (KA p.m p.ξ y) -
        EA p.m (kin p.m (join 0 p.ξ) (join (p.Ti x y) x)) = p.r • y := by
  have hj : join (p.Ti x y) x =
      join (p.T 0 (x-y)) (x-y) + join (p.T p.r y) y := by
    unfold Ti
    generalize p.T 0 (x-y) = a, p.T p.r y = b
    vring
  have hxy (σ) : p.left σ (x-y) = 0 := by rw [(p.lin_left _).map_sub,hx,hy,sub_self]
  rw [hj, (LiftAPI.linear_kin _ _).map_add, (FeedbackAPI.linear_EA _).map_add, Ai,
    ← (FeedbackAPI.linear_KA _ _).map_sub, add_sub_add_comm,
    h.silent_a hxy, h.silent_a hy, zero_smul, zero_add]

end Valid
end

/-! ## Input -/

/-- Wave component to restore to U. -/
def corr (x : MaxA) :=
  p.u true (p.left true x) + p.u false (p.left false x)

def uTime (x y : State) :=
  p.corr x.2.a 0 + (2 : ℝ) • contract3 p.unit (y.1.U - tail (p.corr y.2.a))

def lowR (x y : State) : Low :=
  (x.1.I, join (p.uTime x y) x.1.U, x.1.potential)

def highR (x y : State) : HighFields :=
  ((- cross3 p.unit y.2.b, x.2.b), join (p.Ti x.2.a y.2.a) x.2.a, x.2.momentum)

/-- Principal full lower fields, order −1. -/
def L : MatC State Low := blend (Function.uncurry p.lowR) * p.strip

/-- Principal full higher fields, order 0. -/
def H : MatC State HighFields := ii • (blend (Function.uncurry p.highR) * p.strip)

lemma tail_join {X : Type} (x : X) (y : Sp3 X) : tail (join x y) = y := by
  funext i
  fin_cases i <;> rfl

lemma join_tail {X : Type} (x : Frm X) : join (x 0) (tail x) = x := by
  funext i
  fin_cases i <;> rfl

lemma lowR_spatial (x y) : (p.lowR x y).spatial = x.1 := by
  simp only [lowR, Low.spatial, Low.U, tail_join]
  rfl

lemma highR_spatial (x y) : (p.highR x y).spatial = x.2 := by
  simp only [highR, HighFields.spatial, HighFields.a, tail_join]
  rfl

section
variable [FeedbackAPI]

lemma lin_highR : Lin (Function.uncurry p.highR) := by
  have h := p.lin_Ti
  unfold highR
  generalize p.Ti = f at *
  change IsLinearMap ℝ _
  poly_fam
  exact h.comp (plin% (fun x : State × State => (x.1.2.a,x.2.2.a)))

variable [LiftAPI]

lemma lin_corr : Lin p.corr :=
  ((p.lin_u _).comp (p.lin_left _)).add ((p.lin_u _).comp (p.lin_left _))

lemma lin_lowR : Lin (Function.uncurry p.lowR) := by
  have h := p.lin_corr
  unfold lowR uTime
  generalize p.corr = f at *
  change IsLinearMap ℝ _
  poly_fam <;> exact h.comp (plin% _)
end

def lower (c : ℂ) (v) := p.lowR (p.shade c v) (p.shade (c*ii) v)
def higher (c : ℂ) (v) := p.highR (p.shade c v) (p.shade (c*ii) v)

section
variable [FeedbackAPI]

lemma probe_H (c v) : probe (-c*ii) (p.H *ᵥ v) = p.higher c v := by
  rw [H, Matrix.smul_mulVec, probe_csmul, mul_assoc, Complex.I_mul_I, mul_neg_one, neg_neg,
    ← Matrix.mulVec_mulVec, probe_blend p.lin_highR, probe_strip, probe_strip]
  rfl

variable [LiftAPI]

lemma probe_L (c v) : probe c (p.L *ᵥ v) = p.lower c v := by
  rw [L, ← Matrix.mulVec_mulVec, probe_blend p.lin_lowR, probe_strip, probe_strip]
  rfl

lemma spatial_L :
    mtx Low.spatial * p.L = p.r⁻¹ • π₁ := by
  refine mtxn_ext fun v => probe_ext fun c => ?_
  rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, probe_smul, probe_mtx₁,
    probe_mtx lin_lowSpatial, probe_L, lower, lowR_spatial]
  rfl

end

lemma probe_ni_ext {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {u v : CV X} (h : ∀ c, probe (-c*ii) u = probe (-c*ii) v) : u = v := by
  refine probe_ext fun c => ?_
  have := h (c*ii)
  rwa [neg_mul, mul_assoc, Complex.I_mul_I, mul_neg_one, neg_neg] at this

lemma spatial_H [FeedbackAPI] :
    mtx HighFields.spatial * p.H = π₂ := by
  refine mtxn_ext fun v => probe_ni_ext fun c => ?_
  rw [← Matrix.mulVec_mulVec, probe_mtx₂, probe_mtx lin_highSpatial, probe_H, higher,
    highR_spatial, shade, neg_mul, mul_neg]

section
variable [FeedbackAPI] [LiftAPI]

lemma scale_corr {s : ℝ} (hs : 0 < s) (x) :
    (p.scale s).corr x = s⁻¹ • p.corr x := by
  simp only [corr, p.scale_u _ hs, p.scale_left _ hs, (p.lin_u _).map_smul, smul_add]

lemma rev_corr (x) : p.rev.corr x = -p.corr x := by
  rw [corr, corr]
  change p.rev.u (!false) (p.rev.left (!false) x) +
    p.rev.u (!true) (p.rev.left (!true) x) = _
  simp only [rev_u, rev_left, (p.lin_u _).map_neg, neg_add_rev]

lemma scale_lowR {s : ℝ} (hs : 0 < s) (x y : State) :
    (p.scale s).lowR (s⁻¹ • x.1,x.2) (s⁻¹ • y.1,y.2) = s⁻¹ • p.lowR x y := by
  simp only [lowR, uTime, p.scale_corr hs, p.scale_unit hs]
  generalize p.corr x.2.a = a, p.corr y.2.a = b, p.unit = n
  vring

lemma scale_L {s : ℝ} (hs : 0 < s) : (p.scale s).L = s⁻¹ • p.L := by
  refine mtxn_ext fun v => probe_ext fun c => ?_
  rw [Matrix.smul_mulVec, probe_smul, probe_L, probe_L, lower, p.shade_scale hs,
    p.shade_scale hs, p.scale_lowR hs]
  rfl

lemma rev_lowR (x y : State) :
    p.rev.lowR (x.1,-x.2) (-y.1,y.2) = p.lowR x y := by
  simp only [lowR, uTime, rev_corr, rev_unit, show (-x.2).a = -x.2.a from rfl, p.lin_corr.map_neg]
  generalize p.corr x.2.a = a, p.corr y.2.a = b, p.unit = n
  vring

lemma rev_L : p.rev.L = p.L.map (starRingEnd ℂ) := by
  refine conj_mat fun v => probe_ext fun c => ?_
  simp only [probe_star, probe_L, lower, shade_rev, cci, shade_minus, Prod.fst_neg,
    Prod.snd_neg, neg_neg, rev_lowR]

end

section
variable [FeedbackAPI]

set_option backward.isDefEq.respectTransparency.types false in
lemma scale_H {s : ℝ} (hs : 0 < s) : (p.scale s).H = p.H := by
  refine mtxn_ext fun v => probe_ni_ext fun c => ?_
  simp only [probe_H, higher, highR, p.shade_scale hs, p.scale_unit hs, p.scale_Ti hs]

lemma Valid.rev_highR {p} (h : Valid p) (x y : State) :
    p.rev.highR (x.1,-x.2) (-y.1,y.2) = -p.highR x y := by
  have ht : p.rev.Ti (-x.2).a y.2.a = -p.Ti x.2.a y.2.a := by
    rw [← neg_neg y.2.a, h.rev_Ti, neg_neg]
    exact p.Ti_neg _ _
  simp only [highR, rev_unit, ht]
  generalize p.Ti x.2.a y.2.a = a, p.unit = n
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change (-cross3 (-n) y.2.b, -x.2.b) = (- -cross3 n y.2.b, -x.2.b)
    vring
  · change join (-a) (-x.2.a) = -join a x.2.a
    vring
  · rfl

lemma Valid.rev_H {p} (h : Valid p) : p.rev.H = p.H.map (starRingEnd ℂ) := by
  refine conj_mat fun v => probe_ni_ext fun c => ?_
  have hn : star (-c * ii) = -(-star c * ii) := by rw [cci, star_neg]
  rw [probe_star, hn, probe_minus]
  simp only [probe_H, higher, shade_rev, cci, shade_minus, Prod.fst_neg,
    Prod.snd_neg, neg_neg, h.rev_highR]

end

section
variable [FeedbackAPI]
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f : X → Pixel} {x : X} (df : ContDiffAt ℝ ∞ f x) (h : (f x).Ok)
include df h

lemma cd_highR (u v) :
    ContDiffAt ℝ ∞ (fun y => (f y).highR u v) x := by
  poly_fam [Ti, unit]
  · exact cd_unit df h
  · exact cd_Ti df h _ _

lemma cd_H : ContDiffAt ℝ ∞ (fun y => (f y).H) x :=
  (cd_mul (cd_blend fun _ => cd_highR df h _ _) (cd_strip df h)).const_smul _

variable [LiftAPI]

lemma cd_corr (v) : ContDiffAt ℝ ∞ (fun y => (f y).corr v) x :=
  (cd_u _ df h (cd_left _ df h contDiffAt_const)).add
    (cd_u _ df h (cd_left _ df h contDiffAt_const))

lemma cd_lowR (u v) : ContDiffAt ℝ ∞ (fun y => (f y).lowR u v) x := by
  poly_fam [corr, unit]
  · exact cd_corr df h _
  · exact cd_unit df h
  · exact cd_corr df h _

lemma cd_L : ContDiffAt ℝ ∞ (fun y => (f y).L) x :=
  cd_mul (cd_blend fun _ => cd_lowR df h _ _) (cd_strip df h)

end

/-! ## Action on waves -/

namespace Valid
variable {p} (h : Valid p) [FeedbackAPI] (s : Reply) (σ : Bool)
include h

lemma highR_play (v w) :
    p.highR (p.playR s σ v) (p.playR s σ w) = p.waveHigh s σ v := by
  change ((-cross3 p.unit 0, (0 : MaxA)), join
    (p.Ti (tail (p.a σ v.1)) (tail (p.a σ w.1))) (tail (p.a σ v.1)), _) = _
  rw [h.Ti_wave, join_tail]
  have e : -cross3 p.unit 0 = (0 : MaxA) := by generalize p.unit = n; vring
  rw [e]
  rfl

variable [LiftAPI]

lemma corr_wave (v) : p.corr (tail (p.a σ v)) = p.u σ v := by
  have ho : p.left (!σ) (tail (p.a σ v)) = 0 := by
    have := h.left_other (!σ) v
    rwa [Bool.not_not] at this
  cases σ <;>
    simp only [Bool.not_true, Bool.not_false] at ho <;>
    simp only [corr, ho, h.left_a, h.ok.u_pol, (p.lin_u _).zero, zero_add, add_zero]

lemma uTime_play (v w) :
    p.uTime (p.playR s σ v) (p.playR s σ w) = p.u σ v.1 0 := by
  change p.corr (tail (p.a σ v.1)) 0 + (2 : ℝ) • contract3 p.unit
    (tail (p.u σ w.1) - tail (p.corr (tail (p.a σ w.1)))) = _
  rw [h.corr_wave, h.corr_wave, sub_self]
  generalize p.u σ v.1 0 = a, p.unit = n
  vring

lemma lowR_play (v w) :
    p.lowR (p.playR s σ v) (p.playR s σ w) = p.waveLow σ v := by
  rw [lowR, h.uTime_play]
  exact Prod.ext rfl (Prod.ext (join_tail (p.u σ v.1)) rfl)

lemma higher_play (c v) : p.higher c (p.play s σ *ᵥ v) = p.waveHigh s σ (probe c v) := by
  rw [higher, h.ok.shade_play, h.ok.shade_play, h.highR_play]

lemma lower_play (c v) : p.lower c (p.play s σ *ᵥ v) = p.waveLow σ (probe c v) := by
  rw [lower, h.ok.shade_play, h.ok.shade_play, h.lowR_play]

lemma L_play (v) : p.L *ᵥ p.play s σ *ᵥ enc v = enc (p.waveLow σ v) := by
  refine probe_ext fun c => ?_
  rw [probe_L, h.lower_play, probe_enc, probe_enc, (p.lin_waveLow _).map_smul]

lemma H_play (v) : p.H *ᵥ p.play s σ *ᵥ enc v = ii • enc (p.waveHigh s σ v) := by
  refine probe_ni_ext fun c => ?_
  rw [probe_H, h.higher_play, probe_enc, (p.lin_waveHigh _ _).map_smul,
    probe_csmul, mul_assoc, Complex.I_mul_I, mul_neg_one, neg_neg, probe_enc]

end Valid
end Pixel

/-! ## Output solve

`easy₁`, `easy₀`: multiplier parts on the spatial unit sphere;
`V₁` puts back the radial factor, `V₀` adds Maxwell feedback.
We give the same design for the exact operators (allowing
pseudodifferential Maxwell feedback).
-/

def takeI (n : V 3) (p q : Out₁) :=
  -p.E 0 + (2 : ℝ) • contract3 n (tail q.E)
def takeU (n : V 3) (p q : Out₁) :=
  -p.F.1 - (2 : ℝ) • cross3 n q.F.2
def takeB (n : V 3) (r s : Out₀) :=
  tail r.G + long3 n (s.G 0)
def takeLo (n : V 3) (p q : Out₁) : LoSp :=
  (takeI n p q, takeU n p q, p.potential)

def send₁ (n : V 3) (x : Out₁ × Out₁) : State :=
  (takeLo n x.1 x.2, 0, 0, -contract3 n (tail x.2.flux))
def send₀ (n : V 3) (x : Out₀ × Out₀) : State :=
  (0, takeB n x.1 x.2, -x.1.ea, -x.1.force)
def sendA (x : MaxA) : State := (0, 0, x, 0)

def easy₁ (n : V 3) := blend (send₁ n)
def easy₀ (n : V 3) := blend (send₀ n)

lemma lin_hp : Lin Out₀.hp := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
lemma lin_sendA : Lin sendA := (plin% _)
lemma lin_send₁ (n) : Lin (send₁ n) := (plin% _)

lemma probe_easy₁ (n c v) :
    probe c (easy₁ n *ᵥ v) = send₁ n (probe c v, probe (c*ii) v) :=
  probe_blend (lin_send₁ n) _ _

lemma conj_easy₁ (n) : easy₁ (-n) = (easy₁ n).map (starRingEnd ℂ) := by
  refine conj_mat fun v => probe_ext fun c => ?_
  simp only [probe_easy₁, probe_star, cci, probe_minus]
  generalize probe (star c) v = a, probe (star c*ii) v = b
  vring

lemma cd_easy₁ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → V 3} {x : X}
    (df : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (fun y => easy₁ (f y)) x := by
  refine cd_blend fun _ => ?_
  poly_fam
  exact df

lemma lin_send₀ (n) : Lin (send₀ n) := (plin% _)

lemma probe_easy₀ (n c v) :
    probe c (easy₀ n *ᵥ v) = send₀ n (probe c v, probe (c*ii) v) :=
  probe_blend (lin_send₀ n) _ _

lemma conj_easy₀ (n) : easy₀ (-n) = (easy₀ n).map (starRingEnd ℂ) := by
  refine conj_mat fun v => probe_ext fun c => ?_
  simp only [probe_easy₀, probe_star, cci, probe_minus]
  generalize probe (star c) v = a, probe (star c*ii) v = b
  vring

lemma cd_easy₀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → V 3} {x : X}
    (df : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (fun y => easy₀ (f y)) x := by
  refine cd_blend fun _ => ?_
  poly_fam
  exact df

/-- Unweighted solve on probes. -/
def answer (ξ n : V 3) (p q : Out₁) (r s : Out₀) (a : MaxA) : State :=
  (takeLo n p q, takeB n r s, -r.ea+a, -r.force - contract3 ξ (tail q.flux))

lemma send_answer (n : V 3) (d : ℝ) (p q : Out₁) (r s : Out₀) (a : MaxA) :
    d • send₁ n (p,q) + (send₀ n (r,s) + sendA a) =
      weightFn d (answer (d • n) n p q r s a) := by vring

lemma probe_answer (n : V 3) (d : ℝ) (p : CV Out₁) (r : CV Out₀) (a : CV MaxA) (c) :
    probe c ((d • easy₁ n) *ᵥ p + (easy₀ n *ᵥ r + mtx sendA *ᵥ a)) =
      weightFn d (answer (d • n) n (probe c p) (probe (c*ii) p) (probe c r)
        (probe (c*ii) r) (probe c a)) := by
  rw [Matrix.smul_mulVec, probe_add, probe_add, probe_smul, probe_easy₁, probe_easy₀,
    probe_mtx lin_sendA, send_answer]

namespace Pixel
variable (p : Pixel)

def V₁ := p.r • easy₁ p.unit
def V₀ := easy₀ p.unit + mtx sendA * (p.addition * mtx Out₀.hp)

lemma Ok.rad_unit {p} (h : Ok p) : p.r • p.unit = p.ξ := smul_inv_smul₀ h.pos.ne' _

lemma scale_V₁ {s : ℝ} (hs : 0 < s) :
    (p.scale s).V₁ = s • p.V₁ := by
  rw [V₁, p.scale_unit hs, p.scale_r hs, mul_smul]
  rfl

lemma scale_V₀ [FeedbackAPI] {s : ℝ} (hs : 0 < s) :
    (p.scale s).V₀ = p.V₀ := by
  rw [V₀, p.scale_unit hs, p.scale_addition hs]
  rfl

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → Pixel} {x : X}
    (df : ContDiffAt ℝ ∞ f x) (h : (f x).Ok)
include df h

lemma cd_V₁ : ContDiffAt ℝ ∞ (fun y => (f y).V₁) x :=
  (cd_r df h).smul (cd_easy₁ (cd_unit df h))

lemma cd_V₀ [FeedbackAPI] : ContDiffAt ℝ ∞ (fun y => (f y).V₀) x :=
  (cd_easy₀ (cd_unit df h)).add (cd_mul contDiffAt_const
    (cd_mul (cd_addition df h) contDiffAt_const))
end

/-- Solve in real shade convention (momentum now uses flux of first probe). -/
def solve (x y : Out₁) (r s : Out₀) : State :=
  (takeLo p.unit x y, takeB p.unit r s, -r.ea+p.Ai r.hp s.hp,
    -r.force - contract3 p.ξ (tail x.flux))

lemma Ok.shade_solve [FeedbackAPI] {p} (h : Ok p) (c x r) :
    p.shade c (-ii • (p.V₁ *ᵥ x + p.V₀ *ᵥ r)) =
      p.solve (probe (-c*ii) x) (probe (-(c*ii)*ii) x)
        (probe (-c) r) (probe (-(c*ii)) r) := by
  have a : c * -ii = -c * ii := by rw [mul_neg, neg_mul]
  rw [shade_csmul, shade, a]
  simp only [V₁,V₀, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, probe_answer, h.rad_unit,
    probe_addition, probe_mtx lin_hp, weightFn, inv_smul_smul₀ h.pos.ne']
  rw [show -c*ii * -ii = -c by rw [mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, mul_one],
    ← neg_mul c ii]
  rfl

lemma Valid.listen_solve [FeedbackAPI] {p} (h : Valid p) (s : Reply) (σ x y r w) :
    p.listenR s σ (p.solve x y r w) =
      (-p.left σ r.ea, p.listenAux s σ x.potential (-r.force - contract3 p.ξ (tail x.flux))) := by
  refine Prod.ext ?_ rfl
  change p.left σ (-r.ea+p.Ai r.hp w.hp) = -p.left σ r.ea
  rw [(p.lin_left _).map_add, (p.lin_left _).map_neg, h.left_Ai, add_zero]

end Pixel

/-! ## Exact output operators -/

def normalizer (ξ) := (ell ξ)⁻¹ • ξ

def mv₁ (ξ) := ell ξ • easy₁ (normalizer ξ)
def mv₀ (ξ) := easy₀ (normalizer ξ)

def mul₁ : FOp 3 (Idx Out₁) I := mmulOp fun k => mv₁ (freq k)
def mul₀ : FOp 3 (Idx Out₀) I := mmulOp fun k => mv₀ (freq k)

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

lemma probe_rho (c k i) (v : FSeq 3 (Idx X)) :
    probe c (vecAt k (rhoOp i v)) = normalizer (freq k) i • probe (c*ii) (vecAt k v) := by
  rw [vecAt_rhoOp, rhoSym, mul_smul, probe_csmul, Complex.coe_smul, probe_smul,
    normalizer, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]

lemma probe_diff (c k i) (v : FSeq 3 (Idx X)) :
    probe c (vecAt k (vdiffOp i v)) = freq k i • probe (c*ii) (vecAt k v) := by
  rw [vecAt_vdiffOp, mul_smul, probe_csmul, Complex.coe_smul, probe_smul]

lemma probe_hat {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {f : X → Y} (hf : Lin f) (p : V 3 → X) (c k) :
    probe c (vecAt k (vhat fun x => f (p x))) = f (probe c (vecAt k (vhat p))) := by
  rw [← ap_vhat hf, vecAt_ap, probe_mtx hf]

end

section
variable (A : FOp 3 (Idx HP) (Idx MaxA))

def out₀ := mul₀ + ap sendA ∘ₗ (A ∘ₗ ap Out₀.hp)

lemma probe_unweigh (c k p r) :
    probe c (vecAt k (unweigh (mul₁ p + out₀ A r))) =
      answer (freq k) (normalizer (freq k))
        (probe c (vecAt k p)) (probe (c*ii) (vecAt k p))
        (probe c (vecAt k r)) (probe (c*ii) (vecAt k r))
        (probe c (vecAt k (A (ap Out₀.hp r)))) := by
  have h : ell (freq k) • normalizer (freq k) = freq k :=
    smul_inv_smul₀ (ell_pos _).ne' _
  rw [unweigh, vecAt_mmulOp]
  simp only [out₀, mul₁, mul₀, LinearMap.add_apply, LinearMap.comp_apply,
    vecAt_mmulOp, map_add, vecAt_ap, mv₁, mv₀]
  rw [weightMat, probe_mtx (lin_weightFn _), probe_answer, h,
    weightFn, weightFn, inv_smul_smul₀ (ell_pos _).ne']

private lemma basis_eq {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : V 3 → X} (h : Lin f) (n : V 3) : ∑ i, n i • f (Pi.single i 1) = f n := by
  have e : ∑ i, n i • (Pi.single i 1 : V 3) = n := by
    ext
    simp [Pi.single_apply]
  simpa only [map_sum, map_smul] using! congrArg h.cl e

lemma reads (p : V 3 → Out₁) (r : V 3 → Out₀) :
    ReadsAs A (unweigh (mul₁ (vhat p) + out₀ A (vhat r))) p r := by
  constructor
  all_goals
    refine vecAt_ext fun k => probe_ext fun c => ?_
    rw [vecAt_ap, probe_mtx, probe_unweigh]
    case h => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  all_goals
    simp only [map_neg, map_add, map_sub, map_sum, LinearMap.map_smul_of_tower,
      probe_neg, probe_add, probe_sub, probe_smul, probe_sum, probe_diff, probe_rho, answer,
      takeLo, LoSp.I, LoSp.U, LoSp.potential, HiSp.a, HiSp.b, HiSp.momentum]
  · have h (i) : Lin (fun x : Out₁ => tail x.E i) := (plin% _)
    simp only [probe_hat (plin% (fun x : Out₁ => x.E 0)), probe_hat (h _)]
    rw [Fin.sum_univ_three]; rfl
  · have h (i) : Lin (fun x : Out₁ => cross3 (Pi.single i 1) x.F.2) := (plin% _)
    simp only [probe_hat (plin% (fun x : Out₁ => x.F.1)), probe_hat (h _)]
    rw [basis_eq (f := fun n => cross3 n _) (plin% _)]
    rfl
  · have h (i) : Lin (fun x : Out₀ => long3 (Pi.single i 1) (x.G 0)) := (plin% _)
    simp only [probe_hat (plin% (fun x : Out₀ => tail x.G)), probe_hat (h _)]
    rw [basis_eq (f := fun n => long3 n _) (plin% _)]
    rfl
  · rw [probe_hat (plin% Out₀.ea), ap_vhat lin_hp]
  · rw [probe_hat (plin% Out₁.potential)]
  · have h (i) : Lin (fun x : Out₁ => tail x.flux i) := (plin% _)
    simp only [probe_hat (plin% Out₀.force), probe_hat (h _)]
    rw [Fin.sum_univ_three]; rfl

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F
