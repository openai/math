module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.AxialCoef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiff
import Mathlib.LinearAlgebra.Dual.Lemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiffIdentities
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# The differential ring of coefficients; frame geometry; excess

Internal to the proof of axial reduction.

* `ChartCalc`: calculus in boxes. Gives commuting derivations on the ring `Coef`.
  We have both regular-coordinate geometry data and an optical frame in this ring.
* `Tag`: tracking the five EOpt coefficient classes.
* `Coef.Geometry`: frame geometry with metric a multiple of the null-frame
  standard metric. Applied to the physical metric.
* `Bill`: excess calculus and connection calculation; especially the improved
  classes in `Bill.connL` and `Bill.trace_conn` for the spacetime metric.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section
open scoped TensRing
section

open ER Filter
open scoped Topology

@[expose] public section

/-! ## Calculus in a box -/

abbrev I := Fin 4

namespace ChartCalc

variable {B : Box} {x : X 4} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {f g : X 4 → V}

-- To check tensor algebra with one vector-valued factor, we can
-- simply test against linear functionals and then use tens_ring.

private theorem test {v w : V} (h : ∀ L : Module.Dual ℝ V, L v = L w) : v = w :=
  Module.eval_apply_injective ℝ (LinearMap.ext h)

lemma reg_add (B : Box) (i) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    B.reg i (f+g) x = B.reg i f x + B.reg i g x := by
  simp only [Box.reg, Pi.add_def, pd_add _ hf hg, smul_add, Finset.sum_add_distrib]

lemma reg_smul (B : Box) (i) {c : X 4 → ℝ} (hc : DifferentiableAt ℝ c x)
    (hf : DifferentiableAt ℝ f x) :
    B.reg i (fun y => c y • f y) x = B.reg i c x • f x + c x • B.reg i f x := by
  refine test fun L => ?_
  simp only [Box.reg, pd_smul _ hc hf, map_sum, map_smul, map_add, smul_eq_mul]
  tens_ring

lemma reg_congr (B : Box) (i) (h : f =ᶠ[𝓝 x] g) :
    B.reg i f x = B.reg i g x := by
  simp only [Box.reg, pd_congr _ h]

lemma reg_congr_ev (B : Box) (i) (h : f =ᶠ[𝓝 x] g) :
    B.reg i f =ᶠ[𝓝 x] B.reg i g :=
  h.eventuallyEq_nhds.mono fun _ hy => reg_congr B i hy

lemma der_congr (B : Box) (i) (h : f =ᶠ[𝓝 x] g) :
    B.der i f x = B.der i g x := by
  simp only [Box.der, pd_congr _ h]

variable (h : B.Valid) (hx : x ∈ B.dom)

include h hx

lemma diff : DifferentiableAt ℝ B.y x :=
  (h.smooth_y _ hx).diff le_top

omit h in
lemma patch : B.y x ∈ B.patch := ⟨_, hx, rfl⟩

lemma jac : CAt ⊤ B.J x :=
  CAt.mat_iff.mpr fun i j =>
    CAt.pi_iff.mp ((h.smooth_y _ hx).pd j le_top) i

lemma jac_inv : CAt ⊤ (fun x => (B.J x).inv) x :=
  (jac h hx).matInv (h.det_J _ hx)

lemma reg_smooth (i) (hf : CAt ⊤ f x) : CAt ⊤ (B.reg i f) x := by
  unfold Box.reg
  exact ContDiffAt.sum (fun j _ => ((jac_inv h hx).entry j i).smul (hf.pd _ le_top))

lemma frame (a i) : CAt ⊤ (fun x => B.fr a x i) x :=
  CAt.pi_iff.mp (h.smooth_fr a _ hx) i

lemma reg_pull (i) {u : X 4 → V} (hu : DifferentiableAt ℝ u (B.y x)) :
    B.reg i (u ∘ B.y) x = pd i u (B.y x) := by
  have step (j) : pd j (u ∘ B.y) x = ∑ k, B.J x k j • pd k u (B.y x) :=
    without_expected_type pd_comp j hu (diff h hx)
  refine test fun L => ?_
  simp only [Box.reg, step, map_sum, map_smul, smul_eq_mul]
  tens_ring [Mat.mm_inv_sum (h.det_J _ hx)]

lemma reg_pull_ev (i) {u : X 4 → V} (hu : CAt 1 u (B.y x)) :
    B.reg i (u ∘ B.y) =ᶠ[𝓝 x] pd i u ∘ B.y := by
  filter_upwards [h.open_dom.mem_nhds hx,
    (diff h hx).continuousAt.eventually (hu.ev (by simp))] with z hz h'
  exact reg_pull h hz _ h'.diff1

lemma reg_swap (i j) (hf : CAt 2 f x) :
    B.reg i (B.reg j f) x = B.reg j (B.reg i f) x := by
  let u := f ∘ B.inv
  have hu : CAt 2 u (B.y x) := CAt.chain (f := B.inv) (g := f)
    (show CAt 2 f (B.inv (B.y x)) by rw [h.inv_y hx]; exact hf)
    ((h.smooth_inv _ (patch hx)).lower le_top)
  have he : f =ᶠ[𝓝 x] u ∘ B.y := by
    filter_upwards [h.open_dom.mem_nhds hx] with z hz
    exact congrArg f (h.inv_y hz).symm
  have iter (k l) : B.reg k (B.reg l f) x = pd k (pd l u) (B.y x) := by
    rw [reg_congr _ _ ((reg_congr_ev B l he).trans
      (reg_pull_ev h hx l (hu.lower (by decide))))]
    exact reg_pull h hx _ (hu.pd l (by decide)).diff1
  rw [iter, iter, pd_comm _ _ hu]

lemma der (a) (f : X 4 → V) :
    B.der a f x = ∑ i, CF.fr a i B x • B.reg i f x := by
  refine test fun L => ?_
  simp only [CF.fr, Mat.mv, Box.reg, Box.der, map_sum, map_smul, smul_eq_mul]
  tens_ring [Mat.inv_mm_sum (h.det_J _ hx)]

lemma bracket_vec (a b i) :
    B.der a (fun y => B.fr b y i) x - B.der b (fun y => B.fr a y i) x =
    ∑ c, CF.br a b c B x * B.fr c x i := by
  symm
  let w := fun i => B.der a (fun y => B.fr b y i) x - B.der b (fun y => B.fr a y i) x
  change ∑ c, (∑ j, (B.frame x).inv j c * w j) * B.frame x c i = w i
  tens_ring [Mat.inv_mm_sum (h.det_fr _ hx)]

lemma bracket_der (a b) (hf : CAt 2 f x) :
    B.der a (B.der b f) x - B.der b (B.der a f) x =
    ∑ c, CF.br a b c B x • B.der c f x := by
  have df j := (hf.pd j (l := 1) (by decide)).diff1
  have dfr a j := (frame h hx a j).diff le_top
  have br := bracket_vec h hx a b
  refine test fun L => ?_
  have sym i j := congrArg L (pd_comm i j hf)
  unfold Box.der at br ⊢
  simp only [pd_sum _ (f := fun j y => B.fr _ y j • pd j f y)
    (fun j _ => (dfr _ j).smul (df j)), pd_smul _ (dfr _ _) (df _),
    map_sub, map_sum, map_add, map_smul, smul_eq_mul]
  tens_ring [br, sym]

lemma der_coord (a i) :
    B.der a (fun y => B.y y i) x = CF.fr a i B x := by
  simp only [Box.der, CF.fr, Mat.mv, pd_apply _ (diff h hx)]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma bracket_fr (a b i) :
    B.der a (CF.fr b i B) x - B.der b (CF.fr a i B) x =
      ∑ c, CF.br a b c B x * CF.fr c i B x := by
  let f y := B.y y i
  have he a : CF.fr a i B =ᶠ[𝓝 x] B.der a f := by
    filter_upwards [h.open_dom.mem_nhds hx] with y hy
    exact (der_coord h hy ..).symm
  have hf : CAt 2 f x :=
    (CAt.pi_iff.mp (h.smooth_y _ hx) i).lower le_top
  rw [der_congr B _ (he b), der_congr B _ (he a), bracket_der h hx _ _ hf]
  simp only [f, der_coord h hx, smul_eq_mul]

/-- Bracket of D or screen directions has neither D nor L component:
it kills U and t, so test these two slots in optical components. -/
lemma bracket_screen {a b} (ha : a ≠ 1) (hb : b ≠ 1) :
    CF.br a b 0 B x = 0 ∧ CF.br a b 1 B x = 0 := by
  have uf (y) (hy : y ∈ B.dom) : B.fr 2 y 0 = 0 ∧ B.fr 3 y 0 = 0 ∧
      B.fr 2 y 1 = 0 ∧ B.fr 3 y 1 = 0 :=
    ⟨h.E_U 0 _ hy, h.E_U 1 _ hy, h.E_t 0 _ hy, h.E_t 1 _ hy⟩

  have slots y (hy : y ∈ B.dom) b (hb : b ≠ 1) :
      B.fr b y 0 = 0 ∧ B.fr b y 1 = if b = 0 then 1 else 0 := by
    fin_cases b
    · exact ⟨h.D_U _ hy, h.D_t _ hy⟩
    · exact (hb rfl).elim
    · exact ⟨(uf _ hy).1, (uf _ hy).2.2.1⟩
    · exact ⟨(uf _ hy).2.1, (uf _ hy).2.2.2⟩
  have derivs a b (hb : b ≠ 1) :
      B.der a (fun y => B.fr b y 0) x = 0 ∧ B.der a (fun y => B.fr b y 1) x = 0 := by
    have aux {i c} (hbc : ∀ y ∈ B.dom, B.fr b y i = c) :
        B.der a (fun y => B.fr b y i) x = 0 := by
      rw [der_congr (g := fun _ => c)]
      · simp [Box.der]
      · filter_upwards [h.open_dom.mem_nhds hx] using hbc
    exact ⟨aux (fun y hy => (slots _ hy _ hb).1), aux (fun y hy => (slots _ hy _ hb).2)⟩
  have H := (bracket_vec h hx a b 0).symm
  have T := (bracket_vec h hx a b 1).symm
  simp only [Fin.sum_univ_four, (slots _ hx 0 (by decide)).1,
    uf x hx, derivs _ _ ha, derivs _ _ hb, mul_zero, add_zero, zero_add, sub_zero] at H T
  have : CF.br a b 1 B x = 0 :=
    (mul_eq_zero.mp H).resolve_right (h.L_U x hx).ne'
  exact ⟨by simpa [(slots _ hx 0 (by decide)).2, this] using T, this⟩

lemma norm_frame (a b) :
    (∑ i, ∑ j, CF.g s(i, j) B x * CF.fr a i B x * CF.fr b j B x) =
    B.depth x * Box.η a b := by
  rw [← h.norm_fr a b x hx, Box.metric, Mat.smul_bil, Mat.pull_bil]
  rw [smul_eq_mul, mul_inv_cancel_left₀ (h.depth_pos x hx).ne']
  rfl

/-! ### Coefficient smoothness -/

lemma smooth_g (i) : CAt ⊤ (CF.g i B) x :=
  CAt.pi_iff.mp
    ((h.smooth_g _ (patch hx)).chain (h.smooth_y x hx)) i

lemma smooth_u (i j) : CAt ⊤ (CF.u i j B) x :=
  (CAt.matInv (g := fun x => tensor B.g (B.y x))
    (CAt.mat_iff.mpr fun _ _ => smooth_g h hx _) (h.det_g _ (patch hx))).entry i j

lemma smooth_grade {n f} (hf : Grade n f) : CAt ⊤ (f B) x := by
  induction hf with
  | g i => exact smooth_g h hx i
  | u i j => exact smooth_u h hx i j
  | inv00 => exact (smooth_u h hx 0 0).inv (h.temporal _ (patch hx)).ne
  | aux i =>
    exact CAt.pi_iff.mp ((h.smooth_a _ (patch hx)).chain (h.smooth_y x hx)) i
  | fr a i =>
    exact CAt.pi_iff.mp ((jac h hx).mv (h.smooth_fr a x hx)) i
  | depth => exact h.smooth_depth x hx
  | depth_inv => exact (h.smooth_depth x hx).inv (h.depth_pos x hx).ne'
  | scale => exact h.smooth_σ x hx
  | scale_inv => exact (h.smooth_σ x hx).inv (h.σ_pos x hx).ne'
  | reg i _ ih => exact reg_smooth h hx i ih
  | rat q => exact CAt.const _
  | add _ _ ih ig => exact ih.add ig
  | mul _ _ ih ig => exact ih.mul ig
  | congr _ ha ih =>
    apply ih.congr
    filter_upwards [h.open_dom.mem_nhds hx] with y hy
    exact (ha B h hy).symm
  | mono _ _ ih => exact ih

lemma smooth_gen {f} (hf : Generated f) : CAt ⊤ (f B) x := by
  obtain ⟨_, hg⟩ := hf
  exact smooth_grade h hx hg

end ChartCalc

/-! ## Regular-coordinate differential ring -/

namespace Coef

variable {B : Box} {x : X 4} (h : B.Valid) (hx : x ∈ B.dom)

theorem ext_eval {a b : Coef}
    (hb : ∀ {B : Box} {x : X 4} (h : B.Valid) (hx : x ∈ B.dom),
      eval h hx a = eval h hx b) :
    a = b :=
  Coef.ext fun _ h _ hx => hb h hx

theorem eval_mk {f} (hf : Generated f) :
    eval h hx (mk f hf) = f B x := val_mk _ _ _ h hx

section
include h hx

theorem mk_germ {f} (hf : Generated f) :
    (mk f hf).val B =ᶠ[𝓝 x] f B := by
  filter_upwards [h.open_dom.mem_nhds hx] with y hy
  exact eval_mk h hy hf

theorem smooth_at (a : Coef) : CAt ⊤ (a.val B) x :=
  ChartCalc.smooth_gen h hx a.generated

theorem diff_at (a : Coef) : DifferentiableAt ℝ (a.val B) x :=
  (smooth_at h hx a).diff le_top

end

/-- Regular-coordinate derivatives. -/
def diff : Diff I Coef where
  D i a := mk _ (a.generated.reg i)
  add i a b := ext_eval fun h hx => by
    rw [map_add, eval_mk, eval_mk, eval_mk]
    simp only [CF.reg, val_add, Pi.add_apply]
    exact ChartCalc.reg_add _ _ (diff_at h hx a) (diff_at h hx b)
  mul i a b := ext_eval fun h hx => by
    rw [map_add, map_mul, map_mul, eval_mk, eval_mk, eval_mk]
    simp only [CF.reg, val_mul, Pi.mul_apply]
    exact ChartCalc.reg_smul _ _ (diff_at h hx a) (diff_at h hx b)
  swap i j a := ext_eval fun h hx => by
    rw [eval_mk, eval_mk]
    simp only [CF.reg]
    rw [ChartCalc.reg_congr _ _ (mk_germ h hx _),
      ChartCalc.reg_congr _ _ (mk_germ h hx _)]
    exact ChartCalc.reg_swap h hx i j ((smooth_at h hx a).lower le_top)

theorem eval_diff (i) (a : Coef) :
    eval h hx (diff i a) = B.reg i (a.val B) x :=
  eval_mk h hx _

/-! ### Frame and metric -/

def covariant : Ten Coef := fun i => mk _ (.g i)
def cov := unpack covariant
def contra (i j : I) : Coef := mk _ (.u i j)
def invTime : Coef := mk _ .inv00
def aux (i : IdA) : Coef := mk _ (.aux i)
def depth : Coef := mk _ .depth
def invDepth : Coef := mk _ .depth_inv
def sigma : Coef := mk _ .scale
def invSigma : Coef := mk _ .scale_inv
def frame (a i : I) : Coef := mk _ (.fr a i)

theorem eval_covariant (i) :
    eval h hx (covariant i) = B.g (B.y x) i := eval_mk h hx _

theorem eval_cov (i j) :
    eval h hx (cov i j) = tensor B.g (B.y x) i j := eval_mk h hx _

theorem eval_contra (i j) :
    eval h hx (contra i j) = (tensor B.g (B.y x)).inv i j := eval_mk h hx _

theorem eval_invTime :
    eval h hx invTime = ((tensor B.g (B.y x)).inv 0 0)⁻¹ := eval_mk h hx _

theorem eval_aux (i) :
    eval h hx (aux i) = B.a (B.y x) i := eval_mk h hx _

theorem eval_depth :
    eval h hx depth = B.depth x := eval_mk h hx _

theorem eval_sigma :
    eval h hx sigma = B.σ x := eval_mk h hx _

theorem eval_invSigma :
    eval h hx invSigma = (B.σ x)⁻¹ := eval_mk h hx _

theorem eval_invDepth :
    eval h hx invDepth = (B.depth x)⁻¹ := eval_mk h hx _

theorem eval_frame (a i) :
    eval h hx (frame a i) = CF.fr a i B x := eval_mk h hx _

theorem depth_unit : depth * invDepth = 1 := ext_eval fun h hx => by
  rw [map_mul, map_one, eval_depth, eval_invDepth, mul_inv_cancel₀ (h.depth_pos _ hx).ne']

theorem sigma_unit : sigma * invSigma = 1 := ext_eval fun h hx => by
  rw [map_mul, map_one, eval_sigma, eval_invSigma, mul_inv_cancel₀ (h.σ_pos _ hx).ne']

theorem time_unit : contra 0 0 * invTime = 1 := ext_eval fun h hx => by
  rw [map_mul, map_one, eval_contra, eval_invTime,
    mul_inv_cancel₀ (h.temporal _ (ChartCalc.patch hx)).ne]

theorem g_pair : Diff.Pair cov contra where
  symm := unpack_swap covariant
  symm_inv i j := ext_eval fun h hx => by
    rw [eval_contra, eval_contra]
    exact Mat.Symm.inv (unpack_swap _) i j
  mul i j := ext_eval fun h hx => by
    simp only [map_sum, map_mul, eval_cov, eval_contra, apply_ite (eval h hx),
      map_one, map_zero]
    exact Mat.mm_inv_sum (h.det_g _ (ChartCalc.patch hx)) i j

theorem diff_sigma (i) : diff i sigma = sigma * aux (.z i) := ext_eval fun h hx => by
  rw [eval_diff, map_mul, eval_sigma, eval_aux]
  unfold sigma
  rw [ChartCalc.reg_congr _ _ (mk_germ h hx _)]
  exact h.scale i _ hx

/-- Null frame metric. -/
def η (i j : I) : Coef :=
  if i = 0 then (if j = 1 then -1 else 0)
  else if i = 1 then (if j = 0 then -1 else 0)
  else if i = j then 1 else 0

theorem eval_η (i j) : eval h hx (η i j) = Box.η i j := by
  simp only [η, apply_ite (eval h hx), map_neg, map_one, map_zero, Box.η]

theorem norm_frame (a b) :
    ∑ i, ∑ j, cov i j * frame a i * frame b j = depth * η a b :=
  ext_eval fun h hx => by
    simp only [map_sum, map_mul, eval_cov, eval_frame, eval_depth, eval_η]
    exact ChartCalc.norm_frame h hx a b

theorem η_swap (i j) : η i j = η j i := by
  fin_cases i <;> fin_cases j <;> rfl

lemma eta_action {M : Type} [AddCommGroup M] [Module Coef M] (i) (f : I → M) :
    ∑ j, η i j • f j = if i = 0 then -f 1 else if i = 1 then -f 0 else f i := by
  unfold η
  split_ifs <;> simp only [ite_smul, zero_smul, one_smul, neg_smul,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

lemma eta_sum (i) (f : I → Coef) :
    ∑ j, η i j * f j = if i = 0 then -f 1 else if i = 1 then -f 0 else f i :=
  eta_action i f

lemma eta_identity (a b) :
    ∑ c, η a c * η c b = if a = b then 1 else 0 := by
  rw [eta_sum]
  split
  · subst a; by_cases h : b = 0 <;> simp [η, h, eq_comm]
  · split
    · subst a; by_cases h : b = 1 <;> simp [η, h, eq_comm]
    · rename_i h k
      simp [η, h, k]

/-- Dual frame. -/
def dual (i a : I) : Coef :=
  invDepth * ∑ c, η c a * ∑ j, cov i j * frame c j

lemma frame_dual (a b) :
    ∑ i, frame a i * dual i b = if a = b then 1 else 0 := by
  unfold dual
  tens_ring [norm_frame, eta_identity, depth_unit]

lemma dual_frame (i j) :
    ∑ a, dual i a * frame a j = if i = j then 1 else 0 := by
  have h : Matrix.of dual * Matrix.of frame = 1 := by
    rw [mul_eq_one_comm]
    ext a b
    rw [Matrix.one_apply]
    exact frame_dual _ _
  exact congrFun (congrFun h i) j

/-! ### Bracket coefficients -/

/-- Frame differentiation. -/
def der (a) (z : Coef) := ∑ i, frame a i * diff i z

theorem eval_der (a z) :
    eval h hx (der a z) = B.der a (z.val B) x := by
  simp only [der, map_sum, map_mul, eval_frame, eval_diff]
  exact (ChartCalc.der h hx ..).symm

def br (a b c) :=
  ∑ i, dual i c * (der a (frame b i) - der b (frame a i))

lemma br_frame (a b i) :
    der a (frame b i) - der b (frame a i) = ∑ c, br a b c * frame c i := by
  unfold br
  tens_ring [dual_frame]

theorem eval_der_mk {f} (a) (hf : Generated f) :
    eval h hx (der a (mk f hf)) = B.der a (f B) x := by
  rw [eval_der, ChartCalc.der_congr _ _ (mk_germ h hx _)]

theorem eval_br (a b c) : eval h hx (br a b c) = CF.br a b c B x := by
  have cancel u v := congrArg (eval h hx) (frame_dual u v)
  simp only [map_sum, map_mul, eval_frame, apply_ite (eval h hx), map_one, map_zero] at cancel
  simp only [br, frame, map_sum, map_mul, map_sub, eval_der_mk, ChartCalc.bracket_fr h hx]
  tens_ring [cancel]

lemma br_skew (a b c) : br a b c = -br b a c := by
  simp only [br, ← Finset.sum_neg_distrib, ← mul_neg, neg_sub]

lemma br_self (a c) : br a a c = 0 := by simp [br]

lemma br_screen {a b} (ha : a ≠ 1) (hb : b ≠ 1) :
    br a b 0 = 0 ∧ br a b 1 = 0 :=
  ⟨ext_eval fun h hx => by
    rw [eval_br, map_zero]
    exact (ChartCalc.bracket_screen h hx ha hb).1,
   ext_eval fun h hx => by
    rw [eval_br, map_zero]
    exact (ChartCalc.bracket_screen h hx ha hb).2⟩

def dlog (a) := der a depth * invDepth

lemma eval_dlog (a) : eval h hx (dlog a) = CF.dlog a B x := by
  rw [dlog, map_mul, eval_invDepth, depth, eval_der_mk]
  rfl

end Coef

/-! ### Generated tags -/

namespace Generated

lemma neg {f} (hf : Generated f) : Generated (-f) :=
  ((Generated.rat (-1)).mul hf).congr (fun _ _ _ _ => by simp)

lemma sub {f g} (hf : Generated f) (hg : Generated g) : Generated (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma br (a b c) : Generated (CF.br a b c) :=
  (Coef.br a b c).generated.congr (fun _ h _ hx => Coef.eval_br h hx ..)

lemma dlog (a) : Generated (CF.dlog a) :=
  (Coef.dlog a).generated.congr (fun _ h _ hx => Coef.eval_dlog h hx _)

lemma der (a) {f} (hf : Generated f) : Generated (CF.der a f) :=
  (Coef.der a (Coef.mk f hf)).generated.congr
    (fun _ h _ hx => Coef.eval_der_mk h hx ..)

lemma mark {k f} (h : Mark k f) : Generated f := by
  cases h with
  | g => exact .g _
  | u => exact .u ..
  | aux => exact .aux _
  | dg => exact .reg _ (.g _)
  | daux => exact .reg _ (.aux _)
  | depth => exact .depth
  | dlogD | dlogE | dlogL => exact .dlog _
  | fr => exact .fr ..
  | LE_skew => exact .sub (.br ..) (.br ..)
  | LE_trace =>
    rw [Fin.sum_univ_two]
    exact .add (.br ..) (.br ..)
  | _ => exact .br ..

lemma tagged {n k f} (h : Tagged n k f) : Generated f := by
  induction h with
  | rat => exact .rat _
  | mark hm => exact .mark hm
  | add _ _ ih ig => exact ih.add ig
  | mul _ _ ih ig | mulB _ _ ih ig => exact ih.mul ig
  | der _ _ ih => exact ih.der _
  | mono _ _ _ ih => exact ih
  | congr _ he ih => exact ih.congr he

end Generated

/-! ## Coefficient class API -/

lemma Flag.refl (k : Flag) : k ≤ k := Nat.le_refl _
lemma Flag.d_le (k : Flag) : d ≤ k := Nat.zero_le _

/-- Tagged at derivative budget n. -/
def Tag (n : ℕ) (k : Flag) (c : Coef) : Prop := Tagged n k c.val

namespace Tag

variable {n m : ℕ} {k l : Flag} {z w : Coef}

lemma mono (h : Tag n k z) (hn : n ≤ m) (hk : k ≤ l) : Tag m l z :=
  Tagged.mono h hn hk

lemma raise (h : Tag n k z) (hn : n ≤ m) : Tag m k z := h.mono hn (Flag.refl k)

lemma up (h : Tag n k z) (hk : k ≤ l) : Tag n l z := h.mono le_rfl hk

lemma relax (h : Tag n .d z) : Tag n k z := h.up (Flag.d_le k)

lemma ok (h : Tag n k z) (hn : n ≤ 8 := by decide) : z.In k := h.raise hn

lemma of_agree {f} (he : Agree z.val f) (hf : Tagged n k f) : Tag n k z :=
  hf.congr fun _ h _ hx => (he _ h hx).symm

lemma rat (r : ℚ) : Tag n k (algebraMap ℚ Coef r) :=
  ((of_agree (fun _ h _ hx => Coef.val_rat r h hx) (.rat r)).raise (Nat.zero_le _)).relax

lemma zero : Tag n k 0 := by
  rw [← (algebraMap ℚ Coef).map_zero]
  exact rat _

lemma one : Tag n k 1 := by
  rw [← (algebraMap ℚ Coef).map_one]
  exact rat _

lemma add (hz : Tag n k z) (hw : Tag n k w) : Tag n k (z+w) := by
  rw [Tag, Coef.val_add]
  exact .add hz hw

lemma mul (hz : Tag n .d z) (hw : Tag n k w) : Tag n k (z*w) := by
  rw [Tag, Coef.val_mul]
  exact .mul hz hw

lemma mulB (hz : Tag n .B z) (hw : Tag n .B w) : Tag n .s (z*w) := by
  rw [Tag, Coef.val_mul]
  exact .mulB hz hw

lemma neg (hz : Tag n k z) : Tag n k (-z) := by
  simpa using (rat (-1)).mul hz

lemma sub (hz : Tag n k z) (hw : Tag n k w) : Tag n k (z-w) := by
  rw [sub_eq_add_neg]
  exact hz.add hw.neg

lemma sum {ι : Type*} [Fintype ι] {f : ι → Coef} (hf : ∀ i, Tag n k (f i)) :
    Tag n k (∑ i, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero (fun i _ => hf i)

lemma der {a} (h : Tag n k z) (hk : Flag.Der k a l) :
    Tag (n+1) l (Coef.der a z) :=
  of_agree (fun _ hb _ hx => Coef.eval_der hb hx ..) (Tagged.der hk h)

lemma mark_mk {f} (hg : Generated f) (h : Mark k f) :
    Tag n k (Coef.mk f hg) :=
  (of_agree (Coef.val_mk _ _) (.mark h)).raise (Nat.zero_le _)

lemma covariant (i) : Tag n .d (Coef.covariant i) := mark_mk _ (.g _)

lemma cov (i j) : Tag n .d (Coef.cov i j) := covariant _

lemma contra (i j) : Tag n .d (Coef.contra i j) := mark_mk _ (.u ..)

lemma aux (i) : Tag n .d (Coef.aux i) := mark_mk _ (.aux _)

lemma frame (a i) : Tag n .d (Coef.frame a i) := mark_mk _ (.fr ..)

lemma depth : Tag n .d Coef.depth := mark_mk _ .depth

lemma br {a b c} (h : Mark k (CF.br a b c)) : Tag n k (Coef.br a b c) :=
  (of_agree (fun _ hb _ hx => Coef.eval_br hb hx ..) (.mark h)).raise (Nat.zero_le _)

lemma dlog {a} (h : Mark k (CF.dlog a)) : Tag n k (Coef.dlog a) :=
  (of_agree (fun _ hb _ hx => Coef.eval_dlog hb hx ..) (.mark h)).raise (Nat.zero_le _)

lemma diff_mk {f} (hg : Generated f) (i) (h : Mark k (CF.reg i f)) :
    Tag n k (Coef.diff i (Coef.mk f hg)) := by
  refine (of_agree ?_ (.mark h)).raise (Nat.zero_le _)
  intro _ hb _ hx
  exact (Coef.eval_diff hb hx ..).trans (ChartCalc.reg_congr _ _ (Coef.mk_germ hb hx hg))

lemma dg (i j) : Tag n .s (Coef.diff i (Coef.covariant j)) :=
  diff_mk _ _ (.dg ..)

lemma daux (i j) : Tag n .d (Coef.diff i (Coef.aux j)) :=
  diff_mk _ _ (.daux ..)

lemma LE_skew (a b) : Tag n .b
    (Coef.br 1 (screen a) (screen b) - Coef.br 1 (screen b) (screen a)) := by
  refine (of_agree ?_ (.mark (.LE_skew a b))).raise (Nat.zero_le _)
  intro _ hb _ hx
  change Coef.eval hb hx _ = _
  rw [map_sub, Coef.eval_br, Coef.eval_br]
  rfl

lemma LE_trace : Tag n .b (∑ a, Coef.br 1 (screen a) (screen a)) := by
  refine (of_agree ?_ (.mark .LE_trace)).raise (Nat.zero_le _)
  intro _ hb _ hx
  change Coef.eval hb hx _ = _
  simp only [map_sum, Coef.eval_br, Finset.sum_apply]

end Tag

end
end

/-!
# Frame geometry in the coefficient ring

Koszul formula for the connection of the physical metric, in frame
components. This will feed the excess count and the frame version
of Ricci variation.
-/

section

@[expose] public section

abbrev Scr := Fin 2

namespace Coef

def half := algebraMap ℚ Coef (1/2)

lemma half_add : half + half = 1 := by unfold half; tens_ring

lemma der_add (a x y) : der a (x+y) = der a x + der a y := by
  simp only [der, diff.add, mul_add, Finset.sum_add_distrib]

lemma der_mul (a x y) : der a (x*y) = der a x * y + x * der a y := by
  simp only [der, diff.mul]
  tens_ring

def derHom (a : I) : Coef →+ Coef := AddMonoidHom.mk' (der a) (der_add a)

lemma der_sum (a) {ι : Type*} [Fintype ι] (f : ι → Coef) :
    der a (∑ i, f i) = ∑ i, der a (f i) :=
  map_sum (derHom a) _ _

lemma der_zero (a) : der a 0 = 0 := map_zero (derHom a)

lemma der_neg (a x) : der a (-x) = -der a x := map_neg (derHom a) _

lemma der_one (a) : der a 1 = 0 := by
  have h := der_mul a 1 1
  rw [one_mul, one_mul, mul_one] at h
  simpa using h.symm

lemma der_half (a) : der a half = 0 := by
  have h := der_add a half half
  rw [half_add, der_one] at h
  tens_ring [← h]

lemma der_eta (a i j) : der a (η i j) = 0 := by
  simp [η, apply_ite (der a), der_zero, der_one, der_neg]

lemma der_depth (a) : der a depth = dlog a * depth := by
  unfold dlog
  tens_ring [depth_unit]

lemma sigma2_unit : sigma^2 * invSigma^2 = 1 := by tens_ring [sigma_unit]

lemma der_sigma (a) : der a sigma = (∑ i, frame a i * aux (.z i)) * sigma := by
  simp only [der, diff_sigma]
  tens_ring

lemma diff_sigma2 (i) :
    diff i (sigma^2) = 2 * aux (.z i) * sigma^2 := by
  rw [sq, diff.mul, diff_sigma]
  tens_ring

/-- Geometry with the given frame orthonormal-null up to a common
factor, and given the log derivative of this factor. -/
structure Geometry where
  g : I → I → Coef
  gi : I → I → Coef
  factor : Coef
  over : Coef
  rate : I → Coef
  pair : Diff.Pair g gi
  unit : factor * over = 1
  metric (a b) : ∑ i, ∑ j, g i j * frame a i * frame b j = factor * η a b
  log (a) : der a factor = rate a * factor

def spacetime : Geometry where
  g i j := sigma^2 * cov i j
  gi i j := invSigma^2 * contra i j
  factor := sigma^2 * depth
  over := invSigma^2 * invDepth
  rate a := 2 * (∑ i, frame a i * aux (.z i)) + dlog a
  pair := by
    constructor
    · intro i j; tens_ring [g_pair.symm]
    · intro i j; tens_ring [g_pair.symm_inv]
    · intro i j; tens_ring [sigma_unit, g_pair.mul]
  unit := by tens_ring [sigma_unit, depth_unit]
  metric a b := by tens_ring [norm_frame]
  log a := by
    rw [sq, der_mul, der_mul, der_sigma, der_depth]
    tens_ring

namespace Geometry

variable (G : Geometry)

lemma gi_frames (i j) :
    ∑ a, ∑ b, η a b * frame a i * frame b j = G.factor * G.gi i j := by
  have h a j : ∑ i, G.g i j * frame a i = G.factor * ∑ b, η a b * dual j b := by
    tens_ring [← G.metric, dual_frame]
  have h' b j : frame b j =
      G.factor * ∑ k, G.gi k j * (∑ c, η b c * dual k c) := by
    tens_ring [← h, G.pair.mul]
  conv_lhs =>
    enter [2, a, 2, b, 2]
    rw [h']
  tens_ring [eta_identity, dual_frame]

/-- Regular Christoffel symbols. -/
def gamma := diff.christ G.g G.gi

lemma gamma_swap (k i j) : G.gamma k i j = G.gamma k j i :=
  diff.christ_symm G.pair.symm ..

lemma gamma_metric (i j k) :
    diff i (G.g j k) =
      ∑ p, (G.gamma p i j * G.g p k + G.gamma p i k * G.g j p) :=
  diff.metric_compat G.pair ..

/-- Connection in the frame, last index up. -/
def conn (a b c) :=
  ∑ k, dual k c * (der a (frame b k) +
    ∑ i, ∑ j, G.gamma k i j * frame a i * frame b j)

lemma frame_der (a b k) :
    der a (frame b k) =
      (∑ c, G.conn a b c * frame c k) -
      ∑ i, ∑ j, G.gamma k i j * frame a i * frame b j := by
  unfold conn
  tens_ring [dual_frame]

def lower (a b c) := ∑ d, G.conn a b d * η d c

lemma raise (a b c) : G.conn a b c = ∑ d, G.lower a b d * η d c := by
  unfold lower
  tens_ring [eta_identity]

lemma torsion (a b c) : G.conn a b c - G.conn b a c = br a b c := by
  unfold conn br
  tens_ring [G.gamma_swap]

lemma metricity (a b c) :
    G.lower a b c + G.lower a c b = G.rate a * η b c := by
  let t := ∑ i, ∑ j, G.g i j * frame b i * frame c j
  have g' (i j) :
      der a (G.g i j) = ∑ k, frame a k *
        ∑ p, (G.gamma p k i * G.g p j + G.gamma p k j * G.g i p) := by
    simp only [der, G.gamma_metric]
  have step : der a t = (G.lower a b c + G.lower a c b) * G.factor := by
    simp only [t, der_sum, der_mul, g', G.frame_der, lower]
    tens_ring [G.pair.symm, η_swap, G.metric]
  unfold t at step
  rw [G.metric, der_mul, G.log, der_eta] at step
  calc
    _ = G.over * ((G.lower a b c + G.lower a c b) * G.factor) := by
      tens_ring [G.unit]
    _ = _ := by rw [← step]; tens_ring [G.unit]

end Geometry

def tors (a b c) := ∑ d, br a b d * η d c

lemma tors_skew (a b c) : tors a b c = -tors b a c := by
  unfold tors
  tens_ring [br_skew]

namespace Geometry

variable (G : Geometry)

lemma lower_torsion (a b c) :
    G.lower a b c - G.lower b a c = tors a b c := by
  unfold lower tors
  tens_ring [← G.torsion]

lemma koszul (a b c) :
    G.lower a b c =
      half * (G.rate a * η b c + G.rate b * η a c - G.rate c * η a b +
        tors a b c + tors c a b + tors c b a) := by
  unfold half
  tens_ring [G.metricity, G.lower_torsion, η_swap, tors_skew]

lemma trace_lower (c) :
    ∑ a, ∑ b, η a b * G.lower a b c = (∑ a, br c a a) - G.rate c := by
  simp only [G.koszul, half, tors]
  tens_ring [eta_identity, η_swap, br_skew]

def trace (c) := ∑ a, ∑ b, η a b * G.conn a b c

lemma trace_eq (c) :
    G.trace c = ∑ d, ((∑ a, br d a a) - G.rate d) * η d c := by
  unfold trace
  tens_ring [G.raise, G.trace_lower]

end Geometry
end Coef
end
end

/-!
## Excess

An integer-grading convention. Slot weight is `-1,1,0` on D,L,screen.
Direction of differentiation has excess 1 + weight.
We keep track of coefficient classes through excess two.

| mode | negative | zero | one | two |
| --- | --- | --- | --- | --- |
| shift | vanish | d | b | b |
| low   | vanish | d | b | s |
| reg   | vanish | d | B | s |
| high  | vanish | d | B | S |

Low for basic order-one coefficients, with some special estimates
in `shift` mode to exploit the shear cancellation.
-/

@[expose] public section

open Coef

attribute [scoped simp] screen.ne_zero screen.ne_one screen.inj_iff

def wt (i : I) : ℤ := if i = 0 then -1 else if i = 1 then 1 else 0

def fee (i : I) := 1 + wt i

@[simp] lemma wt_zero : wt 0 = -1 := rfl
@[simp] lemma wt_one : wt 1 = 1 := rfl
@[simp] lemma wt_screen (a) : wt (screen a) = 0 := by simp [wt]

@[simp] lemma fee_zero : fee 0 = 0 := rfl
@[simp] lemma fee_one : fee 1 = 2 := rfl
@[simp] lemma fee_screen (a) : fee (screen a) = 1 := by simp [fee]

lemma fee_nonneg (i) : 0 ≤ fee i := by unfold fee wt; split_ifs <;> decide

lemma fee_le (i) : fee i ≤ 2 := by unfold fee wt; split_ifs <;> decide

lemma wt_eta {a b} (h : η a b ≠ 0) : wt a + wt b = 0 := by
  fin_cases a <;> fin_cases b <;> first | rfl | exact (h rfl).elim

inductive Mode
  | shift | low | reg | high
  deriving DecidableEq

def Mode.first : Mode → Flag
  | .shift | .low => .b
  | .reg | .high => .B

def Mode.second : Mode → Flag
  | .shift => .b
  | .low | .reg => .s
  | .high => .S

/-- Passing to a frame derivative of unspecified direction. -/
def Mode.next : Mode → Mode
  | .shift | .low => .reg
  | .reg | .high => .high

/-- Membership through excess two. n is derivative nesting budget
as for `Tagged`. -/
structure Bill (n : ℕ) (m : Mode) (e : ℤ) (z : Coef) : Prop where
  gone : e < 0 → z = 0
  d : e ≤ 0 → Tag n .d z
  first : e ≤ 1 → Tag n m.first z
  second : e ≤ 2 → Tag n m.second z

namespace Bill

variable {n n' : ℕ} {m m' : Mode} {e r t : ℤ} {x y : Coef}

lemma raise (h : Bill n m e x) (hn : n ≤ n') : Bill n' m e x :=
  ⟨h.gone, fun he => (h.d he).raise hn, fun he => (h.first he).raise hn,
    fun he => (h.second he).raise hn⟩

lemma mode (h : Bill n m e x) (h₁ : m.first ≤ m'.first) (h₂ : m.second ≤ m'.second) :
    Bill n m' e x :=
  ⟨h.gone, h.d, fun he => (h.first he).up h₁, fun he => (h.second he).up h₂⟩

lemma low (h : Bill n .shift e x) : Bill n .low e x :=
  h.mode (by decide) (by decide)

lemma reg (h : Bill n .low e x) : Bill n .reg e x :=
  h.mode (by decide) (by decide)

lemma high (h : Bill n m e x) : Bill n .high e x :=
  h.mode (by cases m <;> decide) (by cases m <;> decide)

lemma mono (h : Bill n m e x) (le : e ≤ r) : Bill n m r x :=
  ⟨fun g => h.gone (le.trans_lt g), fun g => h.d (le.trans g),
    fun g => h.first (le.trans g), fun g => h.second (le.trans g)⟩

lemma zero : Bill n m e 0 := ⟨fun _ => rfl, fun _ => .zero, fun _ => .zero, fun _ => .zero⟩

lemma of_d (h : Tag n .d x) (he : 0 ≤ e) : Bill n m e x :=
  ⟨fun g => (he.not_gt g).elim, fun _ => h, fun _ => h.relax, fun _ => h.relax⟩

lemma of_first (h : Tag n m.first x) (he : 1 ≤ e) : Bill n m e x :=
  ⟨by omega, by omega, fun _ => h, fun _ => h.up (by cases m <;> decide)⟩

lemma of_second (h : Tag n m.second x) (he : 2 ≤ e) : Bill n m e x :=
  ⟨by omega, by omega, by omega, fun _ => h⟩

lemma vacuous (h : 2 < e) : Bill n m e x := by constructor <;> omega

lemma add (hx : Bill n m e x) (hy : Bill n m e y) : Bill n m e (x+y) :=
  ⟨fun h => by rw [hx.gone h, hy.gone h, add_zero],
   fun h => (hx.d h).add (hy.d h), fun h => (hx.first h).add (hy.first h),
   fun h => (hx.second h).add (hy.second h)⟩

lemma scale (hx : Tag n .d x) (hy : Bill n m e y) : Bill n m e (x*y) :=
  ⟨fun h => by rw [hy.gone h, mul_zero],
    fun h => hx.mul (hy.d h), fun h => hx.mul (hy.first h), fun h => hx.mul (hy.second h)⟩

lemma scale_right (hx : Bill n m e x) (hy : Tag n .d y) : Bill n m e (x*y) := by
  rw [mul_comm]
  exact scale hy hx

lemma neg (hx : Bill n m e x) : Bill n m e (-x) := by
  rw [← neg_one_mul]
  exact scale Tag.one.neg hx

lemma sub (hx : Bill n m e x) (hy : Bill n m e y) : Bill n m e (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma sum {ι : Type*} [Fintype ι] {f : ι → Coef} (h : ∀ i, Bill n m e (f i)) :
    Bill n m e (∑ i, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero (fun i _ => h i)

lemma mul (hx : Bill n m e x) (hy : Bill n m r y) (hm : m ≠ .shift := by decide) :
    Bill n m (e+r) (x*y) := by
  rcases lt_trichotomy e 0 with h | rfl | h
  · rw [hx.gone h, zero_mul]; exact zero
  · rw [zero_add]; exact scale (hx.d le_rfl) hy
  rcases lt_trichotomy r 0 with g | rfl | g
  · rw [hy.gone g, mul_zero]; exact zero
  · rw [add_zero]; exact hx.scale_right (hy.d le_rfl)
  by_cases ht : 2 < e+r
  · exact .vacuous ht
  have h₁ : m.first ≤ .B := by cases m <;> decide
  have h₂ : Flag.s ≤ m.second := by cases m <;> first | decide | contradiction
  exact of_second ((((hx.first (by omega)).up h₁).mulB
    ((hy.first (by omega)).up h₁)).up h₂) (by omega)

lemma longitudinal (h : Bill n m e x) :
    Bill (n+1) m e (der 0 x) :=
  ⟨fun he => by rw [h.gone he, der_zero], fun he => (h.d he).der (.D _),
    fun he => (h.first he).der (.D _), fun he => (h.second he).der (.D _)⟩

lemma lateral (h : Bill n m e x) :
    Bill (n+1) .low (e+2) (der 1 x) := by
  rcases lt_trichotomy e 0 with g | rfl | g
  · rw [h.gone g, der_zero]; exact zero
  · exact of_second ((h.d le_rfl).der .L) (by decide)
  · exact vacuous (by omega)

lemma derive (h : Bill n m e x) (a) :
    Bill (n+1) m.next (e + fee a) (der a x) := by
  cases a using frameCases with
  | d =>
    rw [fee_zero, add_zero]
    apply h.longitudinal.mode <;> cases m <;> decide
  | l => apply h.lateral.mode <;> cases m <;> decide
  | e a =>
    have h₀ : Flag.Der .d (screen a) m.next.first := by cases m <;> exact .Ed a
    have h₁ : Flag.Der m.first (screen a) m.next.second := by cases m <;> constructor
    rw [fee_screen]
    rcases lt_trichotomy e 0 with g | rfl | g
    · rw [h.gone g, der_zero]; exact zero
    · exact of_first ((h.d le_rfl).der h₀) (by decide)
    by_cases he : e ≤ 1
    · exact of_second ((h.first he).der h₁) (by omega)
    · exact vacuous (by omega)

end Bill

namespace Tag

variable {n : ℕ} {k : Flag}

lemma half : Tag n k Coef.half := rat _

lemma two : Tag n k 2 := by simpa only [map_ofNat] using (rat (n := n) (k := k) 2)

lemma eta (a b) : Tag n k (η a b) := by
  unfold η
  split_ifs <;> first | exact one.neg | exact zero | exact one

end Tag

namespace Bill

variable {n : ℕ} {m : Mode} {e : ℤ}

lemma mul_eta {x a b} (h : wt a + wt b = 0 → Bill n m e x) :
    Bill n m e (x * η a b) := by
  by_cases z : η a b = 0
  · rw [z, mul_zero]; exact zero
  exact (h (wt_eta z)).scale_right (Tag.eta ..)

lemma DL (c) : Bill n .shift (1 - wt c) (br 0 1 c) := by
  cases c using frameCases with
  | d => exact of_first (Tag.br .DL_D) (by decide)
  | l => exact of_d (Tag.br .DL_L) (by decide)
  | e c =>
    rw [wt_screen]
    exact of_first (Tag.br (.DL_E c)) (by decide)

lemma LE (a c) : Bill n .low (2 - wt c) (br 1 (screen a) c) := by
  cases c using frameCases with
  | d => exact vacuous (by decide)
  | l => exact of_first (Tag.br (.LE_L a)) (by decide)
  | e c =>
    rw [wt_screen]
    exact of_second (Tag.br (.LE_E a c)) (by decide)

lemma DE (a c) : Bill n .shift (0 - wt c) (br 0 (screen a) c) := by
  have h := br_screen (show (0:I) ≠ 1 by decide) (screen.ne_one a)
  cases c using frameCases with
  | d => rw [h.1]; exact zero
  | l => rw [h.2]; exact zero
  | e c =>
    rw [wt_screen]
    exact of_d (Tag.br (.DE_E a c)) (by decide)

lemma EE (a b c) : Bill n .shift (1 - wt c) (br (screen a) (screen b) c) := by
  have h := br_screen (screen.ne_one a) (screen.ne_one b)
  cases c using frameCases with
  | d => rw [h.1]; exact zero
  | l => rw [h.2]; exact zero
  | e c =>
    rw [wt_screen]
    exact of_first (Tag.br (.EE_E a b c)) (by decide)

lemma bracketD (a c) : Bill n .shift (wt a - wt c) (br 0 a c) := by
  cases a using frameCases with
  | d => rw [br_self]; exact zero
  | l => exact DL c
  | e a => rw [wt_screen]; exact DE a c

lemma bracket (a b c) :
    Bill n .low (1 + wt a + wt b - wt c) (br a b c) := by
  cases a using frameCases with
  | d => simp only [wt_zero, add_neg_cancel, zero_add]; exact (bracketD ..).low
  | l =>
    cases b using frameCases with
    | d => rw [br_skew]; exact (DL c).low.neg
    | l => rw [br_self]; exact zero
    | e b => rw [wt_screen]; exact LE b c
  | e a =>
    rw [wt_screen]
    cases b using frameCases with
    | d => rw [br_skew]; exact (DE a c).low.neg
    | l => rw [br_skew]; exact (LE a c).neg
    | e b => rw [wt_screen]; exact (EE a b c).low

lemma torsion (a b c) :
    Bill n .low (1 + wt a + wt b + wt c) (tors a b c) :=
  sum fun d => mul_eta fun h => (bracket a b d).mono (by omega)

lemma log (a) : Bill n .shift (1 + wt a) (dlog a) := by
  cases a using frameCases with
  | d => exact of_d (Tag.dlog .dlogD) (by decide)
  | l => exact of_first (Tag.dlog .dlogL) (by decide)
  | e a =>
    rw [wt_screen]
    exact of_first (Tag.dlog (.dlogE a)) (by decide)

lemma rate (a) : Bill n .shift (1 + wt a) (spacetime.rate a) :=
  add (of_d (Tag.two.mul (.sum (fun _ =>
    (Tag.frame ..).mul (.aux _)))) (fee_nonneg a)) (log a)

lemma lower (a b c) :
    Bill n .low (1 + wt a + wt b + wt c) (spacetime.lower a b c) := by
  rw [spacetime.koszul]
  refine scale Tag.half (add (add (add (sub (add ?_ ?_) ?_) (torsion a b c)) ?_) ?_)
  · exact mul_eta fun h => (rate a).low.mono (by omega)
  · exact mul_eta fun h => (rate b).low.mono (by omega)
  · exact mul_eta fun h => (rate c).low.mono (by omega)
  · exact (torsion ..).mono (by omega)
  · exact (torsion ..).mono (by omega)

lemma conn (a b c) : Bill n .low (1 + wt a + wt b - wt c) (spacetime.conn a b c) := by
  rw [spacetime.raise]
  exact sum fun d => mul_eta fun h => (lower a b d).mono (by omega)

/-! ### Cancellations

* Repeat the preceding estimate for connection along L. Now the
  stronger mode `shift` works. The change is at excess two: we use the
  **combined** torsion terms of Koszul and the skew part of the LE
  bracket matrix. See `skew_slot`, `lowerL`, `connL`.
* We get the stronger mode also for the trace of the connection.
  This uses the trace of the same bracket matrix.

So the large (shear) coefficient doesn't appear there.
-/

lemma boost {x} (h : Bill n .low e x) (hx : e = 2 → Tag n .b x) :
    Bill n .shift e x := by
  refine ⟨h.gone, h.d, h.first, fun he => ?_⟩
  rcases he.eq_or_lt with eq | lt
  · exact hx eq
  exact h.first (by omega)

lemma tors_eq (a b c) :
    tors a b c = if c = 0 then -br a b 1 else if c = 1 then -br a b 0 else br a b c := by
  unfold tors
  simp_rw [η_swap _ c, mul_comm (br ..)]
  rw [eta_sum]

lemma skew_slot {b c} (h : wt b + wt c = 0) :
    Tag n .b (tors 1 b c + tors c 1 b + tors c b 1) := by
  cases b using frameCases <;> cases c using frameCases <;>
    simp only [wt_zero, wt_one, wt_screen] at h <;> try contradiction
  · -- D,L
    simp only [tors_eq, one_ne_zero, ↓reduceIte, br_self, neg_zero, add_zero]
    rw [br_skew, neg_neg]
    exact .add (.br .DL_D) (.br .DL_D)
  · -- L,D
    simp only [tors_eq, ↓reduceIte, br_self, neg_zero, one_ne_zero, zero_add]
    exact .add (.neg (.br .DL_D)) (.neg (.br .DL_D))
  · -- screen,screen
    rename_i b c
    simp only [tors_eq, screen.ne_zero, ↓reduceIte, screen.ne_one, one_ne_zero,
      (br_screen (screen.ne_one c) (screen.ne_one b)).1, neg_zero, add_zero]
    rw [br_skew (screen c), ← sub_eq_add_neg]
    exact Tag.LE_skew ..

lemma lowerL (b c) :
    Bill n .shift (1 + wt 1 + wt b + wt c) (spacetime.lower 1 b c) := by
  rw [spacetime.koszul, add_assoc (_ - _) (tors ..), add_assoc (_ - _)]
  refine scale Tag.half (add (sub (add ?_ ?_) ?_) (boost ?_ ?_))
  · exact mul_eta fun h => (rate _).mono (by omega)
  · exact mul_eta fun h => (rate _).mono (by omega)
  · exact mul_eta fun h => (rate _).mono (by omega)
  · exact add (add (torsion 1 b c) ((torsion ..).mono (by omega)))
      ((torsion ..).mono (by omega))
  · rw [wt_one]
    exact fun _ => skew_slot (by omega)

lemma connL (b c) : Bill n .shift (1 + wt 1 + wt b - wt c) (spacetime.conn 1 b c) := by
  rw [spacetime.raise]
  exact sum fun d => mul_eta fun h => (lowerL b d).mono (by omega)

lemma bracket_trace (a) : Bill n .shift (1 + wt a) (∑ b, br a b b) := by
  refine boost (sum fun b => (bracket ..).mono (by omega)) ?_
  intro he
  have e : a = 1 := by
    unfold wt at he
    split_ifs at he <;> omega
  rw [e, sum_frame, br_self, add_zero, br_skew]
  exact .add (.neg (.br .DL_D)) Tag.LE_trace

lemma trace_conn (c) :
    Bill n .shift (1 - wt c) (spacetime.trace c) := by
  rw [spacetime.trace_eq]
  exact sum fun d => mul_eta fun h => ((bracket_trace d).sub (rate d)).mono (by omega)

end Bill

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial
