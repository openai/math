module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JGrow
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Exit.Supply
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UltraHalo
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Exit

/-!
# Cotangent preliminaries and the escape margin

Part of the proof of `Supply` (Mq). Includes:

* Recenter an escape pair (clock notation for the strong case);
  explicit Hamiltonian force.
* Tools for regularity measured on scaled plots.
* Local criterion `certificate` for constructing escape.
* `Portrait.transfer`: stability of the strict inequality,
  reducing the estimate on the Hamiltonian derivative to a
  comparison estimate. A positive spike in the time derivative
  of the escape multiplier increases the margin.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Cyl SmoothBranching.Damping SmoothBranching.Ultra SmoothBranching.Rig.Zoom SmoothBranching.EAlg Filter Set
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances.Normed

sb_fix_matrix

section

/-! ## Conic tests -/

abbrev Space := V 4 × V 4

def P (g : Fabric) (x k : V 4) : ℝ := bil (met g x)⁻¹ k k

def v (g : Fabric) (x k : V 4) : V 4 := (met g x)⁻¹ *ᵥ k

def Future (g : Fabric) (x k : V 4) : Prop := P g x k = 0 ∧ 0 < v g x k 0

/-- Hamiltonian derivative. -/
def lie {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Fabric) (f : Space → E) (z : Space) : E :=
  fderiv ℝ f z (H g z)

def Strict (g : Fabric) (ν : ℝ) (a : V 4 → ℝ) (f : Symbol) (z : Space) : Prop :=
  0 < D g a z ∧ 2 * |a z.1| * |lie g f z| < ν * D g a z

def Homo (f : Symbol) : Prop :=
  ∀ ⦃x k : V 4⦄ ⦃t : ℝ⦄, x ≠ 0 → k ≠ 0 → t ≠ 0 →
    f (x, t • k) = Real.log |t| + f (x, k)

def Periodic (p : ℕ) (f : Symbol) : Prop :=
  ∀ ⦃x k : V 4⦄, x ≠ 0 → k ≠ 0 → F p f (x, k) = f (x, k)

structure Test (g : Fabric) (ν : ℝ) (a : V 4 → ℝ) (f : Symbol) (z : Space) : Prop where
  cd_a : ContDiffAt ℝ 1 a z.1
  cd_f : ContDiffAt ℝ 1 f z
  strict : Future g z.1 z.2 → Strict g ν a f z

variable {g : Fabric} {x k : V 4} {f : Symbol} {a : V 4 → ℝ}
  {p : ℕ} {t ν : ℝ}

lemma Future.ne (h : Future g x k) : k ≠ 0 := by
  intro e
  simpa [v, e] using h.2

lemma escape_iff :
    Escape g p ν a f ↔
    Echo p a ∧ Periodic p f ∧ Homo f ∧ ∀ x k : V 4, x ≠ 0 → k ≠ 0 → Test g ν a f (x, k) := by
  constructor
  · intro h
    exact ⟨h.echo_a, fun _ _ => h.echo_f, fun _ _ _ => h.homo,
      fun _ _ hx hk => ⟨h.cd_a _ hx, h.cd_f _ ⟨hx, hk⟩, fun e => h.strict hx e.1 e.2⟩⟩
  · rintro ⟨ha, hf, hw, h⟩
    refine ⟨fun x hx => (h x x hx hx).cd_a,
      fun z hz => (h _ _ hz.1 hz.2).cd_f, ha,
      fun hx hk => hf hx hk, fun hx hk hs => hw hx hk hs, ?_⟩
    intro x k hx hn ht
    have he : Future g x k := ⟨hn, ht⟩
    exact (h _ _ hx he.ne).strict he

/-! ## Recenter the test -/

lemma dy_mem (j : ℤ) (hx : x ≠ 0) : dy j x ≠ 0 := (dy_eq_zero _).not.mpr hx

lemma dy_smul (j : ℤ) (t : ℝ) (x : V 4) : dy j (t • x) = t • dy j x :=
  smul_comm _ _ _

/-- Phase-space map, with an independent frequency rescaling. -/
def lift (j : ℤ) (t : ℝ) : Space →L[ℝ] Space :=
  ((2 ^ j : ℝ) • ContinuousLinearMap.fst _ _ _).prod (t • ContinuousLinearMap.snd _ _ _)

lemma v_scale (j : ℤ) (t : ℝ) :
    v g (dy j x) (t • k) = t • v (recenter j g) x k :=
  Matrix.mulVec_smul ..

lemma future_scale (j : ℤ) (ht : 0 < t) :
    Future g (dy j x) (t • k) ↔ Future (recenter j g) x k := by
  simp only [Future, P, bil_smul_smul, v_scale, Pi.smul_apply, smul_eq_mul,
    mul_eq_zero, pow_ne_zero _ ht.ne', false_or, mul_pos_iff_of_pos_left ht]
  rfl

lemma H_fst : (H g (x, k)).1 = (2:ℝ) • v g x k := rfl

lemma H_snd : (H g (x, k)).2 = - grad (P g · k) x := rfl

lemma H_fst_scale (j : ℤ) (t : ℝ) :
    (H g (dy j x, t • k)).1 = t • (H (recenter j g) (x, k)).1 := by
  rw [H_fst, H_fst, v_scale, smul_comm]

lemma grad_dy (u : V 4 → ℝ) (j : ℤ) (y : V 4) :
    grad (u ∘ dy j) y = (2 ^ j : ℝ) • grad u (dy j y) := by
  ext i
  simp only [grad, pd, Function.comp_def, dy, fderiv_comp_smul]
  rfl

lemma lift_H (j : ℤ) (ht : t ≠ 0) :
    lift j t (H (recenter j g) (x, k)) = (2 ^ j / t) • H g (dy j x, t • k) := by
  apply Prod.ext
  · rw [Prod.smul_fst, H_fst_scale, smul_smul, div_mul_cancel₀ _ ht]
    rfl
  · change t • (H _ _).2 = (2 ^ j / t) • (H _ _).2
    have e : (P g · (t • k)) = fun y => (t^2) • P g y k :=
      funext fun _ => bil_smul_smul ..
    rw [H_snd, H_snd, e, grad_const_smul]
    change t • -grad ((P g · k) ∘ dy j) x = _
    rw [grad_dy, smul_neg, smul_neg, smul_smul, smul_smul]
    rw [show 2 ^ j / t * t ^ 2 = t * 2 ^ j by field_simp]

lemma lie_scale (j : ℤ) (ht : t ≠ 0) (hf : DifferentiableAt ℝ f (dy j x, t • k)) :
    lie (recenter j g) (f ∘ lift j t) (x, k) =
      (2 ^ j / t) * lie g f (dy j x, t • k) := by
  change DifferentiableAt ℝ f (lift j t (x, k)) at hf
  rw [lie, fderiv_comp _ hf (lift j t).differentiableAt, (lift j t).fderiv,
    ContinuousLinearMap.comp_apply, lift_H j ht, map_smul]
  rfl

lemma fderiv_recenter (j : ℤ) :
    fderiv ℝ (recenter j a) x = (2 ^ j : ℝ) • fderiv ℝ a (dy j x) :=
  fderiv_comp_smul ..

lemma ell_scale (j : ℤ) (hx : x ≠ 0) :
    fderiv ℝ ell x = (2 ^ j : ℝ) • fderiv ℝ ell (dy j x) := by
  have e : recenter j ell =ᶠ[𝓝 x] fun y => ell y + shift j := by
    filter_upwards [isOpen_X.mem_nhds hx] with y hy using ell_dy hy j
  rw [← fderiv_recenter, e.fderiv_eq, fderiv_add_const]

lemma D_scale (j : ℤ) (hx : x ≠ 0) (ht : t ≠ 0) :
    D (recenter j g) (recenter j a) (x, k) =
      (2 ^ j / t) * D g a (dy j x, t • k) := by
  unfold D
  simp only [H_fst_scale]
  rw [fderiv_recenter, ell_scale j hx]
  simp only [recenter_apply, smul_apply, map_smul, smul_eq_mul]
  field_simp

lemma Homo.shift (hh : Homo f) (j : ℤ) (hx : x ≠ 0) (hk : k ≠ 0) (ht : t ≠ 0) :
    F j f =ᶠ[𝓝 (x, k)]
      fun z => (Real.log |(2 ^ (-j) : ℝ)| - Real.log |t|) + (f ∘ lift j t) z := by
  filter_upwards [(isOpen_X.prod isOpen_X).mem_nhds ⟨hx, hk⟩] with ⟨y, q⟩ hv
  change f (dy j y, (2 ^ (-j) : ℝ) • q) = _ + f (dy j y, t • q)
  rw [hh (dy_mem j hv.1) hv.2 (by positivity), hh (dy_mem j hv.1) hv.2 ht]
  ring

lemma Test.shift (hh : Homo f) (j : ℤ) (hx : x ≠ 0) (hk : k ≠ 0) (ht : 0 < t)
    (h : Test g ν a f (dy j x, t • k)) :
    Test (recenter j g) ν (recenter j a) (F j f) (x, k) := by
  have cf : ContDiffAt ℝ 1 f (lift j t (x, k)) := h.cd_f
  have e := hh.shift j hx hk ht.ne'
  refine ⟨(show ContDiffAt ℝ 1 a (dy j x) from h.cd_a).comp x (contDiff_dy j).contDiffAt,
    (contDiffAt_const.add (cf.comp _ (lift j t).contDiff.contDiffAt)).congr_of_eventuallyEq e, ?_⟩
  intro hn
  have hs := h.strict ((future_scale j ht).mpr hn)
  have hp : 0 < 2 ^ j / t := by positivity
  rw [Strict, D_scale j hx ht.ne', lie, e.fderiv_eq, fderiv_const_add, ← lie,
    lie_scale j ht.ne' (h.cd_f.differentiableAt one_ne_zero), abs_mul, abs_of_pos hp]
  rw [mul_left_comm _ (2 ^ j / t), mul_left_comm ν]
  exact ⟨mul_pos hp hs.1, mul_lt_mul_of_pos_left hs.2 hp⟩

lemma dy_comm (i j : ℤ) (x : V 4) : dy i (dy j x) = dy j (dy i x) :=
  smul_comm _ _ _

lemma Homo.recenter (hh : Homo f) (j : ℤ) : Homo (F j f) := by
  intro x k t hx hk ht
  simp only [F, dy_smul]
  exact hh (dy_mem j hx) (dy_mem _ hk) ht

lemma Periodic.recenter (hf : Periodic p f) (j : ℤ) : Periodic p (F j f) := by
  intro x k hx hk
  simp only [F]
  rw [dy_comm j, dy_comm (-j)]
  exact hf (dy_mem j hx) (dy_mem _ hk)

lemma escape_shift (h : Escape g p ν a f) (j : ℤ) :
    Escape (recenter j g) p ν (recenter j a) (F j f) := by
  rw [escape_iff] at h ⊢
  obtain ⟨ha, hf, hh, h⟩ := h
  refine ⟨?_, hf.recenter j, hh.recenter j, fun x k hx hk =>
    (h _ _ (dy_mem j hx) (smul_ne_zero one_ne_zero hk)).shift hh j hx hk zero_lt_one⟩
  intro x
  rw [recenter_apply, dy_comm, ha]; rfl

variable {E : Type*}

lemma re_re [AddCommMonoid E] [Module ℝ E] (f : V 4 → E) (j i : ℤ) :
    recenter i (recenter j f) = recenter (j+i) f := by
  ext; simp only [recenter_apply, dy_add]

lemma re_zero [AddCommMonoid E] [Module ℝ E] (f : V 4 → E) : recenter 0 f = f := by
  ext; rw [recenter_apply, dy_zero]

lemma F_F (f : Symbol) (j i : ℤ) : F i (F j f) = F (j+i) f := by
  ext; simp only [F, dy_add, neg_add]

lemma F_zero (f : Symbol) : F 0 f = f := by ext; simp [F]

lemma ann_mem (hx : x ∈ ann) : x ∈ X :=
  rad_pos_iff.mp ((by norm_num : (0:ℝ) < 1/128).trans_le hx.1)

lemma exists_ann (hx : x ≠ 0) : ∃ j, dy j x ∈ ann := by
  obtain ⟨j, hj⟩ := exists_dy_mem_band hx (Real.log (1/128)) (k := 1) (by decide)
  rw [mul_one, mem_band_iff, Real.exp_add, Real.exp_log (by norm_num), exp_shift] at hj
  exact ⟨j, hj.1, hj.2.trans (by norm_num)⟩

lemma escape_of_local (ha : Echo p a) (hf : Periodic p f) (hh : Homo f)
    (test : ∀ j x k, x ∈ ann → ‖k‖ = 1 →
      Test (recenter j g) ν (recenter j a) (F j f) (x, k)) :
    Escape g p ν a f := by
  rw [escape_iff]
  refine ⟨ha, hf, hh, fun x k hx hk => ?_⟩
  obtain ⟨j, hj⟩ := exists_ann hx
  have ht : 0 < ‖k‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hk)
  have hz : ‖‖k‖⁻¹ • k‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg ht.le, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hk)]
  have u := (test (-j) _ _ hj hz).shift (hh.recenter _) j hx hk ht
  rwa [re_re, re_re, F_F, neg_add_cancel, re_zero, re_zero, F_zero] at u

/-! ## Managing the period -/

/-- Zero out a symbol off the domain. -/
def clean (f : Symbol) : Symbol := (X ×ˢ X).indicator f

lemma clean_eq (f : Symbol) {z : Space} (hz : z ∈ X ×ˢ X) : clean f z = f z :=
  indicator_of_mem hz _

lemma clean_germ (f : Symbol) {z : Space} (hz : z ∈ X ×ˢ X) :
    clean f =ᶠ[𝓝 z] f := by
  filter_upwards [(isOpen_X.prod isOpen_X).mem_nhds hz] with y hy using clean_eq f hy

lemma periodic_of_F (he : F p f = f) : Periodic p f :=
  fun _ _ _ _ => congrFun he _

lemma Periodic.clean (he : Periodic p f) : F p (clean f) = clean f := by
  funext ⟨x, k⟩
  by_cases h : (x, k) ∈ X ×ˢ X
  · rw [F, clean_eq (z := (dy p x, dy (- (p:ℤ)) k)) _ ⟨dy_mem _ h.1, dy_mem _ h.2⟩, clean_eq _ h]
    exact he h.1 h.2
  · have h' : (dy p x, dy (- (p:ℤ)) k) ∉ X ×ˢ X := by simpa using h
    rw [F, Exit.clean, indicator_of_notMem h', indicator_of_notMem h]

lemma escape_clean (h : Escape g p ν a f) : Escape g p ν a (clean f) := by
  rw [escape_iff] at h ⊢
  obtain ⟨ha, he, hh, h⟩ := h
  refine ⟨ha, periodic_of_F he.clean, ?_, ?_⟩
  · intro x k t hx hk ht
    rw [clean_eq, clean_eq, hh hx hk ht]
    · exact ⟨hx, hk⟩
    · exact ⟨hx, smul_ne_zero ht hk⟩
  · intro x k hx hk
    have e := clean_germ f (z := (x, k)) ⟨hx, hk⟩
    specialize h x k hx hk
    refine ⟨h.cd_a, h.cd_f.congr_of_eventuallyEq e, fun hn => ?_⟩
    rw [Strict, lie, e.fderiv_eq]
    exact h.strict hn

lemma period_mod {p : ℤ} {u : ℤ → E} (h : Function.Periodic u p) (j : ℤ) :
    u (j % p) = u j := by
  have v := h.int_mul (j / p) (j % p)
  rw [Int.cast_id, mul_comm, Int.emod_add_mul_ediv] at v
  exact v.symm

lemma period_dvd {q : ℕ} {u : ℤ → E} (h : Function.Periodic u p) (hd : p ∣ q) :
    Function.Periodic u q := by
  obtain ⟨q, rfl⟩ := hd
  rw [mul_comm, Nat.cast_mul]
  exact h.nat_mul _

lemma re_periodic [AddCommMonoid E] [Module ℝ E] {a : V 4 → E} (h : Echo p a) :
    Function.Periodic (fun j => recenter j a) p := by
  intro j
  dsimp only
  rw [add_comm, ← re_re, show recenter p a = a from funext h]

lemma F_periodic (h : F p f = f) : Function.Periodic (F · f) p := by
  intro j
  dsimp only
  rw [add_comm, ← F_F, h]

lemma F_dvd (h : F p f = f) {q : ℕ} (hd : p ∣ q) : F q f = f := by
  simpa only [zero_add, F_zero] using period_dvd (F_periodic h) hd 0

/-! ## The clock adjustment

In the strong placement, start with a shadow escape symbol equal to
`log |k·Y|` near the cavity, for a shadow clock Y. If Y changes
slightly to Y', adjust the symbol slightly so the identity holds
with the *actual* clock Y'. Use a fiber-linear change of variables.
-/

abbrev Field := V 4 → V 4

def Hat (j : ℤ) (Y : Field) : Field :=
  X.indicator fun x => dy (-j) (Y (dy j x))

variable {Y Y' : Field}

lemma Hat_eq (j : ℤ) (Y : Field) (hx : x ∈ X) :
    Hat j Y x = dy (-j) (Y (dy j x)) :=
  indicator_of_mem hx _

lemma Hat_periodic (h : ∀ x ∈ X, Y (dy p x) = dy p (Y x)) :
    Function.Periodic (Hat · Y) p := by
  intro j
  ext1 x
  dsimp only
  by_cases hx : x ∈ X
  · rw [Hat_eq _ _ hx, Hat_eq _ _ hx, add_comm, dy_add,
      h _ (dy_mem _ hx), neg_add_rev, dy_add, dy_neg_dy]
  · simp [Hat, hx]

lemma Hat_dy (j : ℤ) (Y : Field) (x : V 4) :
    Hat 0 Y (dy j x) = dy j (Hat j Y x) := by
  by_cases hx : x = 0
  · simp [hx, Hat]
  rw [Hat_eq _ _ (dy_mem _ hx), Hat_eq _ _ hx, dy_dy_neg, neg_zero, dy_zero, dy_zero]

def shunt (u u' k : V 4) : V 4 :=
  k + ((k ⬝ᵥ (u' - u)) / u 0) • Pi.single 0 1

lemma shunt_same (u k : V 4) : shunt u u k = k := by simp [shunt]

lemma shunt_smul (u u' k : V 4) (t : ℝ) :
    shunt u u' (t • k) = t • shunt u u' k := by
  rw [shunt, shunt, smul_dotProduct, smul_add, smul_smul, smul_eq_mul, mul_div_assoc]

lemma shunt_dy (u u' k : V 4) (j : ℤ) :
    shunt (dy j u) (dy j u') k = shunt u u' k := by
  simp only [dy, shunt, ← smul_sub, dotProduct_smul, Pi.smul_apply, smul_eq_mul,
    mul_div_mul_left _ _ (show (2 ^ j : ℝ) ≠ 0 by positivity)]

lemma shunt_dot {u : V 4} (hu : u 0 ≠ 0) (u' k : V 4) :
    shunt u u' k ⬝ᵥ u = k ⬝ᵥ u' := by
  rw [shunt, add_dotProduct, smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul,
    div_mul_cancel₀ _ hu, dotProduct_sub, add_sub_cancel]

lemma shunt_ne {u u' : V 4} (hu : u 0 ≠ 0) (hu' : u' 0 ≠ 0) (hk : k ≠ 0) :
    shunt u u' k ≠ 0 := by
  intro h
  have e : k ⬝ᵥ u' = 0 := by rw [← shunt_dot hu, h, zero_dotProduct]
  rw [shunt, add_eq_zero_iff_eq_neg] at h
  rw [h, neg_dotProduct, smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul,
    neg_eq_zero, mul_eq_zero] at e
  apply hk
  rw [h, e.resolve_right hu', zero_smul, neg_zero]

def adjust (Y Y' : Field) (f : Symbol) : Symbol :=
  fun z => f (z.1, shunt (Y z.1) (Y' z.1) z.2)

lemma Homo.adjust (hf : Homo f) (hy : ∀ x ∈ X, Y x 0 ≠ 0 ∧ Y' x 0 ≠ 0) :
    Homo (adjust Y Y' f) := by
  intro x k t hx hk ht
  simp only [Exit.adjust, shunt_smul]
  exact hf hx (shunt_ne (hy x hx).1 (hy x hx).2 hk) ht

lemma adjust_shift (j : ℤ) :
    F j (adjust (Hat 0 Y) (Hat 0 Y') f) = adjust (Hat j Y) (Hat j Y') (F j f) := by
  funext ⟨x, k⟩
  simp only [F, adjust, Hat_dy, shunt_dy]
  simp only [dy, shunt_smul]

lemma Hat_ne_of_ann (h : ∀ j x, x ∈ ann → Hat j Y x 0 ≠ 0) (hx : x ∈ X) :
    Hat 0 Y x 0 ≠ 0 := by
  obtain ⟨j, hj⟩ := exists_ann hx
  rw [← dy_neg_dy j x, Hat_dy, dy, Pi.smul_apply, smul_eq_mul]
  exact mul_ne_zero (by positivity) (h _ _ hj)

/-! ## The Hamiltonian force -/

def row : (V 4 →L[ℝ] ℝ) →L[ℝ] V 4 :=
  .pi fun i => ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)

lemma grad_row (u : V 4 → ℝ) (x) : grad u x = row (fderiv ℝ u x) := rfl

lemma row_dot (L : V 4 →L[ℝ] ℝ) (w : V 4) : row L ⬝ᵥ w = L w := by
  simpa only [grad_row, L.fderiv] using grad_dot L 0 w

def form (u w : V 4) : Mat 4 4 →L[ℝ] ℝ :=
  (dotProductB u).comp (mulVecB.flip w)

abbrev Grad := V 4 →L[ℝ] Ten ℝ

def force (d : Grad) (u w : V 4) : V 4 :=
  row ((form u w).comp (mat.comp d))

lemma force_apply (d : Grad) (u w z : V 4) :
    force d u w ⬝ᵥ z = bil (mat (d z)) u w := by rw [force, row_dot]; rfl

structure GoodAt (g : Fabric) (x : V 4) : Prop where
  diff : DifferentiableAt ℝ g x
  det : (met g x).det ≠ 0

lemma H_force (h : GoodAt g x) :
    (H g (x, k)).2 = force (fderiv ℝ g x) (v g x k) (v g x k) := by
  let hm := mat.hasFDerivAt.comp x h.diff.hasFDerivAt
  change HasFDerivAt (met g) _ x at hm
  have e := (form k k).hasFDerivAt.comp x
    ((differentiableAt_matrix_inv h.det).hasFDerivAt.comp x hm)
  change HasFDerivAt (P g · k) _ x at e
  rw [H_snd, grad_row, e.fderiv, force, ← map_neg]
  congr 1
  ext z
  change -bil ((fderiv ℝ (fun g : Mat 4 4 => g⁻¹) (met g x)) _) k k =
    bil (mat (fderiv ℝ g x z)) ((met g x)⁻¹ *ᵥ k) ((met g x)⁻¹ *ᵥ k)
  rw [fderiv_matrix_inv h.det, neg_bil, neg_neg, bil_mulVec_left, bil_mulVec_right,
    (met_symm g x).inv.eq]
  rfl

def rowX : (Space →L[ℝ] ℝ) →L[ℝ] V 4 :=
  row.comp ((ContinuousLinearMap.compL ℝ _ _ _).flip (.inl ..))

def rowK : (Space →L[ℝ] ℝ) →L[ℝ] V 4 :=
  row.comp ((ContinuousLinearMap.compL ℝ _ _ _).flip (.inr ..))

lemma rowK_dot (L : Space →L[ℝ] ℝ) (w : V 4) : rowK L ⬝ᵥ w = L (0, w) :=
  row_dot (L.comp (.inr ..)) _

lemma gradX_eq {z : Space} (hf : DifferentiableAt ℝ f z) :
    gradX f z = rowX (fderiv ℝ f z) := by
  have e : HasFDerivAt (fun x => (x, z.2)) (.inl ℝ _ _) z.1 :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  change DifferentiableAt ℝ f ((fun x => (x, z.2)) z.1) at hf
  rw [gradX, grad_row,
    show (fun x => f (x, z.2)) = f ∘ fun x => (x, z.2) from rfl,
    (hf.hasFDerivAt.comp (f := fun x => (x, z.2)) _ e).fderiv]
  rfl

lemma gradX_add {z : Space} {c : Symbol}
    (hf : DifferentiableAt ℝ f z) (hc : DifferentiableAt ℝ c z) :
    gradX (f + c) z = gradX f z + gradX c z := by
  rw [gradX_eq (hf.add hc), gradX_eq hf, gradX_eq hc, fderiv_add hf hc, map_add]

end

/-! ## Scaled plots -/

section
open scoped SmoothBranching.Ultra.JGrow
variable {β : Budget} {A δ : Hy ℝ}

section
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup M] [NormedSpace ℝ M]

abbrev Plot (β : Budget) (A δ : Hy ℝ) (f : Hy (E → M)) (x : Hy E) :=
  AllJetAt β A (fun y => f (x + δ • y)) 0

variable {x : Hy E} {f : Hy (E → M)}

lemma plot (h : AllJetAt β A f x) (hd : δ ≲[β] 1) :
    Plot β A δ f x := by
  refine (h.congr_point (y := x + δ • (0:E)) ?_).comp_centered
    (f := fun y => x + δ • y) ?_
  · exact .of_forall (by intro; simp)
  simp only [smul_zero, add_zero, add_sub_cancel_left]
  jgrow [hd, show ‖(0:E)‖ ≲[β] 1 by simp only [norm_zero]; ugrow []]

lemma cd_of_zoom {f : E → M} {x : E} {n : ℕ∞ω} {δ : ℝ}
    (h : ContDiffAt ℝ n (fun y => f (x + δ • y)) 0) (hd : δ ≠ 0) :
    ContDiffAt ℝ n f x := by
  let t y := δ⁻¹ • (y - x)
  rw [show 0 = t x by simp [t]] at h
  simpa [Function.comp_def, t, smul_inv_smul₀ hd] using h.comp x (by unfold t; fun_prop)

lemma Plot.cd_one (h : Plot β A δ f x) (hd : Ev (δ ≠ 0)) :
    Ev (ContDiffAt ℝ 1 f x) := by
  filter_upwards [(h 1).cd, hd] with i h hd
  exact cd_of_zoom (by simpa using h) hd

lemma Plot.value (h : Plot β A δ f x) : ‖f x‖ ≲[β] A := by
  simpa only [smul_zero, add_zero] using h.val

lemma Plot.der (h : Plot β A δ f x) (hd : Ev (δ ≠ 0)) :
    Plot β (A / δ) δ (fderiv ℝ f) x := by
  rw [show (fun [_i : UIdx] => A / δ) = (fun [_i : UIdx] => δ⁻¹ * A) by
    funext; rw [div_eq_mul_inv, mul_comm]]
  refine (h.fderiv.const_smul (c := δ⁻¹) (by ugrow [])).congr ?_
  filter_upwards [hd] with i hd
  refine .of_forall fun y => ?_
  dsimp only
  rw [fderiv_comp_smul (f := fun z => f (x + z)) δ, fderiv_comp_add_left,
    inv_smul_smul₀ hd]

lemma Plot.germ {g : Hy (E → M)} (h : Plot β A δ f x) (he : Ev (g =ᶠ[𝓝 x] f)) :
    Plot β A δ g x := by
  refine h.congr ?_
  filter_upwards [he] with i e
  have t : ContinuousAt (fun y => x + δ • y) 0 := by fun_prop
  exact (show g =ᶠ[𝓝 (x + δ • 0)] f by simpa using e).comp_tendsto t

end

abbrev SymbolJet {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (β : Budget) (A δ : Hy ℝ)
    (f : Hy (Space → M)) (x k : Hy (V 4)) :=
  AllJetAt β A (fun y : Space => f (x + δ • y.1, y.2)) (0, k)

variable {x k : Hy (V 4)}

section
variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
  {f : Hy (Space → M)}

lemma symbolJet (h : AllJetAt β A f (x, k))
    (hx : ‖x‖ ≲[β] 1) (hk : ‖k‖ ≲[β] 1) (hd : δ ≲[β] 1) :
    SymbolJet β A δ f x k := by
  have hz : ‖((0 : V 4), k)‖ ≲[β] 1 := by
    simpa [Prod.norm_def] using hk
  refine AllJetAt.comp_left (f := fun z : Space => (x + δ • z.1, z.2)) (g := f) ?_ ?_
  · jgrow [hx, hd, hz]
  · simpa using h

lemma SymbolJet.cd_one (h : SymbolJet β A δ f x k) (hd : Ev (δ ≠ 0)) :
    Ev (ContDiffAt ℝ 1 f (x, k)) := by
  filter_upwards [(h 1).cd, hd] with i h hd
  let t (z : Space) := (δ⁻¹ • (z.1 - x), z.2)
  rw [show (0, k) = t (x, k) by simp [t]] at h
  simpa [Function.comp_def, t, smul_inv_smul₀ hd] using h.comp (x, k) (by unfold t; fun_prop)

lemma SymbolJet.value (h : SymbolJet β A δ f x k) : ‖f (x, k)‖ ≲[β] A := by
  simpa using h.val

lemma SymbolJet.germ {g : Hy (Space → M)} (h : SymbolJet β A δ f x k)
    (he : Ev (g =ᶠ[𝓝 (x, k)] f)) : SymbolJet β A δ g x k := by
  refine h.congr ?_
  filter_upwards [he] with i e
  have t : ContinuousAt (fun y : Space => (x + δ • y.1, y.2)) (0, k) := by fun_prop
  exact (show g =ᶠ[𝓝 (x + δ • 0, k)] f by simpa using e).comp_tendsto t

end

lemma diff_germ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup M] [NormedSpace ℝ M] {x : Hy E} {u : Hy (E → M)}
    (h : Ev (ContDiffAt ℝ 1 u x)) :
    Ev (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y) :=
  h.mono fun h => (h.eventually (by simp)).mono fun _ h => h.differentiableAt one_ne_zero

variable {f : Hy Symbol}

lemma jet_gradX (h : AllJetAt β A f (x, k)) : AllJetAt β A (gradX f) (x, k) := by
  refine (h.fderiv.map rowX).congr ?_
  have hc : Ev (ContDiffAt ℝ 1 f (x, k)) := by simpa using (h 1).cd
  exact (diff_germ hc).mono fun he => he.mono fun _ => gradX_eq

lemma SymbolJet.dx (h : SymbolJet β (δ * A) δ f x k) (hd : Ev (δ ≠ 0)) :
    SymbolJet β A δ (gradX f) x k := by
  refine ((jet_gradX h).const_smul (c := δ⁻¹) (B := δ⁻¹) (by ugrow [])).mono
    (by ugrow [hd]) |>.congr ?_
  filter_upwards [hd] with i hd
  refine .of_forall ?_
  rintro ⟨y, q⟩
  let u z := f (z, q)
  change grad u (x + δ • y) = δ⁻¹ • grad (fun z => u (x + δ • z)) y
  rw [grad_row, grad_row, fderiv_comp_smul (f := fun z => u (x + z)) δ,
    fderiv_comp_add_left, map_smul, inv_smul_smul₀ hd]

/-! ## Local tests suffice -/

variable [Zoom]

structure Pass (β : Budget) (δ : Hy ℝ)
    (g : Hy Fabric) (W a : Hy (V 4 → ℝ)) (f : Hy Symbol) : Prop
    extends Patch β δ g W a f where
  strong {x k : Hy (V 4)} (hx : Ev (x ∈ ann)) (hk : ‖k‖ ≐ 1)
    (hn : Ev (Future g x k)) :
    Ev (Strict g rate a f (x, k))

lemma Pass.test {g : Hy Fabric} {W a : Hy (V 4 → ℝ)}
    (h : Pass β δ g W a f) (hd : Ev (δ ≠ 0)) :
    Ev (∀ x k, x ∈ ann → ‖k‖ = 1 → Test g rate a f (x, k)) := by
  rw [ev_forall]; intro x
  rw [ev_forall]; intro k
  rw [ev_imp]; intro hx
  rw [ev_imp]; intro hu
  have hk : ‖k‖ ≐ 1 := by ugrow [hu]
  have hs := ev_imp.mpr (h.strong hx hk)
  filter_upwards [Plot.cd_one (h.ajet hx) hd,
    SymbolJet.cd_one (h.fjet hx hk) hd, hs] with _ h₁ h₂ hs using ⟨h₁, h₂, hs⟩

lemma certificate {g : Hy Fabric} {W a : Hy (V 4 → ℝ)} {p : Hy ℕ}
    (hw : Ev (Echo p W)) (ha : Ev (Echo p a))
    (hf : Ev (Periodic p f)) (hh : Ev (Homo f)) (hd : Ev (δ ≠ 0))
    (h : ∀ j : Hy ℤ, Pass β δ (recenter j g) (recenter j W) (recenter j a) (F j f)) :
    Certificate β δ p g W a f := by
  have ht : Ev (∀ j x k, x ∈ ann → ‖k‖ = 1 →
      Test (recenter j g) rate (recenter j a) (F j f) (x, k)) :=
    ev_forall.mpr fun j => (h j).test hd
  have he : Ev (Escape g p rate a f) := by
    filter_upwards [ha, hf, hh, ht] with _ ha hf hh ht using escape_of_local ha hf hh ht
  exact ⟨hw, he, he.mono (fun h => escape_shift h), fun j => (h j).toPatch⟩

end

/-! ## Macroscopic stability

At the macroscopic scale, the background fields and escape symbol
have smooth shadows that already give strict escape. We really
only need shadowing through the first derivative (and size control
on higher derivatives).

This leads to a stability test on the actual symbol. Compare its
Hamiltonian derivative to that of the background symbol, with an
error in terms of W. Similarly, the escape multiplier a can be
tested by comparing to the background multiplier to first order,
with an extra nonnegative time derivative gain offsetting W.
-/

open SmoothBranching.Ultra.Budget

section
variable {l : ℕ}

namespace Color

variable {a a₀ : Hy ℝ}

lemma small (h : NearStd l a₀ a) : a - a₀ ≺[level l] 1 :=
  (nearAt_real_iff h.std).mp h.near

lemma pos (h : NearStd l a₀ a) (hp : Ev (0 < a₀)) :
    Ev (0 < a) ∧ a ≐[level l] 1 := by
  ugrow [small h, hp, h.order_one (hp.mono fun v => v.ne')]

lemma zero (h : NearStd l a₀ a) (ha : a ≺[level l] 1) : Ev (a₀ = 0) := by
  by_contra ne
  have hb := h.order_one (ev_not.mpr ne)
  exact ha hb.2

variable {E : Type*} [NormedAddCommGroup E] {x x₀ y y₀ : Hy E}

lemma cong (h : NearStd l x₀ x) (h₀ : Ev (y₀ = x₀)) (he : Ev (y = x)) :
    NearStd l y₀ y := by
  rw [NearStd.iff_dist (h.std.congr (h₀.mono fun v => v.symm))]
  have d : Ev (dist y y₀ = dist x x₀) := by
    filter_upwards [h₀, he] with _ h₀ he; rw [h₀, he]
  ugrow [d, h.close]

lemma close (h : NearStd l x₀ x) (he : ‖y - x‖ ≺[level l] 1) :
    NearStd l x₀ y := by
  apply h.of_close
  simpa only [dist_eq_norm] using he

lemma order (h : NearStd l x₀ x) (hne : Ev (x₀ ≠ 0)) : ‖x‖ ≐[level l] 1 :=
  (h.map_const continuous_norm).order_one (hne.mono norm_ne_zero_iff.mpr)

lemma shadow [ProperSpace E] (hx : ‖x‖ ≐[level l] 1) :
    ∃ x₀ : Hy E, NearStd l x₀ x ∧ Ev (x₀ ≠ 0) := by
  obtain ⟨x₀, h⟩ := NearStd.of_bounded hx.1
  refine ⟨x₀, h, ?_⟩
  have hn : Ev (‖x₀‖ ≠ 0) := by ugrow [small (h.map_const continuous_norm), hx]
  exact hn.mono norm_ne_zero_iff.mp

end Color

section
variable {E M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- Shadowing to first order; bounded jets. -/
structure Tint (l : ℕ) (u₀ u : Hy (E → M)) (x₀ x : Hy E) : Prop where
  diff₀ : Ev (DifferentiableAt ℝ u₀ x₀)
  value : NearStd l (u₀ x₀) (u x)
  der : NearStd l (fderiv ℝ u₀ x₀) (fderiv ℝ u x)
  jet : AllJetAt (level l) 1 u x

namespace Tint

variable {u₀ u w₀ w : Hy (E → M)} {x₀ x : Hy E}

lemma diff (h : Tint l u₀ u x₀ x) : Ev (DifferentiableAt ℝ u x) :=
  (h.jet 1).cd.mono fun h => h.differentiableAt (by simp)

lemma of_std (hx : NearStd l x₀ x) (hu : Std l u)
    (hc : ∀ n : ℕ, Ev (ContDiffAt ℝ n u x₀)) : Tint l u u x₀ x where
  diff₀ := (hc 1).mono fun h => h.differentiableAt (by simp)
  value := hx.map hu ((hc 1).mono fun h => h.continuousAt)
  der := hx.map (hu.map (fderiv ℝ)) ((hc 1).mono fun h =>
    h.continuousAt_fderiv (by simp))
  jet n := (hx.nearJet (.const n) hu (hc n)).jet

lemma of_smooth (hx : NearStd l x₀ x) {u : E → M}
    (hc : Ev (ContDiffAt ℝ ∞ u x₀)) : Tint l u u x₀ x :=
  of_std hx (.const _) fun _ => hc.mono fun h => h.of_le (WithTop.coe_le_coe.mpr le_top)

lemma comp {v₀ v : Hy (M → N)} (hv : Tint l v₀ v (u₀ x₀) (u x))
    (hu : Tint l u₀ u x₀ x) : Tint l (v₀ ∘ u₀) (v ∘ u) x₀ x where
  diff₀ := by
    filter_upwards [hv.diff₀, hu.diff₀] with _ hv hu using hv.comp _ hu
  value := hv.value
  der := by
    have e : Continuous fun z : (M →L[ℝ] N) × (E →L[ℝ] M) => z.1.comp z.2 := by fun_prop
    apply Color.cong ((hv.der.prod hu.der).map_const e)
    · filter_upwards [hv.diff₀, hu.diff₀] with _ hv hu using fderiv_comp _ hv hu
    · filter_upwards [hv.diff, hu.diff] with _ hv hu using fderiv_comp _ hv hu
  jet := hu.jet.comp_left hv.jet

lemma prodMk {v₀ v : Hy (E → N)} (hu : Tint l u₀ u x₀ x)
    (hv : Tint l v₀ v x₀ x) :
    Tint l (fun y => (u₀ y, v₀ y)) (fun y => (u y, v y)) x₀ x where
  diff₀ := by
    filter_upwards [hu.diff₀, hv.diff₀] with _ hu hv using hu.prodMk hv
  value := hu.value.prod hv.value
  der := by
    have e : Continuous fun z : (E →L[ℝ] M) × (E →L[ℝ] N) => z.1.prod z.2 :=
      (ContinuousLinearMap.prodL (𝕜 := ℝ) (E := E) (F := M) (G := N) ℝ).continuous
    apply Color.cong ((hu.der.prod hv.der).map_const e)
    · filter_upwards [hu.diff₀, hv.diff₀] with _ hu hv using
        (hu.hasFDerivAt.prodMk hv.hasFDerivAt).fderiv
    · filter_upwards [hu.diff, hv.diff] with _ hu hv using
        (hu.hasFDerivAt.prodMk hv.hasFDerivAt).fderiv
  jet := hu.jet.prodMk hv.jet

lemma germ (h : Tint l u₀ u x₀ x)
    (e₀ : Ev (w₀ =ᶠ[𝓝 x₀] u₀)) (e : Ev (w =ᶠ[𝓝 x] u)) : Tint l w₀ w x₀ x where
  diff₀ := by
    filter_upwards [h.diff₀, e₀] with _ h e using h.congr_of_eventuallyEq e
  value := Color.cong h.value (e₀.mono fun v => v.self_of_nhds) (e.mono fun v => v.self_of_nhds)
  der := Color.cong h.der (e₀.mono fun v => v.fderiv_eq) (e.mono fun v => v.fderiv_eq)
  jet := h.jet.congr e

end Tint
end

variable {g₀ g G : Hy Fabric} {x₀ x k₀ k : Hy (V 4)}

/-- Shadowing the metric at one point (just the value). -/
structure Hue (l : ℕ) (g₀ g : Hy Fabric) (x₀ x : Hy (V 4)) : Prop where
  slice₀ : Ev (Sliced (met g₀ x₀))
  val : NearStd l (g₀ x₀) (g x)

namespace Hue

variable (h : Hue l g₀ g x₀ x)
include h

lemma close (hc : ‖G x - g x‖ ≺[level l] 1) : Hue l g₀ G x₀ x :=
  ⟨h.slice₀, Color.close h.val hc⟩

lemma matrix : NearStd l (met g₀ x₀) (met g x) :=
  h.val.map_const mat.continuous

lemma inv : NearStd l (met g₀ x₀)⁻¹ (met g x)⁻¹ :=
  h.matrix.map (.const (·⁻¹))
    (h.slice₀.mono fun h => (differentiableAt_matrix_inv h.det_ne).continuousAt)

lemma slice : Ev (Sliced (met g x)) :=
  (h.matrix.ev (.const fun y => y.IsSymm → Sliced y)
    (h.slice₀.mono Sliced.eventually_symm)).mono fun he => he (met_symm ..)

lemma good (hd : Ev (DifferentiableAt ℝ g x)) : Ev (GoodAt g x) := by
  filter_upwards [h.slice, hd] with _ h hd using ⟨hd, h.det_ne⟩

lemma vel (hk : NearStd l k₀ k) : NearStd l (v g₀ x₀ k₀) (v g x k) :=
  (h.inv.prod hk).map_const (f := fun z => mulVecB z.1 z.2) (by fun_prop)

lemma hz (hk : NearStd l k₀ k) : NearStd l (H g₀ (x₀, k₀)).1 (H g (x, k)).1 :=
  (h.vel hk).map_const (f := ((2 : ℝ) • ·)) (by fun_prop)

lemma quad (hk : NearStd l k₀ k) : NearStd l (P g₀ x₀ k₀) (P g x k) :=
  (hk.prod (h.vel hk)).map_const (f := fun z => dotProductB z.1 z.2) (by fun_prop)

lemma future (hk : NearStd l k₀ k) (he : Ev (k₀ ≠ 0)) (hn : Ev (Future g x k)) :
    Ev (Future g₀ x₀ k₀) := by
  have hz : Ev (P g x k = 0 ∧ 0 < v g x k 0) := hn
  have q₀ := Color.zero (h.quad hk) (by ugrow [hz])
  have e₀ : Ev (v g₀ x₀ k₀ 0 ≠ 0) := by
    filter_upwards [q₀, h.slice₀, he] with _ q hg he
    rw [v, ← bil_single_left]
    exact hg.inv.bil_ne hg.bil_neg_single q.le he
  have ht := (h.vel hk).map_const (continuous_apply 0)
  exact ev_and.mpr ⟨q₀, by ugrow [Color.small ht, ht.order_one e₀, hz]⟩

lemma tick (hk : NearStd l k₀ k) (he : Ev (k₀ ≠ 0)) (hn : Ev (Future g x k)) :
    Ev (0 < (H g (x, k)).1 0) ∧ (H g (x, k)).1 0 ≐[level l] 1 := by
  apply Color.pos ((h.hz hk).map_const (continuous_apply 0))
  filter_upwards [h.future hk he hn] with _ hf
  exact mul_pos (by norm_num : (0:ℝ) < 2) hf.2

lemma ham (hk : NearStd l k₀ k) (hd₀ : Ev (DifferentiableAt ℝ g₀ x₀))
    (hd : Ev (DifferentiableAt ℝ g x))
    (hs : NearStd l (fderiv ℝ g₀ x₀) (fderiv ℝ g x)) :
    NearStd l (H g₀ (x₀, k₀)) (H g (x, k)) := by
  refine (h.hz hk).prod ?_ -- eta
  have c : Continuous fun z : Grad × V 4 => force z.1 z.2 z.2 := by
    unfold force form; fun_prop
  apply Color.cong ((hs.prod (h.vel hk)).map_const c)
  · filter_upwards [hd₀, h.slice₀] with _ hd hg using H_force ⟨hd, hg.det_ne⟩
  · filter_upwards [h.good hd] with _ hg using H_force hg

end Hue

/-! ### Portrait at a fixed recentering -/

variable [Zoom]

omit [Zoom] in
lemma alpha_shift [EscapeAPI] (j : ℤ) : recenter j alpha = alpha :=
  funext fun x => alpha_universal.scale _ (by positivity)

/-- The macroscopic fields are shadowed, also giving bounds through
all standard orders. -/
structure Portrait (l : ℕ) (g : Hy Fabric) (f : Hy Symbol)
    (g₀ : Hy Fabric) (f₀ : Hy Symbol) : Prop where
  lo : 1 ≤ l
  hi : l ≤ 2
  good : Ev (Good g₀)
  strict : Ev (∀ x₀ ∈ X, ∀ k₀, Future g₀ x₀ k₀ →
    Strict g₀ rate alpha f₀ (x₀, k₀))
  field {x₀ x : Hy (V 4)} (hx : NearStd l x₀ x) (ex : Ev (x₀ ≠ 0)) :
    Tint l g₀ g x₀ x
  sym {x₀ x k₀ k : Hy (V 4)} (hx : NearStd l x₀ x) (ex : Ev (x₀ ≠ 0))
      (hk : NearStd l k₀ k) (ek : Ev (k₀ ≠ 0)) :
    Tint l f₀ f (x₀, k₀) (x, k)

namespace Portrait

variable {f f₀ : Hy Symbol} (h : Portrait l g f g₀ f₀)
include h

lemma hue (hx : NearStd l x₀ x) (ex : Ev (x₀ ≠ 0)) : Hue l g₀ g x₀ x where
  val := (h.field hx ex).value
  slice₀ := by
    filter_upwards [h.good, ex] with _ hf ex using hf _ ex

lemma field_jet (hx : ‖x‖ ≐ 1) : AllJetAt (level l) 1 g x :=
  let ⟨_, hx, ex⟩ := Color.shadow (l := l) (x := x) (by ugrow [hx])
  (h.field hx ex).jet

lemma sym_jet (hx : ‖x‖ ≐ 1) (hk : ‖k‖ ≐ 1) : AllJetAt (level l) 1 f (x, k) :=
  let ⟨_, hx, ex⟩ := Color.shadow (l := l) (x := x) (by ugrow [hx])
  let ⟨_, hk, ek⟩ := Color.shadow (l := l) (x := k) (by ugrow [hk])
  (h.sym hx ex hk ek).jet

lemma g_inv_jet (hx : ‖x‖ ≐ 1) :
    AllJetAt (level l) 1 (fun y => (met g y)⁻¹) x := by
  obtain ⟨x₀, hx, ex⟩ := Color.shadow (l := l) (x := x) (by ugrow [hx])
  have u := h.hue hx ex
  have hc := Tint.of_smooth u.matrix
    (u.slice₀.mono fun hg => contDiffAt_matrix_inv hg.det_ne)
  exact ((h.field hx ex).jet.map mat).comp_left hc.jet

lemma low : spare ≤ level l := level_mono h.lo

variable [Early]

lemma high : level l ≤ subp := (level_mono h.hi).trans mac_subp

lemma rate_pos : Ev (0 < rate) ∧ rate ≐[level l] 1 := by
  unfold rate; ugrow [S_tick, h.low]

lemma exp (hx : ‖x‖ ≐ 1) (hk : ‖k‖ ≐ 1) {v : Hy ℝ}
    (hv : v - f (x, k) ≺[level l] 1) :
    Real.exp v ≐[subp] 1 := by
  obtain ⟨x₀, hx, ex⟩ := Color.shadow (l := l) (x := x) (by ugrow [hx])
  obtain ⟨k₀, hk, ek⟩ := Color.shadow (l := l) (x := k) (by ugrow [hk])
  have vv := Color.close (y := v) (h.sym hx ex hk ek).value (by ugrow [hv])
  ugrow [(vv.map_const Real.continuous_exp).order_one (.of_forall (Real.exp_ne_zero _)), h.high]

end Portrait

/-! ### Margin transfer -/

omit [Zoom] in
private lemma strict_transfer
    {a ν L L₁ D D₁ s W t : Hy ℝ} {β : Budget}
    (hν : Ev (0 < ν) ∧ ν ≐[β] 1) (ha : a ≲[β] 1)
    (hp : Ev (0 < ν * D - 2 * |a| * |L|) ∧ (ν * D - 2 * |a| * |L|) ≐[β] 1)
    (hs : Ev (0 ≤ s)) (hw : W ≲[β] 1 + s)
    (ht : Ev (0 < t) ∧ t ≐[β] 1)
    (he : D₁ - D - s * t ≺[β] 1)
    (hl : L₁ - L ≺[β] 1 + s) :
    Ev (0 < D₁ ∧ 2 * |a| * |L₁| < ν * D₁) ∧ W ≲[β] D₁ := by
  let m : Hy ℝ := ν * D - 2 * |a| * |L|
  let good : Hy ℝ := m + s * (ν * t)
  let err : Hy ℝ := ν * (D₁ - D - s * t) - 2 * |a| * |L₁ - L|
  have hb : Ev (0 < good) ∧ 1 + s ≐[β] good := by
    change Ev (0 < m) ∧ m ≐[β] 1 at hp
    unfold good
    ugrow [hp, hs, hν, ht]
  have hj : err ≺[β] 1 + s := by
    unfold err
    ugrow [ha, hs, hν, he, hl]
  have hle : Ev (good + err ≤ ν * D₁ - 2 * |a| * |L₁|) := by
    refine .of_forall ?_
    intro
    unfold good m err
    have hu := mul_le_mul_of_nonneg_left
      (show |L₁| ≤ |L₁-L| + |L| by simpa using abs_add_le (L₁-L) L) (abs_nonneg a)
    linarith only [hu]
  ugrow [hle, hb, hj, hν, hw]

variable [EscapeAPI] [Early]

lemma Portrait.transfer {a : Hy (V 4 → ℝ)} {f f₀ f₁ : Hy Symbol} {s W : Hy ℝ}
    (h : Portrait l g f g₀ f₀) (hx : ‖x‖ ≐ 1) (hk : ‖k‖ ≐ 1)
    (hc : ‖G x - g x‖ ≺[level l] 1) (hn : Ev (Future G x k))
    (hs : Ev (0 ≤ s)) (hw : W ≲[level l] 1 + s)
    (ha : a x - alpha x ≺[level l] 1)
    (gain : ∀ z : Hy (V 4), ‖z‖ ≲[level l] 1 →
      fderiv ℝ a x z - fderiv ℝ alpha x z - s * z 0 ≺[level l] 1)
    (cost : lie G f₁ (x, k) - lie g f (x, k) ≺[level l] W) :
    Ev (Strict G rate a f₁ (x, k)) ∧ W ≲[subp] D G a (x, k) := by
  obtain ⟨x₀, hx, ex⟩ := Color.shadow (l := l) (x := x) (by ugrow [hx])
  obtain ⟨k₀, hk, ek⟩ := Color.shadow (l := l) (x := k) (by ugrow [hk])
  have u := h.hue hx ex
  have tg := h.field hx ex
  have U := u.close hc
  have z := U.hz hk
  have ta := Tint.of_smooth hx (ex.mono fun e => alpha_universal.smooth _ e)
  have av := Color.close (y := a x) ta.value (by ugrow [ha])
  have H0 := u.ham hk tg.diff₀ tg.diff tg.der
  have lv : NearStd l (lie g₀ f₀ (x₀, k₀)) (lie g f (x, k)) :=
    ((h.sym hx ex hk ek).der.prod H0).map_const (f := fun p => p.1 p.2) (by fun_prop)
  let D' : Hy ℝ := fderiv ℝ alpha x (H G (x, k)).1 +
    2 * a x * fderiv ℝ ell x (H G (x, k)).1
  have te := Tint.of_smooth hx (ex.mono fun e => contDiffAt_ell e)
  have dv : NearStd l (D g₀ alpha (x₀, k₀)) D' :=
    (((ta.der.prod av).prod te.der).prod z).map_const
      (f := fun p => p.1.1.1 p.2 + 2 * p.1.1.2 * p.1.2 p.2) (by fun_prop)
  have nv : NearStd l rate rate :=
    NearStd.refl (by unfold rate; ustd [Sstd.mono h.lo])
  have mv := ((nv.prod dv).prod (av.prod lv)).map_const
    (f := fun p => p.1.1 * p.1.2 - 2 * |p.2.1| * |p.2.2|) (by fun_prop)
  have em : Ev (0 < rate * D g₀ alpha (x₀, k₀) -
      2 * |alpha x₀| * |lie g₀ f₀ (x₀, k₀)|) := by
    filter_upwards [h.strict, ex, U.future hk ek hn] with _ hs ex hn using
      sub_pos.mpr (hs _ ex _ hn).2
  have hd : D G a (x, k) - D' - s * (H G (x, k)).1 0 ≺[level l] 1 := by
    simp only [D, D', add_sub_add_right_eq_sub]
    exact gain _ z.bound_norm
  obtain ⟨p, q⟩ := strict_transfer (L₁ := lie G f₁ (x, k)) h.rate_pos av.bound
    (Color.pos mv em) hs hw (U.tick hk ek hn) hd (by ugrow [cost, hw])
  exact ⟨p, by ugrow [q, h.high]⟩

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Exit
