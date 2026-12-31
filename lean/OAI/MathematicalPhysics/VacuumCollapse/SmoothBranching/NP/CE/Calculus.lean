module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.CE.Chamber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Data.Set.Finite.List
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsSample

/-!
# Conormal generators and pointwise estimate calculus

Our two light cones are exactly round Minkowski cones, so we use Lorentz
generators and Euler field in both chambers. We use products up to
arbitrarily high *standard* order in these and up to low order in
translations. The commutator with a translation is again a translation.

A cost `Cost P k n b s` charges a factor P (a local frequency, ≥1)
for each of up to n translations, after b free ones; it allows up to k
conormal fields for free. The basic scale is s. Costs are at a single
ultrapower point, up to bounded factors. We'll use this with frequencies
controlled only in L⁴ on a slice.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.CE

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section
open SmoothBranching.Extensions

open Ultra _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

abbrev I := Fin 4

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ## Generators -/

abbrev Gen := Option (I × I)

def normal (x : V 4) := eta 4 *ᵥ x

def vec (z : Gen) (x : V 4) : V 4 :=
  match z with
  | none => x
  | some (i, j) => normal x i • Pi.single j 1 - normal x j • Pi.single i 1

def Z (z : Gen) (f : V 4 → E) (x : V 4) : E :=
  fderiv ℝ f x (vec z x)

def word : List Gen → (V 4 → E) → (V 4 → E)
  | [], f => f
  | z :: w, f => word w (Z z f)

lemma vec_lin (z) : IsLinearMap ℝ (vec z) := by
  constructor
  · intro x y
    cases z
    · rfl
    simp only [vec, normal, Matrix.mulVec_add, Pi.add_apply, add_smul]; abel
  · intro a x
    cases z
    · rfl
    simp only [vec, normal, Matrix.mulVec_smul, Pi.smul_apply, smul_sub,
      smul_eq_mul, mul_smul]

def col (z : Gen) (i : I) := vec z (Pi.single i 1)

def vecL (z : Gen) := (vec_lin z).mk'.toContinuousLinearMap

lemma pd_vec (z i x) : pd i (vec z) x = col z i :=
  congrArg (· (Pi.single i 1)) (vecL z).hasFDerivAt.fderiv

lemma cd_vec {n : ℕ∞ω} (z) : ContDiff ℝ n (vec z) :=
  (vecL z).contDiff

lemma diff_vec (z x) : DifferentiableAt ℝ (vec z) x :=
  (vecL z).differentiableAt

section
variable {f : V 4 → E} {x : V 4}

lemma cd_Z {n m : ℕ∞ω} (hf : ContDiffAt ℝ n f x) (h : m + 1 ≤ n) (z) :
    ContDiffAt ℝ m (Z z f) x :=
  (hf.fderiv_right h).clm_apply (cd_vec _).contDiffAt

lemma cd_Z' (hf : ContDiffAt ℝ ∞ f x) (z) : ContDiffAt ℝ ∞ (Z z f) x :=
  cd_Z hf (by simp) z

lemma cd_word (hf : ContDiffAt ℝ ∞ f x) (w) : ContDiffAt ℝ ∞ (word w f) x := by
  induction w generalizing f with
  | nil => exact hf
  | cons z w ih => exact ih (cd_Z' hf z)

lemma Z_sum (z) (f : V 4 → E) (x) :
    Z z f x = ∑ i, vec z x i • pd i f x := fderiv_apply_eq_sum_pd ..

lemma pd_Z (hf : ContDiffAt ℝ 2 f x) (i z) :
    pd i (Z z f) x = Z z (pd i f) x + ∑ j, col z i j • pd j f x := by
  have hv (j) : DifferentiableAt ℝ (fun y => vec z y j) x :=
    differentiableAt_pi.mp (diff_vec z x) j
  have hd (j) : DifferentiableAt ℝ (pd j f) x :=
    (hf.pd j (show 1 + 1 ≤ (2 : ℕ∞ω) from le_rfl)).differentiableAt one_ne_zero
  rw [funext (Z_sum z f), pd_fun_sum, Z_sum, ← Finset.sum_add_distrib]
  · exact Finset.sum_congr rfl fun j _ => by
      rw [pd_fun_smul (hv j) (hd j), pd_apply (diff_vec ..), pd_vec, pd_comm hf, add_comm]
  · exact fun j _ => (hv j).smul (hd j)

lemma Z_pd (hf : ContDiffAt ℝ 2 f x) (i z) :
    Z z (pd i f) x = pd i (Z z f) x - ∑ j, col z i j • pd j f x :=
  eq_sub_of_add_eq (pd_Z hf i z).symm

lemma Z_congr {g : V 4 → E} (h : f =ᶠ[𝓝 x] g) (z) :
    Z z f =ᶠ[𝓝 x] Z z g :=
  h.eventuallyEq_nhds.mono fun _ hy => by rw [Z, Z, hy.fderiv_eq]

lemma word_congr {g : V 4 → E} (h : f =ᶠ[𝓝 x] g) (w) :
    word w f =ᶠ[𝓝 x] word w g := by
  induction w generalizing f g with
  | nil => exact h
  | cons z w ih => exact ih (Z_congr h z)

end

/-! ## External smooth jets at a point -/

def Sm (f : Hy (V 4 → E)) (x : Hy (V 4)) : Prop :=
  ∀ n : ℕ, Ev (ContDiffAt ℝ n f x)

lemma top_le {n : ℕ} : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

namespace Sm

variable {x : Hy (V 4)} {f : Hy (V 4 → E)}

lemma of_inf (hf : Ev (ContDiffAt ℝ ∞ f x)) : Sm f x :=
  fun _ => hf.mono fun h => h.of_le top_le

lemma germ (hf : Sm f x) (n : ℕ) : Ev (∀ᶠ y in 𝓝 x, ContDiffAt ℝ n f y) :=
  (hf n).mono fun h => h.eventually (by simp)

lemma diff (hf : Sm f x) : Ev (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) := by
  have h := hf.germ 1
  simp only [Nat.cast_one] at h
  exact h.mono fun h => h.mono fun _ hy => hy.differentiableAt one_ne_zero

lemma cong {g : Hy (V 4 → E)} (hf : Sm f x) (he : Ev (g =ᶠ[𝓝 x] f)) : Sm g x :=
  fun n => ((hf n).and he).mono fun h => h.1.congr_of_eventuallyEq h.2

protected lemma pd (hf : Sm f x) (i) : Sm (pd i f) x :=
  fun n => (hf (n+1)).mono fun h => h.pd i (by simp)

lemma z (hf : Sm f x) (a) : Sm (Z a f) x :=
  fun n => (hf (n+1)).mono fun h => cd_Z h (by simp) _

protected lemma word (hf : Sm f x) (w) : Sm (word w f) x := by
  induction w generalizing f with
  | nil => exact hf
  | cons a w ih => exact ih (hf.z a)

protected lemma pds (hf : Sm f x) (l) : Sm (pds l f) x := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact ih.pd i

end Sm

/-! ## Pointwise cost -/

structure Pitch where
  p : Hy ℝ
  one : Ev (1 ≤ p)

structure Cost (P : Pitch) (k n b : ℕ) (s : Hy ℝ) (f : Hy (V 4 → E)) (x : Hy (V 4)) :
    Prop where
  sm : Sm f x
  bound (w : List Gen) (l : List I) : w.length ≤ k → l.length ≤ n →
    ‖pds l (word w f) x‖ ≲ s * P.p ^ (l.length - b)

abbrev Weak (P : Pitch) (k : ℕ) (s : Hy ℝ) (f : Hy (V 4 → E)) (x : Hy (V 4)) : Prop :=
  Cost P k 2 0 s f x

abbrev High (P : Pitch) (k : ℕ) (s : Hy ℝ) (f : Hy (V 4 → E)) (x : Hy (V 4)) : Prop :=
  Cost P k 3 1 s f x

namespace Pitch

def fee (P : Pitch) (b : ℕ) : Hy ℝ := P.p ^ (1-b)

lemma less (P : Pitch) {m n : ℕ} (h : m ≤ n) : P.p ^ m ≲ P.p ^ n :=
  Bound.of_le (P.one.mono fun h => pow_nonneg (zero_le_one.trans h) _)
    (P.one.mono fun hp => pow_le_pow_right₀ hp h)

lemma cheap (P : Pitch) (n : ℕ) : 1 ≲ P.p ^ n := by simpa using P.less (Nat.zero_le n)

end Pitch

namespace Cost

variable {P : Pitch} {k n b : ℕ} {s t : Hy ℝ} {f : Hy (V 4 → E)} {x : Hy (V 4)}

lemma congr {g : Hy (V 4 → E)} (hf : Cost P k n b s f x)
    (he : Ev (g =ᶠ[𝓝 x] f)) : Cost P k n b s g x := by
  refine ⟨hf.sm.cong he, fun w l hw hl =>
    (Bound.of_ev_eq ?_).trans (hf.bound w l hw hl)⟩
  exact he.mono fun h => congrArg norm (word_congr h w).pds_eq

lemma mono (hf : Cost P k n b s f x) (h : s ≲ t) : Cost P k n b t f x :=
  ⟨hf.sm, fun _ _ hw hl => (hf.bound _ _ hw hl).trans (h.mul .rfl)⟩

lemma weaken {k' n' b'} (hf : Cost P k n b s f x) (hk : k' ≤ k)
    (hn : n' ≤ n) (hb : b' ≤ b) : Cost P k' n' b' s f x :=
  ⟨hf.sm, fun _ _ hw hl => (hf.bound _ _ (hw.trans hk) (hl.trans hn)).trans
     (Bound.rfl.mul (P.less (by omega)))⟩

lemma lower {k'} (hf : Cost P k n b s f x) (hk : k' ≤ k) :
    Cost P k' n b s f x :=
  hf.weaken hk le_rfl le_rfl

lemma plain (hf : Cost P k n b s f x) : Cost P 0 n b s f x := hf.lower (Nat.zero_le _)

lemma weak (hf : High P k s f x) : Weak P k s f x := hf.weaken le_rfl (by decide) (by decide)

lemma val (hf : Cost P k n b s f x) : ‖f x‖ ≲ s := by
  simpa [word] using hf.bound [] [] (Nat.zero_le _) (Nat.zero_le _)

lemma z (hf : Cost P (k+1) n b s f x) (a) : Cost P k n b s (Z a f) x :=
  ⟨hf.sm.z a, fun w l hw hl => hf.bound (a::w) l (by simpa) hl⟩

lemma of_z (hf : Cost P 0 n b s f x)
    (hz : ∀ a, Cost P k n b s (Z a f) x) : Cost P (k+1) n b s f x := by
  refine ⟨hf.sm, fun w l hw hl => ?_⟩
  cases w with
  | nil => exact hf.bound _ _ le_rfl hl
  | cons a w => exact (hz a).bound w l (by simpa using hw) hl

lemma step_fee (P : Pitch) (s : ℝ) (l b : ℕ) [UIdx] :
    s * P.fee b * P.p ^ (l - (b-1)) = s * P.p ^ (l + 1 - b) := by
  rw [Pitch.fee, mul_assoc, ← pow_add, show (1 - b) + (l - (b-1)) = l + 1 - b by omega]

lemma pd_base (hf : Cost P k (n+1) b s f x) (i) :
    Cost P 0 n (b-1) (s * P.fee b) (pd i f) x := by
  refine ⟨hf.sm.pd i, fun w l hw hl => ?_⟩
  obtain rfl : w = [] := by simpa using hw
  simpa only [step_fee, word, List.length_append, List.length_singleton, pds_append,
    pds_cons, pds_nil] using hf.bound [] (l ++ [i]) (Nat.zero_le _) (by simpa)

lemma of_pd_base (hc : Sm f x) (hv : ‖f x‖ ≲ s)
    (hd : ∀ n', n = n'+1 → ∀ i, Cost P 0 n' (b-1) (s * P.fee b) (pd i f) x) :
    Cost P 0 n b s f x := by
  refine ⟨hc, fun w l hw => ?_⟩
  obtain rfl : w = [] := by simpa using hw
  induction l using List.reverseRecOn with
  | nil => intro; simpa [word]
  | append_singleton l i _ =>
    cases n with
    | zero => simp
    | succ n =>
      intro hl
      simpa only [step_fee, word, List.length_append, List.length_singleton, pds_append,
        pds_cons, pds_nil] using (hd n rfl i).bound [] l le_rfl (by simpa using hl)

/-- Possible first differentiation steps in a cost estimate. -/
inductive Step (P : Pitch) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Hy ℝ → (V 4 → V 4) → Prop
  | z (k n b : ℕ) (a : Gen) : Step P (k+1) n b k n b 1 (vec a)
  | t (k n b : ℕ) (i : I) : Step P k (n+1) b 0 n (b-1) (P.fee b) (fun _ => Pi.single i 1)

def D (v : V 4 → V 4) (f : V 4 → E) (x : V 4) : E :=
  fderiv ℝ f x (v x)

lemma Step.lt {k' n' b'} {c : Hy ℝ} {v} (h : Step P k n b k' n' b' @c v) :
    k' + n' < k + n := by cases h <;> omega

lemma lowerStep (hf : Cost P (k-1) n b s f x)
    {k' n' b'} {c : Hy ℝ} {v} (h : Step P k n b k' n' b' @c v) :
    Cost P k' n' b' s f x := by
  cases h <;> apply hf.weaken <;> omega

lemma step (hf : Cost P k n b s f x)
    {k' n' b'} {c : Hy ℝ} {v} (h : Step P k n b k' n' b' @c v) :
    Cost P k' n' b' (s * c) (D v f) x := by
  cases h with
  | z _ _ _ a => simp only [mul_one]; exact hf.z a
  | t _ _ _ i => exact hf.pd_base i

lemma build (hf : Sm f x) (hv : ‖f x‖ ≲ s)
    (hs : ∀ k' n' b' (c : Hy ℝ) v, Step P k n b k' n' b' @c v →
      Cost P k' n' b' (s * c) (D v f) x) :
    Cost P k n b s f x := by
  have h0 : Cost P 0 n b s f x := by
    apply of_pd_base hf hv
    rintro _ rfl i
    exact hs _ _ _ _ _ (.t _ _ _ i)
  cases k with
  | zero => exact h0
  | succ k =>
    refine of_z h0 fun a => ?_
    have h := hs _ _ _ _ _ (.z _ _ _ a)
    simp only [mul_one] at h
    exact h

lemma const {a : Hy E} (ha : ‖a‖ ≲ s) : Cost P k n b s (fun _ => a) x := by
  induction l : k+n using Nat.strong_induction_on generalizing k n b s a with
  | h _ ih =>
    subst l
    refine build (.of_inf (.of_forall contDiffAt_const)) ha fun _ _ _ _ v h => ?_
    unfold D
    simp only [fderiv_fun_const]
    change Cost _ _ _ _ _ (fun _ => (0 : E)) x
    exact ih _ h.lt (by simp; exact .zero) rfl

lemma prodMk {g : Hy (V 4 → F)} (hf : Cost P k n b s f x) (hg : Cost P k n b s g x) :
    Cost P k n b s (fun y => (f y, g y)) x := by
  induction l : k+n using Nat.strong_induction_on generalizing k n b s f g with
  | h _ ih =>
    subst l
    apply build
    · exact fun n => ((hf.sm n).and (hg.sm n)).mono fun h => h.1.prodMk h.2
    · simp only [Prod.norm_def]
      refine Bound.trans ?_ (hf.val.add hg.val)
      exact Bound.of_le (.of_forall (le_max_of_le_left (norm_nonneg _)))
        (.of_forall (max_le (le_add_of_nonneg_right (norm_nonneg _))
          (le_add_of_nonneg_left (norm_nonneg _))))
    intro _ _ _ _ v h
    apply (ih _ h.lt (hf.step h) (hg.step h) rfl).congr
    filter_upwards [hf.sm.diff, hg.sm.diff] with _ hf hg
    filter_upwards [hf, hg] with y hf hg
    rw [D, (hf.hasFDerivAt.prodMk hg.hasFDerivAt).fderiv]; rfl

lemma clm (L : E →L[ℝ] F) (hf : Cost P k n b s f x) :
    Cost P k n b s (fun y => L (f y)) x := by
  induction l : k+n using Nat.strong_induction_on generalizing k n b s f with
  | h _ ih =>
    subst l
    apply build
    · exact fun n => (hf.sm n).mono fun h => L.contDiff.contDiffAt.comp x h
    · exact (Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (L.le_opNorm _))).trans
        (hf.val.const_mul _)
    intro _ _ _ _ v h
    apply (ih _ h.lt (hf.step h) rfl).congr
    filter_upwards [hf.sm.diff] with _ hf
    filter_upwards [hf] with y hf
    rw [D, fderiv_fun_comp y L.differentiableAt hf, L.hasFDerivAt.fderiv]; rfl

lemma zero : Cost P k n b s (fun _ => (0 : E)) x :=
  by apply const; simp; exact .zero

lemma add {g : Hy (V 4 → E)} (hf : Cost P k n b s f x) (hg : Cost P k n b s g x) :
    Cost P k n b s (fun y => f y + g y) x :=
  (hf.prodMk hg).clm (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E)

lemma neg (hf : Cost P k n b s f x) : Cost P k n b s (fun y => -f y) x :=
  hf.clm (-ContinuousLinearMap.id ℝ E)

lemma sub {g : Hy (V 4 → E)} (hf : Cost P k n b s f x) (hg : Cost P k n b s g x) :
    Cost P k n b s (fun y => f y - g y) x := by
  simp only [sub_eq_add_neg]; exact hf.add hg.neg

lemma sum {ι : Type} (T : Finset ι) {g : Hy (ι → V 4 → E)}
    (h : ∀ i, Cost P k n b s (g i) x) :
    Cost P k n b s (fun y => ∑ i ∈ T, g i y) x := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert i T hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

lemma const_smul (c : ℝ) (hf : Cost P k n b s f x) :
    Cost P k n b s (fun y => c • f y) x :=
  hf.clm (c • ContinuousLinearMap.id ℝ E)

protected lemma pd (hf : Cost P k (n+1) b s f x) (i) :
    Cost P k n (b-1) (s * P.fee b) (pd i f) x := by
  induction k generalizing f i with
  | zero => exact hf.pd_base i
  | succ k ih =>
    apply of_z (hf.pd_base i)
    intro a
    have hs : Cost P k n (b-1) (s * P.fee b)
        (fun y => ∑ j, col a i j • pd j f y) x :=
      sum (g := fun j y => col a i j • pd j f y) _
        (fun j => (ih (hf.lower k.le_succ) j).const_smul _)
    apply ((ih (hf.z a) i).sub hs).congr
    have h := hf.sm.germ 2
    norm_num at h
    exact h.mono fun h => h.mono fun _ hy => Z_pd hy _ _

lemma pd_free (hf : Cost P k (n+1) (b+1) s f x) (i) :
    Cost P k n b s (pd i f) x := by
  simpa [Pitch.fee] using hf.pd i

lemma pd_pay (hf : Cost P k (n+1) 0 s f x) (i) :
    Cost P k n 0 (s * P.p) (pd i f) x := by
  simpa [Pitch.fee] using hf.pd i

lemma pred (hf : Cost P k n b s f x) : Cost P (k-1) n b s f x :=
  hf.lower (Nat.sub_le ..)

/-- At most one factor pays the high conormal cost, by the product rule. -/
lemma tame_apply {g : Hy (V 4 → E →L[ℝ] F)} {s₀ t₀ w : Hy ℝ}
    (hg : Cost P k n b s g x) (hf : Cost P k n b t f x)
    (hg₀ : Cost P (k-1) n b s₀ g x) (hf₀ : Cost P (k-1) n b t₀ f x)
    (hw : s₀ * t ≲ w) (hw' : s * t₀ ≲ w) :
    Cost P k n b w (fun y => g y (f y)) x := by
  induction l : k+n using Nat.strong_induction_on generalizing k n b s t f g s₀ t₀ w with
  | h _ ih =>
    subst l
    apply build
    · exact fun n => ((hg.sm n).and (hf.sm n)).mono fun h => h.1.clm_apply h.2
    · exact (Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall ((g x).le_opNorm _))).trans
        ((hg₀.val.mul hf.val).trans hw)
    intro _ _ _ c v h
    have bw : s₀ * (t * c) ≲ w * c := by
      simpa only [mul_assoc] using hw.mul (.refl c)
    have bw' : s * c * t₀ ≲ w * c :=
      (Bound.of_ev_eq (.of_forall (mul_right_comm s c t₀))).trans (hw'.mul .rfl)
    have h₁ := ih _ h.lt (hg₀.lowerStep h) (hf.step h)
      (hg₀.lowerStep h).pred (hf.step h).pred bw bw rfl
    have h₂ := ih _ h.lt (hg.step h) (hf₀.lowerStep h)
      (hg.step h).pred (hf₀.lowerStep h).pred bw' bw' rfl
    apply (h₁.add h₂).congr
    filter_upwards [hg.sm.diff, hf.sm.diff] with _ hg hf
    filter_upwards [hg, hf] with y hg hf
    rw [D, fderiv_clm_apply hg hf]; rfl

lemma clm_apply {g : Hy (V 4 → E →L[ℝ] F)}
    (hg : Cost P k n b s g x) (hf : Cost P k n b t f x) :
    Cost P k n b (s * t) (fun y => g y (f y)) x :=
  hg.tame_apply hf hg.pred hf.pred .rfl .rfl

lemma bilinear (L : E →L[ℝ] F →L[ℝ] G) {g : Hy (V 4 → F)}
    (hf : Cost P k n b s f x) (hg : Cost P k n b t g x) :
    Cost P k n b (s * t) (fun y => L (f y) (g y)) x :=
  (hf.clm L).clm_apply hg

lemma smul {a : Hy (V 4 → ℝ)}
    (ha : Cost P k n b s a x) (hf : Cost P k n b t f x) :
    Cost P k n b (s * t) (fun y => a y • f y) x :=
  ha.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hf

lemma mul {a a' : Hy (V 4 → ℝ)}
    (ha : Cost P k n b s a x) (ha' : Cost P k n b t a' x) :
    Cost P k n b (s * t) (fun y => a y * a' y) x :=
  ha.smul ha'

lemma tame_comp {u : E → F} {a : E}
    (hf : Cost P k n b s f x) (hf₀ : Cost P (k-1) n b 1 f x) (hs : 1 ≲ s)
    (hn : Near (𝓝 a) (f x)) (hu : ContDiffAt ℝ ∞ u a) :
    Cost P k n b s (fun y => u (f y)) x := by
  induction l : k+n using Nat.strong_induction_on generalizing k n b F s with
  | h _ ih =>
    subst l
    have cd (m : ℕ) : Ev (ContDiffAt ℝ m u (f x)) :=
      hn.ev ((hu.of_le top_le).eventually (by simp))
    apply build
    · exact fun m => ((cd m).and (hf.sm m)).mono fun h => h.1.comp x h.2
    · exact (hn.map_nhds hu.continuousAt).boundOne_norm.trans hs
    intro _ _ _ c v h
    have hu' : ContDiffAt ℝ ∞ (fderiv ℝ u) a := hu.fderiv_right (by simp)
    have h₁ := ih _ h.lt (hf₀.lowerStep h) (hf₀.lowerStep h).pred .rfl hu' rfl
    have h₂ := h₁.clm_apply (hf.step h)
    simp only [one_mul] at h₂
    apply h₂.congr
    have hc := cd 1
    simp only [Nat.cast_one] at hc
    filter_upwards [hc, hf.sm.diff] with _ hc hf
    filter_upwards [hf, hf.self_of_nhds.continuousAt.eventually (hc.eventually (by simp))]
      with y hy hcy
    rw [D, fderiv_fun_comp _ (hcy.differentiableAt one_ne_zero) hy]; rfl

lemma pi {ι : Type} [Fintype ι] {f : Hy (V 4 → ι → E)}
    (h : ∀ i, Cost P k n b s (fun y => f y i) x) :
    Cost P k n b s f x := by
  classical
  let L := ContinuousLinearMap.single ℝ (fun _ : ι => E)
  apply (sum Finset.univ (g := fun i y => L i (f y i))
    (fun i => (h i).clm (L i))).congr
  exact .of_forall (Eventually.of_forall fun y => by
    change f y = ∑ i, Pi.single i (f y i)
    funext j
    simp [Finset.sum_apply, Pi.single_apply])

lemma component {ι : Type} [Fintype ι] {f : Hy (V 4 → ι → E)}
    (h : Cost P k n b s f x) (i : ι) :
    Cost P k n b s (fun y => f y i) x :=
  h.clm (ContinuousLinearMap.proj i)

lemma jet_word (hf : AllJetAt .base s f x) (hx : ‖x‖ ≲ 1) (w : List Gen) :
    AllJetAt .base s (word w f) x := by
  induction w generalizing f with
  | nil => exact hf
  | cons a w ih =>
    refine ih (f := Z a f) ?_
    obtain ⟨_, hn⟩ := hx.shadowOne_norm
    apply (AllJetAt.sum (s := Finset.univ)
      (f := fun i y => vec a y i • pd i f y) ?_).congr
    · exact .of_forall (Eventually.of_forall fun y => Z_sum ..)
    · intro i _
      have hv : AllJetAt .base 1 (fun y => vec a y i) x :=
        .of_near (contDiffAt_pi.mp (cd_vec a).contDiffAt i) hn
      simpa only [one_mul] using hv.smul (hf.pd i)

lemma of_jet (hf : AllJetAt .base s f x) (hx : ‖x‖ ≲ 1) :
    Cost P k n b s f x := by
  refine ⟨fun n => (hf n).cd, fun w l _ _ =>
    (Budget.bound_base.mp ((jet_word hf hx w).pds l).val).trans ?_⟩
  simpa only [mul_one] using (Bound.refl s).mul (P.cheap (l.length - b))

lemma of_std {f : V 4 → E} {y : V 4} (hf : ContDiffAt ℝ ∞ f y) (hx : Near (𝓝 y) x) :
    Cost P k n b 1 f x :=
  .of_jet (.of_near hf hx) hx.boundOne_norm

end Cost

/-! ## Change of variables and off-edge estimates -/

def quad (x : V 4) := normal x ⬝ᵥ x

def factor : Gen → ℝ
  | none => 1
  | some _ => 0

lemma normal_vec (a) (x) : normal x ⬝ᵥ vec a x = factor a * quad x := by
  cases a with
  | none => exact (one_mul _).symm
  | some ij =>
    simp only [vec, factor, zero_mul, dotProduct_sub, dotProduct_smul,
      dotProduct_single, smul_eq_mul]
    ring

def normalL := (eta 4).mulVecLin.toContinuousLinearMap

lemma cd_normal : ContDiff ℝ ∞ normal := normalL.contDiff

lemma normal_ne {x : V 4} (hx : x ≠ 0) : normal x ≠ 0 := by
  intro h
  apply hx
  have he : x = eta 4 *ᵥ normal x := by
    rw [normal, Matrix.mulVec_mulVec, eta_mul_eta, Matrix.one_mulVec]
  rw [he, h, Matrix.mulVec_zero]

lemma cd_dot {f g : V 4 → V 4} {x} (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g x) : ContDiffAt ℝ ∞ (fun y => f y ⬝ᵥ g y) x := by
  unfold dotProduct
  fun_prop

lemma cd_quad : ContDiff ℝ ∞ quad :=
  contDiff_iff_contDiffAt.mpr fun _ => cd_dot cd_normal.contDiffAt contDiffAt_id

namespace Chamber

variable (c : Chamber)

def other (x : V 4) := -(x 0 + c.sign * rad (sp x))

lemma quad_eq (x) : quad x = c.edge x * c.other x := by
  have he : quad x = -(x 0 * x 0) + sp x ⬝ᵥ sp x :=
    (dotProduct_comm _ _).trans (bil_eta (m := 3) x x)
  rw [he, ← rad_sq, edge, other]
  linear_combination -(rad (sp x))^2 * c.sign_sq

lemma cd_other {x : V 4} (hx : sp x ≠ 0) : ContDiffAt ℝ ∞ c.other x :=
  ((by fun_prop : ContDiffAt ℝ ∞ (fun y => y 0) x).add
    (contDiffAt_const.mul (contDiffAt_rad_sp hx))).neg

variable {c} {x : V 4}

lemma other_ne (hc : c.Valid) (hx : x ∈ c.core) : c.other x ≠ 0 := by
  cases c with
  | vertex =>
    rw [other, sign, one_mul]
    exact neg_ne_zero.mpr (add_pos_of_pos_of_nonneg hx.2 (rad_nonneg _)).ne'
  | tail a =>
    rw [other, sign, neg_one_mul, ← sub_eq_add_neg, neg_sub]
    have h : a < 1 := hc.2.trans (by norm_num)
    exact sub_ne_zero.mpr (hx.2.2.trans_lt (mul_lt_of_lt_one_left hx.1 h)).ne'

lemma core_quad_ne (hc : c.Valid) (hx : x ∈ c.core) (he : c.edge x ≠ 0) : quad x ≠ 0 :=
  (quad_eq c x).trans_ne (mul_ne_zero he (other_ne hc hx))

lemma core_ne (hx : x ∈ c.core) : x ≠ 0 := by
  rintro rfl
  cases c
  · exact lt_irrefl (0 : ℝ) hx.2
  · simpa using hx.1

lemma core_sp (hx : x ∈ c.core) (he : c.edge x = 0) : sp x ≠ 0 := by
  intro h
  rw [edge, h] at he
  simp at he
  exact core_ne hx (by rw [← tx_sp x, h, he]; exact tx_sp (0 : V 4))

lemma tangent (hx : sp x ≠ 0) (he : c.edge x = 0) (a) :
    grad c.edge x ⬝ᵥ vec a x = 0 := by
  have h := normal_vec a x
  rw [quad_eq c, he, zero_mul, mul_zero, normal, eta_grad hx he, smul_dotProduct,
    smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr (time_ne hx he))

lemma Z_vanish {f : V 4 → ℝ} (hx : sp x ≠ 0) (he : c.edge x = 0)
    (hf : DifferentiableAt ℝ f x) (h : ∀ᶠ y in 𝓝 x, c.edge y = 0 → f y = 0) (a) :
    Z a f x = 0 := by
  rw [Z, ← grad_dot, grad_of_zero hx he hf h, smul_dotProduct, tangent hx he, smul_zero]

lemma edge_divide {f : V 4 → ℝ} (hx : sp x ≠ 0) (he : c.edge x = 0)
    (hf : ContDiffAt ℝ ∞ f x) (h : ∀ᶠ y in 𝓝 x, c.edge y = 0 → f y = 0) :
    ∃ g, ContDiffAt ℝ ∞ g x ∧ g x = pd 0 f x ∧
      ∀ᶠ y in 𝓝 x, f y = c.edge y * g y := by
  have hp : ContDiffAt ℝ ∞ c.project x :=
    contDiffAt_id.sub ((c.cd_edge hx).smul contDiffAt_const)
  have hp' := contDiffAt_id.prodMk hp
  have hg : ContDiffAt ℝ ∞ (chord f) (x, c.project x) := by
    rw [project_eq he]
    apply contDiffAt_chord _ (by simp)
    simpa
  refine ⟨fun y => chord f (y, c.project y) (Pi.single 0 1),
    (hg.comp x hp').clm_apply contDiffAt_const, ?_, ?_⟩
  · dsimp only; rw [project_eq he, chord_diag]; rfl
  have hc := eventually_chord_apply_sub (x := x) (y := x) (f := f)
    (by simpa using (hf.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)))
  have ht : Tendsto c.project (𝓝 x) (𝓝 x) := by
    simpa only [ContinuousAt, project_eq he] using hp.continuousAt
  filter_upwards [ht.eventually h, (tendsto_id.prodMk_nhds ht).eventually hc] with y hy hc
  have e : id y - c.project y = c.edge y • Pi.single 0 1 := sub_sub_cancel _ _
  rw [hy (edge_project ..), sub_zero, e, map_smul] at hc
  exact hc.symm

variable {c' : Chamber} {φ : V 4 → V 4}

lemma divide_map {f : V 4 → ℝ} (hx : sp x ≠ 0) (he : c.edge x = 0)
    (hf : ContDiffAt ℝ ∞ f x) (h : ∀ᶠ y in 𝓝 x, c.edge y = 0 → f y = 0)
    (hc : c'.Valid) (hx' : φ x ∈ c'.core) (hφ : ContDiffAt ℝ ∞ φ x)
    (hd : (jacmat φ x).det ≠ 0)
    (hm : ∀ᶠ y in 𝓝 x, c.edge y = 0 → c'.edge (φ y) = 0) :
    ∃ g, ContDiffAt ℝ ∞ g x ∧ ∀ᶠ y in 𝓝 x, f y = quad (φ y) * g y := by
  have hs := core_sp hx' (hm.self_of_nhds he)
  obtain ⟨g, hg, _, hg'⟩ := edge_divide hx he hf h
  obtain ⟨a, ha, heq⟩ := normal_transform hx he (hφ.differentiableAt (by simp)) hd hs hm
  obtain ⟨b, hb, hb0, hb'⟩ := edge_divide hx he ((c'.cd_edge hs).comp x hφ) hm
  have hba : b x = a := by
    rw [hb0]
    change grad (fun y => c'.edge (φ y)) x 0 = _
    rw [grad_comp_transpose (c'.diff_edge hs) (hφ.differentiableAt (by simp)), heq,
      Pi.smul_apply, pd_edge _ hx, smul_eq_mul, mul_one]
  have hu : ContDiffAt ℝ ∞ (fun y => b y * c'.other (φ y)) x :=
    hb.mul ((c'.cd_other hs).comp x hφ)
  have hn := mul_ne_zero (hba.trans_ne ha) (other_ne hc hx')
  refine ⟨_, hg.div hu hn, ?_⟩
  filter_upwards [hg', hb', hu.continuousAt.eventually_ne hn] with y hg hb hn
  change c'.edge (φ y) = _ at hb
  dsimp
  rw [quad_eq c', hb, mul_assoc (c.edge y), mul_assoc, mul_div_cancel₀ _ hn]
  exact hg

lemma map_vanish (hx : sp x ≠ 0) (he : c.edge x = 0) (hs : sp (φ x) ≠ 0)
    (hφ : DifferentiableAt ℝ φ x)
    (hm : ∀ᶠ y in 𝓝 x, c.edge y = 0 → c'.edge (φ y) = 0)
    (z : Gen) :
    normal (φ x) ⬝ᵥ Z z φ x = 0 := by
  have h := Z_vanish hx he ((c'.diff_edge hs).comp x hφ) hm z
  rw [Z, fderiv_comp _ (c'.diff_edge hs) hφ, ContinuousLinearMap.comp_apply] at h
  rw [normal, eta_grad hs (hm.self_of_nhds he), smul_dotProduct, grad_dot, Z, h,
    smul_zero]

end Chamber

lemma pivot {x v : V 4} {i} (hi : normal x i ≠ 0) (hv : normal x ⬝ᵥ v = 0) :
    v = ∑ j, (v j / normal x i) • vec (some (i, j)) x := by
  simp only [vec, smul_sub, smul_smul, div_mul_cancel₀ _ hi, Finset.sum_sub_distrib,
    ← Finset.sum_smul]
  have e : ∑ j, v j / normal x i * normal x j = 0 := by
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    rw [← dotProduct, dotProduct_comm, hv, zero_div]
  rw [e, zero_smul, sub_zero]
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

lemma decompose {x v : V 4} {i} (hi : normal x i ≠ 0) {b}
    (hv : normal x ⬝ᵥ v = quad x * b) :
    v = b • vec none x +
      ∑ j, ((v j - b * x j) / normal x i) • vec (some (i, j)) x := by
  have h : normal x ⬝ᵥ (v - b • x) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, hv, quad, smul_eq_mul, mul_comm, sub_self]
  exact (add_sub_cancel (b • x) v).symm.trans (congrArg (_ + ·) (pivot hi h))

/-- Smooth decomposition for the pushforward of a generator. -/
def Spans (φ : V 4 → V 4) (x : V 4) (v : V 4 → V 4) : Prop :=
  ∃ (b : V 4 → ℝ) (i : I) (a : I → V 4 → ℝ),
    ContDiffAt ℝ ∞ b x ∧ (∀ j, ContDiffAt ℝ ∞ (a j) x) ∧
      ∀ᶠ y in 𝓝 x, v y = b y • vec none (φ y) + ∑ j, a j y • vec (some (i,j)) (φ y)

section
variable {φ v : V 4 → V 4} {x : V 4}

lemma spans_of_division (hφ : ContDiffAt ℝ ∞ φ x) (hne : φ x ≠ 0)
    (hv : ContDiffAt ℝ ∞ v x) {b} (hb : ContDiffAt ℝ ∞ b x)
    (h : ∀ᶠ y in 𝓝 x, normal (φ y) ⬝ᵥ v y = quad (φ y) * b y) :
    Spans φ x v := by
  obtain ⟨i, hi⟩ : ∃ i, normal (φ x) i ≠ 0 := by
    by_contra! h; exact normal_ne hne (funext h)
  have hi' : ContDiffAt ℝ ∞ (fun y => normal (φ y) i) x :=
    contDiffAt_pi.mp (cd_normal.contDiffAt.comp x hφ) i
  refine ⟨b, i, fun j y => (v y j - b y * φ y j) / normal (φ y) i, hb,
    fun j => ((contDiffAt_pi.mp hv j).sub
      (hb.mul (contDiffAt_pi.mp hφ j))).div hi' hi, ?_⟩
  filter_upwards [h, hi'.continuousAt.eventually_ne hi] with y h hi
  exact decompose hi h

lemma spans_off (hφ : ContDiffAt ℝ ∞ φ x) (hq : quad (φ x) ≠ 0)
    (hv : ContDiffAt ℝ ∞ v x) : Spans φ x v := by
  have hne : φ x ≠ 0 := fun he => hq (by rw [he, quad, dotProduct_zero])
  have hg := cd_quad.contDiffAt.comp x hφ
  refine spans_of_division hφ hne hv
    ((cd_dot (cd_normal.contDiffAt.comp x hφ) hv).div hg hq) ?_
  exact (hg.continuousAt.eventually_ne hq).mono fun _ h => (mul_div_cancel₀ _ h).symm

open Chamber in
lemma spans_change {c c' : Chamber} (hx : x ∈ c.core) (hc : c'.Valid)
    (hx' : φ x ∈ c'.core) (hφ : ContDiffAt ℝ ∞ φ x) (hd : (jacmat φ x).det ≠ 0)
    (hm : ∀ᶠ y in 𝓝 x, c.edge y = 0 ↔ c'.edge (φ y) = 0) (a) :
    Spans φ x (Z a φ) := by
  have hz := cd_Z' hφ a
  by_cases he' : c'.edge (φ x) = 0
  · have he := hm.self_of_nhds.mpr he'
    have hs := core_sp hx he
    have hs' := core_sp hx' he'
    have hm' := hm.mono fun _ h => h.mp
    obtain ⟨b, hb, ht⟩ := divide_map hs he
      (cd_dot (cd_normal.contDiffAt.comp x hφ) hz) (by
        filter_upwards [continuous_sp.continuousAt.eventually_ne hs,
          (continuous_sp.continuousAt.comp hφ.continuousAt).eventually_ne hs',
          hm'.eventually_nhds, (hφ.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp)]
          with y hs hs' hm hφ
        exact fun he => map_vanish hs he hs' (hφ.differentiableAt one_ne_zero) hm _)
      hc hx' hφ hd hm'
    exact spans_of_division hφ (core_ne hx') hz hb ht
  · exact spans_off hφ (core_quad_ne hc hx' he') hz

end

namespace Cost

variable {P : Pitch} {k n b : ℕ} {s : Hy ℝ}
  {f : Hy (V 4 → E)} {x : Hy (V 4)} {y : V 4}
  {φ v : V 4 → V 4}

lemma std_smul {a : V 4 → ℝ} (ha : ContDiffAt ℝ ∞ a y)
    (hf : Cost P k n b s f x) (hn : Near (𝓝 y) x) :
    Cost P k n b s (fun t => a t • f t) x := by
  simpa only [one_mul] using (of_std ha hn).smul hf

lemma spans_weight (h : Spans φ y v) (hn : Near (𝓝 y) x) {w : V 4 → ℝ}
    (hz : ∀ a, Cost P k n b s (fun t => w t • Z a f (φ t)) x) :
    Cost P k n b s (fun t => w t • fderiv ℝ f (φ t) (v t)) x := by
  obtain ⟨r, i, a, hr, ha, he⟩ := h
  have hs := sum (g := fun j t => a j t • w t • Z (some (i,j)) f (φ t)) Finset.univ
    (fun j => std_smul (ha j) (hz _) hn)
  apply ((std_smul hr (hz none) hn).add hs).congr
  refine (hn.ev he.eventually_nhds).mono fun h => h.mono fun t ht => ?_
  dsimp only
  rw [ht, map_add, map_smul, map_sum]
  simp only [map_smul, smul_add, Finset.smul_sum, smul_comm (w t)]
  rfl

lemma spans (h : Spans φ y v) (hn : Near (𝓝 y) x)
    (hz : ∀ a, Cost P k n b s (Z a f ∘ φ) x) :
    Cost P k n b s (fun t => fderiv ℝ f (φ t) (v t)) x := by
  simpa only [one_smul] using spans_weight h hn (w := fun _ => 1) (f := f)
    (by simpa only [one_smul, Function.comp_def] using hz)

lemma pull (hφ : ContDiffAt ℝ ∞ φ y) (hs : ∀ a, Spans φ y (Z a φ))
    (hf : Cost P k n b s f (φ x)) (hn : Near (𝓝 y) x) :
    Cost P k n b s (f ∘ φ) x := by
  have hf' : Sm φ x := fun m => hn.ev ((hφ.of_le top_le).eventually (by simp))
  induction l : k+n using Nat.strong_induction_on generalizing k n b s f with
  | h _ ih =>
    subst l
    apply build (fun m => ((hf.sm m).and (hf' m)).mono fun h => h.1.comp _ h.2) hf.val
    intro _ _ _ c v step
    have he : Ev (D v (f ∘ φ) =ᶠ[𝓝 x] fun t => fderiv ℝ f (φ t) (D v φ t)) := by
      filter_upwards [hf.sm.diff, hf'.diff] with _ hf hφ
      filter_upwards [hφ, hφ.self_of_nhds.continuousAt.eventually hf] with t hφ hf
      rw [D, fderiv_comp _ hf hφ]; rfl
    refine Cost.congr ?_ he
    have lt := step.lt
    cases step with
    | z _ _ _ a =>
      simp only [mul_one]
      exact spans (hs a) hn (fun a => ih _ lt (hf.z a) rfl)
    | t _ _ _ i =>
      have sumCost := sum (g := fun j t => pd i φ t j • pd j f (φ t)) Finset.univ
        (fun j => std_smul
          (contDiffAt_pi.mp (hφ.pd i (by simp : ∞ + 1 ≤ ∞)) j)
          (ih _ lt (hf.pd_base j) rfl) hn)
      exact sumCost.congr (.of_forall (Eventually.of_forall fun _ => fderiv_apply_eq_sum_pd ..))

lemma pd_off (hf : Cost P (k+1) n b s f x) (hn : Near (𝓝 y) x)
    (hq : quad y ≠ 0) (i) :
    Cost P k n b s (pd i f) x :=
  spans (f := f) (v := fun _ => Pi.single i 1)
    (spans_off contDiffAt_id hq contDiffAt_const) hn (hf.z)

lemma pds_off (hf : Cost P k n b s f x) (hn : Near (𝓝 y) x)
    (hq : quad y ≠ 0) (l : List I) (hl : l.length ≤ k) :
    ‖pds l f x‖ ≲ s := by
  induction l using List.reverseRecOn generalizing k f with
  | nil => exact hf.val
  | append_singleton l i ih =>
    simp only [pds_append, pds_cons, pds_nil]
    cases k with
    | zero => simp at hl
    | succ k => exact ih (hf.pd_off hn hq i) (by simpa using hl)

lemma std_mem {α : Type} {s : Set α} (hs : s.Finite) {x : Hy α} (hx : Ev (x ∈ s)) :
    ∃ y ∈ s, Ev (x = y) := by
  by_contra! h
  have hn : Ev (∀ y ∈ s, x ≠ y) := hs.eventually_all.mpr fun y hy => ev_not.mpr (h y hy)
  obtain ⟨_, hx, hn⟩ := (hx.and hn).exists
  exact hn _ hx rfl

lemma jet (hf : Cost P k n b s f x) (hn : Near (𝓝 y) x)
    {m : ℕ} (hq : m ≤ min n b ∨ quad y ≠ 0 ∧ m ≤ k) :
    JetAt .base m s f x := by
  refine .of_pds (hf.sm m) (fun l hl => Budget.bound_base.mpr ?_) (.const m)
  obtain ⟨l₀, hl₀, he⟩ := std_mem (List.finite_length_le I m) hl
  apply (Bound.of_ev_eq (he.mono fun h => by rw [h])).trans (y := ‖pds l₀ f x‖)
  rcases hq with hk|hq
  · simpa [word, Nat.sub_eq_zero_of_le (hl₀.trans (le_min_iff.mp hk).2)]
      using hf.bound [] l₀ (Nat.zero_le _) (hl₀.trans (le_min_iff.mp hk).1)
  · exact hf.pds_off hn hq.1 l₀ (hl₀.trans hq.2)

end Cost

namespace Cost

omit [NormedSpace ℝ E] in
lemma contact {f g : V 4 → E} {x} (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    {s : Set (V 4)} (hx : x ∈ closure s) (he : ∀ᶠ y in 𝓝 x, y ∈ s → g y = f y) :
    g x = f x := by
  by_contra h
  exact (mem_closure_iff_frequently.mp hx)
    ((he.and ((isOpen_ne_fun continuous_fst continuous_snd).eventually_mem h |>.filter_mono
      (hg.prodMk_nhds hf))).mono fun _ ⟨ha,hb⟩ hy => hb (ha hy))

lemma of_contact {P k n b} {a : Hy ℝ} {f g : Hy (V 4 → E)} {x : Hy (V 4)}
    {s : Hy (Set (V 4))} (hf : Cost P k n b a f x) (hg : Sm g x)
    (hx : Ev (x ∈ closure (interior s)))
    (he : Ev (∀ᶠ y in 𝓝 x, y ∈ s → g y = f y)) :
    Cost P k n b a g x := by
  have he' : Ev (∀ᶠ y in 𝓝 x, y ∈ interior s → g y = f y) :=
    he.mono fun h => h.mono fun _ h hy => h (interior_subset hy)
  clear he
  induction l : k+n using Nat.strong_induction_on generalizing k n b a f g with
  | h _ ih =>
    subst l
    refine build hg ((Bound.of_ev_eq ?_).trans hf.val) ?_
    · filter_upwards [hf.sm 0, hg 0, hx, he'] with _ hf hg hx he
      rw [contact hf.continuousAt hg.continuousAt hx he]
    intro _ _ _ _ v h
    refine ih _ h.lt (hf.step h) ?_ ?_ rfl
    · cases h
      · exact hg.z _
      · exact hg.pd _
    · refine he'.mono fun he => he.eventually_nhds.mono fun y hy hym => ?_
      have hz : g =ᶠ[𝓝 y] f :=
        (hy.and (isOpen_interior.eventually_mem hym)).mono fun _ h => h.1 h.2
      rw [D, D, hz.fderiv_eq]

lemma near_zero {P k n b} {s : Hy ℝ} {f : Hy (V 4 → E)} {x : Hy (V 4)}
    (hf : Cost P k n b s f x) (hs : s ≺ 1) : Near (𝓝 0) (f x) := by
  rw [near_nhds_iff]; simp only [dist_zero_right]; exact hf.val.trans_strict hs

end Cost

/-! ## Charging more for the top order

`Quote` is designed to separate the perturbative regime and the persistence
argument. In the latter we go up conormal orders *one at a time*, relying
on already established estimates for the cheap rate.
-/

/-- Multiplier on the estimate at top conormal order only. -/
structure Rent where
  ρ : Hy ℝ
  one : 1 ≲ ρ

lemma Rent.inflate (r : Rent) (s : Hy ℝ) : s ≲ r.ρ * s := by
  simpa using r.one.mul (.refl s)

/-- Cheap up to `k-1`, possibly more expensive at `k`. -/
structure Quote (r : Rent) (P : Pitch) (k n b : ℕ) (s : Hy ℝ) (f : Hy (V 4 → E)) (x : Hy (V 4)) :
    Prop where
  low : Cost P (k-1) n b s f x
  full : Cost P k n b (r.ρ * s) f x

abbrev WeakQ (r : Rent) (P : Pitch) (k : ℕ) (s : Hy ℝ) (f : Hy (V 4 → E)) (x : Hy (V 4)) : Prop :=
  Quote r P k 2 0 s f x

abbrev HighQ (r : Rent) (P : Pitch) (k : ℕ) (s : Hy ℝ) (f : Hy (V 4 → E)) (x : Hy (V 4)) : Prop :=
  Quote r P k 3 1 s f x

namespace Quote

variable {r : Rent} {P : Pitch} {k n b : ℕ} {s t : Hy ℝ} {f : Hy (V 4 → E)} {x : Hy (V 4)}

lemma of_cost (hf : Cost P k n b s f x) : Quote r P k n b s f x :=
  ⟨hf.pred, hf.mono (r.inflate _)⟩

lemma of_jet (hf : AllJetAt .base s f x) (hx : ‖x‖ ≲ 1) : Quote r P k n b s f x :=
  of_cost (.of_jet hf hx)

lemma mono (hf : Quote r P k n b s f x) (h : s ≲ t) : Quote r P k n b t f x :=
  ⟨hf.low.mono h, hf.full.mono (Bound.rfl.mul h)⟩

lemma congr {g : Hy (V 4 → E)} (hf : Quote r P k n b s f x) (he : Ev (g =ᶠ[𝓝 x] f)) :
    Quote r P k n b s g x :=
  ⟨hf.low.congr he, hf.full.congr he⟩

lemma weak (hf : HighQ r P k s f x) : WeakQ r P k s f x :=
  ⟨hf.low.weak, hf.full.weak⟩

lemma pd_free (hf : HighQ r P k s f x) (i) : WeakQ r P k s (pd i f) x :=
  ⟨hf.low.pd_free i, hf.full.pd_free i⟩

lemma zero : Quote r P k n b s (fun _ => (0 : E)) x := of_cost .zero

lemma const {a : Hy E} (ha : ‖a‖ ≲ s) : Quote r P k n b s (fun _ => a) x :=
  of_cost (.const ha)

lemma add {g : Hy (V 4 → E)} (hf : Quote r P k n b s f x) (hg : Quote r P k n b s g x) :
    Quote r P k n b s (fun y => f y + g y) x :=
  ⟨hf.low.add hg.low, hf.full.add hg.full⟩

lemma sub {g : Hy (V 4 → E)} (hf : Quote r P k n b s f x) (hg : Quote r P k n b s g x) :
    Quote r P k n b s (fun y => f y - g y) x :=
  ⟨hf.low.sub hg.low, hf.full.sub hg.full⟩

lemma prodMk {g : Hy (V 4 → F)} (hf : Quote r P k n b s f x) (hg : Quote r P k n b s g x) :
    Quote r P k n b s (fun y => (f y, g y)) x :=
  ⟨hf.low.prodMk hg.low, hf.full.prodMk hg.full⟩

lemma pi {ι : Type} [Fintype ι] {f : Hy (V 4 → ι → E)}
    (h : ∀ i, Quote r P k n b s (fun y => f y i) x) :
    Quote r P k n b s f x :=
  ⟨Cost.pi fun i => (h i).low, Cost.pi fun i => (h i).full⟩

lemma component {ι : Type} [Fintype ι] {f : Hy (V 4 → ι → E)}
    (h : Quote r P k n b s f x) (i : ι) :
    Quote r P k n b s (fun y => f y i) x :=
  ⟨h.low.component i, h.full.component i⟩

lemma clm_apply {g : Hy (V 4 → E →L[ℝ] F)}
    (hg : Quote r P k n b s g x) (hf : Quote r P k n b t f x) :
    Quote r P k n b (s * t) (fun y => g y (f y)) x :=
  ⟨hg.low.clm_apply hf.low, hg.full.tame_apply hf.full hg.low hf.low
    (.of_ev_eq (.of_forall (mul_left_comm s r.ρ t)))
    (.of_ev_eq (.of_forall (mul_assoc r.ρ s t)))⟩

lemma comp {u : E → F} {a : E} (hf : Quote r P k n b 1 f x)
    (hn : Near (𝓝 a) (f x)) (hu : ContDiffAt ℝ ∞ u a) :
    Quote r P k n b 1 (fun y => u (f y)) x :=
  ⟨hf.low.tame_comp hf.low.pred .rfl hn hu, hf.full.tame_comp hf.low (r.inflate _) hn hu⟩

lemma chord {u : E → F} {a : E} {g : Hy (V 4 → E)}
    (hf : Quote r P k n b 1 f x) (hn : Near (𝓝 a) (f x))
    (hg : Quote r P k n b 1 g x) (hm : Near (𝓝 a) (g x))
    (hu : ContDiffAt ℝ ∞ u a) :
    Quote r P k n b 1 (fun y => chord u (f y, g y)) x :=
  (hf.prodMk hg).comp (hn.prodMk hm)
    (contDiffAt_chord (by simpa only [segment_same, mem_singleton_iff, forall_eq] using
      (hu.of_le (show ∞ + 1 ≤ ∞ by simp))) (by simp))

lemma chord_eq [CompleteSpace F] {u : E → F} {a : E} {g : Hy (V 4 → E)}
    (hf : Sm f x) (hn : Near (𝓝 a) (f x))
    (hg : Sm g x) (hm : Near (𝓝 a) (g x)) (hu : ContDiffAt ℝ ∞ u a) :
    Ev (∀ᶠ y in 𝓝 x, SmoothBranching.chord u (f y, g y) (f y - g y) = u (f y) - u (g y)) := by
  have h := eventually_chord_apply_sub (x := a) (y := a) (f := u) (by
    simpa only [segment_same, mem_singleton_iff, forall_eq] using
      (hu.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)))
  filter_upwards [(hn.prodMk hm).ev h.eventually_nhds, hf 0, hg 0] with _ h hf hg
  exact (hf.continuousAt.prodMk_nhds hg.continuousAt).eventually h

lemma comp_sub [CompleteSpace F] {u : E → F} {a : E} {g : Hy (V 4 → E)}
    (hf : Quote r P k n b 1 f x) (hn : Near (𝓝 a) (f x))
    (hg : Quote r P k n b 1 g x) (hm : Near (𝓝 a) (g x))
    (hd : Quote r P k n b s (fun y => f y - g y) x)
    (hu : ContDiffAt ℝ ∞ u a) :
    Quote r P k n b s (fun y => u (f y) - u (g y)) x := by
  have ht := (hf.chord hn hg hm hu).clm_apply hd
  simp only [one_mul] at ht
  exact ht.congr ((chord_eq hf.low.sm hn hg.low.sm hm hu).mono fun h => h.mono fun _ he => he.symm)

lemma of_contact {g : Hy (V 4 → E)} {D : Hy (Set (V 4))}
    (hf : Quote r P k n b s f x) (hg : Sm g x) (hx : Ev (x ∈ closure (interior D)))
    (he : Ev (∀ᶠ y in 𝓝 x, y ∈ D → g y = f y)) :
    Quote r P k n b s g x :=
  ⟨hf.low.of_contact hg hx he, hf.full.of_contact hg hx he⟩

end Quote

/-! ## Wave profiles and rates -/

namespace Chamber

def weight (c : Chamber) (i : Slot) : ℝ :=
  c.p + 0.04 * (grade i).val

lemma weight_bounds (c : Chamber) (i) :
    c.p ≤ c.weight i ∧ c.weight i ≤ c.p + 0.08 := by
  have h : ((grade i).val : ℝ) ≤ 2 := by exact_mod_cast (show (grade i).val ≤ 2 by omega)
  unfold weight
  exact ⟨le_add_of_nonneg_right (by positivity), by linarith⟩

lemma weight_incr (c : Chamber) {i j} (h : grade i < grade j) :
    c.weight i + 0.04 ≤ c.weight j := by
  have h' : ((grade i).val : ℝ) + 1 ≤ (grade j).val := by exact_mod_cast h
  unfold weight
  linarith

lemma p_min (c : Chamber) : 0.62 ≤ c.p := by cases c <;> norm_num [p]

lemma force_weight (c : Chamber) (i) : c.weight i + 0.04 ≤ c.q := by
  have h := (c.weight_bounds i).2
  cases c <;> norm_num [p, q] at * <;> linarith

end Chamber

variable {d : Hy ℝ}

lemma rpow_bounded (hd : d ≲ 1) {a : ℝ} (ha : 0 ≤ a) : d ^ a ≲ 1 := by
  obtain ⟨_, hn⟩ := hd.shadowOne
  exact (hn.map_nhds (continuousAt_id.rpow_const (Or.inr ha))).boundOne

lemma rpow_tiny (hd : d ≺ 1) {a : ℝ} (ha : 0 < a) : d ^ a ≺ 1 := by
  rw [← near_zero_iff, ← Real.zero_rpow ha.ne']
  exact (near_zero_iff.mpr hd).map_nhds (continuousAt_id.rpow_const (Or.inr ha.le))

lemma rpow_mono (hp : Ev (0 < d)) (hd : d ≲ 1) {a b : ℝ} (h : a ≤ b) :
    d ^ b ≲ d ^ a := by
  have ht := (rpow_bounded hd (sub_nonneg.mpr h)).mul (Bound.refl (d ^ a))
  simp only [one_mul] at ht
  exact (Bound.of_ev_eq (hp.mono fun hp => by rw [← Real.rpow_add hp, sub_add_cancel])).trans ht

lemma rpow_unit (hp : Ev (0 < d)) (h : d ≐ 1) (a : ℝ) : d ^ a ≐ 1 := by
  obtain ⟨x, hx, hn⟩ := h.shadowOne
  have hx' : 0 < x :=
    lt_of_le_of_ne ((Near.const _).le hn (hp.mono fun h => h.le)) hx.symm
  exact (hn.map_nhds (continuousAt_id.rpow_const (Or.inl hx))).orderOne
    (Real.rpow_pos_of_pos hx' _).ne'

/-- Cost accounting on one section. -/
structure Scale where
  c : Chamber
  d : Hy ℝ
  H : Hy ℝ
  ε : Hy ℝ
  pos : Ev (0 < d)
  sized : d ≲ 1
  trace_le : ε ≲ H

namespace Scale

variable (r : Scale)

/-- Field cost, by slot. -/
def s (i : Slot) : Hy ℝ := r.H * r.d ^ r.c.weight i

/-- Field cost ignoring grade. -/
def S : Hy ℝ := r.H * r.d ^ r.c.p

/-- Extra gain sought in the source. -/
def gain : Hy ℝ := r.d ^ (0.04:ℝ)

def cost (i : Slot) : Hy ℝ := r.s i * r.gain

/-- Scale of deviations from the flat model, used for principal coefficients. -/
def dev : Hy ℝ := r.d ^ (0.2:ℝ)

def force : Hy ℝ := r.ε * r.d ^ r.c.q

lemma dev_bound : r.dev ≲ 1 := rpow_bounded r.sized (by norm_num)
lemma gain_bound : r.gain ≲ 1 := rpow_bounded r.sized (by norm_num)

lemma s_le (i) : r.s i ≲ r.S :=
  Bound.rfl.mul (rpow_mono r.pos r.sized (r.c.weight_bounds i).1)

/-- Hypothesis entering perturbative estimates. -/
structure Thin : Prop where
  tiny : r.S ≺ 1
  bound : r.H ≲ 1

lemma thin_of_small (h : r.H ≺ 1) : r.Thin := by
  have hp : 0 ≤ r.c.p := by linarith [r.c.p_min]
  refine ⟨?_, h.bound⟩
  simpa only [S, one_mul] using h.mul_bound (rpow_bounded r.sized hp)
    (.of_forall one_ne_zero)

lemma thin_at_end (h : r.H ≲ 1) (hd : r.d ≺ 1) : r.Thin := by
  have hp : 0 < r.c.p := by linarith [r.c.p_min]
  refine ⟨?_, h⟩
  simpa only [S, one_mul] using h.mul_strict (rpow_tiny hd hp) (.of_forall one_ne_zero)

lemma Thin.S_dev {r : Scale} (h : r.Thin) : r.S ≲ r.dev := by
  have hp : 0.2 ≤ r.c.p := by linarith [r.c.p_min]
  simpa only [S, dev, one_mul] using h.bound.mul (rpow_mono r.pos r.sized hp)

lemma cost_s (i) : r.cost i ≲ r.s i := by
  simpa only [cost, mul_one] using (Bound.refl (r.s i)).mul r.gain_bound

lemma to_cost (i) : r.H * r.d ^ (r.c.weight i + 0.04) ≲ r.cost i :=
  Bound.of_ev_eq (r.pos.mono fun h => by rw [Real.rpow_add h, ← mul_assoc]; rfl)

lemma force_cost (i) : r.force ≲ r.cost i :=
  (r.trace_le.mul (rpow_mono r.pos r.sized (r.c.force_weight i))).trans (r.to_cost i)

lemma higher {i j} (h : grade i < grade j) : r.s j ≲ r.cost i :=
  ((Bound.refl r.H).mul (rpow_mono r.pos r.sized (r.c.weight_incr h))).trans (r.to_cost i)

lemma dev_S_cost (i) : r.dev * r.S ≲ r.cost i := by
  have hp : r.c.weight i + 0.04 ≤ r.c.p + 0.2 := by linarith [(r.c.weight_bounds i).2]
  refine Bound.trans ?_ (((Bound.refl r.H).mul (rpow_mono r.pos r.sized hp)).trans (r.to_cost i))
  exact Bound.of_ev_eq (r.pos.mono fun h => by rw [Real.rpow_add h, dev, S]; ring)

def inflate (R : Rent) : Scale :=
  { r with H := R.ρ * r.H, trace_le := r.trace_le.trans (R.inflate _) }

lemma s_inflate (R : Rent) (i) [UIdx] :
    (r.inflate R).s i = R.ρ * r.s i :=
  mul_assoc ..

lemma cost_inflate (R : Rent) (i) [UIdx] :
    (r.inflate R).cost i = R.ρ * r.cost i := by
  rw [cost, s_inflate, mul_assoc]
  rfl

end Scale

def compSlot (u : WField) (i : Slot) (x : V 4) := u x i

def jet (u : WField) (x : V 4) : WJet := (u x, grad u x)

namespace Model

/-- Cost decomposition by higher slots (for each output index). -/
structure Split (R : Rent) (P : Pitch) (k : ℕ) (r : Scale) (v : Hy (V 4 → WJet))
    (x : Hy (V 4)) : Prop where
  all : WeakQ R P k r.S v x
  split (i) : ∃ l : Hy (V 4 → WJet),
    WeakQ R P k r.S l x ∧ WeakQ R P k (r.cost i) (fun y => v y - l y) x ∧
    Ev (∀ y j, grade i < grade j → (l y).1 j = 0 ∧ ∀ p, (l y).2 p j = 0)

variable {R : Rent} {P : Pitch} {k : ℕ} {r : Scale} {u : Hy WField} {x : Hy (V 4)}

def cut (i : Slot) (u : WField) (x : V 4) (j : Slot) :=
  if grade i < grade j then 0 else u x j

lemma split_slots {f : Hy WField} (i : Slot)
    (hf : ∀ j, WeakQ R P k (r.s j) (compSlot f j) x) :
    WeakQ R P k r.S (cut i f) x ∧
      WeakQ R P k (r.cost i) (fun y => f y - cut i f y) x := by
  constructor
  · apply Quote.pi
    intro j
    by_cases h : grade i < grade j
    · simp only [cut, ite_eq_left h]; exact Quote.zero
    · simp only [cut, ite_eq_right h]; exact (hf j).mono (r.s_le j)
  · apply Quote.pi
    intro j
    by_cases h : grade i < grade j
    · simp only [Pi.sub_apply, cut, ite_eq_left h, sub_zero]; exact (hf j).mono (r.higher h)
    · simp only [Pi.sub_apply, cut, ite_eq_right h, sub_self]; exact Quote.zero

lemma jet_split (hu : ∀ j, HighQ R P k (r.s j) (compSlot u j) x) :
    Split R P k r (jet u) x := by
  have hS : HighQ R P k r.S u x := Quote.pi fun j => (hu j).mono (r.s_le j)
  refine ⟨hS.weak.prodMk (Quote.pi fun i => hS.pd_free i), ?_⟩
  have hd (p j) : WeakQ R P k (r.s j) (compSlot (pd p u) j) x :=
    ((hu j).pd_free p).congr
      (hS.low.sm.diff.mono fun h => h.mono fun _ h => (pd_apply h j).symm)
  intro i
  have h0 := split_slots i (fun j => (hu j).weak)
  have h1 p := split_slots i (hd p)
  refine ⟨fun y => (cut i u y, fun p => cut i (pd p u) y),
    h0.1.prodMk (Quote.pi fun p => (h1 p).1),
    h0.2.prodMk (Quote.pi fun p => (h1 p).2), ?_⟩
  exact .of_forall (fun _ j h => by simp [cut, h])

variable (M : Model E G)

def profile (q : ℝ × E × G × WJet) : WVal :=
  M.S q.1 q.2.1 q.2.2.1 q.2.2.2

lemma linear_low (hm : M.Flat) (i : Slot) (a) (v : WJet)
    (hv : ∀ j, grade i < grade j → v.1 j = 0 ∧ ∀ p, v.2 p j = 0) :
    fderiv ℝ M.profile (a, M.b0, 0, 0) (0, 0, 0, v) i = 0 := by
  let e (v : WJet) := (a, M.b0, (0 : G), v)
  have he := ((hasFDerivAt_const (𝕜 := ℝ) a (0 : WJet)).prodMk
      ((hasFDerivAt_const (𝕜 := ℝ) M.b0 (0 : WJet)).prodMk
        ((hasFDerivAt_const (𝕜 := ℝ) (0 : G) (0 : WJet)).prodMk
          (hasFDerivAt_id (𝕜 := ℝ) (0 : WJet)))))
  change HasFDerivAt e _ 0 at he
  have hc : DifferentiableAt ℝ M.profile (e 0) :=
    (M.smoothS a).differentiableAt (by simp)
  have hx := hm.2 a i v hv
  change fderiv ℝ (M.profile ∘ e) 0 v i = _ at hx
  rw [(hc.hasFDerivAt.comp _ he).fderiv] at hx
  exact hx

variable {a : Hy (V 4 → ℝ)} {b : Hy (V 4 → E)}
    {h : Hy (V 4 → G)} {v : Hy (V 4 → WJet)} {a₀ : ℝ}

lemma source_cost
    (hr : r.Thin) (hm : r.d ≺ 1 → M.Flat)
    (ha : WeakQ R P k 1 a x) (hna : Near (𝓝 a₀) (a x))
    (hb : WeakQ R P k 1 b x) (hnb : Near (𝓝 M.b0) (b x))
    (hb' : WeakQ R P k r.dev (fun y => b y - M.b0) x)
    (hh : WeakQ R P k r.force h x)
    (hv : Split R P k r v x)
    (i) :
    WeakQ R P k (r.cost i) (fun y => M.S (a y) (b y) (h y) (v y) i) x := by
  have hc := (r.cost_s i).trans (r.s_le i)
  have ht := r.force_cost i
  have hs := hr.tiny.bound
  let p : Hy (V 4 → ℝ × E × G × WJet) := fun y => (a y, b y, h y, v y)
  let q : Hy (V 4 → ℝ × E × G × WJet) := fun y => (a y, b y, 0, 0)
  let p₀ : ℝ × E × G × WJet := (a₀, M.b0, 0, 0)
  have cd : ContDiffAt ℝ ∞ M.profile p₀ := M.smoothS _
  have hh' := hh.mono (ht.trans hc)
  have hp : WeakQ R P k 1 p x :=
    ha.prodMk (hb.prodMk ((hh'.mono hs).prodMk (hv.all.mono hs)))
  have hq : WeakQ R P k 1 q x := ha.prodMk (hb.prodMk Quote.zero)
  have np : Near (𝓝 p₀) (p x) :=
    hna.prodMk (hnb.prodMk ((hh'.low.near_zero hr.tiny).prodMk (hv.all.low.near_zero hr.tiny)))
  have nq : Near (𝓝 p₀) (q x) := hna.prodMk (hnb.prodMk (Near.const _))
  let L : Hy (V 4 → _ →L[ℝ] _) := fun y => chord M.profile (p y, q y)
  have hL : WeakQ R P k 1 L x := hp.chord np hq nq cd
  obtain ⟨l, hl, hdiff, hl₀⟩ := hv.split i
  let low : Hy (V 4 → ℝ × E × G × WJet) := fun y => (0, 0, 0, l y)
  let high : Hy (V 4 → ℝ × E × G × WJet) := fun y => (0, 0, h y, v y - l y)
  have hlow : WeakQ R P k r.S low x :=
    Quote.zero.prodMk (Quote.zero.prodMk (Quote.zero.prodMk hl))
  have hhigh : WeakQ R P k (r.cost i) high x :=
    Quote.zero.prodMk (Quote.zero.prodMk ((hh.mono ht).prodMk hdiff))
  suffices hoff : WeakQ R P k (r.cost i) (fun y => L y (low y) i) x by
    have hgood := (hL.clm_apply hhigh).component i
    simp only [one_mul] at hgood
    apply (hoff.add hgood).congr
    refine (Quote.chord_eq hp.low.sm np hq.low.sm nq cd).mono fun he => he.mono fun y hy => ?_
    have e : p y - q y = low y + high y := by simp [p, q, low, high]
    have hz : M.profile (q y) = 0 := M.rest _ _
    rw [hz, sub_zero, e, map_add] at hy
    exact congrFun hy.symm i
  by_cases hd : r.d ≺ 1
  · -- Subtract the anchor chord, which gives 0 on the low slots.
    let o : Hy (V 4 → ℝ × E × G × WJet) := fun y => (a y, M.b0, 0, 0)
    have ho : WeakQ R P k 1 o x :=
      ha.prodMk (Quote.const (.const _))
    have no : Near (𝓝 p₀) (o x) := hna.prodMk (Near.const _)
    have hp' : WeakQ R P k r.dev (fun y => p y - o y) x := by
      simp only [p, o, Prod.mk_sub_mk, sub_self, sub_zero]
      exact Quote.zero.prodMk (hb'.prodMk ((hh'.mono hr.S_dev).prodMk (hv.all.mono hr.S_dev)))
    have hq' : WeakQ R P k r.dev (fun y => q y - o y) x := by
      simp only [q, o, Prod.mk_sub_mk, sub_self]
      exact Quote.zero.prodMk (hb'.prodMk Quote.zero)
    have cd' : ContDiffAt ℝ ∞ (chord M.profile) (p₀, p₀) :=
      contDiffAt_chord (by simpa) (by simp)
    have hoff := (hp.prodMk hq).comp_sub (np.prodMk nq) (ho.prodMk ho)
      (no.prodMk no) (hp'.prodMk hq') cd'
    have hbnd := ((hoff.clm_apply hlow).mono (r.dev_S_cost i)).component i
    apply hbnd.congr
    refine hl₀.mono fun h => Eventually.of_forall fun y => ?_
    have he : fderiv ℝ M.profile (o y) (low y) i = 0 :=
      M.linear_low (hm hd) _ _ _ (h y)
    dsimp only
    rw [chord_diag, sub_apply, Pi.sub_apply, he, sub_zero]
  · have hd' : 1 ≲ r.dev :=
      (rpow_unit r.pos ⟨r.sized, not_not.mp hd⟩ _).2
    exact (((hL.mono hd').clm_apply hlow).mono (r.dev_S_cost i)).component i

lemma principal_cost
    (hr : r.Thin) (hm : r.d ≺ 1 → M.Flat)
    (ha : HighQ R P k 1 a x) (hna : Near (𝓝 a₀) (a x))
    (hb : HighQ R P k 1 b x) (hnb : Near (𝓝 M.b0) (b x))
    (hb' : HighQ R P k r.dev (fun y => b y - M.b0) x)
    (hu : HighQ R P k r.S u x) :
    HighQ R P k r.dev (fun y => M.B (a y) (b y) (u y) - eta 4) x := by
  let p : Hy (V 4 → ℝ × E × WVal) := fun y => (a y, b y, u y)
  have hp : HighQ R P k 1 p x := ha.prodMk (hb.prodMk (hu.mono hr.tiny.bound))
  have np : Near (𝓝 (a₀, M.b0, 0)) (p x) :=
    hna.prodMk (hnb.prodMk (hu.low.near_zero hr.tiny))
  by_cases hd : r.d ≺ 1
  · let o : Hy (V 4 → ℝ × E × WVal) := fun y => (a y, M.b0, 0)
    have ho : HighQ R P k 1 o x := ha.prodMk (Quote.const (.const _))
    have no : Near (𝓝 (a₀, M.b0, 0)) (o x) := hna.prodMk (Near.const _)
    have hp' : HighQ R P k r.dev (fun y => p y - o y) x := by
      simp only [p, o, Prod.mk_sub_mk, sub_self, sub_zero]
      exact Quote.zero.prodMk (hb'.prodMk (hu.mono hr.S_dev))
    simpa only [p, o, (hm hd).1] using hp.comp_sub np ho no hp' (M.smoothB a₀)
  · exact ((hp.comp np (M.smoothB a₀)).sub (Quote.const (.const _))).mono
      (rpow_unit r.pos ⟨r.sized, not_not.mp hd⟩ _).2

end Model

/-- The scalar principal wave operator. -/
def box (B : BField) (f : V 4 → ℝ) (x : V 4) :=
  wavePrincipal (B x) f x

lemma cd_box {n : ℕ} {B : V 4 → Mat 4 4} {f : V 4 → ℝ} {x}
    (hb : ContDiffAt ℝ n B x) (hf : ContDiffAt ℝ (n + 1 + 1 : ℕ∞ω) f x) :
    ContDiffAt ℝ n (box B f) x := by
  have hh (i j) : ContDiffAt ℝ n (pd i (pd j f)) x :=
    (hf.pd j le_rfl).pd i le_rfl
  unfold box wavePrincipal
  fun_prop

lemma Sm.box {B : Hy BField} {f : Hy (V 4 → ℝ)} {x : Hy (V 4)}
    (hb : Sm B x) (hf : Sm f x) :
    Sm (box B f) x :=
  fun n => ((hb n).and (hf (n+1+1))).mono fun h => cd_box h.1 (by simpa using h.2)

lemma wave_slot (B : Mat 4 4) {u : WField} {x} (hu : ContDiffAt ℝ 2 u x) (i : Slot) :
    wavePrincipal B (compSlot u i) x = wavePrincipal B u x i := by
  have he j k : pd j (pd k (compSlot u i)) x = pd j (pd k u) x i :=
    pds_apply (l := [j, k]) (by simpa) i
  simp only [wavePrincipal, he, Finset.sum_apply, Pi.smul_apply]

/-- Source and coefficient bounds on the scaled solution, including for
derivatives even at the edges of the region where we use the equation. -/
theorem profile_cost {R : Rent} {P : Pitch} {k : ℕ} {r : Scale} {s : Hy (Set (V 4))}
    {u : Hy WField} {g : Hy BField} {x : Hy (V 4)}
    (hr : r.Thin)
    (hm : HasModel s u g x r.d r.force)
    (hx : Ev (x ∈ closure (interior s))) (hs : ‖x‖ ≲ 1)
    (hu : ∀ i, HighQ R P k (r.s i) (compSlot u i) x) :
    HighQ R P k r.dev (fun y => (g y)⁻¹ - eta 4) x ∧
    ∀ i, WeakQ R P k (r.cost i) (box (fun y => (g y)⁻¹) (compSlot u i)) x := by
  obtain ⟨M, flat, a, b, h, hnb, ha, hb, hh, he⟩ := hm
  have h₀ : HighQ R P k r.S u x := Quote.pi fun i => (hu i).mono (r.s_le i)
  have ha₀ : HighQ R P k 1 a x := Quote.of_jet ha hs
  obtain ⟨a₀, hna⟩ := ha₀.low.val.shadowOne_norm
  have hb' : HighQ R P k r.dev (fun y => b y - M.b0) x :=
    (Quote.of_jet hb hs).mono (rpow_mono r.pos r.sized (by norm_num))
  have hb₀ : HighQ R P k 1 b x :=
    (((hb'.mono r.dev_bound).add (Quote.const (a := M.b0) (.const _)))).congr
      (.of_forall (Eventually.of_forall fun _ => (sub_add_cancel _ _).symm))
  have high : HighQ R P k r.dev (fun y => (g y)⁻¹ - eta 4) x :=
    (M.principal_cost hr flat ha₀ hna hb₀ hnb hb' h₀).congr
      (he.mono fun h => h.mono fun _ h => congrArg (· - _) h.1)
  have sm : Sm (fun y => (g y)⁻¹) x := by
    intro m
    filter_upwards [high.low.sm m] with _ h
    simpa using (h.add (contDiffAt_const (c := eta 4)))
  refine ⟨high, fun i => ?_⟩
  have src := M.source_cost hr flat ha₀.weak hna hb₀.weak hnb hb'.weak
    (Quote.of_jet hh hs) (Model.jet_split hu) i
  apply src.of_contact (sm.box (hu i).low.sm) hx
  have cd := h₀.low.sm.germ 2
  norm_num at cd
  filter_upwards [he, cd] with _ he cd
  filter_upwards [he, cd] with y he cd
  intro hy
  exact (wave_slot _ cd i).trans (congrFun (he.2 hy) i)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.CE
