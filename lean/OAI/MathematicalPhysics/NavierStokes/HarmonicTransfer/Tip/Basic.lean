module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Definition
public import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Integral
import OAI.Analysis.AsymptoticField.Derivative


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public section
namespace HarmonicTransfer.Tip

open Analysis.AsymptoticField Set Metric
open scoped FastCol Topology

variable [Scale]

/-! ## The finite-order test algebra -/

namespace Short

variable {k : ℕ} {A B : ℝ}

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {U : Set X} {f g : X → Y}

theorem mono (h : Short k U f A) (le : A ≤ B) : Short k U f B :=
  ⟨h.isOpen, h.reg, h.nonneg.trans le, fun hx vs hk hv => (h.bound hx vs hk hv).trans le⟩

theorem truncate {l : ℕ} (h : Short k U f A) (hk : l ≤ k) : Short l U f A :=
  ⟨h.isOpen, h.reg, h.nonneg, fun hx vs hl => h.bound hx vs (hl.trans hk)⟩

theorem pred (h : Short (k + 1) U f A) : Short k U f A := h.truncate (by omega)

theorem norm_le (h : Short k U f A) {x : X} (hx : x ∈ U) : ‖f x‖ ≤ A :=
  h.bound hx [] (by simp) (by simp)

theorem regAt (h : Short k U f A) {x : X} (hx : x ∈ U) : RegularAt f x :=
  h.reg.regAt (h.isOpen.mem_nhds hx)

theorem congr (h : Short k U f A) (e : EqOn g f U) : Short k U g A where
  isOpen := h.isOpen
  reg := h.reg.congr e
  nonneg := h.nonneg
  bound hx vs hk hv := by
    rw [cds_congr_nhds (e.eventuallyEq_of_mem (h.isOpen.mem_nhds hx))]
    exact h.bound hx vs hk hv

theorem deriv (h : Short (k + 1) U f A) {v : X} (hv : ‖v‖ ≤ 1) :
    Short k U (dirDerivWithin univ v f) A where
  isOpen := h.isOpen
  reg := h.reg.cds_univ h.isOpen [v]
  nonneg := h.nonneg
  bound hx vs hk hb := by
    rw [← cds_singleton, ← cds_append]
    apply h.bound hx _ (by simpa)
    simp only [List.mem_append, List.mem_singleton]
    rintro w (hw | rfl)
    · exact hb w hw
    · exact hv

theorem intro (ho : IsOpen U) (hr : RegularOn f U) (hA : 0 ≤ A)
    (val : ∀ x ∈ U, ‖f x‖ ≤ A)
    (hd : ∀ j, k = j + 1 → ∀ v, ‖v‖ ≤ 1 → Short j U (dirDerivWithin univ v f) A) :
    Short k U f A where
  isOpen := ho
  reg := hr
  nonneg := hA
  bound hx vs hk hv := by
    cases vs using List.reverseRecOn with
    | nil => exact val _ hx
    | append_singleton ws v =>
      simp only [List.length_append, List.length_singleton] at hk
      rw [cds_append]
      apply (hd (k - 1) (by omega) v (hv v (by simp))).bound hx ws (by omega)
      exact fun w hw => hv w (List.mem_append_left _ hw)

theorem apply {d : ℕ} {f : X → Fin d → Y} (h : Short k U f A) (i : Fin d) :
    Short k U (fun x => f x i) A where
  isOpen := h.isOpen
  reg := h.reg.apply i
  nonneg := h.nonneg
  bound hx vs hk hv := by
    rw [(h.regAt hx).cdr.cds_apply]
    exact (norm_le_pi_norm _ i).trans (h.bound hx vs hk hv)

theorem of_cjet (ho : IsOpen U) (hr : RegularOn f U) (hA : 0 ≤ A)
    (h : ∀ x ∈ U, JetBound (closedBall 0 1) f x A) : Short k U f A :=
  ⟨ho, hr, hA, fun hx vs _ hv => (h _ hx).bound vs
    (fun v hvm => mem_closedBall_zero_iff.mpr (hv v hvm))⟩

theorem const (ho : IsOpen U) (y : Y) : Short k U (fun _ => y) ‖y‖ :=
  of_cjet ho (.const _) (norm_nonneg _) fun _ _ => .const _

theorem of_cjet_radius {r : ℝ} (ho : IsOpen U) (hr : RegularOn f U) (hA : 0 ≤ A)
    (hr₀ : 0 < r) (hr₁ : r ≤ 1)
    (h : ∀ x ∈ U, JetBound (closedBall 0 r) f x A) : Short k U f (A / r ^ k) where
  isOpen := ho
  reg := hr
  nonneg := by positivity
  bound hx vs hk hv := by
    obtain ⟨c, hc⟩ := exists_norm_col_eq hr₀
    apply (le_div_iff₀' (pow_pos hr₀ _)).mpr
    have le := pow_le_pow_of_le_one hr₀.le hr₁ hk
    apply (mul_le_mul_of_nonneg_right le (norm_nonneg _)).trans
    rw [← hc]
    refine (h _ hx).scaled_bound c _ fun v hvm => ?_
    rw [mem_closedBall_zero_iff, norm_smul, hc]
    exact mul_le_of_le_one_right hr₀.le (hv v hvm)

variable [ModelVectorSpace Y Y₀]

theorem add (h : Short k U f A) (h' : Short k U g B) :
    Short k U (fun x => f x + g x) (max A B) where
  isOpen := h.isOpen
  reg := h.reg.add h'.reg
  nonneg := h.nonneg.trans (le_max_left ..)
  bound hx vs hk hv := by
    rw [(h.regAt hx).cdr.cds_add (h'.regAt hx).cdr]
    have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
    exact um_add ((h.bound hx vs hk hv).trans (le_max_left ..))
      ((h'.bound hx vs hk hv).trans (le_max_right ..))

theorem sum {ι : Type*} {s : Finset ι} {f : ι → X → Y}
    (ho : IsOpen U) (hA : 0 ≤ A) (h : ∀ i ∈ s, Short k U (f i) A) :
    Short k U (fun x => ∑ i ∈ s, f i x) A := by
  simp only [← Finset.sum_apply]
  exact Finset.sum_induction _ (fun g => Short k U g A)
    (fun _ _ u v => (u.add v).mono (max_le le_rfl le_rfl))
    ((const ho 0).mono (norm_zero.trans_le hA))
    h

theorem smul {a : X → 𝓡} (h : Short k U a A) (hf : Short k U f B) :
    Short k U (fun x => a x • f x) (A * B) := by
  induction k using Nat.strong_induction_on generalizing a f with
  | h k ih =>
    refine intro h.isOpen (h.reg.smul hf.reg) (mul_nonneg h.nonneg hf.nonneg) ?_ ?_
    · intro x hx
      exact norm_smul_le_of_le (h.norm_le hx) (hf.norm_le hx)
    rintro j rfl v hv
    have hs := (ih j (by omega) (h.deriv hv) hf.pred).add (ih j (by omega) h.pred (hf.deriv hv))
    exact (hs.mono (max_le le_rfl le_rfl)).congr
      fun x hx => (h.regAt hx).cdr.dirDerivWithin_smul (hf.regAt hx).cdr _

theorem mul {a b : X → 𝓡} (h : Short k U a A) (h' : Short k U b B) :
    Short k U (fun x => a x * b x) (A * B) := h.smul h'

theorem neg (h : Short k U f A) : Short k U (fun x => -f x) A := by
  simpa using (const h.isOpen (-1 : 𝓡)).smul h

theorem sub (h : Short k U f A) (h' : Short k U g B) :
    Short k U (fun x => f x - g x) (max A B) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

variable {d : ℕ} {V : Set (AsymptoticVector d)}
  {u : X → AsymptoticVector d} {v : X} {F : AsymptoticVector d → Y}

omit [ModelVectorSpace Y Y₀] in
theorem dirDerivWithin_comp {x : X} (hf : RegularAt F (u x)) (hu : RegularAt u x) (v : X) :
    dirDerivWithin univ v (fun y => F (u y)) x =
      ∑ i, dirDerivWithin univ v u x i • dirDerivWithin univ (asymptoticUnitVec i) F (u x) := by
  rw [hf.cdr.dirDerivWithin_after hu.cdr]
  exact dirDerivWithin_eq_sum_asymptoticUnitVec ..

private theorem comp_d_aux (ho : IsOpen U) (hf : RegularOn F V) (hV : IsOpen V)
    (hu : RegularOn u U) (hm : MapsTo u U V)
    (hd : Short k U (dirDerivWithin univ v u) B) (hA : 0 ≤ A)
    (h : ∀ i, Short k U (fun x => dirDerivWithin univ (asymptoticUnitVec i) F (u x)) A) :
    Short k U (dirDerivWithin univ v (fun x => F (u x))) (B * A) := by
  apply (sum (s := Finset.univ) ho (mul_nonneg hd.nonneg hA)
    (fun i _ => (hd.apply i).smul (h i))).congr
  exact fun x hx => dirDerivWithin_comp (hf.regAt (hV.mem_nhds (hm hx))) (hu.regAt (ho.mem_nhds hx)) _

theorem comp (h : Short k V F A) (hu : Short k U u 1)
    (hm : MapsTo u U V) : Short k U (fun x => F (u x)) A := by
  induction k using Nat.strong_induction_on generalizing F with
  | h k ih =>
    refine intro hu.isOpen (h.reg.comp hu.reg hm) h.nonneg (fun x hx => h.norm_le (hm hx)) ?_
    rintro j rfl v hv
    rw [← one_mul A]
    exact comp_d_aux hu.isOpen h.reg h.isOpen hu.reg hm (hu.deriv hv) h.nonneg
      (fun i => ih j (by omega) (h.deriv (norm_asymptoticUnitVec i |>.le)) hu.pred)

theorem deriv_comp (h : Short (k + 1) V F A) (hu : Short k U u 1)
    (hm : MapsTo u U V) (hd : Short k U (dirDerivWithin univ v u) B) :
    Short k U (dirDerivWithin univ v (fun x => F (u x))) (B * A) :=
  comp_d_aux hu.isOpen h.reg h.isOpen hu.reg hm hd h.nonneg
    fun i => (h.deriv (norm_asymptoticUnitVec i |>.le)).comp hu hm

/-- Intro for a one-dimensional domain. -/
theorem intro_speed {W : Set 𝓡} {γ : 𝓡 → Y} (ho : IsOpen W) (hr : RegularOn γ W)
    (val : ∀ t ∈ W, ‖γ t‖ ≤ A) (hd : Short k W (dirDerivWithin univ 1 γ) A) :
    Short (k + 1) W γ A := by
  apply intro ho hr hd.nonneg val
  intro j hj v hv
  obtain rfl : k = j := by omega
  apply (((const ho v).smul hd).mono (mul_le_of_le_one_left hd.nonneg hv)).congr
  exact fun t _ => by dsimp only; rw [← dirDerivWithin_smul_dir, smul_eq_mul, mul_one]

end Short

/-! ## Basic weak transfers -/

namespace Weak

variable {n m : AsymptoticVector3} {A B h : ℝ}

theorem interval_sub : uIcc (0 : 𝓡) 1 ⊆ (closedBall 0 1) :=
  fun _ ht => mem_closedBall_zero_iff.mpr ((dc_norm_step ht).trans_eq norm_one)

theorem Curve.short {γ : 𝓡 → AsymptoticVector3} (hc : Curve n γ h) : Short 3 (closedBall 0 1) γ 1 :=
  .intro_speed hc.speed.isOpen hc.reg (fun _ ht => (mem_ball_zero_iff.mp (hc.maps ht)).le)
    (hc.speed.mono hc.small.le)

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {f g : AsymptoticVector3 → Y}

theorem mono (hf : Weak n f A) (le : A ≤ B) : Weak n f B where
  reg := hf.reg
  nonneg := hf.nonneg.trans le
  test hc hp := (hf.test hc hp).trans <|
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left le hp.nonneg) (sq_nonneg _)

/-- Nominal propagation. The condition is on transversality only; in
particular the backward map `φ` may be very contracting tangentially. -/
theorem comp (hf : Weak n f A) {φ : AsymptoticVector3 → AsymptoticVector3} (hs : Short 3 small φ 1)
    (hm : MapsTo φ small small)
    (ht : ∀ x ∈ small, ∀ v r, ‖v‖ ≤ r → r ≤ ‖m ⬝ᵥ v‖ → r ≤ ‖n ⬝ᵥ dirDerivWithin univ v φ x‖) :
    Weak m (fun x => f (φ x)) A where
  reg := hf.reg.comp hs.reg hm
  nonneg := hf.nonneg
  test {γ h _ _} hc hp := by
    refine hf.test (γ := fun t => φ (γ t)) (h := h) ?_ hp
    refine ⟨hc.pos, hc.small, hm.comp hc.maps, hs.reg.comp hc.reg hc.maps, ?_, ?_⟩
    · simpa only [mul_one] using hs.deriv_comp hc.short.pred hc.maps hc.speed
    · intro t ht'
      rw [(hs.regAt (hc.maps ht')).cdr.dirDerivWithin_after (hc.short.regAt ht').cdr]
      exact ht _ (hc.maps ht') _ _ (hc.speed.norm_le ht') (hc.transverse ht')

theorem Test.mul {k : ℕ} {ψ a : 𝓡 → 𝓡} (h : Test k ψ A) (ha : Short k (closedBall 0 1) a B) :
    Test k (fun t => ψ t * a t) (A * B) :=
  ⟨h.toShort.mul ha,
    h.left.mono (fun _ e => mul_eq_zero_of_left e _),
    h.right.mono (fun _ e => mul_eq_zero_of_left e _)⟩

theorem test_deriv {k : ℕ} {f : 𝓡 → 𝓡} {a b : 𝓡}
    (hf : Short (k + 1) (closedBall 0 1) f A)
    (ha : ∀ᶠ t in 𝓝 0, f t = a) (hb : ∀ᶠ t in 𝓝 1, f t = b) :
    Test k (dirDerivWithin univ 1 f) A :=
  have h {x c : 𝓡} (e : ∀ᶠ t in 𝓝 x, f t = c) : ∀ᶠ t in 𝓝 x, dirDerivWithin univ 1 f t = 0 :=
    e.eventually_nhds.mono fun _ h =>
      (dirDerivWithin_congr_near (g := fun _ => c) h 1).trans (dirDerivWithin_const ..)
  ⟨hf.deriv norm_one.le, h ha, h hb⟩

theorem congr (hf : Weak n f A) (e : EqOn g f small) : Weak n g A where
  reg := hf.reg.congr e
  nonneg := hf.nonneg
  test hc hp := by
    refine le_trans ?_ (hf.test hc hp)
    refine le_of_eq (congrArg _ (intervalIntegral_congr ?_))
    exact fun t ht => congrArg _ (e (hc.maps (interval_sub ht)))

variable [ModelVectorSpace Y Y₀]

theorem ni_test {γ : 𝓡 → AsymptoticVector3} {ψ : 𝓡 → 𝓡} (hf : RegularOn f small)
    (hc : Curve n γ h) (hp : Test 2 ψ B) :
    NearlyInternalOn (fun t => ψ t • f (γ t)) (uIcc 0 1) :=
  (hp.reg.smul (hf.comp hc.reg hc.maps)).ni.mono interval_sub

theorem intervalIntegral_le {f : 𝓡 → Y} (hf : NearlyInternalOn f (uIcc 0 1))
    (h : ∀ t ∈ (closedBall 0 1), ‖f t‖ ≤ A) :
    ‖intervalIntegral 0 1 f‖ ≤ A :=
  norm_intervalIntegral_le_unit hf (fun t ht => h t (interval_sub ht))

theorem of_sup (hf : RegularOn f small) (ha : ∀ x ∈ small, ‖f x‖ ≤ A) : Weak n f A where
  reg := hf
  nonneg := (norm_nonneg _).trans (ha 0 (by simp [small]))
  test hc hp := by
    apply intervalIntegral_le (ni_test hf hc hp)
    intro t ht
    apply (le_div_iff₀ (pow_pos hc.pos _)).mpr
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hc.pos.le hc.small.le)).trans
      (norm_smul_le_of_le (hp.toShort.norm_le ht) (ha _ (hc.maps ht)))

theorem zero (ha : 0 ≤ A) : Weak n (fun _ => (0 : Y)) A :=
  of_sup (RegularOn.const _) fun _ _ => (norm_zero).trans_le ha

theorem smul (hf : Weak n f A) {a : AsymptoticVector3 → 𝓡} (ha : Short 2 small a B) :
    Weak n (fun x => a x • f x) (B * A) where
  reg := ha.reg.smul hf.reg
  nonneg := mul_nonneg ha.nonneg hf.nonneg
  test hc hp := by
    have hr := hf.test hc (hp.mul (ha.comp hc.short.pred hc.maps))
    simpa only [mul_assoc, mul_smul] using hr

theorem neg (hf : Weak n f A) : Weak n (fun x => - f x) A := by
  simpa using hf.smul (Short.const isOpen_ball (-1))

theorem add (hf : Weak n f A) (hg : Weak n g A) : Weak n (fun x => f x + g x) A where
  reg := hf.reg.add hg.reg
  nonneg := hf.nonneg
  test hc hp := by
    simp only [smul_add, intervalIntegral_add (ni_test hf.reg hc hp) (ni_test hg.reg hc hp)]
    have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
    exact um_add (hf.test hc hp) (hg.test hc hp)

theorem sub (hf : Weak n f A) (hg : Weak n g A) : Weak n (fun x => f x - g x) A := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem sum {ι : Type*} {s : Finset ι} {f : ι → AsymptoticVector3 → Y}
    (hA : 0 ≤ A) (hf : ∀ i ∈ s, Weak n (f i) A) : Weak n (fun x => ∑ i ∈ s, f i x) A := by
  simp only [← Finset.sum_apply]
  exact Finset.sum_induction _ (fun g => Weak n g A) (fun _ _ => add) (zero hA) hf

private theorem test_apply {f : AsymptoticVector3 → AsymptoticVector3} (hf : RegularOn f small)
    {γ : 𝓡 → AsymptoticVector3} (hc : Curve n γ h) {ψ : 𝓡 → 𝓡} (hp : Test 2 ψ B) (i : Fin 3) :
    intervalIntegral 0 1 (fun t => ψ t • f (γ t)) i =
      intervalIntegral 0 1 (fun t => ψ t • f (γ t) i) :=
  (intervalIntegral_clm (ni_test hf hc hp) (.proj i)).symm

theorem pi {f : AsymptoticVector3 → AsymptoticVector3}
    (h : ∀ i, Weak n (fun x => f x i) A) : Weak n f A := by
  have hf : RegularOn f small := .pi (fun i => (h i).reg)
  have ha := (h 0).nonneg
  refine ⟨hf, ha, fun hc hp => ?_⟩
  rw [pi_norm_le_iff_of_nonneg (div_nonneg (mul_nonneg hp.nonneg ha) (sq_nonneg _))]
  intro i
  rw [test_apply hf hc hp]
  exact (h i).test hc hp

theorem apply {f : AsymptoticVector3 → AsymptoticVector3} (hf : Weak n f A) (i : Fin 3) :
    Weak n (fun x => f x i) A where
  reg := hf.reg.apply i
  nonneg := hf.nonneg
  test hc hp := by
    rw [← test_apply hf.reg hc hp]
    exact (norm_le_pi_norm _ i).trans (hf.test hc hp)

omit [ModelVectorSpace Y Y₀] in
theorem of_forall_lt (hA : 0 ≤ A) (hf : ∀ B, A < B → Weak n f B) : Weak n f A where
  reg := (hf (A + 1) (lt_add_one _)).reg
  nonneg := hA
  test hc hp :=
    ge_of_tendsto
      ((continuousWithinAt_const.mul continuousWithinAt_id).div_const _ (s := Ioi A))
      (eventually_nhdsWithin_of_forall fun B hB => (hf B hB).test hc hp)

theorem of_approx (hf : RegularOn f small)
    (h : ∀ ε : ℝ, 0 < ε → ∃ g, Weak n g A ∧ ∀ x ∈ small, ‖f x - g x‖ ≤ ε) :
    Weak n f A := by
  have hA := (h 1 zero_lt_one).choose_spec.1.nonneg
  refine of_forall_lt hA fun B hB => ?_
  obtain ⟨g, hg, hs⟩ := h B (hA.trans_lt hB)
  simpa using (of_sup (hf.sub hg.reg) hs).add (hg.mono hB.le)

theorem integrate {a b : 𝓡} {F : 𝓡 → AsymptoticVector3 → Y}
    (hr : RegularOn (fun x => intervalIntegral a b (fun t => F t x)) small)
    (hn : NearlyInternalOn (fun p : 𝓡 × AsymptoticVector3 => F p.1 p.2) (uIcc a b ×ˢ small))
    (h : ∀ t ∈ uIcc a b, Weak n (F t) A) :
    Weak n (fun x => intervalIntegral a b (fun t => F t x)) (‖b - a‖ * A) where
  reg := hr
  nonneg := mul_nonneg (norm_nonneg _) (h _ left_mem_uIcc).nonneg
  test {γ l B ψ} hc hp := by
    let g t s := ψ t • F s (γ t)
    have hg : NearlyInternalOn (fun p : 𝓡 × 𝓡 => g p.1 p.2) (uIcc 0 1 ×ˢ uIcc a b) :=
      (hp.reg.ni.comp NearlyInternalOn.id.fst (fun _ h => interval_sub h.1)).smul
        (hn.comp (NearlyInternalOn.id.snd.prod
          (hc.reg.ni.comp NearlyInternalOn.id.fst (fun _ h => interval_sub h.1)))
          (fun _ h => ⟨h.2, hc.maps (interval_sub h.1)⟩))
    have e : intervalIntegral 0 1 (fun t => ψ t • intervalIntegral a b (fun s => F s (γ t))) =
        intervalIntegral 0 1 (fun t => intervalIntegral a b (g t)) :=
      intervalIntegral_congr fun t ht => (intervalIntegral_smul
        (hn.comp (NearlyInternalOn.id.prod (NearlyInternalOn.const (γ t)))
          (fun _ hs => ⟨hs, hc.maps (interval_sub ht)⟩)) _).symm
    rw [e, intervalIntegral_swap hg]
    rw [mul_left_comm B, mul_div_assoc]
    exact norm_intervalIntegral_le
      (NearlyInternalOn.intervalIntegral_const
        (hg.comp (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst) (fun _ h => ⟨h.2, h.1⟩)))
      (fun s hs => (h s hs).test hc hp)

end Weak

end HarmonicTransfer.Tip

end

end OAI.MathematicalPhysics.NavierStokes
