module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ChEngineDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Compact integration and kernel calculus
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-! ### Compact vector integrals -/

open scoped FastInstances

theorem compact_zero {X E : Type} [TopologicalSpace X] [R1Space X] [Zero E] {f : X → E}
    {K : Set X} (hK : IsCompact K) (hz : ∀ x ∉ K, f x = 0) :
    HasCompactSupport f :=
  .of_support_subset_isCompact hK (fun x hx => by_contra fun h => hx (hz x h))

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [FiniteDimensional ℂ E]
variable {Y : Type} [MeasureSpace Y]

theorem intV_eq_integral {f g : Y → E} (hg : Integrable g) (he : f =ᵐ[volume] g) :
    intV f = ∫ y, g y :=
  (intV_eq (hg.congr he.symm)).trans (integral_congr_ae he)

section

variable {X : Type} [MeasureSpace X] [SFinite (volume (α := X))] [SFinite (volume (α := Y))]

theorem intV_prod {f : X × Y → E} (hf : Integrable f) :
    intV f = intV (fun x => intV (fun y => f (x,y))) := by
  rw [intV_eq hf]
  change Integrable f (volume.prod volume) at hf
  exact (integral_prod f hf).trans (intV_eq_integral hf.integral_prod_left
    (hf.prod_right_ae.mono fun x h => intV_eq h)).symm

theorem intV_prod_symm {f : X × Y → E} (hf : Integrable f) :
    intV f = intV (fun y => intV (fun x => f (x,y))) := by
  rw [intV_eq hf]
  change Integrable f (volume.prod volume) at hf
  exact (integral_prod_symm f hf).trans (intV_eq_integral hf.integral_prod_right
    (hf.prod_left_ae.mono fun y h => intV_eq h)).symm

theorem intV_swap {f : X → Y → E} (hf : Integrable (Function.uncurry f)) :
    intV (fun x => intV (f x)) = intV (fun y => intV (fun x => f x y)) :=
  (intV_prod hf).symm.trans (intV_prod_symm hf)

end

section

variable [TopologicalSpace Y] [T2Space Y] [OpensMeasurableSpace Y]
  [IsLocallyFiniteMeasure (volume (α := Y))]

theorem intV_setIntegral {f : Y → E} {K : Set Y} (hK : IsCompact K)
    (hz : ∀ y ∉ K, f y = 0) (hc : ContinuousOn f K) :
    intV f = ∫ y in K, f y := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  exact intV_eq ((hc.integrableOn_compact hK).integrable_of_forall_notMem_eq_zero hz)

theorem continuous_intV {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] [SecondCountableTopology Y]
    {K : Set Y} {f : X → Y → E} (hK : IsCompact K)
    (hz : ∀ x y, y ∉ K → f x y = 0) (hc : Continuous (Function.uncurry f)) :
    Continuous (fun x => intV (f x)) :=
  (continuous_parametric_integral_of_continuous hc hK).congr fun x =>
    (intV_setIntegral hK (hz x) (hc.comp (continuous_const.prodMk continuous_id)
      |>.continuousOn)).symm

end

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [OpensMeasurableSpace Y]
  [IsLocallyFiniteMeasure (volume (α := Y))]
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {x : X} {K : Set Y} {f : X → Y → E} {n : ℕ} (hK : IsCompact K)
  (hz : ∀ᶠ z in 𝓝 x, ∀ y ∉ K, f z y = 0)
  (hc : ∀ y ∈ K, ContDiffAt ℝ n (Function.uncurry f) (x,y))
include hK hz hc

theorem eventEq_intV :
    (fun z => intV (f z)) =ᶠ[𝓝 x] fun z => ∫ y in K, f z y := by
  have he : ∀ᶠ z in 𝓝 x, ∀ y ∈ K, ContDiffAt ℝ n (Function.uncurry f) (z,y) :=
    hK.eventually_forall_of_forall_eventually fun y hy => (hc y hy).eventually (by simp)
  filter_upwards [he, hz] with z he hz
  exact intV_setIntegral hK hz (fun y hy =>
    ((he y hy).continuousAt.comp (continuousAt_const.prodMk continuousAt_id))
      |>.continuousWithinAt)

theorem contDiffAt_intV : ContDiffAt ℝ n (fun z => intV (f z)) x :=
  (contDiffAt_setIntegral_compact hK hc (by simp)).congr_of_eventuallyEq
    (eventEq_intV hK hz hc)

theorem iteratedFDeriv_intV :
    iteratedFDeriv ℝ n (fun z => intV (f z)) x =
      ∫ y in K, iteratedFDeriv ℝ n (fun z => f z y) x :=
  ((eventEq_intV hK hz hc).iteratedFDeriv ℝ n).self_of_nhds.trans
    (iteratedFDeriv_setIntegral_compact hK hc)

end

namespace Ch
open scoped Extensions.Matrix

open EAlg
open scoped Matrix Real Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

section

variable {α : Type} [MeasureSpace α]

theorem mul_intV (A : Mtx) (f : α → Mtx) :
    A * intV f = intV (fun z => A * f z) :=
  map_intV (LinearMap.mulLeft ℂ A) f

theorem intV_mul (f : α → Mtx) (A : Mtx) :
    intV f * A = intV (fun z => f z * A) :=
  map_intV (LinearMap.mulRight ℂ A) f

theorem mulVec_intV (A : Mtx) (f : α → Ten ℂ) :
    A *ᵥ intV f = intV (fun z => A *ᵥ f z) :=
  map_intV (Matrix.mulVecLin A) f

theorem intV_mulVec (f : α → Mtx) (v : Ten ℂ) :
    intV f *ᵥ v = intV (fun z => f z *ᵥ v) :=
  map_intV ((Matrix.mulVecBilin ℂ ℂ).flip v) f

end

@[expose] section

abbrev VecFld := V 3 → Ten ℂ

namespace SpK

/-! ### Sending a wave -/

variable (A B : SpK)

/-- Kernel action. -/
def send (K : SpK) : VecFld →ₗ[ℂ] VecFld where
  toFun f x := intV (fun y => K x y *ᵥ f y)
  map_add' _ _ := by
    funext x
    simp only [Pi.add_apply, Matrix.mulVec_add, intV_add]
  map_smul' _ _ := by
    funext x
    simp only [Pi.smul_apply, Matrix.mulVec_smul, intV_smul, RingHom.id_apply]

theorem send_apply (f : VecFld) (x : V 3) :
    A.send f x = intV (fun y => A x y *ᵥ f y) := rfl

theorem add_send : send (A+B) = A.send + B.send := by
  refine LinearMap.ext fun f => funext fun x => ?_
  simp only [send_apply, LinearMap.add_apply, Pi.add_apply, Matrix.add_mulVec, intV_add]

theorem smul_send (c : ℂ) : send (c • A) = c • A.send := by
  refine LinearMap.ext fun f => funext fun x => ?_
  simp only [send_apply, LinearMap.smul_apply, Pi.smul_apply, Matrix.smul_mulVec, intV_smul]

def sendLin : SpK →ₗ[ℂ] VecFld →ₗ[ℂ] VecFld where
  toFun := send
  map_add' := add_send
  map_smul' c A := smul_send A c

theorem sum_send {ι : Type} (s : Finset ι) (K : ι → SpK) :
    send (∑ i ∈ s, K i) = ∑ i ∈ s, (K i).send :=
  map_sum sendLin K s

theorem send_zero_at (f : VecFld) (x : V 3) (h : ∀ y, A x y = 0) :
    A.send f x = 0 := by
  simp only [send_apply, h, Matrix.zero_mulVec, intV_zero]

/-! ### Nice kernels -/

/-- Support set used for the spatial cutoffs. -/
def disk : Set (V 3) := Metric.closedBall 0 0.5

theorem mem_disk {x : V 3} : x ∈ disk ↔ ‖x‖ ≤ 0.5 := by
  rw [disk, Metric.mem_closedBall, dist_zero_right]

theorem compact_disk : IsCompact disk := isCompact_closedBall ..

/-- A continuous kernel supported in disk × disk. -/
structure Nice (K : SpK) : Prop where
  continuous : Continuous (Function.uncurry K)
  left {x y : V 3} : x ∉ disk → K x y = 0
  right {x y : V 3} : y ∉ disk → K x y = 0

namespace Nice

variable {A B} (hA : Nice A) (hB : Nice B)

theorem zero : Nice 0 :=
  ⟨continuous_const, fun _ => rfl, fun _ => rfl⟩

include hA

theorem ct {X : Type} [TopologicalSpace X] {f g : X → V 3}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => A (f x) (g x)) :=
  hA.continuous.comp (hf.prodMk hg)

theorem support {x y : V 3} (h : A x y ≠ 0) : x ∈ disk ∧ y ∈ disk :=
  ⟨by_contra (mt hA.left h), by_contra (mt hA.right h)⟩

theorem outside {x y : V 3} (h : (x,y) ∉ disk ×ˢ disk) : A x y = 0 :=
  by_contra fun ha => h (hA.support ha)

theorem compact : HasCompactSupport (Function.uncurry A) :=
  compact_zero (compact_disk.prod compact_disk) (fun _ h => hA.outside h)

theorem integrable : Integrable (Function.uncurry A) :=
  hA.continuous.integrable_of_hasCompactSupport hA.compact

theorem send_zero (f : VecFld) {x : V 3} (hx : x ∉ disk) :
    A.send f x = 0 :=
  A.send_zero_at _ _ fun _ => hA.left hx

theorem compact_send (f : VecFld) : HasCompactSupport (A.send f) :=
  compact_zero compact_disk (fun _ hx => hA.send_zero f hx)

variable {f : VecFld}

theorem continuous_send (hf : Continuous f) : Continuous (A.send f) := by
  refine continuous_intV compact_disk ?_ (hA.continuous.matrix_mulVec (hf.comp continuous_snd))
  intro x y hy
  rw [hA.right hy, Matrix.zero_mulVec]

theorem send_eq (hf : Continuous f) (x : V 3) :
    A.send f x = ∫ y, A x y *ᵥ f y := by
  refine intV_eq (((hA.ct continuous_const continuous_id').matrix_mulVec hf)
    |>.integrable_of_hasCompactSupport (compact_zero compact_disk ?_))
  intro y hy
  rw [hA.right hy, Matrix.zero_mulVec]

include hB

theorem add : Nice (A+B) where
  continuous := hA.continuous.add hB.continuous
  left hx := by simp only [Pi.add_apply, hA.left hx, hB.left hx, add_zero]
  right hy := by simp only [Pi.add_apply, hA.right hy, hB.right hy, add_zero]

theorem sub : Nice (A-B) where
  continuous := hA.continuous.sub hB.continuous
  left hx := by simp only [Pi.sub_apply, hA.left hx, hB.left hx, sub_zero]
  right hy := by simp only [Pi.sub_apply, hA.right hy, hB.right hy, sub_zero]

theorem comp_eq (x y : V 3) :
    A.comp B x y = ∫ z, A x z * B z y := by
  refine intV_eq (((hA.ct continuous_const continuous_id').matrix_mul
    (hB.ct continuous_id' continuous_const)).integrable_of_hasCompactSupport
    (compact_zero compact_disk ?_))
  intro z hz
  rw [hA.right hz, zero_mul]

theorem comp : Nice (A.comp B) where
  continuous := by
    refine continuous_intV (f := fun (p : V 3 × V 3) z => A p.1 z * B z p.2) compact_disk ?_
      ((hA.ct continuous_fst.fst continuous_snd).matrix_mul
        (hB.ct continuous_snd continuous_fst.snd))
    intro p z hz
    rw [hA.right hz, zero_mul]
  left hx := by simp only [comp_apply, hA.left hx, zero_mul, intV_zero]
  right hy := by simp only [comp_apply, hB.right hy, mul_zero, intV_zero]

theorem send_comp (hf : Continuous f) : (A.comp B).send f = A.send (B.send f) := by
  funext x
  simp only [send_apply, comp_apply, intV_mulVec, mulVec_intV, Matrix.mulVec_mulVec]
  refine (intV_swap (((hA.ct continuous_const continuous_fst).matrix_mul
    hB.continuous |>.matrix_mulVec (hf.comp continuous_snd))
    |>.integrable_of_hasCompactSupport
      (compact_zero (compact_disk.prod compact_disk) ?_))).symm
  intro p hp
  change (A x p.1 * B p.1 p.2) *ᵥ _ = 0
  rw [hB.outside hp, mul_zero, Matrix.zero_mulVec]

theorem comp_assoc {C : SpK} (hC : Nice C) :
    (A.comp B).comp C = A.comp (B.comp C) := by
  funext x y
  simp only [comp_apply, intV_mul, mul_intV, mul_assoc]
  refine (intV_swap (((hA.ct continuous_const continuous_fst).matrix_mul
    (hB.continuous.matrix_mul (hC.ct continuous_snd continuous_const)))
    |>.integrable_of_hasCompactSupport
      (compact_zero (compact_disk.prod compact_disk) ?_))).symm
  intro p hp
  change A x p.1 * (B p.1 p.2 * C p.2 y) = 0
  rw [hB.outside hp, zero_mul, mul_zero]

end Nice

theorem Nice.sum {ι : Type} {s : Finset ι} {K : ι → SpK} (h : ∀ i ∈ s, Nice (K i)) :
    Nice (∑ i ∈ s, K i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Nice.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-! ### Associative stacking -/

/-- Induction on a non-empty stack of kernels with upper index bounded by `n`. -/
theorem stack_induction {i n : ℕ} {K : ℕ → SpK} (P : ℕ → SpK → Prop)
    (base : i < n → P (i+1) (K i))
    (succ : ∀ j, i < j → j < n → P j (stack K i j) →
      P (j+1) ((K j).comp (stack K i j)))
    (hin : i < n) :
    P n (stack K i n) := by
  suffices ∀ j, i < j → j ≤ n → P j (stack K i j) from this n hin le_rfl
  intro j hij
  induction j, hij using Nat.le_induction with
  | base => intro _; rw [stack_one]; exact base hin
  | succ j hij ih =>
    intro hj
    rw [stack_succ _ hij]
    exact succ j hij hj (ih (Nat.le_of_succ_le hj))

variable {K : ℕ → SpK} {i j n : ℕ}

theorem Nice.stack (h : ∀ k ∈ Finset.Ico i n, Nice (K k)) :
    Nice (stack K i n) := by
  rcases le_or_gt n i with he|he
  · rw [stack_zero _ he]; exact Nice.zero
  refine stack_induction (fun _ => Nice)
    (fun hi => h i (Finset.mem_Ico.mpr ⟨le_rfl, hi⟩)) ?_ he
  exact fun j hij hj ih => (h j (Finset.mem_Ico.mpr ⟨hij.le, hj⟩)).comp ih

theorem stack_join (h : ∀ k ∈ Finset.Ico i n, Nice (K k)) (hj : i < j) (hn : j < n) :
    stack K i n = (stack K j n).comp (stack K i j) := by
  have good {a b : ℕ} (ha : i ≤ a) (hb : b ≤ n) : Nice (stack K a b) :=
    .stack fun k hk => h k (Finset.Ico_subset_Ico ha hb hk)
  refine stack_induction (fun b B => stack K i b = B.comp (stack K i j))
    (fun _ => stack_succ _ hj) ?_ hn
  intro b hjb hb ih
  rw [stack_succ K (hj.trans hjb), ih]
  exact ((h b (Finset.mem_Ico.mpr ⟨(hj.trans hjb).le, hb⟩)).comp_assoc
    (good hj.le hb.le) (good le_rfl hn.le)).symm

end SpK

namespace Sym

/-- Niceness through the chain. -/
def Nice (F : Sym) (M : Masks) (imp : Bool) (G : Grid) : Prop :=
  ∀ i ∈ G.steps, (F.step M imp G i).Nice

namespace Nice

variable {F : Sym} {M : Masks} {imp : Bool} {G : Grid} (h : F.Nice M imp G)
include h

theorem chain : (F.chain M imp G).Nice :=
  SpK.Nice.stack h

theorem sub {i j : ℕ} (hi : G.lo ≤ i) (hj : j ≤ G.hi) :
    F.Nice M (G.pulse imp i) (G.sub i j) := by
  intro k hk
  rw [step_sub _ _ _ _ _ _ hi _ hk]
  exact h k (G.sub_steps_mono _ _ hi hj hk)

theorem join {i : ℕ} (hi : G.lo < i) (hj : i < G.hi) :
    F.chain M imp G =
      (F.chain M false (G.sub i G.hi)).comp (F.chain M imp (G.sub G.lo i)) := by
  rw [← G.pulse_other imp i hi.ne', chain_sub _ _ _ _ _ _ hi.le]
  exact SpK.stack_join h hi hj

theorem first (hlen : G.lo+1 < G.hi) :
    F.chain M imp G =
      (F.chain M false (G.sub (G.lo+1) G.hi)).comp
        (F.kernel (M G.lo) imp G.start (G.time (G.lo+1))) := by
  rw [h.join (Nat.lt_succ_self _) hlen, F.chain_one M imp (G.sub G.lo (G.lo+1)) rfl]
  rfl

end Nice

/-! ### The full integrand -/

def phase (F : Sym) (s t : ℝ) (x y k : V 3) : ℝ :=
  F.S s t x k - y ⬝ᵥ k

variable (F : Sym) (m : Band) (imp : Bool) (s t : ℝ) (x y k : V 3)

def paint : Mtx :=
  (F.χ x * F.χ y / (2 * π)^3) • m s t x k • F.a imp s t x k

def pic : Mtx :=
  Micro.cis (F.phase s t x y k) • F.paint m imp s t x y k

theorem pic_wave :
    F.pic m imp s t x y k =
      (F.χ x * F.χ y / (2 * π)^3) • F.wave m imp s t x y k :=
  smul_comm ..

theorem kernel_pic :
    F.kernel m imp s t x y = intV (F.pic m imp s t x y) := by
  rw [kernel, ← intV_smul_real]
  exact intV_congr (fun k => (F.pic_wave m imp s t x y k).symm)

theorem paint_nonzero_of_pic (h : F.pic m imp s t x y k ≠ 0) :
    F.paint m imp s t x y k ≠ 0 := by
  intro he
  exact h (by rw [pic, he, smul_zero])

theorem of_paint (h : F.paint m imp s t x y k ≠ 0) :
    F.a imp s t x k ≠ 0 ∧ m s t x k ≠ 0 ∧ F.χ x ≠ 0 ∧ F.χ y ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro he <;> apply h <;> simp [paint, he]

end Sym

/-! ### Aperture change -/

namespace SpK

/-- Intertwine through the interior steps. -/
private theorem stack_intertwine (A B : ℕ → SpK) (c : V 3 → ℝ) {l n : ℕ} (hlen : l < n)
    (h : ∀ i, l ≤ i → i < n → ∀ x y, c x • A i x y = c y • B i x y) :
    ∀ x y, c x • stack A l n x y = c y • stack B l n x y := by
  refine stack_induction (fun j a => ∀ x y, c x • a x y = c y • stack B l j x y)
    ?_ ?_ hlen
  · intro hn x y
    rw [stack_one, h l le_rfl hn]
  · intro j hj hn ih x y
    rw [stack_succ B hj, comp_apply, comp_apply, ← intV_smul_real, ← intV_smul_real]
    refine intV_congr fun z => ?_
    rw [← smul_mul_assoc, h j hj.le hn, smul_mul_assoc, ← mul_smul_comm, ih, mul_smul_comm]

theorem stack_transfer (A B : ℕ → SpK) (c : V 3 → ℝ) (l n : ℕ)
    (h : ∀ i, l ≤ i → i+1 < n → ∀ x y, c x • A i x y = c y • B i x y)
    (hfinal : ∀ i, l ≤ i → i+1 = n → ∀ x y, A i x y = c x • c y • B i x y)
    (x y : V 3) :
    stack A l n x y = c x • c y • stack B l n x y := by
  rcases le_or_gt n l with he|he
  · simp only [stack_zero _ he, Pi.zero_apply, smul_zero]
  obtain _|n := n
  · omega
  rcases eq_or_ne n l with rfl|hne
  · rw [stack_one, stack_one, hfinal _ le_rfl rfl]
  have hn : l < n := by omega
  rw [stack_succ A hn, stack_succ B hn, comp_apply, comp_apply,
    ← intV_smul_real, ← intV_smul_real]
  refine intV_congr fun z => ?_
  rw [hfinal n hn.le rfl, smul_mul_assoc, smul_mul_assoc, ← mul_smul_comm (c z),
    stack_intertwine A B c hn (fun i hi hj => h i hi (Nat.succ_lt_succ hj)),
    mul_smul_comm]

end SpK

namespace Masks

/-- Charge two aperture factors at each intermediate slice. -/
def charges (M : Masks) (G : Grid) (c : V 3 → ℝ) : Masks := fun i =>
  if i+1 < G.hi then fun s t x k => (c x)^2 * M i s t x k else M i

end Masks

namespace Sym

variable (F F' : Sym) (M N : Masks) (imp : Bool) (G : Grid) (c : V 3 → ℝ)

theorem chain_transfer
    (h : ∀ i ∈ G.steps, ∀ x y, F.step M imp G i x y = c x • c y • F'.step N imp G i x y)
    (x y : V 3) :
    F.chain M imp G x y =
      c x • c y • F'.chain (N.charges G c) imp G x y := by
  refine SpK.stack_transfer _ _ _ _ _ ?_ ?_ _ _
  · intro i hi hj x y
    have e : F'.step (N.charges G c) imp G i x y = (c x)^2 • F'.step N imp G i x y := by
      exact F'.kernel_factor _ _ _ _ _ _ _ _ (fun _ k _ => by rw [Masks.charges, ite_eq_left hj])
    rw [h i (G.mem_steps.mpr ⟨hi, hj.le⟩), e, ← mul_smul, ← sq, smul_comm]
  · intro i hi hj x y
    rw [h i (G.mem_steps.mpr ⟨hi, hj.le⟩), step, step, Masks.charges,
      ite_eq_right (not_lt.mpr hj.ge)]

theorem send_transfer
    (h : ∀ i ∈ G.steps, ∀ x y, F.step M imp G i x y = c x • c y • F'.step N imp G i x y)
    (f : VecFld) (x : V 3) :
    (F.chain M imp G).send f x =
      c x • (F'.chain (N.charges G c) imp G).send (fun y => c y • f y) x := by
  rw [SpK.send_apply, SpK.send_apply, ← intV_smul_real]
  refine intV_congr fun y => ?_
  rw [F.chain_transfer F' M N imp G c h, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.mulVec_smul]

end Sym

end

end Ch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
