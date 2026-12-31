module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.ModelFieldAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.EM.ModelFieldGain
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Rose.At
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothAt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Flux on the characteristic cone

Finish `FieldAPI`, using normal form of the Maxwell symbol and visible slots in an adapted
frame. Subtract an exact radiation before doing any perturbation
estimates; an uncontrolled block need not be small. A dimension-four
Weyl identity in double forms gives a short proof of uniqueness from
the remaining slots, letting us control the whole residual.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.EM

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

noncomputable section

section
open SmoothBranching.Extensions
open scoped SmoothAt TensorRing.Gen Ultra.Grow

open _root_.Set _root_.Filter Ultra _root_.Matrix
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

set_option maxHeartbeats 20000

local notation "I" => Fin 4
local notation "η" => eta 4

theorem ηη (i j : I) :
    ∑ k, η i k * η k j = if i = j then 1 else 0 := by
  simpa only [Matrix.mul_apply, Matrix.one_apply] using congrArg (fun m => m i j) (eta_mul_eta 4)

theorem trace_zero (W : I → I → I → I → I → ℝ)
    (hl : ∀ i j a b c, W i j a b c = -W j i a b c)
    (hr : ∀ i j a b c, W i j a b c = -W i j b a c)
    (hs : ∀ i j a b c, W i j a b c = W i j b c a)
    (ht : ∀ j b c, ∑ a, ∑ i, η a i * W i j a b c = 0)
    (i j a b c : I) : W i j a b c = 0 := by
  let R := fun i j a b c => ∑ x, ∑ y, η i x * η j y * W x y a b c
  have hz : ∀ i j a b c, R i j a b c = 0 := by
    apply DoubleForm.trace_free_23 <;> intros <;> dsimp only [R]
    · tensor_ring [hl]
    · tensor_ring [hr]
    · tensor_ring [hs]
    · tensor_ring [ht]
  calc
    _ = ∑ x, ∑ y, η i x * η j y * R x y a b c := by
      dsimp only [R]
      tensor_ring [ηη]
    _ = 0 := by simp [hz]

def wedge {α : Type} (g : α → α → ℝ) (F : α → α → α → α → ℝ)
    (x i j a b c : α) : ℝ :=
  g x a * F i j b c + g x b * F i j c a + g x c * F i j a b +
  g i a * F j x b c + g i b * F j x c a + g i c * F j x a b +
  g j a * F x i b c + g j b * F x i c a + g j c * F x i a b

namespace Algebra

variable {A : T4 4}

theorem wedge_zero (ha : Algebra A) (ht : tr η A = 0) (x i j a b c : I) :
    wedge η A x i j a b c = 0 := by
  have hz (i j) : ∑ k, ∑ l, η k l * A k i l j = 0 :=
    congrArg (fun m => m i j) ht
  apply trace_zero <;> intros <;> unfold wedge
  · tensor_ring [ha.left]
  · tensor_ring [ha.right]
  · tensor_ring
  · tensor_ring [ha.left, ha.right, (isSymm_eta 4).apply, ηη, hz]

/-- Metric wedge Weyl vanishes: its trace vanishes by degree counting,
hence it vanishes by dimension. -/
theorem wedge_eval (ha : Algebra A) (ht : tr η A = 0) (x y z u v w : V 4) :
    wedge (bil η) (eval4 A) x y z u v w = 0 := by
  calc
    _ = ∑ i, ∑ j, ∑ k, ∑ a, ∑ b, ∑ c, wedge η A i j k a b c *
        (x i * y j * z k * u a * v b * w c) := by
      simp only [wedge, bil, mulVec, dotProduct, eval4]
      tensor_ring
    _ = 0 := by simp only [ha.wedge_zero ht, zero_mul, Finset.sum_const_zero]

theorem el (ha : Algebra A) (a b c d) :
    eval4 A a b c d = -eval4 A b a c d := by unfold eval4; tensor_ring [ha.left]

theorem er (ha : Algebra A) (a b c d) :
    eval4 A a b c d = -eval4 A a b d c := by unfold eval4; tensor_ring [ha.right]

theorem es (ha : Algebra A) (a b c d) :
    eval4 A a b c d = eval4 A c d a b := by unfold eval4; tensor_ring [ha.swap]

theorem ec (ha : Algebra A) (a b c d) :
    eval4 A a b c d + eval4 A a c d b + eval4 A a d b c = 0 := by
  calc
    _ = ∑ i, ∑ j, ∑ k, ∑ l, (A i j k l + A i k l j + A i l j k) *
        a i * b j * c k * d l := by unfold eval4; tensor_ring
    _ = 0 := by simp only [ha.cycle, zero_mul, Finset.sum_const_zero]

/-- Kernel test in one null direction, assuming the UN block and UU tidal
block vanish. -/
theorem kernel (ha : Algebra A) (ht : tr η A = 0) {U N : V 4}
    (uu : bil η U U = 0) (un : bil η U N = 1)
    (hd : ∀ x y, eval4 A U N x y = 0)
    (hu : ∀ x y, eval4 A U x U y = 0) (x y z) :
    eval4 A U x y z = 0 := by
  have nu : bil η N U = 1 := (bil_comm (isSymm_eta 4) N U).trans un
  have hd' (x y) : eval4 A x y U N = 0 := (ha.es ..).trans (hd ..)
  have hu' (x y) : eval4 A x U y U = 0 := by
    rw [ha.el, ha.er, hu, neg_zero, neg_zero]
  have hmix (x y) : eval4 A N x y U = 0 := by
    have hy := ha.wedge_eval ht U N x U N y
    simp only [wedge, uu, un, nu, hd, hd', hu', zero_mul, one_mul,
      mul_zero, zero_add, add_zero] at hy
    -- hy: A N x y U + A x U N y = 0; second equals first by Bianchi
    have hb := ha.ec N x y U
    rw [ha.el N U, hd, neg_zero, add_zero, ha.es N y, ha.el U x] at hb
    linear_combination hy/2 + hb/2
  have hy := ha.wedge_eval ht U N x U y z
  simp only [wedge, uu, nu, hd, hmix, hu', zero_mul, one_mul,
    mul_zero, zero_add, add_zero] at hy
  rw [ha.er N, hmix, ha.er x U U, hu'] at hy
  simp only [neg_zero, mul_zero, zero_add, add_zero] at hy
  rw [ha.el, hy, neg_zero]

theorem kernel_pair (ha : Algebra A) (ht : tr η A = 0) {U N : V 4}
    (uu : bil η U U = 0) (un : bil η U N = 1) (nn : bil η N N = 0)
    (hd : ∀ x y, eval4 A U N x y = 0)
    (hu : ∀ x y, eval4 A U x U y = 0)
    (hn : ∀ x y, eval4 A N x N y = 0) :
    A = 0 := by
  have hU := ha.kernel ht uu un hd hu
  have hN := ha.kernel ht nn ((bil_comm (isSymm_eta 4) N U).trans un)
    (fun _ _ => by rw [ha.el, hd, neg_zero]) hn
  have hl (x y z) : eval4 A x U y z = 0 := by rw [ha.el, hU, neg_zero]
  have hr (x y z) : eval4 A x y N z = 0 := (ha.es ..).trans (hN ..)
  have hs (x y z) : eval4 A x y z N = 0 := by rw [ha.er, hr, neg_zero]
  have hz (x y z w) : eval4 A x y z w = 0 := by
    simpa only [wedge, un, hU, hl, hr, hs, one_mul, mul_zero, add_zero]
      using ha.wedge_eval ht U x y N z w
  ext
  rw [← eval4_single A, hz]
  rfl

end Algebra

/-! ### Injectivity from slots -/

structure Spanning (U N : V 4) (e : Fin 3 → V 4) : Prop where
  uu : bil η U U = 0
  un : bil η U N = 1
  nn : bil η N N = 0
  ue (i) : bil η U (e i) = 0
  ne (i) : bil η N (e i) = 0
  span {f : V 4 → ℝ} : IsLinearMap ℝ f →
    f U = 0 → f N = 0 → (∀ i, f (e i) = 0) → ∀ x, f x = 0

def missing (N : V 4) (e : Fin 3 → V 4) (A : T4 4) : Mat 3 3 :=
  of fun i j => eval4 A N (e i) N (e j)

def normal (U : V 4) := η *ᵥ U

/-- Delete the νν component of Ricci. -/
def reduced (ν N : V 4) (t : Mat 4 4) : Mat 4 4 :=
  of fun i j => t i j - ν i * ν j * bil t N N

namespace Algebra

variable {U N : V 4} {e : Fin 3 → V 4} {A : T4 4}

theorem dup (ha : Algebra A) (x y z) :
    eval4 A x y z z = 0 := by
  linarith only [ha.er x y z z]

theorem tidy (ha : Algebra A) (hs : Spanning U N e) {z : V 4}
    (u : ∀ y, eval4 A z U z y = 0) (n : ∀ y, eval4 A z N z y = 0)
    (ee : ∀ i j, eval4 A z (e i) z (e j) = 0)
    (x y) : eval4 A z x z y = 0 :=
  hs.span eval4_linear2 (u y) (n y) (fun i =>
    hs.span eval4_linear4 ((ha.es ..).trans (u _)) ((ha.es ..).trans (n _)) (ee i) y) x

theorem ricci_pair (ha : Algebra A) (h : Mat 4 4) (v : V 4)
    (hv : ∀ x y, eval4 A v x v y = 0) :
    bil (tr h A) v v = 0 := by
  let δ := fun (i : I) => (Pi.single i 1 : V 4)
  calc
    _ = ∑ i, ∑ j, h i j * eval4 A v (δ i) v (δ j) := by
      simp only [bil, tr, dotProduct, mulVec, of_apply, eval4, δ, Pi.single_apply]
      tensor_ring! [ha.left, ha.right]
    _ = 0 := by simp [hv]

theorem determined (ha : Algebra A) (hs : Spanning U N e)
    (ht : reduced (normal U) N (tr η A) = 0)
    (hp : printSlots U N e A = 0)
    (hm : missing N e A = 0) :
    A = 0 := by
  have hun : eval4 A U N U N = 0 := congrArg (·.2.2.1) hp
  have hu : ∀ x, eval4 A U N U x = 0 :=
    hs.span eval4_linear4 (ha.dup ..) hun (fun i => congrArg (·.2.1 i) hp)
  have hn : ∀ x, eval4 A U N N x = 0 :=
    hs.span eval4_linear4 (by rw [ha.er, hun, neg_zero]) (ha.dup ..)
      (fun i => congrArg (·.2.2.2.2 i) hp)
  have hd (x y) : eval4 A U N x y = 0 :=
    hs.span eval4_linear3 (hu y) (hn y) (fun i =>
      hs.span eval4_linear4 (by rw [ha.er, hu, neg_zero]) (by rw [ha.er, hn, neg_zero])
        (fun j => congrArg (·.2.2.2.1 i j) hp) y) x
  have dup (x y) : eval4 A x x x y = 0 := (ha.es ..).trans (ha.dup ..)
  have hU := ha.tidy hs (dup U) hu (fun i j => congrArg (·.1 i j) hp)
  have hN := ha.tidy hs (z := N) (fun _ => by rw [ha.el, hn, neg_zero]) (dup N)
    (fun i j => congrArg (fun m => m i j) hm)
  apply ha.kernel_pair _ hs.uu hs.un hs.nn hd hU hN
  simp only [reduced, ha.ricci_pair η N hN, mul_zero, sub_zero] at ht
  exact ht

end Algebra

/-! ### Normal form modulo radiation -/

theorem normal_dot (U v : V 4) :
    normal U ⬝ᵥ v = bil η U v :=
  (dotProduct_comm ..).trans (bil_comm (isSymm_eta _) v U)

theorem polarization {U N : V 4} {e : Fin 3 → V 4} {A : T4 4}
    (hs : Spanning U N e) (ha : Algebra A) :
    ∃ S : Mat 4 4, S.IsSymm ∧ S *ᵥ U = 0 ∧
      ∀ i j, bil S (e i) (e j) = missing N e A i j := by
  let B : Mat 4 4 := of fun i j => ∑ a, ∑ b, N a * N b * A a i b j
  let P : Mat 4 4 := of fun i j => (if i = j then 1 else 0) - U i * normal N j
  have hp (x) : P *ᵥ x = x - bil η N x • U := by
    rw [← normal_dot]
    ext
    simp only [P, mulVec, dotProduct, of_apply, Pi.sub_apply, Pi.smul_apply]
    tensor_ring!
  have hu : P *ᵥ U = 0 := by rw [hp, bil_comm (isSymm_eta _), hs.un, one_smul, sub_self]
  have he (i) : P *ᵥ e i = e i := by rw [hp, hs.ne, zero_smul, sub_zero]
  have hb (x y) : bil B x y = eval4 A N x N y := by
    simp only [B, bil, dotProduct, mulVec, of_apply, eval4]
    tensor_ring
  refine ⟨pull B P, IsSymm.ext fun i j => ?_, ?_, fun i j => ?_⟩
  · rw [← bil_single (pull B P) j i, ← bil_single (pull B P) i j, bil_pull, bil_pull, hb, hb, ha.es]
  · ext; rw [← bil_single_left, bil_pull, hu, bil_zero_right]; rfl
  · rw [bil_pull, he, he, hb]; rfl

def plane (ν : V 4) (S : Mat 4 4) : T4 4 := fun i j k l =>
  ν i * ν k * S j l - ν j * ν k * S i l - ν i * ν l * S j k + ν j * ν l * S i k

theorem plane_eval (ν : V 4) (S : Mat 4 4) (a b c d : V 4) :
    eval4 (plane ν S) a b c d =
      (ν ⬝ᵥ a) * (ν ⬝ᵥ c) * bil S b d - (ν ⬝ᵥ b) * (ν ⬝ᵥ c) * bil S a d -
      (ν ⬝ᵥ a) * (ν ⬝ᵥ d) * bil S b c + (ν ⬝ᵥ b) * (ν ⬝ᵥ d) * bil S a c := by
  simp only [eval4, plane, bil, mulVec, dotProduct]
  tensor_ring

section

variable {ν U N : V 4} {h S : Mat 4 4}

theorem plane_alg (hs : S.IsSymm) : Algebra (plane ν S) := by
  constructor <;> intros <;> unfold plane <;> tensor_ring [hs.apply]

theorem plane_curl : curl (front ν (plane ν S)) = 0 := by
  ext
  simp only [curl, front, Pi.smul_apply, plane, Pi.zero_apply]
  tensor_ring

theorem plane_equations (hh : h.IsSymm) (hs : S.IsSymm)
    (hu : S *ᵥ U = 0) (hz : ν ⬝ᵥ U = 0) (ha : ∃ r : ℝ, h *ᵥ ν = r • U) :
    coDiv h (front ν (plane ν S)) = 0 ∧
    ∃ t, tr h (plane ν S) = of fun i j => ν i * ν j * t := by
  obtain ⟨r, hr⟩ := ha
  have hr' (i) : ∑ j, h i j * ν j = r * U i := congrFun hr i
  have hu' (i) : ∑ j, S i j * U j = 0 := congrFun hu i
  unfold dotProduct at hz
  constructor
  · ext
    simp only [coDiv, front, Pi.smul_apply, plane, Pi.zero_apply]
    tensor_ring! [hh.apply, hs.apply, hr', hu', hz]
  · refine ⟨∑ i, ∑ j, h i j * S i j, ?_⟩
    ext
    simp only [tr, of_apply, plane]
    tensor_ring! [hh.apply, hs.apply, hr', hu', hz]

theorem reduced_sub (q r : Mat 4 4) (hn : ν ⬝ᵥ N = 1)
    (hr : ∃ t, r = of fun i j => ν i * ν j * t) :
    reduced ν N (q-r) = reduced ν N q := by
  obtain ⟨t, rfl⟩ := hr
  ext
  simp only [reduced, bil, dotProduct, mulVec, Matrix.sub_apply, of_apply]
  unfold dotProduct at hn
  tensor_ring! [hn]

end

theorem eval_sub (A B : T4 4) (a b c d) :
    eval4 (A - B) a b c d = eval4 A a b c d - eval4 B a b c d := by
  simp only [eval4, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem eval_smul (A : T4 4) (r : ℝ) (a b c d) :
    eval4 (r • A) a b c d = r * eval4 A a b c d := by
  simp only [eval4, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem print_sub (U N : V 4) (e : Fin 3 → V 4) (A B : T4 4) :
    printSlots U N e (A-B) = printSlots U N e A - printSlots U N e B := by
  simp only [printSlots, eval_sub]; rfl

theorem print_smul (U N : V 4) (e : Fin 3 → V 4) (r : ℝ) (A : T4 4) :
    printSlots U N e (r • A) = r • printSlots U N e A := by
  simp only [printSlots, eval_smul]; rfl

/-- Remove the missing block exactly, preserving slots, flux, and reduced trace. -/
theorem remove {U N : V 4} {e : Fin 3 → V 4} {h : Mat 4 4} {A : T4 4}
    (hs : Spanning U N e) (ha : Algebra A) (hh : h.IsSymm)
    (hu : ∃ r : ℝ, h *ᵥ normal U = r • U) :
    ∃ F, Algebra F ∧ missing N e F = 0 ∧
      printSlots U N e F = printSlots U N e A ∧
      reduced (normal U) N (tr h F) = reduced (normal U) N (tr h A) ∧
      normal U ⬝ᵥ J h F = normal U ⬝ᵥ J h A := by
  obtain ⟨S, sym, su, sm⟩ := polarization hs ha
  have huu := (normal_dot ..).trans hs.uu
  obtain ⟨hd, ht⟩ := plane_equations hh sym su huu hu
  have hp : Algebra (plane (normal U) S) := plane_alg sym
  refine ⟨_, ha.sub hp, ?_, ?_, ?_, (flux_sub hh ha hp _ hd plane_curl).symm⟩
  · ext i j
    simp only [missing, of_apply, eval_sub, plane_eval, normal_dot, hs.un, hs.ue,
      zero_mul, one_mul, sub_zero, add_zero, Matrix.zero_apply]
    rw [sm]
    exact sub_self _
  · have h0 (x) : bil S U x = 0 := by rw [bil_comm sym, bil, su, dotProduct_zero]
    have hz (b c d) : eval4 (plane (normal U) S) U b c d = 0 := by
      simp [plane_eval, huu, h0]
    simp only [printSlots, eval_sub, hz, sub_zero]
  · rw [tr_sub]
    exact reduced_sub _ _ ((normal_dot ..).trans hs.un) ht

theorem tr_smul (h : Mat 4 4) (A : T4 4) (r : ℝ) :
    tr h (r • A) = r • tr h A := by
  ext
  simp only [tr, of_apply, Pi.smul_apply, Matrix.smul_apply]
  tensor_ring

theorem reduced_smul (ν N : V 4) (t : Mat 4 4) (r : ℝ) :
    reduced ν N (r • t) = r • reduced ν N t := by
  ext
  simp only [reduced, of_apply, Matrix.smul_apply, bil, mulVec, dotProduct]
  tensor_ring

theorem missing_smul (N : V 4) (e : Fin 3 → V 4) (A : T4 4) (r : ℝ) :
    missing N e (r • A) = r • missing N e A := by
  simp only [missing, eval_smul]
  rfl

/-! ### Quantitative control by the visible blocks -/

theorem nmap {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {x : Hy E} {a : E}
    (hx : Near (𝓝 a) x) (f : E → F) (hf : ContDiffAt ℝ ∞ f a) :
    Near (𝓝 (f a)) (f x) := hx.map_nhds hf.continuousAt

theorem alg_limit {F : Hy (T4 4)} {F₀ : T4 4}
    (hn : Near (𝓝 F₀) F) (ha : Ev (Algebra F)) :
    Algebra F₀ := by
  have h (i j k l) : Near (𝓝 (F₀ i j k l)) (F i j k l) :=
    nmap hn (fun A => A i j k l) (by smooth_at)
  constructor <;> intro i j k l
  · exact (h ..).eq_of_eq (h ..).neg (ha.mono fun h => h.left ..)
  · exact (h ..).eq_of_eq (h ..).neg (ha.mono fun h => h.right ..)
  · exact (h ..).eq_of_eq (h ..) (ha.mono fun h => h.swap ..)
  · exact (((h ..).add (h ..)).add (h ..)).eq_of_const (ha.mono fun h => h.cycle ..)

section

variable {U N : Hy (V 4)} {e : Hy (Fin 3 → V 4)} {h : Hy (Mat 4 4)}
  {U₀ N₀ : V 4} {e₀ : Fin 3 → V 4}

theorem reduced_near {t : Hy (Mat 4 4)} {t₀ : Mat 4 4}
    (hu : Near (𝓝 U₀) U) (hn : Near (𝓝 N₀) N) (ht : Near (𝓝 t₀) t) :
    Near (𝓝 (reduced (normal U₀) N₀ t₀)) (reduced (normal U) N t) :=
  nmap (hu.prodMk (hn.prodMk ht)) (fun p => reduced (normal p.1) p.2.1 p.2.2) (by
    unfold reduced normal bil
    smooth_at)

theorem print_near {F : Hy (T4 4)} {F₀ : T4 4}
    (hu : Near (𝓝 U₀) U) (hn : Near (𝓝 N₀) N)
    (he : Near (𝓝 e₀) e) (hf : Near (𝓝 F₀) F) :
    Near (𝓝 (printSlots U₀ N₀ e₀ F₀)) (printSlots U N e F) :=
  nmap ((hu.prodMk hn).prodMk (he.prodMk hf))
    (fun p => printSlots p.1.1 p.1.2 p.2.1 p.2.2) (by unfold printSlots eval4; smooth_at)

/-- Quantitative estimate by normalization and passage to the limit.
`t` supplied in the reduced-trace equality means we do not need to estimate
the deleted component. -/
theorem residual_bound {F : Hy (T4 4)} {s : Hy ℝ} {t : Hy (Mat 4 4)}
    (hu : Near (𝓝 U₀) U) (hn : Near (𝓝 N₀) N)
    (he : Near (𝓝 e₀) e) (hh : Near (𝓝 η) h) (hs : Spanning U₀ N₀ e₀)
    (ha : Ev (Algebra F)) (hm : Ev (missing N e F = 0))
    (hr : Ev (reduced (normal U) N (tr h F) = reduced (normal U) N t))
    (hp : ‖printSlots U N e F‖ ≲ s) (ht : ‖t‖ ≲ s) : ‖F‖ ≲ s := by
  by_contra bad
  have bad' : s ≺ ‖F‖ := bad
  let r : Hy ℝ := ‖F‖⁻¹
  have small' : r * s ≺ 1 := by unfold r; ugrow [bad']
  have unit' : Ev (‖r • F‖ = 1) := by
    unfold r
    filter_upwards [bad'.nz] with i hi
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hi]
  obtain ⟨F₀, hf⟩ := exists_near_of_norm_le (unit'.mono fun h => h.le)
  have halg := alg_limit hf (ha.mono fun h => h.smul _)
  have hnorm := hf.norm.eq_of_const unit'
  apply (norm_pos_iff.mp (hnorm.symm ▸ one_pos))
  refine halg.determined hs ?_ ?_ ?_
  · have trn := nmap (hh.prodMk hf) (fun p => tr p.1 p.2) (by unfold tr; smooth_at)
    have tn : Near (𝓝 0) (r • t) := close (by simp only [sub_zero]; vgrow [ht, small'])
    have hz : reduced (normal U₀) N₀ 0 = 0 := by
      ext; simp [reduced, bil]
    rw [← hz]
    apply (reduced_near hu hn trn).eq_of_eq (reduced_near hu hn tn)
    filter_upwards [hr] with i hi
    rw [tr_smul, reduced_smul, reduced_smul, hi]
  · apply (print_near hu hn he hf).unique
    apply close
    simp only [sub_zero, print_smul]
    vgrow [hp, small']
  · have h := nmap (hn.prodMk (he.prodMk hf)) (fun p => missing p.1 p.2.1 p.2.2)
      (by unfold missing eval4; smooth_at)
    exact h.eq_of_const (hm.mono fun h => by rw [missing_smul, h, smul_zero])

theorem normal_flux {A : Hy (T4 4)} {s : Hy ℝ}
    (hu : Near (𝓝 U₀) U) (hn : Near (𝓝 N₀) N)
    (he : Near (𝓝 e₀) e) (hh : Near (𝓝 η) h)
    (hs : Ev (Spanning U N e)) (hs₀ : Spanning U₀ N₀ e₀)
    (ha : Ev (Algebra A)) (hsym : Ev (h.IsSymm))
    (hnul : Ev (∃ r : ℝ, h *ᵥ normal U = r • U))
    (hp : ‖printSlots U N e A‖ ≲ s) (ht : ‖tr h A‖ ≲ s) :
    normal U ⬝ᵥ J h A ≲ s ^ 2 := by
  obtain ⟨F, hF⟩ := ev_exists.mp ((((hs.and ha).and hsym).and hnul).mono
    fun ⟨⟨⟨hs, ha⟩, hh⟩, hn⟩ => remove hs ha hh hn)
  have hp' : ‖printSlots U N e F‖ ≲ s :=
    Bound.trans (.of_ev_eq (hF.mono fun hf => congrArg norm hf.2.2.1)) hp
  have hb := residual_bound hu hn he hh hs₀ hF.left hF.right.left hF.right.right.right.left hp' ht
  have hν := nb (nmap hu normal (by unfold normal; smooth_at))
  exact Bound.trans (.of_ev_eq (hF.mono fun hf => hf.2.2.2.2.symm)) (bdot hν (J_b (nb hh) hb))

end

open News

/-! ### Applying on the cone -/

namespace Config

variable (p : Config) {n : V 3} {y : V 4}

theorem u_rad (hn : n ∈ sky) :
    rad (sp (p.o.U n)) = - p.o.U n 0 := by
  have h := p.valid.frame _ hn
  have e := h.uu
  rw [bil_eta, ← rad_sq] at e
  apply (sq_eq_sq₀ (rad_nonneg _) (neg_nonneg.mpr h.past.le)).mp
  rw [neg_sq]
  linarith only [e]

theorem u_rad_pos (hn : n ∈ sky) :
    0 < rad (sp (p.o.U n)) := by
  rw [p.u_rad hn]
  exact neg_pos.mpr (p.valid.frame _ hn).past

theorem u_zone (hn : n ∈ sky) : p.o.U n ∈ zone p.w :=
  ⟨p.u_rad_pos hn, by rw [p.u_rad hn, neg_neg],
    (p.valid.frame _ hn).past.le.trans (mul_pos p.inp.wall.1 (p.u_rad_pos hn)).le⟩

theorem sky_compact : IsCompact sky :=
  (isCompact_rad_le 1).of_isClosed_subset (isClosed_eq continuous_rad continuous_const)
    (fun _ h => le_of_eq h)

theorem e_cont (hn : n ∈ sky) : ContinuousAt p.o.e n := by
  have hd := p.valid.cd _ hn
  apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := ∞)
  unfold Rose.e da3 proj q
  simp only [Matrix.col, sp_tx, Matrix.vecMulVec]
  smooth_at

theorem represent (hy : y ∈ sector p.w p.cap) (hc : face (-1) y = 0) :
    ∃ n ∈ sky, ∃ d : ℝ, 0 < d ∧ y = d • p.o.U n := by
  obtain ⟨χ, maps, -, -, inv⟩ := p.valid.angle.2.2
  let n := χ (dir (sp y))
  have hn : n ∈ sky := maps (rad_dir (p.sp_ne hy))
  let d := rad (sp y) / rad (sp (p.o.U n))
  have he : d * rad (sp (p.o.U n)) = rad (sp y) :=
    div_mul_cancel₀ _ (p.u_rad_pos hn).ne'
  refine ⟨n, hn, d, div_pos hy.1.1 (p.u_rad_pos hn), ?_⟩
  have hz : dir (sp (p.o.U n)) = dir (sp y) := inv (rad_dir (p.sp_ne hy))
  have hs : sp y = sp (d • p.o.U n) := by
    calc
      _ = rad (sp y) • dir (sp y) := (rad_smul_dir _).symm
      _ = _ := by rw [← hz, ← he, mul_smul, rad_smul_dir, sp_smul]
  have ht : y 0 = (d • p.o.U n) 0 := by
    rw [p.u_rad hn] at he
    unfold face at hc
    rw [Pi.smul_apply, smul_eq_mul]
    linarith only [he, hc]
  exact (tx_sp y).symm.trans ((congrArg₂ tx ht hs).trans (tx_sp _))

theorem normal_forward {d : ℝ} (hd : 0 < d) (hn : n ∈ sky) :
    normal (p.o.U n) =
      rad (sp (p.o.U n)) • forward (-1) (unit (d • p.o.U n)) := by
  ext i
  rw [normal, eta_mulVec_apply, Pi.smul_apply, forward, unit, sp_smul, dir_smul hd]
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [p.u_rad hn]
  · simpa [smul_eq_mul, sp_apply] using (congrFun (rad_smul_dir (sp (p.o.U n))) j).symm

theorem ruled {d : ℝ} (hd : 0 < d) (hn : n ∈ sky) (he : y = d • p.o.U n)
    (hy : y ∈ sector p.w p.cap) (hc : face (-1) y = 0) :
    ∃ r : ℝ, p.h y *ᵥ normal (p.o.U n) = r • p.o.U n := by
  obtain ⟨s, hs⟩ := p.inp.ruled y hy (by unfold face at hc; linarith only [hc])
  have ei : p.h y *ᵥ p.g y *ᵥ p.o.U n = p.o.U n := by
    rw [mulVec_mulVec, Config.h, nonsing_inv_mul _ (p.inp.metric _ hy).isUnit_det, one_mulVec]
  have hf : p.g y *ᵥ p.o.U n = s • normal (p.o.U n) := by
    subst y
    rw [mulVec_smul, mulVec_smul, smul_comm s d] at hs
    exact smul_right_injective _ hd.ne' hs
  rw [hf, mulVec_smul] at ei
  have hs0 : s ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at ei
    exact (p.valid.frame _ hn).past.ne (congrFun ei.symm 0)
  exact ⟨s⁻¹, (inv_smul_smul₀ hs0 _).symm.trans (congrArg _ ei)⟩

theorem slots_res {d : ℝ} (hd : 0 < d) (hn : n ∈ sky) :
    d ^ 3 • p.o.slots n (p.A (d • p.o.U n)) =
      p.o.slots n (d ^ 3 • p.D (d • p.o.U n)) - p.c.palette n := by
  rw [← p.model.slots _ hn]
  simp only [Rose.slots, Config.A]
  rw [← print_smul, smul_sub, print_sub, p.model.homog _
    (zone_mono p.w1.le (p.u_zone hn)) _ hd]

end Config

namespace Tip
open Ultra.Extensions

variable {p : Config} {y : Hy (V 4)} {n : Hy (V 3)} {d : Hy ℝ}

theorem slots (hd : Ev (0 < d)) (hn : Ev (n ∈ sky))
    (he : Ev (y = d • p.o.U n)) (hs : d ≺ 1) :
    ‖p.o.slots n (p.A y)‖ ≲ d ^ (-2.385 : ℝ) := by
  have hz : Ev (d ^ 3 • p.o.slots n (p.A y) =
      p.o.slots n (d ^ 3 • p.D (d • p.o.U n)) - p.c.palette n) := by
    filter_upwards [hd, hn, he] with i hd hn he
    rw [he, p.slots_res hd hn]
  vgrow [hz, p.etched d n hd hs hn, hd]

theorem near_unit {x : Hy ℝ} {a : ℝ} (ha : 0 < a) (hx : Near (𝓝 a) x) :
    x ≐ 1 := by vgrow! [small hx, ha]

theorem flux_of_span
    (span : ∀ n ∈ sky, Spanning (p.o.U n) (p.o.N n) (p.o.e n)) :
    Flux p := by
  intro y t hc
  obtain ⟨n, hn⟩ := ev_exists.mp ((t.mem.and hc).mono fun h => p.represent h.1 h.2)
  obtain ⟨d, hdr⟩ := ev_exists.mp hn.right
  have hd := hdr.left
  have he := hdr.right
  have hn := hn.left
  obtain ⟨n₀, h₀, hr⟩ := Config.sky_compact.exists_near hn
  have hu := hr.map_nhds (p.valid.cd _ h₀).continuousAt
  have hg : gap y ≐ d := by
    have hgd : Ev (gap y = d * gap (p.o.U n)) := by
      filter_upwards [he, hd] with i he hd
      rw [he, gap_smul hd.le]
    have hgz := near_unit (gap_pos p.wall (p.u_zone h₀))
      (hu.map_nhds continuous_gap.continuousAt)
    ugrow [hgd, hgz]
  have ds := hg.2.trans_strict t.thin
  have hslot := slots hd hn he ds
  unfold Rose.slots at hslot
  have hnul : Ev (∃ r : ℝ, p.h y *ᵥ normal (p.o.U n) = r • p.o.U n) := by
    filter_upwards [hd, hn, he, t.mem, hc] with i hd hn he hy hc using p.ruled hd hn he hy hc
  have hf := normal_flux hu (hr.map_nhds (p.valid.cdN _ h₀).continuousAt)
    (hr.map_nhds (p.e_cont h₀)) (close t.h_small)
    (hn.mono fun h => span _ h) (span _ h₀) t.alg
    (t.mem.mono fun h => p.symm h) hnul hslot
    (t.trace.trans (by ugrow [hg, t.pos, hd, ds]))
  have hr0 := near_unit (p.u_rad_pos h₀)
    (hu.map_nhds (f := fun v => rad (sp v)) (continuous_rad.comp continuous_sp).continuousAt)
  have heq : Ev (normal (p.o.U n) ⬝ᵥ J (p.h y) (p.A y) =
      rad (sp (p.o.U n)) * (forward (-1) (unit y) ⬝ᵥ p.stress y)) := by
    filter_upwards [hd, hn, he] with i hd hn he
    rw [he, p.normal_forward hd hn, smul_dotProduct]; rfl
  ugrow [hg, t.pos, hd, hf, hr0, heq]

end Tip

/-! ### Assembly -/

private theorem span (p : Config) (n : V 3) (hn : n ∈ sky) :
    Spanning (p.o.U n) (p.o.N n) (p.o.e n) := by
  have h := p.valid.frame _ hn
  refine ⟨h.uu, h.un, h.nn, h.ue, (fun i =>
    (bil_comm (isSymm_eta _) ..).trans (h.en i)), ?_⟩
  intro f hf hu hN he v
  rw [h.expand hn v]
  simp only [hf.map_add, hf.map_sum, hf.map_smul, hu, hN, he, smul_zero,
    Finset.sum_const_zero, add_zero]

public theorem field : FieldAPI where
  gain {w cap g D L o c} hv hi he hm := by
    let p : Config := ⟨w, cap, g, D, o, c, L, hv, hi, he, hm⟩
    exact EM.gain p (Tip.flux_of_span (span p))

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.NP.Alt.EM.field

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.EM
