module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Knot.Knot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.ReadingAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Knot.Span
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TaylorTendsJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Stability of eikonal and metric jets

Jet convergence lemmas for reading marks in a chart:

* `phase_stability`: spatial trace and eikonal-type residual tending to
  zero imply full jet tends to zero;
* `metric_stability`: small Ricci defect forces flatness to the same
  accuracy under vanishing of the selected metric rows.

We use limits of sequences (or filter-indexed families); no convergence
is assumed of the higher derivatives being estimated. The application to the
logic gate is `logic`, implementing `Knot.API.logic`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Knot

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter _root_.Matrix Taylor
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {ι : Type*} {l : Filter ι} {n m : ℕ}

/-! ## Jet calculus at the origin -/

public section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Jet convergence at the origin. -/
abbrev AtZero (n : ℕ) (l : Filter ι) (f : ι → E → F) (f₀ : E → F) :=
  TendsJet n l f (fun _ => 0) f₀ 0

/-- Jet convergence to zero there. -/
abbrev Vanish (n : ℕ) (l : Filter ι) (f : ι → E → F) :=
  AtZero n l f (fun _ => 0)

variable {p q : ℕ} {A : ι → E → Mat p q} {A₀ : E → Mat p q}

lemma jet_entry (h : AtZero n l A A₀) (j k) :
    AtZero n l (fun i x => A i x j k) (fun x => A₀ x j k) :=
  h.post (contDiffAt_id.matrix_elem j k)

lemma jet_matrix
    (h : ∀ j k, AtZero n l (fun i x => A i x j k) (fun x => A₀ x j k)) :
    AtZero n l A A₀ :=
  TendsJet.pi fun j => TendsJet.pi (h j)

lemma jet_mulVec {u : ι → E → V q} {u₀}
    (h : AtZero n l A A₀) (hu : AtZero n l u u₀) :
    AtZero n l (fun i x => A i x *ᵥ u i x) (fun x => A₀ x *ᵥ u₀ x) :=
  (h.prodMk hu).post (contDiffAt_fst.matrix_mulVec contDiffAt_snd)

lemma jet_grad {u : ι → V p → F} {u₀}
    (h : AtZero n l u u₀) (hm : m + 1 ≤ n) :
    AtZero m l (fun i => grad (u i)) (grad u₀) :=
  TendsJet.pi fun j => h.pd_right j hm

lemma jet_matrix_inv {A : ι → E → Mat p p} {A₀}
    (h : AtZero n l A A₀) (hd : (A₀ 0).det ≠ 0) :
    AtZero n l (fun i x => (A i x)⁻¹) (fun x => (A₀ x)⁻¹) :=
  h.post (contDiffAt_id.matrix_inv hd)

variable {f g : ι → E → F}

lemma van_add (hf : Vanish n l f) (hg : Vanish n l g) :
    Vanish n l (fun i x => f i x + g i x) := by
  simpa only [add_zero] using hf.add hg

lemma van_sub (hf : Vanish n l f) (hg : Vanish n l g) :
    Vanish n l (fun i x => f i x - g i x) := by
  simpa only [sub_zero] using hf.sub hg

lemma van_sum {α : Type*} {u : α → ι → E → F} {s : Finset α}
    (h : ∀ a ∈ s, Vanish n l (u a)) : Vanish n l (fun i x => ∑ a ∈ s, u a i x) := by
  simpa only [Finset.sum_const_zero] using TendsJet.sum h

lemma van_pd {u : ι → V p → F} (h : Vanish n l u) (j : Fin p)
    (hm : m + 1 ≤ n) : Vanish m l (fun i => pd j (u i)) := by
  have e : pd j (fun _ => (0 : F)) = fun _ => 0 := by funext; simp [pd]
  simpa only [e] using h.pd_right j hm

lemma van_mul_left {u v : ι → E → ℝ} {u₀}
    (hu : AtZero n l u u₀) (hv : Vanish n l v) :
    Vanish n l (fun i x => u i x * v i x) := by
  simpa only [mul_zero] using hu.mul hv

lemma van_coeff {u : ι → V p → F} (hu : Vanish n l u) (s : DKey p) (hs : s.card ≤ n) :
    Tendsto (fun i => coeff (u i) s) l (𝓝 0) := by
  simpa only [coeff_zero] using hu.tendsto_coeff hs

lemma van_of_coeff {u : ι → V p → F}
    (hu : ∀ᶠ i in l, ContDiffAt ℝ n (u i) 0)
    (h : ∀ s : DKey p, s.card ≤ n → Tendsto (fun i => coeff (u i) s) l (𝓝 0)) :
    Vanish n l u := by
  exact TendsJet.of_coeff hu contDiffAt_const fun s hs => by rw [coeff_zero]; exact h s hs

lemma van_congr (hf : Vanish n l f)
    (h : ∀ᶠ i in l, f i =ᶠ[𝓝 0] g i) : Vanish n l g :=
  hf.congr h (EventuallyEq.refl _ _)

end

variable {p : ℕ}

public lemma jet_matmul {A D : ι → V p → Mat p p} {A₀ D₀}
    (ha : AtZero n l A A₀) (hd : AtZero n l D D₀) :
    AtZero n l (fun i x => A i x * D i x) (fun x => A₀ x * D₀ x) :=
  jet_matrix fun a d => TendsJet.sum (s := Finset.univ)
    (fun k _ => (jet_entry ha a k).mul (jet_entry hd k d))

public lemma van_pull {A D : ι → V p → Mat p p} {D₀}
    (ha : Vanish n l A) (hd : AtZero n l D D₀) :
    Vanish n l (fun i x => pull (A i x) (D i x)) := by
  have ht : AtZero n l (fun i x => (D i x)ᵀ) (fun x => (D₀ x)ᵀ) :=
    jet_matrix fun a d => jet_entry hd d a
  simpa only [pull, mul_zero, zero_mul] using jet_matmul (jet_matmul ht ha) hd

public lemma van_bil {A : ι → V p → Mat p p} {u : ι → V p → V p} {u₀}
    (ha : Vanish n l A) (hu : AtZero n l u u₀) :
    Vanish n l (fun i x => bil (A i x) (u i x) (u i x)) := by
  have hb := jet_mulVec ha hu
  simp only [zero_mulVec] at hb
  exact van_sum (s := Finset.univ) fun k _ => van_mul_left (hu.apply k) (hb.apply k)

lemma null_multiset {α : Type*} (s : Multiset α) (a : ι → α → ℝ)
    (ha : ∀ j ∈ s, Tendsto (fun i => a i j) l (𝓝 0))
    {u : ι → ℝ} (he : ∀ᶠ i in l, u i = (s.map (a i)).sum) :
    Tendsto u l (𝓝 0) := by
  have := tendsto_multiset_sum s ha
  rw [Multiset.map_const', Multiset.sum_replicate, smul_zero] at this
  exact this.congr' (he.mono fun _ h => h.symm)

/-- At order n in the product all splits of derivatives use orders
strictly below n, except where one factor is merely evaluated. -/
lemma product_gain {f g : ι → V p → ℝ} {f₀}
    (hf : AtZero (n - 1) l f f₀) (hg : Vanish (n - 1) l g)
    (hcf : ∀ᶠ i in l, ContDiffAt ℝ n (f i) 0) (hcg : ∀ᶠ i in l, ContDiffAt ℝ n (g i) 0)
    (hf0 : ∀ᶠ i in l, f i 0 = 0)
    (ha : (∀ᶠ i in l, g i 0 = 0) ∨ AtZero n l f f₀) :
    Vanish n l (fun i x => f i x * g i x) := by
  refine van_of_coeff ((hcf.and hcg).mono fun i h => h.1.mul h.2) fun s hs => ?_
  have key (a b : DKey p) (h : a.card + b.card ≤ n) :
      Tendsto (fun i => coeff (f i) a * coeff (g i) b) l (𝓝 0) := by
    rcases eq_or_ne a 0 with rfl|na
    · exact tendsto_const_nhds.congr' (hf0.mono fun i hi => by simp only [coeff_empty, hi, zero_mul])
    have hp := Multiset.card_pos.mpr na
    have tg := van_coeff hg b (by omega)
    rcases ha with hz|ht
    · rcases eq_or_ne b 0 with rfl|nb
      · exact tendsto_const_nhds.congr' (hz.mono fun i hi => by simp only [coeff_empty, hi, mul_zero])
      have := Multiset.card_pos.mpr nb
      simpa only [mul_zero] using (hf.tendsto_coeff (s := a) (by omega)).mul tg
    · simpa only [mul_zero] using (ht.tendsto_coeff (s := a) (by omega)).mul tg
  exact null_multiset s.antidiagonal (fun i p => coeff (f i) p.1 * coeff (g i) p.2)
    (fun p hp => key _ _ (by rw [← Multiset.card_add, Multiset.mem_antidiagonal.mp hp]; exact hs))
    ((hcf.and hcg).mono fun i h =>
      coeff_mul (h.1.of_le (Nat.cast_le.mpr hs)) (h.2.of_le (Nat.cast_le.mpr hs)))

/-! ## Phase stability -/

lemma coeff_trace (s : DKey p) {u : V (p+1) → ℝ} (hu : ContDiffAt ℝ s.card u 0) :
    coeff (fun x => u (tx 0 x)) s = coeff u (s.map Fin.succ) := by
  induction s using Multiset.induction_on generalizing u with
  | empty => simp
  | cons j s ih =>
    rw [Multiset.card_cons, Nat.cast_add, Nat.cast_one] at hu
    have ht : ContDiffAt ℝ (s.card + 1) (tx 0 : V p → _) 0 :=
      contDiffAt_const.tx contDiffAt_id
    have htu : ContDiffAt ℝ (s.card + 1) (u ∘ tx 0) 0 :=
      ContDiffAt.comp 0 (by rwa [tx_zero_zero]) ht
    have e : pd j (u ∘ tx 0) =ᶠ[𝓝 0] fun x => pd j.succ u (tx 0 x) := by
      have hc := ht.continuousAt.tendsto
      rw [tx_zero_zero] at hc
      exact (hc.eventually (hu.eventually (by simp))).mono fun _ hx =>
        pd_tx_right (hx.differentiableAt (by simp)) j
    change coeff (u ∘ tx 0) _ = _
    rw [← coeff_pd j htu, coeff_congr e, ih (hu.pd _ le_rfl), coeff_pd, Multiset.map_cons]
    rwa [Multiset.card_map]

lemma of_spatial {s : DKey (p+1)} (h : 0 ∉ s) :
    ∃ t : DKey p, t.map Fin.succ = s := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, rfl⟩
  | cons i s ih =>
    rw [Multiset.mem_cons, not_or] at h
    obtain ⟨t,rfl⟩ := ih h.2
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (Ne.symm h.1)
    exact ⟨j ::ₘ t, by rw [Multiset.map_cons]⟩

lemma coeff_transport (s : DKey p) {u : V p → ℝ}
    (hu : ContDiffAt ℝ (s.card + 1) u 0) (v : V p) :
    coeff (fun x => v ⬝ᵥ grad u x) s = ∑ j, v j * coeff u (j ::ₘ s) := by
  rw [show (fun x => v ⬝ᵥ grad u x) = (fun x => ∑ j, v j • pd j u x) from rfl,
    coeff_sum (f := fun j x => v j • pd j u x)
      (fun j _ => (contDiffAt_const (c := v j)).smul (hu.pd j le_rfl))]
  exact Finset.sum_congr rfl fun j _ => by rw [coeff_const_smul, coeff_pd j hu]; rfl

/-- Augment the spatial trace by one transverse derivative. Solve on
coefficients, successively in the number of time derivatives. -/
lemma transport {u : ι → V (p+1) → ℝ} {v : ι → V (p+1)} {v₀}
    (hc : ∀ᶠ i in l, ContDiffAt ℝ n (u i) 0)
    (hs : Vanish n l (fun i x => u i (tx 0 x)))
    (hv : Tendsto v l (𝓝 v₀)) (ht : v₀ 0 ≠ 0)
    (hd : Vanish (n-1) l (fun i x => v i ⬝ᵥ grad (u i) x)) :
    Vanish n l u := by
  refine van_of_coeff hc fun s h => ?_
  induction hk : s.count 0 using Nat.strong_induction_on generalizing s with
  | h k ih =>
    by_cases hz : 0 ∈ s
    swap
    · obtain ⟨t,rfl⟩ := of_spatial hz
      rw [Multiset.card_map] at h
      exact (van_coeff hs t h).congr' (hc.mono fun _ hi =>
        coeff_trace t (hi.of_le (Nat.cast_le.mpr h)))
    obtain ⟨s,rfl⟩ := Multiset.exists_cons_of_mem hz
    rw [Multiset.card_cons] at h
    have hv' := tendsto_pi_nhds.mp hv
    have ts (j : Fin p) :
        Tendsto (fun i => v i j.succ * coeff (u i) (j.succ ::ₘ s)) l (𝓝 0) := by
      have hk' : (j.succ ::ₘ s).count 0 < k := by rw [← hk]; simp [Ne.symm j.succ_ne_zero]
      have hm := ih _ hk' (j.succ ::ₘ s) (by rwa [Multiset.card_cons]) rfl
      simpa only [mul_zero] using (hv' j.succ).mul hm
    have ta := ((van_coeff hd s (by omega)).sub
      (tendsto_finsetSum Finset.univ (fun j _ => ts j))).div (hv' 0) ht
    rw [Finset.sum_const_zero, sub_zero, zero_div] at ta
    refine ta.congr' ?_
    filter_upwards [hc, (hv' 0).eventually (eventually_ne_nhds ht)] with i hi hne
    simp only [Pi.div_apply]
    rw [coeff_transport s (hi.of_le (by exact_mod_cast h)), Fin.sum_univ_succ,
      add_sub_cancel_right, mul_div_cancel_left₀ _ hne]

/-- Semilinear stability. Only need convergence on spatial slice of the
unknown, plus vanishing initial gradient to freeze the top-order
transport direction at each step. -/
public lemma phase_stability {u : ι → V (p+1) → ℝ} {c : ι → V (p+1) → V (p+1)} {c₀}
    {A : ι → V (p+1) → Mat (p+1) (p+1)} {A₀}
    (hu : ∀ᶠ i in l, ContDiffAt ℝ n (u i) 0)
    (hs : Vanish n l (fun i x => u i (tx 0 x)))
    (hz : ∀ᶠ i in l, grad (u i) 0 = 0)
    (hc : AtZero (n-1) l c c₀) (ht : c₀ 0 0 ≠ 0) (ha : AtZero (n-1) l A A₀)
    (he : Vanish (n-1) l (fun i x => (c i x + A i x *ᵥ grad (u i) x) ⬝ᵥ grad (u i) x)) :
    Vanish n l u := by
  induction n with
  | zero =>
    exact TendsJet.zero (by simpa only [tx_zero_zero] using hs.tendsto)
      (by simpa only [Nat.cast_zero] using hu) contDiffAt_const
  | succ n ih =>
    rw [Nat.add_sub_cancel] at hc ha he
    refine transport hu hs hc.tendsto ht ?_
    rw [Nat.add_sub_cancel]
    let q := fun i => grad (u i)
    have dq : ∀ᶠ i in l, ContDiffAt ℝ n (q i) 0 :=
      hu.mono fun i h => contDiffAt_pi.mpr fun j => h.pd j (by simp)
    have hm := Nat.sub_le n 1
    have tq : Vanish (n-1) l q := by
      rcases eq_or_ne n 0 with rfl|hne
      · exact TendsJet.zero (tendsto_const_nhds.congr' (hz.mono fun _ h => h.symm))
          (by simpa only [Nat.cast_zero] using dq) contDiffAt_const
      · have h := ih (hu.mono fun _ h => h.of_le (by simp)) (hs.of_le (Nat.le_succ n))
          (hc.of_le hm) (ha.of_le hm) (he.of_le hm)
        exact TendsJet.pi fun j => van_pd h j (by omega)
    let b := fun i x => (c i x + A i x *ᵥ q i x) - c i 0
    have tb := ((hc.of_le hm).add (jet_mulVec (ha.of_le hm) tq)).sub
      (TendsJet.const hc.tendsto)
    have db : ∀ᶠ i in l, ContDiffAt ℝ n (b i) 0 := by
      filter_upwards [hc.eventually_cd, ha.eventually_cd, dq] with i h₁ h₂ h₃
      exact (h₁.add (h₂.matrix_mulVec h₃)).sub contDiffAt_const
    have zp : Vanish n l (fun i x => b i x ⬝ᵥ q i x) := by
      refine van_sum (u := fun j i x => b i x j * q i x j) fun j _ =>
        product_gain (tb.apply j) (tq.apply j)
          (db.mono fun _ h => contDiffAt_pi.mp h j) (dq.mono fun _ h => contDiffAt_pi.mp h j)
          (hz.mono fun i hi => by simp [b, q, hi])
          (.inl (hz.mono fun _ h => congrFun h j))
    refine van_congr (van_sub he zp) (Eventually.of_forall fun _ => Eventually.of_forall fun _ => ?_)
    simp only [b, q, sub_dotProduct, sub_sub_cancel]

/-! ## Metric stability -/

open Bichar Coord Radial

namespace Stable

/-- Twice the connection with first index lowered. -/
def low (h : Pair4) (a b c : Fin 4) (x : V 4) : ℝ :=
  pd b (h c a) x + pd c (h b a) x - pd a (h b c) x

/-- Twice linearized Christoffel. -/
def lin (h : Pair4) (a b c : Fin 4) (x : V 4) : ℝ :=
  sgn a * low h a b c x

section

variable {x : V 4} {h : Pair4}

lemma cd_low {k : ℕ∞ω} (hh : ∀ a b, ContDiffAt ℝ (k+1) (h a b) x) (a b c) :
    ContDiffAt ℝ k (low h a b c) x :=
  (((hh _ _).pd b le_rfl).add ((hh _ _).pd c le_rfl)).sub ((hh _ _).pd a le_rfl)

lemma lin_form (h : Pair4) (a b c x) :
    lin h a b c x = ∑ d, eta 4 a d * low h d b c x := by
  rw [Finset.sum_eq_single a]
  · rfl
  · intro d _ hd; rw [eta, diagonal_apply_ne _ (Ne.symm hd), zero_mul]
  · simp

lemma pd_lin (hh : ∀ a b, ContDiffAt ℝ 2 (h a b) x) (j a b c) :
    pd j (lin h a b c) x = sgn a *
      (pd j (pd b (h c a)) x + pd j (pd c (h b a)) x - pd j (pd a (h b c)) x) := by
  have hd j a b : DifferentiableAt ℝ (pd j (h a b)) x :=
    ((hh a b).pd (m := 1) j le_rfl).differentiableAt one_ne_zero
  unfold lin low
  rw [pd_const_mul, pd_fun_sub ((hd _ _ _).fun_add (hd _ _ _)) (hd _ _ _),
    pd_fun_add (hd _ _ _) (hd _ _ _)]

lemma curvature_lin (hh : ∀ a b, ContDiffAt ℝ 2 (h a b) x)
    (hs : ∀ a b, h a b =ᶠ[𝓝 x] h b a) (i j) :
    curvature h i j x = ∑ k, (pd k (lin h k i j) x - pd i (lin h k k j) x) := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pd_lin hh, pd_lin hh, (((hs k j).pd k).pd i).eq_of_nhds,
    pd_comm (hh i k) k j, pd_comm (hh j k) k i, pd_comm (hh k k) i j, ← mul_sub]
  congr 1
  abel

end

/-- Deviation from Minkowski divided by `t`. -/
def error (g : Met) (t : ℝ) : Pair4 :=
  fun a b x => t⁻¹ * (g x a b - eta 4 a b)

def gamma (g : Met) (t : ℝ) (a b c : Fin 4) (x : V 4) : ℝ :=
  (2 * t⁻¹) * christ g x a b c

def remainder (g : Met) (t : ℝ) (a b c : Fin 4) (x : V 4) : ℝ :=
  lin (error g t) a b c x - gamma g t a b c x

def quad (g : Met) (t : ℝ) (i j k : Fin 4) (x : V 4) : ℝ :=
  ∑ a, (christ g x k k a * gamma g t a i j x - christ g x k i a * gamma g t a k j x)

section

variable {g : Met} {x : V 4} {k : ℕ∞ω}

lemma error_cd (hg : IsMetricAt k g x) (t a b) :
    ContDiffAt ℝ k (error g t a b) x :=
  contDiffAt_const.mul ((hg.contDiffAt.matrix_elem _ _).sub contDiffAt_const)

lemma error_symm (hg : IsMetricAt k g x) (t a b) :
    error g t a b =ᶠ[𝓝 x] error g t b a := by
  filter_upwards [hg.eventually_isSymm] with y hy
  rw [error, error, hy.apply, (isSymm_eta _).apply]

lemma pd_error (hg : DifferentiableAt ℝ g x) (t j a b) :
    pd j (error g t a b) x = t⁻¹ * pd j g x a b := by
  unfold error
  rw [pd_const_mul, pd_fun_sub (hg.matrix_elem a b) (differentiableAt_const _),
    pd_matrix_elem hg, pd_const, sub_zero]

lemma gamma_eq (hg : DifferentiableAt ℝ g x) (t a b c) :
    gamma g t a b c x =
      ∑ d, (g x)⁻¹ a d * low (error g t) d b c x := by
  rw [gamma, christ, ← mul_assoc, show 2 * t⁻¹ * 2⁻¹ = t⁻¹ by ring, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [low, pd_error hg, pd_error hg, pd_error hg, ← mul_add, ← mul_sub, mul_left_comm]

lemma remainder_eq (hg : DifferentiableAt ℝ g x) (t a b c) :
    remainder g t a b c x =
      ∑ d, (eta 4 a d - (g x)⁻¹ a d) * low (error g t) d b c x := by
  simp only [remainder, gamma_eq hg, lin_form, sub_mul, Finset.sum_sub_distrib]

lemma pd_remainder (hg : IsMetricAt 2 g x) (t j a b c) :
    pd j (remainder g t a b c) x =
      pd j (lin (error g t) a b c) x - 2 * t⁻¹ * pd j (christ g) x a b c := by
  have hd := (hg.christ_contDiffAt (s := 1) le_rfl).differentiableAt one_ne_zero
  have hd' := differentiableAt_pi.mp hd a
  have hd'' := differentiableAt_pi.mp hd' b
  have hlow := (cd_low (k := 1) (error_cd hg t) a b c).differentiableAt one_ne_zero
  have hlin : DifferentiableAt ℝ (lin (error g t) a b c) x := hlow.const_mul _
  have hc : DifferentiableAt ℝ (gamma g t a b c) x :=
    (differentiableAt_pi.mp hd'' c).const_mul _
  unfold remainder
  rw [pd_fun_sub hlin hc]
  unfold gamma
  rw [pd_const_mul, pd_apply hd'' c, pd_apply hd' b, pd_apply hd a]

lemma scaled_riemann (g : Met) (t : ℝ) (i j k : Fin 4) :
    (2 * t⁻¹) * riemannUp g x k j k i =
      ((2 * t⁻¹) * pd k (christ g) x k i j - (2 * t⁻¹) * pd i (christ g) x k k j) +
        quad g t i j k x := by
  rw [riemannUp, mul_add, mul_sub, Finset.mul_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun a _ => ?_)
  rw [gamma, gamma, mul_sub, mul_left_comm, mul_left_comm (2 * t⁻¹)]

lemma defect (hg : IsMetricAt 2 g x) (t i j) :
    curvature (error g t) i j x = 2 * (t⁻¹ * ricci g x j i) +
      ∑ k, (pd k (remainder g t k i j) x - pd i (remainder g t k k j) x -
        quad g t i j k x) := by
  rw [curvature_lin (error_cd hg t) (error_symm hg t), ← mul_assoc, ricci, of_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [scaled_riemann, pd_remainder hg, pd_remainder hg]
  abel

end

variable {g : ι → Met} {t : ι → ℝ}

lemma metric_induction
    (ht : Tendsto t l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < t i)
    (ih : ∀ a b, Vanish n l (fun i => error (g i) (t i) a b)) :
    AtZero n l g (fun _ => eta 4) := by
  refine jet_matrix fun a b => ?_
  refine (((TendsJet.const ht).mul (ih a b)).add
    (TendsJet.fixed (c := eta 4 a b))).congr ?_ ?_
  · filter_upwards [hpos] with i hi
    exact Eventually.of_forall fun x => by
      dsimp only
      rw [error, mul_inv_cancel_left₀ hi.ne', sub_add_cancel]
  · exact Eventually.of_forall fun _ => by simp

lemma van_low
    (ih : ∀ a b, Vanish (n+1) l (fun i => error (g i) (t i) a b)) (a b c : Fin 4) :
    Vanish n l (fun i => low (error (g i) (t i)) a b c) :=
  van_sub (van_add (van_pd (ih _ _) _ le_rfl) (van_pd (ih _ _) _ le_rfl))
    (van_pd (ih _ _) _ le_rfl)

/-- Going up to order n+2: all but the linear part of the
connection tends to zero through order n+1. -/
lemma van_remainder
    (hg : ∀ᶠ i in l, IsMetricAt (n+2 : ℕ) (g i) 0)
    (hz : ∀ᶠ i in l, g i 0 = eta 4)
    (h : AtZero (n+1) l g (fun _ => eta 4))
    (ih : ∀ a b, Vanish (n+1) l (fun i => error (g i) (t i) a b))
    (a b c : Fin 4) :
    Vanish (n+1) l (fun i => remainder (g i) (t i) a b c) := by
  have hi := jet_matrix_inv h (lorentz_eta 4).det_ne
  have hp (d : Fin 4) : Vanish (n+1) l
      (fun i x => (eta 4 a d - (g i x)⁻¹ a d) * low (error (g i) (t i)) d b c x) := by
    have hf := (TendsJet.fixed (c := eta 4 a d)).sub (jet_entry hi a d)
    refine product_gain (hf.of_le (Nat.sub_le _ _)) (van_low ih d b c)
      hf.eventually_cd (hg.mono fun i hi => cd_low ?_ d b c) ?_ (.inr hf)
    · exact error_cd (hi.of_le (by rw [← Nat.cast_add_one])) _
    · exact hz.mono fun i hi => by rw [hi, inv_eta, sub_self]
  refine van_congr (van_sum (s := Finset.univ) (fun d _ => hp d)) ?_
  filter_upwards [hg] with i hi
  exact (hi.eventually (by generalize (n+2) = m; simp)).mono fun x hx =>
    (remainder_eq (hx.contDiffAt.differentiableAt (by simp)) _ _ _ _).symm

lemma van_quad
    (ht : Tendsto t l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < t i)
    (ih : ∀ a b, Vanish (n+1) l (fun i => error (g i) (t i) a b))
    (hr : ∀ a b c, Vanish (n+1) l (fun i => remainder (g i) (t i) a b c)) (a b k) :
    Vanish n l (fun i => quad (g i) (t i) a b k) := by
  have hγ (a b c) : Vanish n l (fun i => gamma (g i) (t i) a b c) := by
    have hl : Vanish n l (fun i => lin (error (g i) (t i)) a b c) :=
      van_mul_left TendsJet.fixed (van_low ih _ _ _)
    refine van_congr (van_sub hl ((hr a b c).of_le (Nat.le_succ n)))
      (Eventually.of_forall fun _ => Eventually.of_forall fun _ => ?_)
    simp only [remainder, sub_sub_cancel]
  have hc (a b c) : Vanish n l (fun i x => christ (g i) x a b c) := by
    refine van_congr (van_mul_left (TendsJet.const (ht.div_const 2)) (hγ a b c)) ?_
    filter_upwards [hpos] with i hi
    refine Eventually.of_forall fun x => ?_
    simp only [gamma, ← mul_assoc, div_mul_cancel₀ _ (two_ne_zero' ℝ),
      mul_inv_cancel₀ hi.ne', one_mul]
  unfold quad
  exact van_sum (fun d _ => van_sub (van_mul_left (hc k k d) (hγ d a b))
    (van_mul_left (hc k a d) (hγ d k b)))

lemma van_symbol
    (ht : Tendsto t l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < t i)
    (hg : ∀ᶠ i in l, IsMetricAt (n+2 : ℕ) (g i) 0)
    (hz : ∀ᶠ i in l, g i 0 = eta 4)
    (hr : Vanish n l (fun i x => (t i)⁻¹ • ricci (g i) x))
    (ih : ∀ a b, Vanish (n+1) l (fun i => error (g i) (t i) a b))
    (a b : Fin 4) (s : DKey 4) (hs : s.card = n) :
    Tendsto (fun i => symbol (jet (error (g i) (t i))) a b s) l (𝓝 0) := by
  have hv := van_remainder hg hz (metric_induction ht hpos ih) ih
  have hq := van_quad ht hpos ih hv
  have hj : Vanish n l (fun i => curvature (error (g i) (t i)) a b) := by
    have p := van_mul_left (TendsJet.fixed (c := 2)) (jet_entry hr b a)
    have q := van_sum (s := Finset.univ) fun k _ =>
      van_sub (van_sub (van_pd (hv k a b) k le_rfl) (van_pd (hv k k b) a le_rfl)) (hq a b k)
    refine van_congr (van_add p q) (hg.mono fun i hi => ?_)
    have hi := hi.of_le (s := 2) (by simp)
    exact (hi.eventually (by simp)).mono fun x hx => (defect hx _ _ _).symm
  exact (van_coeff hj s hs.le).congr' (hg.mono fun i hi =>
    coeff_curvature (error_cd (hi.of_le (by simp [hs])) _) a b)

end Stable

open Stable

/-- Metric stability in chart coordinates. Selected independent
rows through J are zero. If Ricci is o(t) in jet through J-2, then
the metric is Minkowski plus o(t) in jet through J. -/
public lemma metric_stability
    {g : ι → Met} {t : ι → ℝ} {J : ℕ}
    (ht : Tendsto t l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < t i)
    (hg : ∀ᶠ i in l, IsMetricAt J (g i) 0)
    (hz : ∀ᶠ i in l, g i 0 = eta 4)
    (hp : ∀ᶠ i in l, ∀ a b (s : DKey 4), 1 ≤ s.card → s.card ≤ J →
      (a,b,s) ∈ metricRows s.card → coeff (fun x => g i x a b) s = 0)
    (hr : Vanish (J-2) l (fun i x => (t i)⁻¹ • ricci (g i) x)) :
    Vanish J l (fun i x => (t i)⁻¹ • (g i x - eta 4)) := by
  suffices h : ∀ n ≤ J, ∀ a b, Vanish n l (fun i => error (g i) (t i) a b) from
    jet_matrix (h _ le_rfl)
  intro n hn
  induction n with
  | zero =>
    intro a b
    exact TendsJet.zero
      (tendsto_const_nhds.congr' (hz.mono fun i hi => by simp [error, hi]))
      (hg.mono fun i hi => (error_cd hi _ _ _).of_le (by simp))
      contDiffAt_const
  | succ n ih =>
    have hg' := hg.mono fun i hi => hi.of_le (Nat.cast_le.mpr hn)
    specialize ih (Nat.le_of_succ_le hn)
    refine fun a b => van_of_coeff (hg'.mono fun i hi => error_cd hi _ _ _) fun s hs => ?_
    rcases lt_or_eq_of_le hs with h|h
    · exact van_coeff (ih _ _) s (Nat.le_of_lt_succ h)
    refine coefficient_tendsto (x := fun i => jet (error (g i) (t i))) ?_ ?_ ?_ a b s h
    · intro a b s hm
      have hs := (metricRows_spec _).1.1 _ _ _ hm
      have h1 : 1 ≤ s.card := by rw [hs]; exact Nat.succ_pos _
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hg', hp] with i hi hpi
      rw [jet]
      change 0 = coeff (fun x => (t i)⁻¹ • (g i x a b - eta 4 a b)) s
      have hc := (hi.contDiffAt.matrix_elem a b).of_le (Nat.cast_le.mpr hs.le)
      rw [coeff_const_smul, coeff_sub hc contDiffAt_const,
        hpi a b s h1 (hs.le.trans hn) (by rwa [hs]), coeff_const,
        ite_eq_right (Multiset.card_pos.mp h1), sub_zero, smul_zero]
    · intro a b s hs
      cases n with
      | zero => omega
      | succ n => exact van_symbol ht hpos hg' hz (hr.of_le (by omega)) ih a b s (by omega)
    · intro a b s _
      refine tendsto_const_nhds.congr' (hg.mono fun i hi => ?_)
      exact (sub_eq_zero.mpr (congrFun (coeff_congr (error_symm hi (t i) a b)) s)).symm

/-! ## Relative phase estimate -/

lemma perturb_bil {M : Mat p p} (hm : M.IsSymm)
    {u v w : V p} {t : ℝ} (ht : t ≠ 0)
    (hu : bil M u u = 0) (hw : w = t⁻¹ • (u-v)) :
    ((2:ℝ) • (M *ᵥ v) + (t • M) *ᵥ w) ⬝ᵥ w = -(t⁻¹ * bil M v v) := by
  have he : u = v + t • w := by rw [hw, smul_smul, mul_inv_cancel₀ ht, one_smul]; abel
  rw [he, bil_add_left, bil_add_right, bil_add_right] at hu
  simp only [bil_smul_left, bil_smul_right] at hu
  rw [hm.bil_comm v w] at hu
  rw [dotProduct_comm, dotProduct_add, smul_mulVec,
    dotProduct_smul, dotProduct_smul]
  change 2 * bil M w v + t * bil M w w = _
  apply mul_left_cancel₀ ht
  rw [mul_neg, mul_inv_cancel_left₀ ht]
  linear_combination hu

public lemma grad_relative {u v : V p → ℝ} {x}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (t : ℝ) :
    grad (fun y => t * (u y - v y)) x = t • (grad u x - grad v x) := by
  funext
  rw [grad, pd_const_mul, pd_fun_sub hu hv]; rfl

/-- Relative eikonal stability. `u` genuine phase, `v` approximate
phase, `M` inverse metric. The small eikonal defect for the latter
controls the jet difference at the same scale if we have that degree
of control already on a spatial slice, and exact gradient match at
the mark. We formulate "small" as o(`t`) in a family, with `t` itself
only assumed convergent; references must converge and have limiting
transversality. -/
public lemma eikonal_stability (hn : 1 ≤ n)
    {u v : ι → V (p+1) → ℝ} {M : ι → V (p+1) → Mat (p+1) (p+1)} {t : ι → ℝ} {v₀ M₀ t₀}
    (ht : Tendsto t l (𝓝 t₀)) (hp : ∀ᶠ i in l, 0 < t i)
    (hu : ∀ᶠ i in l, ContDiffAt ℝ n (u i) 0)
    (he : ∀ᶠ i in l, ∀ᶠ x in 𝓝 0,
      (M i x).IsSymm ∧ bil (M i x) (grad (u i) x) (grad (u i) x) = 0)
    (hz : ∀ᶠ i in l, grad (u i) 0 = grad (v i) 0)
    (hv : AtZero n l v v₀)
    (hm : AtZero (n-1) l M M₀)
    (htr : (M₀ 0 *ᵥ grad v₀ 0) 0 ≠ 0)
    (hd : Vanish (n-1) l (fun i x => (t i)⁻¹ * bil (M i x) (grad (v i) x) (grad (v i) x)))
    (hs : Vanish n l (fun i x => (t i)⁻¹ * (u i (tx 0 x) - v i (tx 0 x)))) :
    Vanish n l (fun i x => (t i)⁻¹ * (u i x - v i x)) := by
  have hc := (TendsJet.fixed (c := (2:ℝ))).smul
    (jet_mulVec hm (jet_grad hv (Nat.sub_add_cancel hn).le))
  have hne : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hn)
  have d := hu.and hv.eventually_cd
  refine phase_stability ?_ hs ?_ hc (mul_ne_zero two_ne_zero htr) ((TendsJet.const ht).smul hm) ?_
  · exact d.mono fun _ h => contDiffAt_const.mul (h.1.sub h.2)
  · filter_upwards [d, hz] with i h hi
    rw [grad_relative (h.1.differentiableAt hne) (h.2.differentiableAt hne), hi, sub_self, smul_zero]
  · refine hd.neg.congr ?_ (Eventually.of_forall fun _ => neg_zero)
    filter_upwards [d, he, hp] with i h hei hpi
    filter_upwards [h.1.eventually (by simp), h.2.eventually (by simp), hei] with x hux hvx hx
    exact (perturb_bil hx.1 hpi.ne' hx.2
      (grad_relative (hux.differentiableAt hne) (hvx.differentiableAt hne) _)).symm

/-! ## Apply to logic gates -/

open Code

namespace Logic

local notation "q" => bil (eta 4)

/-! ### Special conformal phases are null

For a level c, multiply the level set equation by the conformal
denominator. We get a quadratic `level` with null gradient on
its zero set. -/

def level (a : V 4) (r c : ℝ) (y : V 4) : ℝ :=
  a ⬝ᵥ y - r * q y y - c

lemma mink_mul (u v : V 4) : q u (eta 4 *ᵥ v) = u ⬝ᵥ v := by
  rw [bil, mulVec_mulVec, eta_mul_eta, one_mulVec]

lemma pd_square (y : V 4) (i : Fin 4) :
    pd i (fun y => q y y) y = 2 * (eta 4 *ᵥ y) i := by
  have hm := differentiableAt_const (𝕜 := ℝ) (x := y) (eta 4)
  change pd i (fun y => id y ⬝ᵥ eta 4 *ᵥ id y) y = _
  rw [pd_dotProduct differentiableAt_id (hm.matrix_mulVec differentiableAt_id),
    pd_matrix_mulVec hm differentiableAt_id, pd_const, pd_id, zero_mulVec, zero_add]
  rw [id_eq, show y ⬝ᵥ eta 4 *ᵥ Pi.single i 1 = _ from bil_comm (isSymm_eta _) y (Pi.single i 1)]
  simp [bil, two_mul]

lemma level_grad (a : V 4) (r c : ℝ) (y) :
    grad (level a r c) y = a - (2*r) • (eta 4 *ᵥ y) := by
  have hf := (differentiableAt_const (x := y) a).dotProduct differentiableAt_id
  have hg : DifferentiableAt ℝ (fun y => r * q y y) y :=
    (differentiableAt_id.dotProduct ((differentiableAt_const _).matrix_mulVec differentiableAt_id)).const_mul r
  funext i
  change pd i (fun y => a ⬝ᵥ id y - r * q y y - c) y = _
  rw [pd_fun_sub (hf.fun_sub hg) (differentiableAt_const _), pd_fun_sub hf hg,
    pd_dotProduct (differentiableAt_const _) differentiableAt_id,
    pd_id, pd_const, pd_const_mul, pd_square, pd_const]
  simp [← mul_assoc, mul_comm r (2:ℝ)]

lemma both_mul (u : V 4) : q (eta 4 *ᵥ u) (eta 4 *ᵥ u) = q u u := by
  rw [mink_mul, dotProduct_comm]; rfl

lemma level_null {a : V 4} {r c} (ha : q a a = 4*r*c) {y} (hy : level a r c y = 0) :
    q (grad (level a r c) y) (grad (level a r c) y) = 0 := by
  rw [level_grad]
  simp only [bil_sub_left, bil_sub_right, bil_smul_left, bil_smul_right, ha]
  rw [both_mul, bil_comm (isSymm_eta _) (eta 4 *ᵥ y), mink_mul]
  unfold level at hy
  linear_combination -4*r * hy

def denom (b y : V 4) : ℝ :=
  1 - 2 * q b y + q b b * q y y

def special (k b y : V 4) : ℝ :=
  k ⬝ᵥ specialConformal b y

lemma level_eq (k b y : V 4) (c) (hy : denom b y ≠ 0) :
    level (k + (2*c) • (eta 4 *ᵥ b)) (k ⬝ᵥ b + c*q b b) c y =
      denom b y * (special k b y - c) := by
  rw [level, add_dotProduct, smul_dotProduct,
    show (eta 4 *ᵥ b) ⬝ᵥ y = q b y from (dotProduct_comm ..).trans
      (bil_comm (isSymm_eta _) y b), smul_eq_mul]
  unfold denom at hy ⊢
  rw [special, specialConformal]
  rw [dotProduct_smul, smul_eq_mul, mul_sub, mul_inv_cancel_left₀ hy,
    dotProduct_sub, dotProduct_smul, smul_eq_mul]
  ring

lemma cd_bil {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → V 4}
    {j : ℕ∞ω} {x} (hf : ContDiffAt ℝ j f x) (hg : ContDiffAt ℝ j g x) :
    ContDiffAt ℝ j (fun y => q (f y) (g y)) x :=
  hf.dotProduct ((contDiffAt_const (c := eta 4)).matrix_mulVec hg)

lemma cd_denom {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → V 4}
    {j : ℕ∞ω} {x} (hf : ContDiffAt ℝ j f x) (hg : ContDiffAt ℝ j g x) :
    ContDiffAt ℝ j (fun y => denom (f y) (g y)) x :=
  (contDiffAt_const.sub (contDiffAt_const.mul (cd_bil hf hg))).add
    ((cd_bil hf hf).mul (cd_bil hg hg))

lemma denom_zero (b : V 4) : denom b 0 = 1 := by simp [denom, bil]

lemma cd_special {j : ℕ∞ω} (k b : V 4) :
    ContDiffAt ℝ j (Function.uncurry (special k)) (b,0) :=
  contDiffAt_const.dotProduct (((cd_denom contDiffAt_fst contDiffAt_snd).inv
    (by simpa only [denom_zero] using one_ne_zero)).smul
    (contDiffAt_snd.sub ((cd_bil contDiffAt_snd contDiffAt_snd).smul contDiffAt_fst)))

lemma special_null {k : V 4} (hk : q k k = 0) (b : V 4) :
    ∀ᶠ y in 𝓝 0, q (grad (special k b) y) (grad (special k b) y) = 0 := by
  have hs : ContDiffAt ℝ 1 (special k b) 0 :=
    (cd_special k b).comp 0 ((contDiffAt_const (c := b)).prodMk contDiffAt_id)
  have hd y : ContDiffAt ℝ 1 (denom b) y := cd_denom contDiffAt_const contDiffAt_id
  filter_upwards [hs.eventually (by simp),
    (hd 0).continuousAt.eventually_ne (show denom b 0 ≠ 0 by rw [denom_zero]; exact one_ne_zero)]
    with y hs hy
  let c := special k b y
  let a := k + (2*c) • (eta 4 *ᵥ b)
  let r := k ⬝ᵥ b + c*q b b
  have ha : q a a = 4*r*c := by
    unfold a r
    simp only [bil_add_left, bil_add_right, bil_smul_left, bil_smul_right, hk]
    rw [both_mul, bil_comm (isSymm_eta _) (eta 4 *ᵥ b), mink_mul]; ring
  have e : level a r c =ᶠ[𝓝 y] fun z => denom b z * (special k b z - c) :=
    ((hd y).continuousAt.eventually_ne hy).mono fun _ hz => level_eq k b _ c hz
  have hz : level a r c y = 0 := by rw [e.eq_of_nhds, sub_self, mul_zero]
  have ed : grad (level a r c) y = denom b y • grad (special k b) y := by
    funext i
    have ds := hs.differentiableAt one_ne_zero
    rw [grad, (e.pd i).eq_of_nhds,
      pd_fun_mul ((hd y).differentiableAt one_ne_zero) (ds.fun_sub (differentiableAt_const _)),
      pd_fun_sub ds (differentiableAt_const _), sub_self, mul_zero, zero_add, pd_const, sub_zero]
    rfl
  have hz := level_null ha hz
  rw [ed, bil_smul_left, bil_smul_right] at hz
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hy)).resolve_left hy

/-! ### Gate and curvature induction set-up -/

variable {j : Job} {b : Gate}

structure Active (j : Job) (b : Gate) : Prop where
  good : j.Good
  top : j.tier = .top
  mem : b ∈ j.c.emitters

def factor (s : Sample) (b : Gate) : ℝ :=
  (Real.exp (-2 * s.gate b 0) * s.scale b ^ 2)⁻¹

def centered (s : Sample) (j : Job) (b : Gate) (x : V 4) : V 4 :=
  s.chart j.d b x - s.gate b

namespace Active

variable {s : Sample} (hj : Active j b)

include hj

lemma depth : j.depth = j.d.J := Job.depth_of_top hj.top

lemma gate : b ∈ j.c.gates := (j.c.mem_emitters.mp hj.mem).1

lemma emit : b.kind ≠ .write := (j.c.mem_emitters.mp hj.mem).2

lemma arm (i) : Arm.mk b i ∈ j.c.arms :=
  j.c.mk_mem_arms.mpr ⟨hj.gate, fun _ => hj.emit⟩

lemma factor_ne (hs : s.Regular j) : factor s b ≠ 0 :=
  inv_ne_zero (mul_ne_zero (Real.exp_pos _).ne'
    (pow_ne_zero _ (hs.tetrad b hj.gate).scale.ne'))

lemma physical_metric (hs : s.Regular j) :
    IsMetricAt j.d.J (physical s.g) (s.gate b) := by
  have ha := j.c.arm_mem_cords.mpr (hj.arm none)
  have hm : Regular s.g (s.gate b) := hs.metric _ ha
  have hc : ContDiffAt ℝ j.depth s.g (s.gate b) := hs.cd _ ha
  rw [hj.depth] at hc
  refine ⟨((contDiffAt_const.mul (contDiff_apply ..).contDiffAt).exp).smul hc, ?_, ?_⟩
  · exact hm.sliced_near.mono fun _ h => h.toLorentz.isSymm.smul _
  · rw [physical, det_smul]
    exact mul_ne_zero (pow_ne_zero _ (Real.exp_pos _).ne') hm.sliced.toLorentz.det_ne

variable [ReadingAPI]

lemma detChart (hs : s.Regular j) :
    (jacmat (s.chart j.d b) 0).det ≠ 0 := by
  rw [ReadingAPI.jac_chart]
  exact (hs.tetrad b hj.gate).orient.ne'

lemma metric (hs : s.Regular j) : IsMetricAt j.d.J (s.metric j.d b) 0 := by
  have hm : IsMetricAt j.d.J (physical s.g) (s.chart j.d b 0) := by
    rw [ReadingAPI.chart_zero]
    exact hj.physical_metric hs
  exact (hm.pullback ((ReadingAPI.cd_chart ..).contDiffAt.of_le (by
    rw [← Nat.cast_add_one]; exact WithTop.coe_le_coe.mpr le_top)) (hj.detChart hs)).smul
    (hj.factor_ne hs)

lemma ricci [CurvatureAPI] (hs : s.Regular j) :
    Coord.ricci (s.metric j.d b) =ᶠ[𝓝 0] pullback (s.chart j.d b) (Coord.ricci (physical s.g)) := by
  change Coord.ricci (factor s b • pullback _ _) =ᶠ[_] _
  rw [ricci_smul (hj.factor_ne hs)]
  have hc : ContDiff ℝ 3 (s.chart j.d b) := (ReadingAPI.cd_chart ..).of_le
    (WithTop.coe_le_coe.mpr le_top)
  have hm : IsMetricAt 2 (physical s.g) (s.chart j.d b 0) := by
    rw [ReadingAPI.chart_zero]
    exact (hj.physical_metric hs).of_le (by exact_mod_cast hj.good.J)
  have hd : ContinuousAt (fun y => (jacmat (s.chart j.d b) y).det) 0 :=
    (hc.contDiffAt.jacmat (r := 1) (by norm_num)).continuousAt.matrix_det
  filter_upwards [hc.continuous.continuousAt.eventually (hm.eventually (by simp)),
    hd.eventually_ne (hj.detChart hs)] with _ hy hd
  exact hy.ricci_pullback hc.contDiffAt hd

end Active

/-- Work by compactness. We seek a uniform λ>0 such that if 0<t≤λ
and the physical Ricci jet is ≤ λ*t, then errors are ≤ t. If this
fails at λ→0, take an ultralimit. -/
structure Test (j : Job) (b : Gate) (B ε : ℝ) (s : Sample) (t : ℝ) : Prop where
  reg : s.Regular j
  rows : ∃ tilt, s.ZeroRows j tilt
  frame : ‖s.frame b‖ ≤ B
  inv : ‖(s.frame b)⁻¹‖ ≤ B
  special : |s.z (.special b)| ≤ B
  chart : ∀ i m, Knob.chart b i m ∈ j.knobs → |s.z (.chart b i m)| ≤ B
  pos : 0 < t
  small : t ≤ ε
  ricci : ∀ n ≤ j.d.J - 2,
    ‖iteratedFDeriv ℝ n (Coord.ricci (physical s.g)) (s.gate b)‖ ≤ ε*t

abbrev L : Filter ℕ := ↑(Ultrafilter.of (atTop : Filter ℕ))
def eps (i : ℕ) : ℝ := 1 / (i+1 : ℝ)

lemma eps_lim : Tendsto eps L (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)

variable {B : ℝ}

lemma limit {E : Type*} [NormedAddCommGroup E] [ProperSpace E] {f : ℕ → E}
    (hf : ∀ i, ‖f i‖ ≤ B) : ∃ x, Tendsto f L (𝓝 x) := by
  obtain ⟨x,_,hx⟩ := (isCompact_closedBall 0 B).ultrafilter_le_nhds'
    ((Ultrafilter.of atTop).map f)
    (Eventually.of_forall (f := L) fun i => show f i ∈ Metric.closedBall 0 B by simpa using hf i)
  exact ⟨x,hx⟩

lemma invertible {M N : Mat p p} (h : M * N = 1) : (matCL p p M).IsInvertible := by
  refine ⟨ContinuousLinearEquiv.equivOfInverse (matCL _ _ M) (matCL _ _ N) ?_ ?_, rfl⟩
  · intro x; rw [matCL_apply, matCL_apply, mulVec_mulVec, mul_eq_one_comm.mp h, one_mulVec]
  · intro x; rw [matCL_apply, matCL_apply, mulVec_mulVec, h, one_mulVec]

structure Family (j : Job) (b : Gate) (B : ℝ) (s : ℕ → Sample) (t : ℕ → ℝ) : Prop where
  active : Active j b
  test (i) : Test j b B (eps i) (s i) (t i)

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma scaled {u : ℕ → E → F} {x : ℕ → E} {t : ℕ → ℝ}
    (ht : ∀ i, 0 < t i) (hu : ∀ i, ContDiffAt ℝ n (u i) (x i))
    (h : ∀ i, ∀ k ≤ n, ‖iteratedFDeriv ℝ k (u i) (x i)‖ ≤ eps i * t i) :
    TendsJet n L (fun i => (t i)⁻¹ • u i) x (fun _ => 0) 0 := by
  refine ⟨contDiffAt_const, Eventually.of_forall (fun i => contDiffAt_const.smul (hu i)),
    fun k hk => ?_⟩
  rw [iteratedFDeriv_fun_zero, Pi.zero_apply]
  refine squeeze_zero_norm (fun i => ?_) eps_lim
  rw [iteratedFDeriv_const_smul_apply ((hu i).of_le (Nat.cast_le.mpr hk)), norm_smul,
    norm_inv, Real.norm_of_nonneg (ht i).le, inv_mul_le_iff₀ (ht i), mul_comm]
  exact h i k hk

lemma scaled_bound {u : ι → E → F} {t : ι → ℝ}
    (ht : ∀ᶠ i in l, 0 < t i) (hu : Vanish n l (fun i => (t i)⁻¹ • u i)) :
    ∀ᶠ i in l, ∀ k ≤ n, ‖iteratedFDeriv ℝ k (u i) 0‖ ≤ t i := by
  refine (eventually_all_finite (Set.finite_Iic n)).mpr fun k hk => ?_
  have hv := (hu.iter k hk).norm
  rw [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero] at hv
  filter_upwards [ht, hu.eventually_cd, hv.eventually (ge_mem_nhds zero_lt_one)] with i hi hc hm
  let v := (t i)⁻¹ • u i
  have he : u i = t i • v := (smul_inv_smul₀ hi.ne' _).symm
  rw [he, iteratedFDeriv_const_smul_apply (hc.of_le (Nat.cast_le.mpr hk)), norm_smul,
    Real.norm_of_nonneg hi.le]
  exact mul_le_of_le_one_right hi.le hm

end

namespace Family

variable {s : ℕ → Sample} {t : ℕ → ℝ} (h : Family j b B s t)

include h

lemma pos : ∀ᶠ i in L, 0 < t i := Eventually.of_forall fun i => (h.test i).pos

lemma small : Tendsto t L (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds eps_lim
    (fun i => (h.test i).pos.le) (fun i => (h.test i).small)

lemma nonlinear_jet : ∃ F, AtZero n L (fun i => nonlinear j.d (s i).z b) F := by
  let S := (through (Fin 4) (j.d.J+1)).filter fun m => 2 ≤ m.card
  have hv (m) (a) : ∃ x, m ∈ S →
      Tendsto (fun i => (s i).z (.chart b a m)) L (𝓝 x) := by
    by_cases hm : m ∈ S
    · obtain ⟨hm, hm'⟩ := Finset.mem_filter.mp hm
      have hk : Knob.chart b a m ∈ j.knobs :=
        mem_knobs.mpr ⟨h.active.mem, hm', mem_through.mp hm⟩
      obtain ⟨x,hx⟩ := limit (f := fun i => (s i).z (.chart b a m))
        (fun i => (h.test i).chart a m hk)
      exact ⟨x,fun _ => hx⟩
    · exact ⟨0,fun h => (hm h).elim⟩
  choose x hx using hv
  refine ⟨poly S x, ?_⟩
  exact (tendsCAt_poly (a := fun i m a => (s i).z (.chart b a m))
    (fun m hm => tendsto_pi_nhds.mpr (fun a => hx m a hm))).tendsJet tendsto_const_nhds

lemma centered_jet : ∃ F, AtZero n L (fun i => centered (s i) j b) F := by
  obtain ⟨F,hf⟩ := h.nonlinear_jet (n := n)
  obtain ⟨M,hm⟩ := limit (fun i => (h.test i).frame)
  refine ⟨_, ((jet_mulVec (TendsJet.const hm) (TendsJet.id tendsto_const_nhds)).add hf).congr
    (Eventually.of_forall fun i => Eventually.of_forall fun x => ?_) (EventuallyEq.refl _ _)⟩
  rw [centered, Sample.chart, ite_eq_right h.active.emit]
  rw [add_assoc, add_sub_cancel_left]

section
variable [ReadingAPI]

lemma charts : ∃ F,
    AtZero j.d.J L (fun i => centered (s i) j b) F ∧ F 0 = 0 ∧
    AtZero j.d.J L (fun i => jacmat ((s i).chart j.d b)) (jacmat F) ∧
    (fderiv ℝ F 0).IsInvertible := by
  obtain ⟨F,hf⟩ := h.centered_jet (n := j.d.J + 1)
  have hz : F 0 = 0 := tendsto_nhds_unique hf.tendsto
    (tendsto_const_nhds.congr (fun i => by rw [centered, ReadingAPI.chart_zero, sub_self]))
  have hj : AtZero j.d.J L (fun i => jacmat ((s i).chart j.d b)) (jacmat F) := by
    refine jet_matrix fun a d => ((hf.pd_right d le_rfl).apply a).congr
      (Eventually.of_forall fun i => Eventually.of_forall fun x => ?_) (EventuallyEq.refl _ _)
    unfold centered
    simp only [jacmat_apply, pd, fderiv_sub_const]
  refine ⟨F, hf.of_le (Nat.le_succ _), hz, hj, ?_⟩
  obtain ⟨N,hN⟩ := limit (fun i => (h.test i).inv)
  rw [← matCL_jacmat]
  refine invertible (tendsto_nhds_unique (hj.tendsto.matrix_mul hN)
    (tendsto_const_nhds.congr fun i => ?_))
  rw [ReadingAPI.jac_chart, Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr ((h.test i).reg.tetrad _ h.active.gate).orient.ne')]

/-! ### Metric control -/

lemma physical_ric :
    Vanish (j.d.J-2) L (fun i x =>
      (t i)⁻¹ • ricci (physical (s i).g) ((s i).chart j.d b x)) := by
  obtain ⟨F,hf,hz,-⟩ := h.charts
  have hr := scaled (fun i => (h.test i).pos)
    (fun i => (h.active.physical_metric (h.test i).reg).ricci_contDiffAt
      (by exact_mod_cast (Nat.sub_add_cancel h.active.good.J).le)) (fun i => (h.test i).ricci)
  have hb := (hf.of_le (Nat.sub_le _ _)).andThen
    (hr.centered.congr_point (y := fun i => centered (s i) j b 0)
      (Eventually.of_forall fun _ => by simp [centered, ReadingAPI.chart_zero]) hz.symm)
  simpa only [Pi.smul_apply, centered, add_sub_cancel] using hb

lemma ric [CurvatureAPI] :
    Vanish (j.d.J-2) L (fun i x => (t i)⁻¹ • ricci ((s i).metric j.d b) x) := by
  obtain ⟨F,-,-,hj,-⟩ := h.charts
  refine van_congr (van_pull h.physical_ric (hj.of_le (Nat.sub_le _ _))) (Eventually.of_forall fun i => ?_)
  filter_upwards [h.active.ricci (h.test i).reg] with x hx
  rw [hx, smul_pull]; rfl

lemma metric (i) : IsMetricAt j.d.J ((s i).metric j.d b) 0 :=
  h.active.metric (h.test i).reg

lemma flat [CurvatureAPI] :
    Vanish j.d.J L (fun i x => (t i)⁻¹ • ((s i).metric j.d b x - eta 4)) := by
  refine metric_stability h.small h.pos (Eventually.of_forall h.metric)
    (Eventually.of_forall fun i => ReadingAPI.metric_zero (h.test i).reg h.active.gate)
    (Eventually.of_forall fun i a d m h₁ h₂ hm => ?_) h.ric
  obtain ⟨tilt,ht⟩ := (h.test i).rows
  exact ht (.metric b a d m) (mem_rows.mpr ⟨h.active.top,h.active.mem,h₁,h₂,hm⟩)

lemma inverse_metric [CurvatureAPI] :
    AtZero j.d.J L (fun i x => ((s i).metric j.d b x)⁻¹) (fun _ => eta 4) := by
  have hg := metric_induction h.small h.pos (fun a d => jet_entry h.flat a d)
  simpa only [inv_eta] using jet_matrix_inv hg (lorentz_eta _).det_ne

lemma inverse_flat [CurvatureAPI] :
    Vanish j.d.J L (fun i x => (t i)⁻¹ • (((s i).metric j.d b x)⁻¹ - eta 4)) := by
  have ha := (jet_matmul (jet_matmul h.inverse_metric h.flat)
    (TendsJet.fixed (c := eta 4))).neg
  refine ha.congr (Eventually.of_forall fun i => ?_) (Eventually.of_forall fun _ => by simp)
  filter_upwards [(h.metric i).eventually (by simp)] with x hx
  rw [Matrix.mul_smul, smul_mul_assoc, ← smul_neg, mul_sub, sub_mul, mul_assoc _ (eta 4),
    eta_mul_eta, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hx.det_ne),
    one_mul, mul_one, neg_sub]

end

/-! ### Phase control -/

section

variable (w : Option (Fin 4))

lemma target_eq (z) :
    targetPhase j.d z (.mk b w) =
      special (j.d.phase b w) (Pi.single 0 (z (.special b))) := by
  funext; simp only [targetPhase, Design.normal, Arm.gate_mk, Arm.slot_mk, ite_eq_right h.active.emit]
  rfl

lemma target_jet :
    ∃ z, AtZero n L (fun i => targetPhase j.d (s i).z (.mk b w))
      (targetPhase j.d z (.mk b w)) := by
  obtain ⟨c,hc⟩ := limit (f := fun i => (s i).z (.special b)) (fun i => (h.test i).special)
  refine ⟨fun _ => c, ?_⟩
  simp only [h.target_eq]
  have ht : Tendsto (fun i => (Pi.single 0 ((s i).z (.special b)) : V 4))
      L (𝓝 (Pi.single 0 c)) :=
    (continuous_single 0).continuousAt.tendsto.comp hc
  exact ((TendsJet.const ht).prodMk (TendsJet.id tendsto_const_nhds)).post
    (cd_special (j.d.phase b w) _)

lemma null : PastNull (j.d.phase b w) := by
  obtain ⟨_,hd⟩ := h.active.good.2
  exact hd.null _ h.active.gate _ (fun _ => h.active.emit)

lemma order : 1 ≤ j.d.J := (by decide : 1 ≤ 2).trans h.active.good.J

variable [ReadingAPI]

lemma phase_cd (i) : ContDiffAt ℝ j.d.J ((s i).phase j.d (.mk b w)) 0 := by
  rw [← h.active.depth]
  exact ReadingAPI.cd_phase (h.test i).reg (h.active.arm w)

lemma phase_grad (i) :
    grad ((s i).phase j.d (.mk b w)) 0 =
      grad (targetPhase j.d (s i).z (.mk b w)) 0 := by
  obtain ⟨tilt,ht⟩ := (h.test i).rows
  have ha := h.active.arm w
  rw [ReadingAPI.targetPhase_grad,
    ← ReadingAPI.phase_grad h.active.good (h.test i).reg ht ha, Sample.phase]
  have du := (h.test i).reg.cd_U _ (j.c.arm_mem_sockets.mpr ha)
  have hd : DifferentiableAt ℝ ((s i).U (.arm (.mk b w)))
      ((s i).chart j.d (Arm.mk b w).gate 0) := by
    rw [ReadingAPI.chart_zero]
    exact du.differentiableAt (by exact_mod_cast (Nat.ne_zero_of_lt h.active.good.depth))
  funext
  rw [grad, pd_comp hd ((ReadingAPI.cd_chart ..).contDiffAt.differentiableAt (by simp)),
    ReadingAPI.chart_zero, fderiv_apply_eq_sum_pd, ← ReadingAPI.jac_chart (s i) j.d]
  rfl

lemma phase_spatial :
    Vanish j.d.J L (fun i x => (t i)⁻¹ • (s i).phaseError j.d (.mk b w) (tx 0 x)) := by
  refine van_of_coeff (Eventually.of_forall fun i => ?_) fun m hm =>
    tendsto_const_nhds.congr fun i => ?_
  · have hd : ContDiffAt ℝ j.d.J ((s i).phaseError j.d (.mk b w)) (tx 0 0) := by
      rw [tx_zero_zero]
      exact (h.phase_cd w i).sub ((ReadingAPI.cd_targetPhase _ _ _).of_le
        (WithTop.coe_le_coe.mpr le_top))
    exact (contDiffAt_const (c := (t i)⁻¹)).smul (hd.comp 0 (contDiffAt_const.tx contDiffAt_id))
  · obtain ⟨tilt,ht⟩ := (h.test i).rows
    have hh : m.card ≤ phaseDepth j.d j.tier (.mk b w) := by
      rw [phaseDepth, Arm.gate_mk, ite_eq_right h.active.emit, h.active.top]
      exact hm
    have he := ht (.phase (.mk b w) m) (mem_rows.mpr ⟨h.active.arm w, hh⟩)
    rw [Sample.eval] at he
    rw [coeff_const_smul, he, smul_zero]

lemma phase [CurvatureAPI] :
    Vanish j.d.J L (fun i x => (t i)⁻¹ • (s i).phaseError j.d (.mk b w) x) := by
  obtain ⟨z,hv⟩ := h.target_jet (n := j.d.J) w
  refine eikonal_stability (p := 3) h.order h.small h.pos (Eventually.of_forall (h.phase_cd w))
    (Eventually.of_forall fun i => ?_) (Eventually.of_forall (h.phase_grad w))
    hv (h.inverse_metric.of_le (Nat.sub_le _ _)) ?_ ?_ (h.phase_spatial w)
  · have he := ReadingAPI.optical_phase h.active.good (h.test i).reg (h.active.arm w)
    rw [Arm.gate_mk] at he
    filter_upwards [he, (h.metric i).eventually_isSymm] with x hx hs
    exact ⟨hs.inv, hx.1⟩
  · rw [eta_mulVec_apply, ite_eq_left rfl, ReadingAPI.targetPhase_grad,
      Design.normal, Arm.gate_mk, Arm.slot_mk]
    exact neg_ne_zero.mpr (h.null w).1.ne'
  · refine van_congr (van_bil (h.inverse_flat.of_le (Nat.sub_le _ _))
      (jet_grad hv (Nat.sub_add_cancel h.order).le)) (Eventually.of_forall fun i => ?_)
    simp only [h.target_eq]
    filter_upwards [special_null (h.null w).2 (Pi.single 0 ((s i).z (.special b)))] with x hx
    unfold bil at hx ⊢
    rw [smul_mulVec, sub_mulVec, dotProduct_smul, dotProduct_sub, hx, sub_zero, smul_eq_mul]

end

/-! ### Relation of the five phases -/

variable {r : Option (Fin 4) → ℝ} (hr : ∑ w, r w • j.d.phase b w = 0)

include hr

lemma target_sum (z x) : ∑ w, r w • targetPhase j.d z (.mk b w) x = 0 := by
  simp only [h.target_eq, special, ← smul_dotProduct, ← sum_dotProduct, hr, zero_dotProduct]

variable [ReadingAPI] [CurvatureAPI]

lemma combo :
    Vanish j.d.J L (fun i x => (t i)⁻¹ •
      ∑ w, r w * (s i).U (.arm (.mk b w)) ((s i).gate b + x)) := by
  obtain ⟨F,hf,hz,-,hd⟩ := h.charts
  refine (hf.pull h.order hd ?_).congr_point
    (Eventually.of_forall fun i => by simp only [centered, ReadingAPI.chart_zero, sub_self]) hz
  refine van_congr (van_sum (s := Finset.univ)
    (fun w _ => van_mul_left (TendsJet.fixed (c := r w)) (h.phase w)))
    (Eventually.of_forall fun i => Eventually.of_forall fun x => ?_)
  simp only [Sample.phaseError, Sample.phase, Arm.gate_mk, Function.comp_apply, centered,
    add_sub_cancel, smul_eq_mul, mul_left_comm (r _) (t i)⁻¹, ← Finset.mul_sum]
  simp only [mul_sub, Finset.sum_sub_distrib]
  have he := h.target_sum hr (s i).z x
  simp only [smul_eq_mul] at he
  rw [he, mul_zero, sub_zero]

lemma accurate : ∀ᶠ i in L, Accurate j b r (s i) (t i) := by
  let u (i) := fun x => ∑ w, r w * (s i).U (.arm (.mk b w)) x
  have hc := scaled_bound (u := fun i x => u i ((s i).gate b + x)) h.pos (h.combo hr)
  have hp := eventually_all.mpr fun w =>
    scaled_bound (u := fun i => (s i).phaseError j.d (.mk b w)) h.pos (h.phase w)
  have hm := scaled_bound (u := fun i x => (s i).metric j.d b x - eta 4) h.pos h.flat
  filter_upwards [hm,hp,hc] with i hm hp hc
  refine ⟨hm,hp,fun n hn => ?_⟩
  have := hc n hn
  rw [iteratedFDeriv_comp_add_left, add_zero] at this
  exact this

end Family

variable {r : Option (Fin 4) → ℝ} [ReadingAPI] [CurvatureAPI]

lemma uniform (hj : Active j b) (hr : ∑ w, r w • j.d.phase b w = 0) (B : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s t, Test j b B ε s t → Accurate j b r s t := by
  by_contra! h
  choose s t ht bad using fun i => h (eps i) (by unfold eps; positivity)
  have f : Family j b B s t := ⟨hj,ht⟩
  obtain ⟨i,hi⟩ := (f.accurate hr).exists
  exact bad i hi

end Logic

open Logic

lemma Accurate.of_eventually {j : Job} {b : Gate} {r s} {u : ℝ}
    (h : ∀ᶠ t in 𝓝[>] u, Accurate j b r s t) : Accurate j b r s u := by
  have ht : Tendsto id (𝓝[>] u) (𝓝 u) := tendsto_id.mono_left nhdsWithin_le_nhds
  exact ⟨fun n hn => ge_of_tendsto ht (h.mono fun _ h => h.flat n hn),
    fun i n hn => ge_of_tendsto ht (h.mono fun _ h => h.phase i n hn),
    fun n hn => ge_of_tendsto ht (h.mono fun _ h => h.combo n hn)⟩

variable [ReadingAPI] [CurvatureAPI]

/-- Quantitative readout at a logic gate (`Knot.API.logic`). -/
public theorem logic {j : Job} {b : Gate} {r : Option (Fin 4) → ℝ} :
    j.Good → j.tier = .top → b ∈ j.c.emitters → ∑ i, r i • j.d.phase b i = 0 →
    ∀ B : ℝ, ∃ C : ℝ, 0 < C ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ s : Sample, ∀ tilt, ∀ δ ∈ Set.Icc 0 ε, s.Regular j → s.ZeroRows j tilt →
      ‖s.frame b‖ ≤ B → ‖(s.frame b)⁻¹‖ ≤ B → |s.z (.special b)| ≤ B →
      (∀ i m, Knob.chart b i m ∈ j.knobs → |s.z (.chart b i m)| ≤ B) →
      (∀ n ≤ j.d.J - 2,
        ‖iteratedFDeriv ℝ n (Coord.ricci (physical s.g)) (s.gate b)‖ ≤ δ) →
      Accurate j b r s (C*δ) := by
  intro hj ht hb hr B
  obtain ⟨ε,he,h⟩ := uniform ⟨hj,ht,hb⟩ hr B
  refine ⟨ε⁻¹, by positivity, ε*ε/2, by positivity, ?_⟩
  intro s tilt δ hδ hs hz hf hi ha hc hric
  have hu : ε⁻¹ * δ < ε :=
    (inv_mul_lt_iff₀ he).mpr (hδ.2.trans_lt (half_lt_self (mul_pos he he)))
  refine .of_eventually ?_
  filter_upwards [Ioo_mem_nhdsGT hu] with t ht
  exact h s t ⟨hs,⟨tilt,hz⟩,hf,hi,ha,hc,(mul_nonneg (by positivity) hδ.1).trans_lt ht.1,ht.2.le,
    fun n hn => (hric n hn).trans ((inv_mul_le_iff₀ he).mp ht.1.le)⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Knot
