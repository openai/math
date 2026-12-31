module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Response

/-!
# Triangular rows

Here we read the linear response equation at successive degrees.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Bichar
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed
sb_fix_matrix

/-! ## Jet tools -/

open Taylor

section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Vanishing below order d (no regularity in this predicate). -/
def Vanish (d : ℕ) (u : V 2 → E) : Prop := ∀ m : Multiset (Fin 2), m.card < d → coeff u m = 0

namespace Vanish

variable {n m d : ℕ}

lemma mono {u : V 2 → E} (hu : Vanish d u) (hm : m ≤ d) : Vanish m u :=
  fun s hs => hu s (hs.trans_le hm)

lemma value {u : V 2 → E} (hu : Vanish d u) (hd : 0 < d) : u 0 = 0 :=
  coeff_empty.symm.trans (hu 0 hd)

lemma degree_zero (u : V 2 → E) : Vanish 0 u := fun _ h => (Nat.not_lt_zero _ h).elim

lemma degree_one {u : V 2 → E} (h : u 0 = 0) : Vanish 1 u := by
  intro s hs
  rw [Multiset.card_eq_zero.mp (show s.card = 0 by omega), coeff_empty, h]

lemma fun_zero : Vanish d (fun _ => (0 : E)) := fun _ _ => coeff_zero

lemma jet {u : V 2 → E} (hu : Vanish d u) (hc : ContDiffAt ℝ n u 0) (hn : n < d) :
    EqJet n u (fun _ => 0) 0 :=
  .of_coeff_eq hc contDiffAt_const (fun s hs => (hu s (hs.trans_lt hn)).trans coeff_zero.symm)

variable {f g : V 2 → E} {u : V 2 → F}

lemma jet_bilinear (B : E →L[ℝ] F →L[ℝ] G)
    (hf : ContDiffAt ℝ n f 0) (hg : ContDiffAt ℝ n g 0)
    (hu : ContDiffAt ℝ n u 0)
    (h : EqJet m f g 0) (hv : Vanish d u) (hn : n ≤ m + d) :
    EqJet n (fun x => B (f x) (u x)) (fun x => B (g x) (u x)) 0 := by
  apply EqJet.of_coeff_eq ((B.contDiff.contDiffAt.comp _ hf).clm_apply hu)
    ((B.contDiff.contDiffAt.comp _ hg).clm_apply hu)
  intro s hs
  have hc := Nat.cast_le (α := ℕ∞ω) |>.mpr hs
  simp only [Function.comp_apply]
  rw [coeff_bilinear _ (hf.of_le hc) (hu.of_le hc),
    coeff_bilinear _ (hg.of_le hc) (hu.of_le hc)]
  refine congrArg _ (Multiset.map_congr rfl fun p hp => ?_)
  rw [← Multiset.mem_antidiagonal.mp hp, Multiset.card_add] at hs
  by_cases hp' : p.1.card ≤ m
  · rw [h.coeff_eq hp']
  · rw [hv p.2 (by omega), map_zero, map_zero]

lemma jet_apply {f g : V 2 → F →L[ℝ] G}
    (hf : ContDiffAt ℝ n f 0) (hg : ContDiffAt ℝ n g 0)
    (hu : ContDiffAt ℝ n u 0)
    (h : EqJet m f g 0) (hv : Vanish d u) (hn : n ≤ m + d) :
    EqJet n (fun x => f x (u x)) (fun x => g x (u x)) 0 :=
  jet_bilinear (ContinuousLinearMap.id ℝ _) hf hg hu h hv hn

lemma freeze {f : V 2 → F →L[ℝ] G}
    (hf : ContDiffAt ℝ n f 0) (hu : ContDiffAt ℝ n u 0) (hv : Vanish n u) :
    EqJet n (fun x => f x (u x)) (fun x => f 0 (u x)) 0 :=
  jet_apply hf contDiffAt_const hu (.of_zero (hf.of_le (by simp)) contDiffAt_const rfl)
    hv (by omega)

end Vanish

lemma coeff_grad {s : Multiset (Fin 2)} {u : V 2 → E}
    (hu : ContDiffAt ℝ (s.card + 1 : ℕ) u 0) (i : Fin 2) :
    coeff (grad u) s i = coeff u (i ::ₘ s) := by
  rw [← coeff_apply (hu.grad (by simp))]
  exact coeff_pd i (by simpa using hu)

lemma Vanish.grad_lt {d : ℕ} {u : V 2 → E} (hv : Vanish d u)
    (hu : ContDiffAt ℝ d u 0) : Vanish (d - 1) (grad u) := by
  intro s hs
  funext i
  exact (coeff_grad (hu.of_le (Nat.cast_le.mpr (by omega))) i).trans (hv _ (by
    rw [Multiset.card_cons]
    omega))

lemma sum_count_mul (s : Multiset (Fin 2)) (b : V 2) :
    ∑ i, b i * s.count i = (s.map b).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ← ih, add_comm]
    simp [Multiset.count_cons, mul_add, Finset.sum_add_distrib]

lemma coeff_euler_weighted {s : Multiset (Fin 2)} {u : V 2 → ℝ}
    (hu : ContDiffAt ℝ (s.card + 1 : ℕ) u 0) (b : V 2) :
    coeff (fun x => (b * x) ⬝ᵥ grad u x) s = (s.map b).sum * coeff u s := by
  have e : (fun x => (b * x) ⬝ᵥ grad u x) =
      fun x => ∑ i, b i • (x i • pd i u x) := by
    funext x
    simp only [dotProduct, Pi.mul_apply, grad, mul_assoc, smul_eq_mul]
  rw [e, coeff_sum (f := fun i x => b i • (x i • pd i u x))]
  · rw [← sum_count_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_const_smul, coeff_x_pd (by simpa using hu)]
    simp [mul_assoc]
  · intro i _
    exact (contDiffAt_const (c := b i)).smul
      ((contDiffAt_pi.mp contDiffAt_id i).smul (hu.pd i (by simp)))

end

/-! ## Splitting linear response at a fixed angle -/

variable {a : ℕ}

namespace Test
variable (b : Test a)
open Slot ContinuousLinearMap

def K (θ : V 2) := b.s.metric b.u b.k b.t (tx 0 θ)
def G (θ : V 2) := b.s.metric b.u b.g b.t (tx 0 θ)
def c := -(1 / 2) * (b.G 0)⁻¹ 0 1

def H (θ : V 2) := b.s.H b.u b.g b.t (tx 0 θ) 0
def Hp (θ : V 2) := b.s.Hp b.u b.g b.t (tx 0 θ)

lemma H_jet : EqJet a b.H (fun _ => 0) 0 := b.law.H_jet b.good
lemma Hp_jet : EqJet 1 b.Hp (fun θ => b.r.b * θ) 0 := b.law.Hp_jet b.good

def D (θ : V 2) := fderiv ℝ b.obs (0, tx 0 θ, tx 1 0)
def d (θ : V 2) := fderiv ℝ (fun x => observe x.1 x.2) (b.G θ, tx 1 0)

/-- Response to radial position. -/
def radial (θ : V 2) : ℝ →L[ℝ] ℝ × V 2 :=
  b.D θ ∘L inr ℝ _ _ ∘L inl ℝ _ _ ∘L (txCLE 2).toContinuousLinearMap ∘L inl ℝ _ _

/-- Response to metric variation. -/
def grav (θ : V 2) : Mat 4 4 →L[ℝ] ℝ × V 2 :=
  b.d θ ∘L inl ℝ _ _

/-- Response to slope. -/
def shape (θ : V 2) : V 2 →L[ℝ] ℝ × V 2 :=
  b.d θ ∘L inr ℝ _ _ ∘L (txCLE 2).toContinuousLinearMap ∘L
    inr ℝ _ _ ∘L (-ContinuousLinearMap.id ℝ _)

lemma M_eq (x : ℝ) (θ : V 2) :
    b.M (x, tx 0 θ) = line (b.G θ) (b.K θ) x := by
  simp only [M, metric, gLine, Pi.add_apply, Pi.smul_apply, add_pull, smul_pull]
  rfl

lemma obs_eq (θ : V 2) :
    b.obs (0, tx 0 θ, tx 1 0) = (b.H θ, b.Hp θ) := by
  rw [obs, M_eq, line_zero]
  rfl

lemma sliced_near : ∀ᶠ θ in 𝓝 0, Sliced (b.G θ) :=
  tendsto_section.eventually (b.good.metric_near b.u)

lemma sliced : Sliced (b.G 0) := b.sliced_near.self_of_nhds

lemma symm_near : ∀ᶠ θ in 𝓝 0, (b.K θ).IsSymm :=
  (tendsto_section.eventually ((tendsto_X ..).eventually b.symm)).mono
    fun _ h => h.pull _

lemma cd_obs' : ContDiffAt ℝ (a + 2 : ℕ) b.obs (0, tx 0 0, tx 1 0) :=
  tx_zero_zero (n := 2) ▸ b.cd_obs

lemma diff_obs : ∀ᶠ θ in 𝓝 0, DifferentiableAt ℝ b.obs (0, tx 0 θ, tx 1 0) := by
  filter_upwards [tendsto_const_nhds.prodMk_nhds
    (tendsto_section.prodMk_nhds tendsto_const_nhds) |>.eventually
      (b.cd_obs.eventually (finite_order _))] with _ h
  exact h.differentiableAt (by simp)

lemma cd_H : ContDiffAt ℝ (a + 2 : ℕ) b.H 0 :=
  cd_section (b.good.cd_H b.u le_rfl)
lemma cd_Hp : ContDiffAt ℝ (a + 2 : ℕ) b.Hp 0 :=
  cd_section (b.good.cd_Hp b.u le_rfl)

lemma le_add_two {n : ℕ} (hn : n ≤ a) : (n : ℕ∞ω) ≤ (a + 2 : ℕ) :=
  Nat.cast_le.mpr (by omega)
lemma succ_le_add_two {n : ℕ} (hn : n ≤ a) : (n : ℕ∞ω) + 1 ≤ (a + 2 : ℕ) := by
  exact_mod_cast show n + 1 ≤ a + 2 by omega

section
variable {n : ℕ} (hn : n ≤ a)
include hn

lemma cd_K : ContDiffAt ℝ n b.K 0 := by
  have hk : ContDiffAt ℝ n (fun x => b.k (tx b.t (b.s.X x))) 0 :=
    (b.ck.of_le (le_add_two hn)).comp 0 (contDiffAt_const.tx b.s.contDiff_X.contDiffAt)
  exact cd_section (hk.pull (cd_Xjet contDiffAt_const contDiffAt_const contDiffAt_id))

lemma cd_G : ContDiffAt ℝ n b.G 0 :=
  cd_section (b.good.cd_metric b.u (le_add_two hn))

lemma cd_D : ContDiffAt ℝ n b.D 0 :=
  (b.cd_obs'.fderiv_right (succ_le_add_two hn)).comp 0
    (contDiffAt_const.prodMk ((contDiffAt_const.tx contDiffAt_id).prodMk contDiffAt_const))

lemma cd_d : ContDiffAt ℝ n b.d 0 :=
  ((cd_observe b.sliced radial_ne).fderiv_right (succ_le_add_two hn)).comp 0
    ((b.cd_G hn).prodMk contDiffAt_const)

lemma cd_radial : ContDiffAt ℝ n b.radial 0 := (b.cd_D hn).clm_comp contDiffAt_const
lemma cd_grav : ContDiffAt ℝ n b.grav 0 := (b.cd_d hn).clm_comp contDiffAt_const
lemma cd_shape : ContDiffAt ℝ n b.shape 0 := (b.cd_d hn).clm_comp contDiffAt_const
end

/-- Angular part of the variation. -/
lemma angular_near :
    ∀ᶠ θ in 𝓝 0, ∀ y,
      b.D θ (0, tx 0 y, 0) = (fderiv ℝ b.H θ y, fderiv ℝ b.Hp θ y) := by
  filter_upwards [b.diff_obs, b.cd_H.eventually (finite_order _), b.cd_Hp.eventually (finite_order _)]
    with θ hd hh hp y
  have h := along hd ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
    (((hasDerivAt_const _ (0 : ℝ)).tx (hd_line θ y)).prodMk (hasDerivAt_const _ (tx 1 0))))
    (by simp)
  simp only [b.obs_eq] at h
  exact h.unique ((along (hh.differentiableAt (by simp)) (hd_line θ y) (line_zero ..)).prodMk
    (along (hp.differentiableAt (by simp)) (hd_line θ y) (line_zero ..)))

/-- Metric variation and slope variation together. -/
lemma mixed_near :
    ∀ᶠ θ in 𝓝 0, ∀ v,
      b.D θ (1, 0, tx 0 (-v)) = b.grav θ (b.K θ) + b.shape θ v := by
  filter_upwards [b.diff_obs, b.sliced_near] with θ hd hs v
  have hp := hd_line (tx 1 0) (tx 0 (-v))
  have h := along hd ((hasDerivAt_id' (0 : ℝ)).prodMk
    ((hasDerivAt_const _ (tx 0 θ)).prodMk hp)) (by simp)
  simp only [obs, b.M_eq] at h
  change _ = b.d θ (b.K θ, 0) + b.d θ (0, tx 0 (-v))
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have h' := along (cdDiff (cd_observe hs radial_ne))
    ((hd_line (b.G θ) (b.K θ)).prodMk hp) (by simp)
  exact h.unique h'

lemma split_near :
    ∀ᶠ θ in 𝓝 0,
      b.response θ =
        b.radial θ (b.z.P θ) +
        (fderiv ℝ b.H θ (b.z.y θ), fderiv ℝ b.Hp θ (b.z.y θ)) +
        (b.grav θ (b.K θ) + b.shape θ (grad b.z.P θ)) := by
  filter_upwards [b.angular_near, b.mixed_near] with θ ha hm
  rw [← ha, ← hm, show b.radial θ (b.z.P θ) = b.D θ (0, tx (b.z.P θ) 0, 0) from rfl,
    ← map_add, ← map_add]
  simp only [Prod.mk_add_mk, ← tx_add, add_zero, zero_add]
  rfl

/-! ## Identifying coefficients -/

lemma shape_formula {θ : V 2} (hg : Sliced (b.G θ)) (v : V 2) :
    b.shape θ v =
      (-(b.Hp θ ⬝ᵥ v), sp (fderiv ℝ (Bichar.vel (b.G θ)) (tx 1 0) (tx 0 (-v)))) := by
  have h := hd_line (tx 1 0) (tx 0 (-v))
  have hh : DifferentiableAt ℝ (ham (b.G θ)) (tx 1 0) :=
    cdDiff (cd_slice₂ (cd_ham hg radial_ne))
  have hv : DifferentiableAt ℝ (Bichar.vel (b.G θ)) (tx 1 0) :=
    cdDiff (cd_slice₂ (cd_vel hg radial_ne))
  have h₁ := along (cdDiff (cd_observe hg radial_ne))
    ((hasDerivAt_const _ (b.G θ)).prodMk h) (by simp)
  have h₂ := (along hh h (line_zero ..)).prodMk (along hv h (line_zero ..)).sp
  rw [fderiv_ham hg radial_ne, dotProduct_comm, dot_tx, dotProduct_neg, mul_zero, zero_add] at h₂
  exact h₁.unique h₂

/-- The central twist is strictly positive. -/
def Q : V 2 →L[ℝ] V 2 := snd ℝ _ _ ∘L b.shape 0

lemma Q_pos {v : V 2} (hv : v ≠ 0) : 0 < v ⬝ᵥ b.Q v := by
  have hu (c : ℝ) : tx 0 (-v) ≠ c • tx 1 0 := by
    intro h
    rw [← tx_smul, smul_zero] at h
    have h' := congrArg sp h
    rw [sp_tx, sp_tx, neg_eq_zero] at h'
    exact hv h'
  have ht := vert_twist b.sliced radial_ne hu
  rw [dotProduct_comm, dot_tx, mul_zero, zero_add, dotProduct_neg, neg_lt_zero] at ht
  change 0 < v ⬝ᵥ (b.shape 0 v).2
  rw [dotProduct_comm, b.shape_formula b.sliced]
  exact ht

lemma radial_fst (x : ℝ) :
    (b.radial 0 x).1 = x * b.r.κ := by
  suffices h : (b.radial 0 1).1 = b.r.κ by
    calc
      _ = (b.radial 0 (x • (1 : ℝ))).1 := by rw [smul_eq_mul, mul_one]
      _ = _ := by rw [map_smul, Prod.smul_fst, h, smul_eq_mul]
  have h := hd_line (0 : V 3) (tx 1 0)
  have h₁ := d_fst (along b.diff_obs.self_of_nhds ((hasDerivAt_const _ 0).prodMk
    (h.prodMk (hasDerivAt_const _ (tx 1 0)))) (by simp))
  simp only [obs, M, gLine_zero] at h₁
  have h₂ := along ((b.good.cd_H b.u le_rfl).differentiableAt (by simp)) h (line_zero ..)
  rw [← (b.law.hgood b.good).radial, pd, ← tx_single_zero]
  exact h₁.unique h₂

lemma hamVar_center (J : Mat 4 4) :
    hamVar (b.G 0) (tx 1 0) J = b.c * J 0 0 := by
  have hv : Bichar.vel (b.G 0) (tx 1 0) = 0 := by
    have e := dot_vel b.sliced radial_ne
    have eh : ham (b.G 0) (tx 1 0) = 0 := b.H_jet.value
    have ep : sp (Bichar.vel (b.G 0) (tx 1 0)) = 0 :=
      b.Hp_jet.value.trans (mul_zero _)
    rw [eh, dotProduct_comm, dot_tx, dotProduct_zero, add_zero, mul_one] at e
    rw [← tx_sp (Bichar.vel _ _), e, ep, tx_zero_zero]
  have hw : wav (b.G 0) (tx 1 0) = Pi.single 1 1 := by
    rw [G, tx_zero_zero, b.law.wav_metric b.good]
  rw [hamVar, aff, hw, tang, hv, tx_single_zero, bil, single_one_dotProduct,
    Matrix.mulVec_single_one, Matrix.mulVec_single_one, c]
  simp only [Matrix.col_apply]
  ring

lemma grav_fst {J : Mat 4 4} (hs : J.IsSymm) :
    (b.grav 0 J).1 = b.c * J 0 0 := by
  have h := hd_line (b.G 0) J
  have hp := hasDerivAt_const (0 : ℝ) (tx 1 0 : V 3)
  have h₁ := d_fst (along (cdDiff (cd_observe b.sliced radial_ne)) (h.prodMk hp) (by simp))
  have he : ∀ᶠ r in 𝓝 0, Sliced (line (b.G 0) J r) := by
    have ht : Tendsto (line (b.G 0) J) (𝓝 0) (𝓝 (b.G 0)) :=
      by simpa only [ContinuousAt, line_zero] using h.continuousAt
    filter_upwards [ht.eventually b.sliced.eventually_symm] with r h
    exact h (b.sliced.isSymm.add (hs.smul r))
  have h₂ := deriv_ham h hp he radial_ne
  rw [line_zero, b.hamVar_center, zero_dotProduct, add_zero] at h₂
  exact h₁.unique h₂

end Test

namespace Rates.Valid

variable {r : Rates} (h : r.Valid a)
include h

lemma κ_sum (s : Multiset (Fin 2)) :
    r.κ * (s.map r.α).sum = (s.map r.b).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih => simp [mul_add, ih, h.κ_mul_α]

lemma rate_ang (s : through (Fin 2) a) :
    (Mode.ang s).rate r = r.κ - (s.val.map r.b).sum := by
  rw [Mode.rate, Mode.weight, neg_sub, mul_comm, mul_sub, mul_one, h.κ_sum]

lemma rate_move (i : Fin 2) :
    (Mode.move (a := a) i).rate r = r.b i := by
  rw [Mode.rate, Mode.weight, neg_neg, mul_comm, h.κ_mul_α]

lemma rate_mat (i j : Fin 2) :
    (Mode.mat (a := a) i j).rate r = r.b i - r.b j := by
  rw [Mode.rate, Mode.weight, neg_sub, mul_comm, mul_sub, h.κ_mul_α, h.κ_mul_α]

end Rates.Valid

namespace Slot

variable (s : Slot a) {n : ℕ∞ω}

lemma cd_P₀ : ContDiffAt ℝ n s.P 0 := cd_P contDiffAt_const contDiffAt_id
lemma cd_y₀ : ContDiffAt ℝ n s.y 0 := cd_y contDiffAt_const contDiffAt_id
lemma cd_grad₀ : ContDiffAt ℝ n (grad s.P) 0 := s.cd_P₀.grad le_rfl

end Slot

namespace Test
variable (b : Test a)
open Slot

/-! ## Scalar row -/

private lemma jet_DH {n : ℕ} (hn : n ≤ a) (hy : n = a → b.z.B = 0) :
    EqJet n (fun θ => fderiv ℝ b.H θ (b.z.y θ)) (fun _ => 0) 0 := by
  have ha := b.valid.one_le
  have hj : EqJet (a-1) (fderiv ℝ b.H) (fun _ => 0) 0 := by
    simpa using! (b.H_jet.of_le (m := a - 1 + 1) (by omega)).fderiv
  obtain ⟨k, hv, hk⟩ : ∃ k, Vanish k b.z.y ∧ n ≤ a - 1 + k := by
    by_cases he : n = a
    · exact ⟨1, .degree_one (by rw [y_zero, hy he]), by omega⟩
    · exact ⟨0, .degree_zero _, by omega⟩
  exact Vanish.jet_apply (b.cd_H.fderiv_right (succ_le_add_two hn)) contDiffAt_const
    b.z.cd_y₀ hj hv hk

lemma scalar_jet {n : ℕ} (hn : n ≤ a) (hz : Vanish n b.z.P) (hk : Vanish n b.K)
    (hy : n = a → b.z.B = 0) :
    EqJet n b.row.P
      (fun θ => b.r.κ • b.z.P θ +
        (b.c • b.K θ 0 0 + -((b.r.b * θ) ⬝ᵥ grad b.z.P θ))) 0 := by
  have hq : EqJet n (fun θ => -(b.Hp θ ⬝ᵥ grad b.z.P θ))
      (fun θ => -((b.r.b * θ) ⬝ᵥ grad b.z.P θ)) 0 :=
    (Vanish.jet_bilinear dotProductB (b.cd_Hp.of_le (le_add_two hn))
      (contDiffAt_const.mul contDiffAt_id) b.z.cd_grad₀ b.Hp_jet (hz.grad_lt b.z.cd_P₀)
      (by omega)).neg
  have hr := Vanish.freeze (b.cd_radial hn) b.z.cd_P₀ hz
  have hg := Vanish.freeze (b.cd_grav hn) (b.cd_K hn) hk
  refine (b.response_jet.1.of_le hn).symm.trans ?_
  refine ((hr.fst.add (b.jet_DH hn hy)).add (hg.fst.add hq)).congr ?_ ?_
  · filter_upwards [b.split_near, b.sliced_near] with θ e hs
    rw [e, b.shape_formula hs]
    rfl
  · filter_upwards [b.symm_near] with θ hs
    rw [b.radial_fst, mul_comm _ b.r.κ, add_zero, b.grav_fst hs]
    rfl

def C (m : Multiset (Fin 2)) := b.c * coeff b.K m 0 0

lemma row_ang (m : through (Fin 2) a)
    (hz : Vanish m.val.card b.z.P) (hk : Vanish m.val.card b.K)
    (hy : m.val.card = a → b.z.B = 0) :
    b.row (.ang m) = (Mode.ang m).rate b.r * b.z (.ang m) + b.C m := by
  have hn := mem_through.mp m.property
  have hc := b.cd_K hn
  have hc₀ := contDiffAt_pi.mp hc 0
  have hr : ContDiffAt ℝ m.val.card (fun θ => b.r.κ • b.z.P θ) 0 :=
    (contDiffAt_const (c := b.r.κ)).smul b.z.cd_P₀
  have ht : ContDiffAt ℝ m.val.card (fun θ => b.c • b.K θ 0 0) 0 :=
    (contDiffAt_const (c := b.c)).smul (contDiffAt_pi.mp hc₀ 0)
  have hq : ContDiffAt ℝ m.val.card (fun θ => -((b.r.b * θ) ⬝ᵥ grad b.z.P θ)) 0 :=
    ((contDiffAt_const.mul contDiffAt_id).dotProduct b.z.cd_grad₀).neg
  rw [← coeff_P b.row, (b.scalar_jet hn hz hk hy).coeff_eq le_rfl,
    coeff_add hr (ht.add hq), coeff_add ht hq, coeff_neg,
    coeff_const_smul, coeff_const_smul, coeff_euler_weighted b.z.cd_P₀, coeff_P,
    coeff_apply hc₀, coeff_apply hc, b.valid.rate_ang, C]
  simp only [smul_eq_mul]
  rw [add_comm (b.c * _), ← add_assoc, ← sub_eq_add_neg, ← sub_mul]
  rfl

/-! ## Motion rows -/

lemma motion_jet {n : ℕ} (hn : n ≤ 1)
    (hz : Vanish (n+1) b.z.P) (hk : Vanish (n+1) b.K)
    (hy : Vanish n b.z.y) :
    EqJet n (fun θ => b.z.A *ᵥ (b.r.b * θ) + b.row.y θ)
      (fun θ => b.r.b * b.z.y θ + b.Q (grad b.z.P θ)) 0 := by
  have ha := hn.trans b.valid.one_le
  have hr := (EqJet.refl (b.cd_radial ha)).clm_apply (hz.jet b.z.cd_P₀ (by omega))
  have hg := (EqJet.refl (b.cd_grav ha)).clm_apply (hk.jet (b.cd_K ha) (by omega))
  have hq := Vanish.freeze (b.cd_shape ha) b.z.cd_grad₀ (hz.grad_lt b.z.cd_P₀)
  have hd := Vanish.freeze (b.cd_Hp.fderiv_right (succ_le_add_two ha)) b.z.cd_y₀ hy
  refine (b.response_jet.2.of_le hn).symm.trans ?_
  refine ((hr.snd.add hd).add (hg.snd.add hq.snd)).congr ?_ ?_
  · filter_upwards [b.split_near] with θ h
    exact congrArg Prod.snd h
  · refine .of_forall fun θ => ?_
    simp only [map_zero, Prod.snd_zero, zero_add, jet_diag b.Hp_jet]
    rfl

lemma row_move (hz : Vanish 1 b.z.P) (hk : Vanish 1 b.K) (i : Fin 2) :
    b.row (.move i) = (Mode.move (a := a) i).rate b.r * b.z (.move i) +
      b.Q (grad b.z.P 0) i := by
  have h := (b.motion_jet (Nat.zero_le 1) hz hk (.degree_zero _)).value
  rw [mul_zero, Matrix.mulVec_zero, zero_add, y_zero, y_zero] at h
  rw [b.valid.rate_move]
  exact congrFun h i

private lemma jet_dir {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F}
    (hj : EqJet 1 f g 0) (v : E) {u w : F}
    (hf : HasDerivAt (fun x => f (line 0 v x)) u 0)
    (hg : HasDerivAt (fun x => g (line 0 v x)) w 0) : u = w := by
  rw [hf.unique (along (hj.left.differentiableAt (by simp)) (hd_line 0 v) (line_zero ..)),
    hg.unique (along (hj.right.differentiableAt (by simp)) (hd_line 0 v) (line_zero ..)),
    hj.fderiv_eq le_rfl]

private lemma mat_eq (hz : Vanish 2 b.z.P) (hk : Vanish 2 b.K) (hy : b.z.B = 0)
    (v : V 2) :
    b.z.A *ᵥ (b.r.b * v) + b.row.A *ᵥ v =
    b.r.b * (b.z.A *ᵥ v) + b.Q (fderiv ℝ (grad b.z.P) 0 v) := by
  have hj := b.motion_jet le_rfl hz hk (.degree_one (by rw [y_zero, hy]))
  have h := hd_line 0 v
  have hd := along (cdDiff b.z.cd_grad₀) h (line_zero ..)
  apply jet_dir hj v
  · exact (hd_mat _ (h.const_mul b.r.b)).add ((hd_mat _ h).const_add b.row.B)
  · exact (((hd_mat _ h).const_add b.z.B).const_mul b.r.b).add
      (b.Q.hasFDerivAt.comp_hasDerivAt 0 hd)

lemma row_mat (hz : Vanish 2 b.z.P) (hk : Vanish 2 b.K) (hy : b.z.B = 0)
    (i j : Fin 2) :
    b.row (.mat i j) = (Mode.mat (a := a) i j).rate b.r * b.z (.mat i j) +
      b.Q (pd j (grad b.z.P) 0) i := by
  have h := b.mat_eq hz hk hy (Pi.single j 1)
  have e : b.r.b * Pi.single j 1 = b.r.b j • Pi.single j 1 := by
    funext l
    by_cases hl : l = j <;> simp [hl]
  rw [e, Matrix.mulVec_smul, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h
  have he : b.r.b j * b.z (.mat i j) + b.row (.mat i j) =
      b.r.b i * b.z (.mat i j) + b.Q (pd j (grad b.z.P) 0) i := congrFun h i
  rw [b.valid.rate_mat, sub_mul, sub_add_eq_add_sub, ← he, add_sub_cancel_left]

end Test

namespace Slot

variable {s w : Slot a}

namespace OK

variable (hs : s.OK)
include hs

lemma q_eq {θ v : V 2} (h : s.Aᵀ *ᵥ v = -grad s.P θ) : s.q θ = v := by
  rw [q, ← Matrix.mulVec_neg, ← h, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
    Matrix.mul_nonsing_inv _ hs.unit_det, Matrix.transpose_one, Matrix.one_mulVec]

variable (ha : 1 ≤ a)
  (hz : Vanish 2 (s.pre w).P) (hy : (s.pre w).B = 0)
include ha hz hy

lemma inert_profile : w.profile 0 = 0 := by
  rw [profile_eq, ← hs.DX_mul_pre ha, ← profile_eq, profile, y_zero, hy,
    hz.value (by decide), tx_zero_zero, Matrix.mulVec_zero]

lemma inert_grad : w.Aᵀ *ᵥ s.q 0 = -grad w.P 0 := by
  have hz' := (hz.grad_lt (s.pre w).cd_P₀).value (by decide)
  have hy' : w.y 0 = 0 := by
    simpa [profile] using congrArg sp (hs.inert_profile ha hz hy)
  funext i
  have h := hd_line (0 : V 2) (Pi.single i 1)
  have h₁ := along ((s.pre w).diff_P 0) h (line_zero ..)
  have h₂ := along (w.diff_P 0) h (line_zero ..)
  have h₃ := along (hs.diff_q 0) h (line_zero ..)
  have hw : HasDerivAt (fun x => w.y (line 0 (Pi.single i 1) x))
      (w.A *ᵥ Pi.single i 1) 0 :=
    (hd_mat _ h).const_add w.B
  have hd := (h₂.add (h₃.dotProduct hw)).div_const s.c
  have h0 : fderiv ℝ (s.pre w).P 0 (Pi.single i 1) = 0 := congrFun hz' i
  rw [h0, pre_P s w ha] at h₁
  rw [line_zero, hy', dotProduct_zero, zero_add, ← dot_move, dotProduct_single_one] at hd
  have e := div_eq_zero_iff.mp (hd.unique h₁)
  exact eq_neg_of_add_eq_zero_right (e.resolve_right hs.c_pos.ne')

lemma inert_line (x : ℝ) (ho : (line s w x).OK) :
    (line s w x).profile 0 = s.profile 0 ∧ (line s w x).q 0 = s.q 0 := by
  constructor
  · have hl := lin_profile (a := a) 0
    rw [line, hl.map_add s (x • w), hl.map_smul x w, hs.inert_profile ha hz hy,
      smul_zero, add_zero]
  · have hl := lin_grad_P (a := a) 0
    apply ho.q_eq
    rw [line, lin_A.map_add, lin_A.map_smul, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.add_mulVec, Matrix.smul_mulVec, hs.mulVec_q, hs.inert_grad ha hz hy,
      hl.map_add s (x • w), hl.map_smul x w, smul_neg, neg_add]

end OK

lemma OK.preDot_special (hs : s.OK) (ha : 1 ≤ a) (w u v : Slot a) :
    (s.preDot w u v).spin = v.spin ∧
    (s.preDot w u v).c = (v.c * s.c - w.c * u.c) / s.c ^ 2 := by
  have ho : (line s u 0).OK := by rw [line_zero]; exact hs
  have hd := hd_pre ho ha (hd_line s u) (hd_line w v)
  rw [line_zero, line_zero] at hd
  constructor
  · have h := lin_hasDerivAt lin_spin (hd_line w v)
    exact (lin_hasDerivAt lin_spin hd).unique h
  · have h := (lin_hasDerivAt lin_c (hd_line w v)).div (lin_hasDerivAt lin_c (hd_line s u))
      ho.c_pos.ne'
    rw [line_zero, line_zero] at h
    exact (lin_hasDerivAt lin_c hd).unique h

end Slot

namespace Test
open Slot

lemma row_special (b : Test a) (hk : b.k = 0)
    (hz : Vanish 2 b.z.P) (hy : b.z.B = 0) :
    b.row.spin = 0 ∧ b.row.c = 0 := by
  have he : ∀ᶠ x in 𝓝 0,
      (b.U x).spin = b.u.spin ∧
      (b.U x).c = (b.S x).c * (b.s.hv b.g b.t 0 - b.r.κ) := by
    filter_upwards [b.near_good] with x hx
    have hi : (b.S x).profile 0 = b.s.profile 0 ∧ (b.S x).q 0 = b.s.q 0 :=
      b.ok.inert_line b.valid.one_le hz hy x hx.ok
    have hp : (b.S x).pt b.t = b.s.pt b.t := by
      rw [← site_zero, ← site_zero, site, site, hi.1]
    simp only [U, gLine, hk, smul_zero, add_zero, field_spin, hp, Slot.slope,
      field_c, hv, hi.1, hi.2]
    exact ⟨rfl, trivial⟩
  have hs := (lin_hasDerivAt lin_spin b.hd_U).unique
    ((hasDerivAt_const 0 b.u.spin).congr_of_eventuallyEq (he.mono fun _ hx => hx.1))
  have hd := (lin_hasDerivAt lin_c b.hd_S).mul_const (b.s.hv b.g b.t 0 - b.r.κ)
  have hc := (lin_hasDerivAt lin_c b.hd_U).unique
    (hd.congr_of_eventuallyEq (he.mono fun _ hx => hx.2))
  have hr := b.ok.preDot_special b.valid.one_le b.w b.u b.v
  refine ⟨hr.1.trans hs, hr.2.trans ?_⟩
  rw [hc, u, field_c, mul_assoc, mul_comm _ b.s.c, sub_self, zero_div]

end Test

/-! ## Homogeneous triangularity -/

lemma Slot.vanish {z : Slot a} {n : ℕ} (hn : n ≤ a+1)
    (hz : ∀ m : through (Fin 2) a, m.val.card < n → z (.ang m) = 0) :
    Vanish n z.P := by
  intro m hm
  let s : through (Fin 2) a := ⟨m, mem_through.mpr (by omega)⟩
  exact (z.coeff_P s).trans (hz s hm)

lemma Slot.pd_grad (z : Slot a) (i j : Fin 2) :
    pd j (grad z.P) 0 i = coeff z.P (i ::ₘ {j}) := by
  rw [← coeff_grad z.cd_P₀]
  change _ = coeff (grad z.P) (j ::ₘ 0) _
  rw [← coeff_pd _ z.cd_grad₀, coeff_empty]

namespace Test

/-- Zero metric variation. -/
def homogeneous {r : Rates} {g : Met} {t : ℝ} {s : Slot a} (hr : r.Valid a)
    (hg : Good g t s) (w : Slot a) : Test a where
  r := r
  g := g
  t := t
  s := s
  w := w
  k := 0
  valid := hr
  good := hg
  ck := contDiffAt_const
  symm := .of_forall fun _ => Matrix.isSymm_zero

variable (b : Test a) (hk : b.k = 0)
open Slot
include hk

lemma K_zero : b.K = fun _ => 0 := by
  funext θ
  rw [K, hk, metric, Pi.zero_apply, zero_pull]

lemma vanish_K {d : ℕ} : Vanish d b.K := by rw [b.K_zero hk]; exact .fun_zero

lemma C_zero (m : Multiset (Fin 2)) : b.C m = 0 := by
  rw [C, b.K_zero hk, coeff_zero, Matrix.zero_apply, mul_zero]

lemma move_diag (hz : Vanish 2 b.z.P) (i : Fin 2) :
    b.row (.move i) = (Mode.move (a := a) i).rate b.r * b.z (.move i) := by
  rw [b.row_move (hz.mono (by decide)) (b.vanish_K hk),
    (hz.grad_lt b.z.cd_P₀).value (by decide), map_zero, Pi.zero_apply, add_zero]

lemma mat_diag (hz : Vanish 3 b.z.P) (hy : b.z.B = 0) (i j : Fin 2) :
    b.row (.mat i j) = (Mode.mat (a := a) i j).rate b.r * b.z (.mat i j) := by
  have hd : pd j (grad b.z.P) 0 = 0 :=
    funext fun l => (b.z.pd_grad l j).trans (hz _ (by simp))
  rw [b.row_mat (hz.mono (by decide)) (b.vanish_K hk) hy,
    hd, map_zero, Pi.zero_apply, add_zero]

lemma triangular (i : Mode a) (hz : ∀ j : Mode a, i.level < j.level → b.z j = 0) :
    b.row i = i.rate b.r * b.z i := by
  have ha := b.valid.large
  have hv (h : i.level ≤ 2) : Vanish 3 b.z.P := by
    refine Slot.vanish (by omega) (fun m hm => hz (.ang m) ?_)
    change _ < 1 + 2 * (a - m.val.card)
    omega
  have hy (h : i.level < 2) : b.z.B = 0 := funext fun j => hz (.move j) h
  have hs (h : i.level < 2) := b.row_special hk ((hv h.le).mono (by decide)) (hy h)
  cases i with
  | ang m =>
    have hm := mem_through.mp m.property
    have hm' : Vanish m.val.card b.z.P := by
      refine Slot.vanish (by omega) (fun s hs => hz (.ang s) ?_)
      simp only [Mode.level]
      omega
    rw [b.row_ang m hm' (b.vanish_K hk) (fun he => hy (by simp [Mode.level, he])),
      b.C_zero hk, add_zero]
  | move i => exact b.move_diag hk ((hv le_rfl).mono (by decide)) i
  | mat i j =>
    have h : (Mode.mat (a := a) i j).level < 2 := by simp [Mode.level]
    exact b.mat_diag hk (hv h.le) (hy h) i j
  | scale =>
    rw [b.valid.rate_zero_iff.mpr (show (Mode.scale (a := a)).neutral from trivial), zero_mul]
    exact (hs (by simp [Mode.level])).2
  | spin =>
    rw [b.valid.rate_zero_iff.mpr (show (Mode.spin (a := a)).neutral from trivial), zero_mul]
    exact (hs (by simp [Mode.level])).1

end Test

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame
