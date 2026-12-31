module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR.Chart

/-!
# Vector field commutations

* First-order identities with `Z`: brackets with ordinary and good derivatives,
  and mutual brackets.
* Thus gradient bounds through order `k` are equivalent whether we commute the
  field or its gradient. Similarly for the good derivatives. We give `J` versions,
  using `Chart`.
* Commutation of a multiple of the flat wave operator with each `Z`.
* Tame products: `Tame` packages a low-order `J` estimate and a high-order
  estimate with a loss. These estimates compose without multiplying losses.
* Commuting waves: for a variable principal operator as in `j_commuted`,
  a bound for the wave source through top order implies the analogous bound
  for the commuted sources. We can allow the high-order loss, as we have tame
  estimates on the principal perturbation and field gradients, and can
  decompose the perturbation favorably with respect to the fields.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Topology Ultra PDE Matrix
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

open scoped ContDiff

variable {E F G : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {k : ℕ} {i : Fin 4}

section

variable {p : V 4} {f g : V 4 → E}

/-! ## Calculus rules for `Z` -/

lemma Z_congr (h : f =ᶠ[𝓝 p] g) : Z i f p = Z i g p := by
  rw [Z, Z, h.fderiv_eq]

lemma Z_eq (f : V 4 → E) (i : Fin 4) (p : V 4) :
    Z i f p = ∑ j, field i p j • pd j f p :=
  fderiv_apply_eq_sum_pd f p _

lemma Z_comp {g : E → F} (hg : DifferentiableAt ℝ g (f p))
    (hf : DifferentiableAt ℝ f p) :
    Z i (fun q => g (f q)) p = fderiv ℝ g (f p) (Z i f p) := by
  rw [Z, fderiv_fun_comp _ hg hf]
  rfl

lemma Z_map (L : E →L[ℝ] F) (hf : DifferentiableAt ℝ f p) :
    Z i (fun q => L (f q)) p = L (Z i f p) := by
  rw [Z_comp L.differentiableAt hf, L.fderiv]

lemma Z_const (c : E) : Z i (fun _ => c) p = 0 := by
  rw [Z, fderiv_const_apply]
  rfl

lemma Z_add (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    Z i (fun q => f q + g q) p = Z i f p + Z i g p := by
  rw [Z, fderiv_fun_add hf hg]
  rfl

lemma Z_sub (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    Z i (fun q => f q - g q) p = Z i f p - Z i g p := by
  rw [Z, fderiv_fun_sub hf hg]
  rfl

lemma Z_neg : Z i (fun q => -f q) p = -Z i f p := by
  rw [Z, fderiv_fun_neg]
  rfl

lemma Z_sum {ι : Type*} [Fintype ι] {f : ι → V 4 → E}
    (hf : ∀ j, DifferentiableAt ℝ (f j) p) :
    Z i (fun q => ∑ j, f j q) p = ∑ j, Z i (f j) p := by
  rw [Z, fderiv_fun_sum (fun j _ => hf j), _root_.sum_apply]
  rfl

lemma Z_smul {c : V 4 → ℝ} (hc : DifferentiableAt ℝ c p) (hf : DifferentiableAt ℝ f p) :
    Z i (fun q => c q • f q) p = Z i c p • f p + c p • Z i f p := by
  rw [Z, fderiv_fun_smul hc hf, add_comm]
  rfl

lemma Z_mul {f g : V 4 → ℝ} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    Z i (fun q => f q * g q) p = Z i f p * g p + f p * Z i g p :=
  Z_smul hf hg

lemma Z_clm_apply {g : V 4 → E →L[ℝ] F} (hg : DifferentiableAt ℝ g p)
    (hf : DifferentiableAt ℝ f p) :
    Z i (fun q => g q (f q)) p = Z i g p (f p) + g p (Z i f p) := by
  rw [Z, fderiv_clm_apply hg hf, _root_.add_apply, add_comm]
  rfl

lemma Z_bilinear (B : E →L[ℝ] F →L[ℝ] G) {g : V 4 → F}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    Z i (fun q => B (f q) (g q)) p = B (Z i f p) (g p) + B (f p) (Z i g p) := by
  have h : DifferentiableAt ℝ (fun q => B (f q)) p := B.differentiableAt.comp _ hf
  rw [Z_clm_apply h hg, Z_map B hf]

lemma Z_t (i : Fin 4) (p : V 4) : Z i t p = t (field i p) := fderiv_t _ _

/-! ## Brackets -/

lemma fderiv_field (i : Fin 4) (p v : V 4) :
    fderiv ℝ (field i) p v = field i v :=
  congrArg (fun d : V 4 →L[ℝ] V 4 => d v) ((fieldCLM i).fderiv (x := p))

private lemma bracket_Z {u : V 4 → V 4}
    (hu : DifferentiableAt ℝ u p) (hf : ContDiffAt ℝ 2 f p) (i : Fin 4) :
    fderiv ℝ (Z i f) p (u p) - Z i (fun q => fderiv ℝ f q (u q)) p =
    fderiv ℝ f p (field i (u p) - Z i u p) := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have he := (cd_field (p := p) i).differentiableAt one_ne_zero
  have hs := hf.isSymmSndFDerivAt (by simp)
  rw [Z_clm_apply hd hu]
  unfold Z
  rw [fderiv_clm_apply hd he, _root_.add_apply, ContinuousLinearMap.flip_apply,
    hs.eq, ContinuousLinearMap.comp_apply, fderiv_field, map_sub, add_comm, add_sub_add_left_eq_sub]

lemma pd_Z_sub (hf : ContDiffAt ℝ 2 f p) (i j : Fin 4) :
    pd j (Z i f) p - Z i (pd j f) p =
    fderiv ℝ f p (field i (Pi.single j 1)) := by
  have h := bracket_Z (differentiableAt_const (Pi.single j 1)) hf i
  rw [Z_const, sub_zero] at h
  exact h

lemma pd_Z (hf : ContDiffAt ℝ 2 f p) (i j : Fin 4) :
    pd j (Z i f) p = Z i (pd j f) p + ∑ a, field i (Pi.single j 1) a • pd a f p := by
  rw [← sub_eq_iff_eq_add', pd_Z_sub hf, fderiv_apply_eq_sum_pd]

lemma Z_Z_sub (hf : ContDiffAt ℝ 2 f p) (i j : Fin 4) :
    Z i (Z j f) p - Z j (Z i f) p =
    fderiv ℝ f p (field j (field i p) - field i (field j p)) := by
  have h := bracket_Z ((cd_field i).differentiableAt one_ne_zero) hf j
  rwa [show Z j (field i) p = field i (field j p) from fderiv_field _ _ _] at h

lemma Z_scale_comm (hf : ContDiffAt ℝ 2 f p) (i : Fin 4) :
    Z i (Z 0 f) p = Z 0 (Z i f) p := by
  rw [← sub_eq_zero, Z_Z_sub hf, field_zero, field_zero, sub_self, map_zero]

lemma Inside.boost_comm (hp : Inside p) (hf : ContDiffAt ℝ 2 f p) (i j : Fin 3) :
    Z i.succ (Z j.succ f) p - Z j.succ (Z i.succ f) p =
    n p i • Z j.succ f p - n p j • Z i.succ f p := by
  rw [Z_Z_sub hf]
  unfold Z
  rw [← map_smul, ← map_smul, ← map_sub]
  congr 1
  simp only [field_succ, sp_tx, t_tx, ← tx_smul, ← Pi.single_smul,
    smul_eq_mul, ← tx_sub]
  have h (k : Fin 3) : n p k * t p = sp p k := by rw [mul_comm, mul_n hp.t_pos.ne']
  rw [h, h]
  congr 1
  simp only [Pi.single_apply, eq_comm (a := j) (b := i), sub_self]
  rw [← mul_n hp.t_pos.ne', ← mul_n hp.t_pos.ne']
  ring

lemma Inside.smul_X (hp : Inside p) (i : Fin 3) (f : V 4 → E) :
    t p • X i f p = Z i.succ f p := by
  rw [hp.X_Z, smul_inv_smul₀ hp.t_pos.ne']

lemma Inside.cd_X (hp : Inside p) (hf : ContDiffAt ℝ k f p)
    (i : Fin 3) {l : ℕ} (hl : l + 1 ≤ k) :
    ContDiffAt ℝ l (X i f) p :=
  ((cd_t.inv hp.t_pos.ne').smul (cd_Z hf i.succ hl)).congr_of_eventuallyEq
    (hp.eventually.mono fun _ h => h.X_Z i f)

private lemma Inside.bracket_X (hp : Inside p) (hf : ContDiffAt ℝ 2 f p)
    (i : Fin 3) (j : Fin 4) :
    t p • (X i (Z j f) p - Z j (X i f) p) =
      (Z i.succ (Z j f) p - Z j (Z i.succ f) p) + t (field j p) • X i f p := by
  have e : Z i.succ f =ᶠ[𝓝 p] (fun q => t q • X i f q) :=
    hp.eventually.mono fun _ h => (h.smul_X i f).symm
  have hd : ContDiffAt ℝ (2 : ℕ) f p := by exact_mod_cast hf
  have hx := (hp.cd_X hd i (l := 1) le_rfl).differentiableAt (by simp)
  rw [smul_sub, hp.smul_X, Z_congr e, Z_smul diff_t hx, Z_t]
  abel

lemma Inside.X_scale_comm (hp : Inside p) (hf : ContDiffAt ℝ 2 f p) (i : Fin 3) :
    X i (Z 0 f) p - Z 0 (X i f) p = X i f p := by
  apply (smul_right_inj hp.t_pos.ne').mp
  rw [hp.bracket_X hf, Z_scale_comm hf, sub_self, field_zero, zero_add]

lemma Inside.X_boost_comm (hp : Inside p) (hf : ContDiffAt ℝ 2 f p) (i j : Fin 3) :
    X i (Z j.succ f) p - Z j.succ (X i f) p = n p i • X j f p := by
  apply (smul_right_inj hp.t_pos.ne').mp
  rw [hp.bracket_X hf, hp.boost_comm hf, field_succ, t_tx,
    ← mul_n hp.t_pos.ne', mul_comm, mul_smul, hp.smul_X, sub_add_cancel,
    smul_comm (t p), hp.smul_X]

end

/-! ## Field estimates before or after commuting

The key property is stability: the commutator of a `Z` with one of our
derivatives can be estimated at the same scale as those derivatives.
-/

section

variable {p : Hy (V 4)} {a : Hy ℝ} {f : Hy (V 4 → E)}

lemma Reg.eventually_two (hf : Reg 2 f p) :
    Ev (∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 f q) := by
  simpa only [Nat.cast_ofNat] using hf.eventually

variable {ι : Type*}

private structure Stable (D : ι → (V 4 → E) → V 4 → E) (a : Hy ℝ) (p : Hy (V 4)) :
    Prop where
  reg {k : ℕ} {f : Hy (V 4 → E)} :
    Reg (k + 1) f p → ∀ i, Reg k (D i f) p
  comm {k : ℕ} {f : Hy (V 4 → E)} (hd : Reg 2 f p) (h : ∀ i, J k a (D i f) p)
    (i : ι) (j : Fin 4) : J k a (fun q => D i (Z j f) q - Z j (D i f) q) p

private lemma stable_pd (hp : Good p) : Stable (E := E) pd a p where
  reg hd i := hd.pd i le_rfl
  comm {k f} hd h i j := by
    have hc : J k a (fun q => ∑ b, field j (Pi.single i 1) b • pd b f q) p :=
      .sum fun b => (J.std _).smul_one_left (h b)
    apply hc.congr hp
    exact hd.eventually_two.mono fun he => he.mono fun _ hf => by
      dsimp only
      rw [pd_Z hf, add_sub_cancel_left]

protected lemma Reg.X (hf : Reg (k + 1) f p) (hp : Good p) (i : Fin 3) :
    Reg k (X i f) p :=
  (hp.ev.and hf.ev).mono fun h => h.1.cd_X h.2 i le_rfl

lemma Good.still (hp : Good p) : Ev (∀ᶠ q in 𝓝 p, Inside q) :=
  hp.ev.mono fun h => h.eventually

private lemma stable_X (hp : Good p) : Stable (E := E) X a p where
  reg hd := hd.X hp
  comm hd h i j := by
    cases j using Fin.cases with
    | zero =>
      apply (h i).congr hp
      exact (hp.still.and hd.eventually_two).mono fun he =>
        (he.1.and he.2).mono fun _ hh => hh.1.X_scale_comm hh.2 i
    | succ j =>
      apply ((hp.j_n.apply i).smul_one_left (h j)).congr hp
      exact (hp.still.and hd.eventually_two).mono fun he =>
        (he.1.and he.2).mono fun _ hh => hh.1.X_boost_comm hh.2 i j

variable {D : ι → (V 4 → E) → V 4 → E}

private lemma Stable.snip (hs : Stable D a p) (hp : Good p) (hd : Reg 2 f p)
    (h : ∀ i, J (k + 1) a (D i f) p) (j : Fin 4) (i : ι) :
    J k a (D i (Z j f)) p :=
  ((hs.comm hd (fun b => (h b).of_le (Nat.le_succ k)) i j).add ((h i).Z hp j)).congr_all
    fun _ => (sub_add_cancel _ _).symm

private lemma Stable.iter (hs : Stable D a p) (hp : Good p) (hd : Reg (k + 1) f p)
    (h : ∀ i, J k a (D i f) p) (I : List (Fin 4)) {l : ℕ} (hl : l + I.length ≤ k) (i : ι) :
    J l a (D i (Zpow I f)) p := by
  induction I generalizing l i with
  | nil => exact (h i).of_le hl
  | cons j I ih =>
    rw [List.length_cons] at hl
    exact hs.snip hp (hd.Zpow I (by omega)) (ih (l := l + 1) (by omega)) j i

private lemma Stable.of_word (hs : Stable D a p) (hp : Good p) (hd : Reg (k + 1) f p)
    (h : ∀ I : List (Fin 4), I.length ≤ k → ∀ i, ‖D i (Zpow I f) p‖ ≲ a) (i : ι) :
    J k a (D i f) p := by
  induction k generalizing f i with
  | zero => exact .of_order_zero hp (hs.reg hd i) (h [] le_rfl i)
  | succ k ih =>
    have hlo : ∀ i, J k a (D i f) p :=
      ih (hd.of_le (Nat.le_succ _)) fun I hI => h I (Nat.le_succ_of_le hI)
    apply J.of_Z hp ((hs.reg hd i).diff (Nat.succ_pos _)) (h [] (Nat.zero_le _) i)
    intro j
    have hsnip : J k a (D i (Z j f)) p := by
      apply ih (hd.Z j le_rfl)
      intro I hI b
      simpa only [Zpow_snoc] using h (I ++ [j]) (by simpa) b
    exact (hsnip.sub (hs.comm (hd.of_le (by omega)) hlo i j)).congr_all
      fun _ => (sub_sub_cancel _ _).symm

lemma J.grad_iter (h : J k a (grad f) p) (hp : Good p) (hd : Reg (k + 1) f p)
    (I : List (Fin 4)) {l : ℕ} (hl : l + I.length ≤ k) :
    J l a (grad (Zpow I f)) p :=
  .pi <| (stable_pd hp).iter hp hd (fun i => h.apply i) I hl

lemma J.grad_word (h : J k a (grad f) p) (hp : Good p) (hd : Reg (k + 1) f p)
    (I : List (Fin 4)) (hl : I.length ≤ k) (i : Fin 4) :
    ‖pd i (Zpow I f) p‖ ≲ a :=
  ((h.grad_iter hp hd I (l := 0) (by rwa [zero_add])).apply i).val hp

lemma J.grad_of_word (hp : Good p) (hd : Reg (k + 1) f p)
    (h : ∀ I : List (Fin 4), I.length ≤ k → ∀ i, ‖pd i (Zpow I f) p‖ ≲ a) :
    J k a (grad f) p :=
  .pi <| (stable_pd hp).of_word hp hd h

lemma J.grad_real {f : Hy (V 4 → ℝ)} (h : J k a (grad f) p) (hp : Good p) (hd : Reg (k + 1) f p)
    (I : List (Fin 4)) (hl : I.length ≤ k) (i : Fin 4) :
    pd i (Zpow I f) p ≲ a :=
  (abs_same _).2.trans (h.grad_word hp hd I hl i)

lemma j_X_iter (hp : Good p) (hd : Reg (k + 1) f p)
    (h : ∀ i, J k a (X i f) p) (I : List (Fin 4)) {l : ℕ} (hl : l + I.length ≤ k)
    (i : Fin 3) : J l a (X i (Zpow I f)) p :=
  (stable_X hp).iter hp hd h I hl i

lemma j_X_of_word (hp : Good p) (hd : Reg (k + 1) f p)
    (h : ∀ I : List (Fin 4), I.length ≤ k → ∀ i, ‖X i (Zpow I f) p‖ ≲ a) :
    ∀ i, J k a (X i f) p :=
  (stable_X hp).of_word hp hd h

/-! ### Commutator bounds -/

lemma j_Z_pd_sub (hp : Good p) (hd : Reg 2 f p) (h : ∀ j, J k a (pd j f) p)
    (i j : Fin 4) : J k a (fun q => Z i (pd j f) q - pd j (Z i f) q) p :=
  ((stable_pd hp).comm hd h j i).neg.congr_all fun _ => (neg_sub _ _).symm

lemma j_Z_Z_sub (hp : Good p) (hd : Reg 2 f p) (h : ∀ j, J k a (Z j f) p)
    (i j : Fin 4) : J k a (fun q => Z i (Z j f) q - Z j (Z i f) q) p := by
  cases i using Fin.cases with
  | zero =>
    apply J.zero.congr hp
    exact hd.eventually_two.mono fun he => he.mono fun _ hf =>
      sub_eq_zero.mpr (Z_scale_comm hf j).symm
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      apply J.zero.congr hp
      exact hd.eventually_two.mono fun he => he.mono fun _ hf =>
        sub_eq_zero.mpr (Z_scale_comm hf i.succ)
    | succ j =>
      apply (((hp.j_n.apply i).smul_one_left (h j.succ)).sub
        ((hp.j_n.apply j).smul_one_left (h i.succ))).congr hp
      exact (hp.still.and hd.eventually_two).mono fun he =>
        (he.1.and he.2).mono fun _ hh => hh.1.boost_comm hh.2 i j

lemma J.grad_comm (h : J (k + 1) a (grad f) p) (hp : Good p) (hd : Reg 3 f p)
    (i j b : Fin 4) :
    J k a (fun q => Z i (Z j (pd b f)) q - Z j (pd b (Z i f)) q) p := by
  have h1 := j_Z_Z_sub hp (hd.pd b le_rfl) (fun z => (h.apply b).Z hp z) i j
  have hr : Reg 2 f p := hd.of_le (by decide)
  have h2 := (j_Z_pd_sub hp hr (fun z => h.apply z) i b).Z hp j
  apply (h1.add h2).congr hp
  have hd1 : Reg 1 (Z i (pd b f)) p := (hd.pd b (l := 2) le_rfl).Z i le_rfl
  have hd2 : Reg 1 (pd b (Z i f)) p := (hd.Z i (l := 2) le_rfl).pd b le_rfl
  exact ((hd1.diff le_rfl).and (hd2.diff le_rfl)).mono fun he =>
    (he.1.and he.2).mono fun _ hh => by
      dsimp only
      rw [Z_sub hh.1 hh.2, sub_add_sub_cancel]

end

/-! ## Commuting the flat wave operator -/

section
open SmoothBranching.Extensions

variable {p : V 4} {f : V 4 → E}

lemma flat_eq (f : V 4 → E) (p : V 4) :
    wavePrincipal (eta 4) f p =
    -pd 0 (pd 0 f) p + ∑ i : Fin 3, pd i.succ (pd i.succ f) p := by
  simp only [wavePrincipal, eta, diagonal_apply, ite_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Fin.sum_univ_succ]
  simp

private lemma cd_der_two (hf : ContDiffAt ℝ 3 f p) (i : Fin 4) :
    ContDiffAt ℝ 2 (pd i f) p :=
  hf.pd i (by norm_num)

private lemma diff_diag (hf : ContDiffAt ℝ 3 f p) (i : Fin 4) :
    DifferentiableAt ℝ (pd i (pd i f)) p :=
  ((cd_der_two hf i).pd i (m := 1) (by norm_num)).differentiableAt one_ne_zero

lemma pd_diag_Z (hf : ContDiffAt ℝ 3 f p) (i j : Fin 4) :
    pd j (pd j (Z i f)) p =
      Z i (pd j (pd j f)) p +
      (2 : ℝ) • fderiv ℝ (pd j f) p (field i (Pi.single j 1)) := by
  let v := field i (Pi.single j 1)
  have hd : ContDiffAt ℝ 2 f p := hf.of_le (by norm_num)
  have e : pd j (Z i f) =ᶠ[𝓝 p] (fun q => Z i (pd j f) q + ∑ a, v a • pd a f q) :=
    (hd.eventually (by simp)).mono fun _ h => pd_Z h i j
  have hz : DifferentiableAt ℝ (Z i (pd j f)) p :=
    (cd_Z (k := 2) (l := 1) (by exact_mod_cast cd_der_two hf j) i le_rfl).differentiableAt (by simp)
  have hv (a : Fin 4) : DifferentiableAt ℝ (fun q => v a • pd a f q) p :=
    ((cd_der_two hf a).differentiableAt (by norm_num)).const_smul _
  have hs : DifferentiableAt ℝ (fun q => ∑ a, v a • pd a f q) p :=
    .fun_sum fun a _ => hv a
  rw [e.pd_eq, pd_fun_add hz hs, pd_fun_sum (fun a _ => hv a), pd_Z (cd_der_two hf j),
    fderiv_apply_eq_sum_pd, two_smul, ← add_assoc]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by rw [pd_fun_const_smul, pd_comm hd j a]

private lemma diag_trace (hf : ContDiffAt ℝ 2 f p) (i : Fin 4) :
    -fderiv ℝ (pd 0 f) p (field i (Pi.single 0 1)) +
    ∑ j : Fin 3, fderiv ℝ (pd j.succ f) p (field i (Pi.single j.succ 1)) =
    if i = 0 then wavePrincipal (eta 4) f p else 0 := by
  cases i using Fin.cases with
  | zero =>
    simp only [field_zero, ite_eq_left, flat_eq]
    rfl
  | succ i =>
    simp only [field_succ, sp_single_zero, Pi.zero_apply, t, Pi.single_eq_same,
      tx_single_succ, sp_single_succ, Pi.single_apply, Ne.symm (Fin.succ_ne_zero _),
      ite_false, Pi.single_zero, tx_single_zero, ite_eq_right i.succ_ne_zero]
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left rfl, neg_add_eq_zero]
      exact pd_comm hf i.succ 0
    · intro j _ hj
      rw [ite_eq_right (Ne.symm hj), Pi.single_zero, map_zero]
    · simp

lemma flat_comm (hf : ContDiffAt ℝ 3 f p) (i : Fin 4) :
    wavePrincipal (eta 4) (Z i f) p =
    Z i (wavePrincipal (eta 4) f) p +
    (2 : ℝ) • (if i = 0 then wavePrincipal (eta 4) f p else 0) := by
  have h0 : DifferentiableAt ℝ (fun q => -pd 0 (pd 0 f) q) p := (diff_diag hf 0).neg
  have hs : DifferentiableAt ℝ (fun q => ∑ j : Fin 3, pd j.succ (pd j.succ f) q) p :=
    .fun_sum fun j _ => diff_diag hf j.succ
  have hd : ContDiffAt ℝ 2 f p := hf.of_le (by norm_num)
  rw [← diag_trace hd, funext (flat_eq f), flat_eq, Z_add h0 hs, Z_neg,
    Z_sum (fun j : Fin 3 => diff_diag hf j.succ), smul_add, smul_neg, Finset.smul_sum]
  simp only [pd_diag_Z hf, Finset.sum_add_distrib]
  abel

def coneSq (p : V 4) : ℝ := t p * t p - rad (sp p) ^ 2

lemma Inside.coneSq_eq (hp : Inside p) : coneSq p = t p * Q p := by
  rw [coneSq, hp.t_mul_Q', rad_sq]

lemma cd_coneSq {m : ℕ∞ω} : ContDiffAt ℝ m coneSq p :=
  (cd_t.mul cd_t).sub (contDiff_sq_rad.comp contDiff_sp).contDiffAt

lemma Z_coneSq (i : Fin 4) (p : V 4) : Z i coneSq p = if i = 0 then 2 * coneSq p else 0 := by
  have hr : DifferentiableAt ℝ (fun x => rad x ^ 2) (sp p) :=
    contDiff_sq_rad.contDiffAt.differentiableAt one_ne_zero
  have hs : DifferentiableAt ℝ (fun q => rad (sp q) ^ 2) p := hr.comp _ (differentiable_sp _)
  have ht : DifferentiableAt ℝ (fun q => t q * t q) p := diff_t.mul diff_t
  unfold coneSq
  rw [Z_sub ht hs, Z_mul diff_t diff_t, Z_t, Z_comp hr (differentiable_sp _),
    fderiv_sq_rad, Z, fderiv_sp, rad_sq]
  cases i using Fin.cases with
  | zero =>
    rw [field_zero, ite_eq_left rfl]
    ring
  | succ i =>
    rw [field_succ, t_tx, sp_tx, dotProduct_single, ite_eq_right i.succ_ne_zero]
    ring

lemma diff_flat (hf : ContDiffAt ℝ 3 f p) :
    DifferentiableAt ℝ (wavePrincipal (eta 4) f) p := by
  rw [funext (flat_eq f)]
  exact (diff_diag hf 0).neg.add (.fun_sum fun j _ => diff_diag hf j.succ)

lemma coneSq_comm_flat (hf : ContDiffAt ℝ 3 f p) (i : Fin 4) :
    Z i (fun q => coneSq q • wavePrincipal (eta 4) f q) p =
      coneSq p • wavePrincipal (eta 4) (Z i f) p := by
  rw [Z_smul (cd_coneSq.differentiableAt one_ne_zero) (diff_flat hf),
    Z_coneSq, flat_comm hf, smul_add, add_comm]
  split
  · rw [mul_comm, mul_smul]
  · rw [smul_zero, smul_zero, zero_smul]

end

/-! ## Tame products

We will estimate nonlinear expressions after commuting. At low orders
we have estimates from bootstrap, and at high orders we allow a loss
depending on the point (from an energy density). We need product estimates
that do not multiply two high-order bounds.
-/

section

variable {p : Hy (V 4)} {a b c : Hy ℝ}
variable {f : Hy (V 4 → E)} {g : Hy (V 4 → F)}

/-- Estimate a product from separate cost estimates at complementary orders.
This also handles many shifted-order variants used for commutators. -/
lemma j_cross (B : E →L[ℝ] F →L[ℝ] G) (hp : Good p)
    (h : ∀ i j : ℕ, i + j = k → ∃ a b : Hy ℝ, J i a f p ∧ J j b g p ∧ a * b ≲ c) :
    J k c (fun q => B (f q) (g q)) p := by
  induction k generalizing f g with
  | zero =>
    obtain ⟨_, _, hf, hg, hb⟩ := h 0 0 rfl
    exact (hf.bilinear B hg).mono hb
  | succ k ih =>
    obtain ⟨_, _, hf, hg', hb⟩ := h (k + 1) 0 rfl
    obtain ⟨_, _, _, hg, _⟩ := h 0 (k + 1) (zero_add _)
    have he := ((hf.reg hp).diff (Nat.succ_pos _)).and ((hg.reg hp).diff (Nat.succ_pos _))
    apply J.of_Z hp
    · exact he.mono fun h' => (h'.1.and h'.2).mono fun _ hh =>
        (B.differentiableAt.comp _ hh.1).clm_apply hh.2
    · exact ((hf.of_le (Nat.zero_le _)).bilinear B hg').val hp |>.trans hb
    · intro z
      have h1 : J k c (fun q => B (Z z f q) (g q)) p := by
        apply ih
        intro i j hij
        obtain ⟨a, b, hf, hg, hb⟩ := h (i + 1) j (by omega)
        exact ⟨a, b, hf.Z hp z, hg, hb⟩
      have h2 : J k c (fun q => B (f q) (Z z g q)) p := by
        apply ih
        intro i j hij
        obtain ⟨a, b, hf, hg, hb⟩ := h i (j + 1) (by omega)
        exact ⟨a, b, hf, hg.Z hp z, hb⟩
      exact (h1.add h2).congr hp <| he.mono fun h' =>
        (h'.1.and h'.2).mono fun _ hh => Z_bilinear B hh.1 hh.2

/-- Two regularity tiers at a point. -/
structure Tiers (p : Hy (V 4)) where
  good : Good p
  lo : ℕ
  top : ℕ
  order : lo ≤ top
  twice : top ≤ 2 * lo
  loss : Hy ℝ
  one : 1 ≲ loss

/-- Bound in both tiers. -/
structure Tame (s : Tiers p) (a : Hy ℝ) (f : Hy (V 4 → E)) : Prop where
  low : J s.lo a f p
  high : J s.top (s.loss * a) f p

def Tiers.pen (s : Tiers p) (i : ℕ) : Hy ℝ := if i ≤ s.lo then 1 else s.loss

lemma Tiers.pen_lower (s : Tiers p) (k : ℕ) : 1 ≲ s.pen k := by
  by_cases h : k ≤ s.lo
  · simpa only [pen, ite_eq_left h] using Bound.refl 1
  · simpa only [pen, ite_eq_right h] using s.one

lemma Tiers.pen_upper (s : Tiers p) (k : ℕ) : s.pen k ≲ s.loss := by
  by_cases h : k ≤ s.lo
  · simpa only [pen, ite_eq_left h] using s.one
  · simpa only [pen, ite_eq_right h] using Bound.refl s.loss

lemma Tiers.pen_prod_high (s : Tiers p) {i j : ℕ} (h : i + j ≤ s.top + 1) :
    s.pen i * s.pen j ≲ s.loss := by
  have hor : i ≤ s.lo ∨ j ≤ s.lo := by have := s.twice; omega
  rcases hor with hi | hj
  · simpa only [pen, ite_eq_left hi, one_mul] using s.pen_upper j
  · simpa only [pen, ite_eq_left hj, mul_one] using s.pen_upper i

lemma Tiers.pen_prod (s : Tiers p) {i j : ℕ} (h : i + j ≤ k) (hk : k ≤ s.top) :
    s.pen i * s.pen j ≲ s.pen k := by
  by_cases hl : k ≤ s.lo
  · have hi : i ≤ s.lo := by omega
    have hj : j ≤ s.lo := by omega
    simpa only [pen, ite_eq_left hi, ite_eq_left hj, ite_eq_left hl, one_mul] using Bound.refl 1
  · simpa only [pen, ite_eq_right hl] using s.pen_prod_high (i := i) (j := j) (by omega)

variable {s : Tiers p}

namespace Tame

lemma of_j (h : J s.top a f p) : Tame s a f where
  low := h.of_le s.order
  high := h.mono (by simpa only [one_mul] using s.one.mul (Bound.refl a))

lemma get (h : Tame s a f) (k : ℕ) (hk : k ≤ s.top) : J k (s.pen k * a) f p := by
  by_cases hl : k ≤ s.lo
  · simpa only [Tiers.pen, ite_eq_left hl, one_mul] using h.low.of_le hl
  · simpa only [Tiers.pen, ite_eq_right hl] using h.high.of_le hk

lemma of_get (h : ∀ k, k ≤ s.top → J k (s.pen k * a) f p) : Tame s a f where
  low := by simpa only [Tiers.pen, ite_eq_left le_rfl, one_mul] using h _ s.order
  high := (h _ le_rfl).mono ((s.pen_upper _).mul .rfl)

lemma val (h : Tame s a f) : ‖f p‖ ≲ a :=
  h.low.val s.good

lemma real {f : Hy (V 4 → ℝ)} (h : Tame s a f) : f p ≲ a :=
  h.low.real s.good

lemma mono (hf : Tame s a f) (h : a ≲ b) : Tame s b f where
  low := hf.low.mono h
  high := hf.high.mono (.mul .rfl h)

lemma const {c : Hy E} (h : ‖c‖ ≲ a) : Tame s a (fun _ => c) := of_j (.const h)

lemma std (c : E) : Tame s 1 (fun _ => c) := of_j (.std c)

lemma zero : Tame s a (fun _ => (0 : E)) := of_j .zero

section
variable {g : Hy (V 4 → E)}

lemma add (hf : Tame s a f) (hg : Tame s a g) : Tame s a (fun q => f q + g q) :=
  ⟨hf.low.add hg.low, hf.high.add hg.high⟩

lemma neg (hf : Tame s a f) : Tame s a (fun q => -f q) :=
  ⟨hf.low.neg, hf.high.neg⟩

lemma sub (hf : Tame s a f) (hg : Tame s a g) : Tame s a (fun q => f q - g q) :=
  ⟨hf.low.sub hg.low, hf.high.sub hg.high⟩

lemma congr (hf : Tame s a f) (he : Ev (g =ᶠ[𝓝 p] f)) : Tame s a g :=
  ⟨hf.low.congr s.good he, hf.high.congr s.good he⟩

lemma congr_inside (hf : Tame s a f)
    (he : ∀ [UIdx] (q : V 4), Inside q → g q = f q) : Tame s a g :=
  hf.congr (s.good.still.mono fun h => h.mono he)

lemma congr_all (hf : Tame s a f) (he : ∀ [UIdx] (q : V 4), g q = f q) : Tame s a g :=
  hf.congr_inside fun _ _ => he _

end

lemma map (L : E →L[ℝ] F) (hf : Tame s a f) : Tame s a (fun q => L (f q)) :=
  ⟨hf.low.map L, hf.high.map L⟩

lemma sum {ι : Type*} [Fintype ι] {f : Hy (ι → V 4 → E)}
    (h : ∀ i, Tame s a (f i)) : Tame s a (fun q => ∑ i, f i q) :=
  ⟨.sum fun i => (h i).low, .sum fun i => (h i).high⟩

lemma pi {ι : Type*} [Fintype ι] {f : Hy (V 4 → ι → E)}
    (h : ∀ i, Tame s a (fun q => f q i)) : Tame s a f :=
  ⟨.pi fun i => (h i).low, .pi fun i => (h i).high⟩

lemma apply {ι : Type*} [Fintype ι] {f : Hy (V 4 → ι → E)}
    (h : Tame s a f) (i : ι) : Tame s a (fun q => f q i) :=
  ⟨h.low.apply i, h.high.apply i⟩

end Tame

lemma cross_high (B : E →L[ℝ] F →L[ℝ] G) (s : Tiers p)
    (m n : ℕ) (hk : k + m + n ≤ s.top + 1)
    (hf : ∀ i, i ≤ k → J i (s.pen (i + m) * a) f p)
    (hg : ∀ j, j ≤ k → J j (s.pen (j + n) * b) g p) :
    J k (s.loss * (a * b)) (fun q => B (f q) (g q)) p := by
  apply j_cross B s.good
  intro i j hij
  refine ⟨_, _, hf i (by omega), hg j (by omega), ?_⟩
  have h := s.pen_prod_high (i := i + m) (j := j + n) (by omega)
  exact .trans (.of_ev_eq (.of_forall fun {_} => mul_mul_mul_comm _ _ _ _)) (h.mul .rfl)

lemma Tame.bilinear (B : E →L[ℝ] F →L[ℝ] G)
    (hf : Tame s a f) (hg : Tame s b g) :
    Tame s (a * b) (fun q => B (f q) (g q)) where
  low := hf.low.bilinear B hg.low
  high := cross_high B s 0 0 (Nat.le_succ _) hf.get hg.get

lemma Tame.smul {f : Hy (V 4 → ℝ)} (hf : Tame s a f) (hg : Tame s b g) :
    Tame s (a * b) (fun q => f q • g q) :=
  hf.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hg

lemma Tame.mul {f g : Hy (V 4 → ℝ)} (hf : Tame s a f) (hg : Tame s b g) :
    Tame s (a * b) (fun q => f q * g q) :=
  hf.smul hg

lemma Tame.mul_one_left {f g : Hy (V 4 → ℝ)} (hf : Tame s 1 f) (hg : Tame s a g) :
    Tame s a (fun q => f q * g q) := by
  simpa only [one_mul] using hf.mul hg

lemma Tame.mul_one_right {f g : Hy (V 4 → ℝ)} (hf : Tame s a f) (hg : Tame s 1 g) :
    Tame s a (fun q => f q * g q) := by
  simpa only [mul_one] using hf.mul hg

section

variable {m n : ℕ} {F : Hy (V 4 → Mat m n)}

lemma Tame.entry (hf : Tame s a F) (i : Fin m) (j : Fin n) :
    Tame s a (fun q => F q i j) :=
  ⟨hf.low.entry i j, hf.high.entry i j⟩

lemma Tame.matrix (h : ∀ i j, Tame s a (fun q => F q i j)) : Tame s a F :=
  ⟨.matrix fun i j => (h i j).low, .matrix fun i j => (h i j).high⟩

end

/-! ### Composition with regular maps -/

section

universe u

variable {E F : Type u}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f : Hy (V 4 → E)} {g : Hy (E → F)}

private lemma tame_comp_aux (hf : Tame s 1 f) (hk : k ≤ s.top)
    (hg : JetAt .base k a g (f p)) :
    J k (s.pen k * a) (fun q => g (f q)) p := by
  induction k using Nat.strong_induction_on generalizing F
  rename_i k ih _ _
  have hv : ‖g (f p)‖ ≲ s.pen k * a :=
    (Budget.bound_base.mp hg.val).trans (by
      simpa only [one_mul] using (s.pen_lower k).mul (Bound.refl a))
  cases k with
  | zero =>
    apply J.of_order_zero s.good _ hv
    exact (hg.cd.and ((hf.get _ hk).reg s.good).ev).mono fun h => h.1.comp _ h.2
  | succ k =>
    have he : Ev (∀ᶠ q in 𝓝 p, DifferentiableAt ℝ g (f q) ∧ DifferentiableAt ℝ f q) := by
      refine (hg.cd.and ((hf.get _ hk).reg s.good).ev).mono ?_
      rintro u ⟨hg, hf⟩
      have h1 : ((k + 1 : ℕ) : ℕ∞ω) ≠ 0 := by simp
      exact ((hf.continuousAt.eventually (hg.eventually (by simp))).and
        (hf.eventually (by simp))).mono fun _ h =>
          ⟨h.1.differentiableAt h1, h.2.differentiableAt h1⟩
    apply J.of_Z s.good (he.mono fun h => h.mono fun _ hh => hh.1.comp _ hh.2) hv
    intro z
    have hz : J k (s.pen (k + 1) * a) (fun q => fderiv ℝ g (f q) (Z z f q)) p := by
      apply j_cross (ContinuousLinearMap.id ℝ (E →L[ℝ] F)) s.good
      intro i j hij
      have h1 := ih i (by omega) (by omega)
        (hg.fderiv.of_le (ev_const.mpr (show i ≤ k by omega)))
      refine ⟨_, _, h1, (hf.get (j + 1) (by omega)).Z s.good z, ?_⟩
      have hb := s.pen_prod (i := i) (j := j + 1) (by omega) hk
      simp only [mul_one]
      exact .trans (.of_ev_eq (.of_forall fun {_} => mul_right_comm _ _ _)) (hb.mul .rfl)
    exact hz.congr s.good (he.mono fun h => h.mono fun _ hh => Z_comp hh.1 hh.2)

/-- A tame input of unit size stays tame under an ordinary (both tiers
without loss) smooth map at its value. -/
lemma Tame.comp (hf : Tame s 1 f) (hg : JetAt .base s.top a g (f p)) :
    Tame s a (fun q => g (f q)) :=
  .of_get fun _ hk => tame_comp_aux hf hk (hg.of_le (ev_const.mpr hk))

end

end

/-! ## Commuted wave equation

Consider waves with a principal perturbation that can be written as
a combination of `Z i (pd j u)`. We multiply through by `coneSq` and
commute with words in `Z`. In this form there is no commutation error
from the flat principal part. Errors involve products of coefficients
and solution gradients, each with up to `top` commutations. A count
of the commutations ensures there is at most one high factor (above
`lo`), so these errors are controlled by the same high-tier loss.
-/

/-- Perturbation of `coneSq` times the flat wave operator. -/
private def operator (c : Fin 4 → Fin 4 → V 4 → ℝ) (f : V 4 → E) (p : V 4) : E :=
  coneSq p • wavePrincipal (eta 4) f p + ∑ i, ∑ j, c i j p • Z i (pd j f) p

/-- Commutation error for a single coefficient. -/
private def commTerm (z i j : Fin 4) (c : V 4 → ℝ) (f : V 4 → E) (p : V 4) : E :=
  Z z c p • Z i (pd j f) p +
    c p • (Z z (Z i (pd j f)) p - Z i (pd j (Z z f)) p)

section

variable {p : V 4} {f : V 4 → E} {c : Fin 4 → Fin 4 → V 4 → ℝ}

private lemma comm_operator (hc : ∀ i j, DifferentiableAt ℝ (c i j) p)
    (hf : ContDiffAt ℝ 3 f p) (z : Fin 4) :
    operator c (Z z f) p =
      Z z (operator c f) p - ∑ i, ∑ j, commTerm z i j (c i j) f p := by
  have h (i j : Fin 4) : DifferentiableAt ℝ (Z i (pd j f)) p :=
    (cd_Z (k := 2) (l := 1) (by exact_mod_cast cd_der_two hf j) i le_rfl).differentiableAt (by simp)
  have ht (i j : Fin 4) : DifferentiableAt ℝ (fun q => c i j q • Z i (pd j f) q) p :=
    (hc i j).smul (h i j)
  have hr (i : Fin 4) : DifferentiableAt ℝ (fun q => ∑ j, c i j q • Z i (pd j f) q) p :=
    .fun_sum fun j _ => ht i j
  have hs : DifferentiableAt ℝ (fun q => ∑ i, ∑ j, c i j q • Z i (pd j f) q) p :=
    .fun_sum fun i _ => hr i
  have hd : DifferentiableAt ℝ (fun q => coneSq q • wavePrincipal (eta 4) f q) p :=
    (cd_coneSq.differentiableAt one_ne_zero).smul (diff_flat hf)
  unfold operator
  rw [Z_add hd hs, coneSq_comm_flat hf, Z_sum hr, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Z_sum (ht i), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    rw [Z_smul (hc i j) (h i j), commTerm, smul_sub,
      add_sub_add_left_eq_sub, sub_sub_cancel]

end

section

variable {p : Hy (V 4)} {f : Hy (V 4 → E)} {s : Tiers p} {a b : Hy ℝ}

private lemma j_commTerm {c : Hy (V 4 → ℝ)}
    (n : ℕ) (hn : 0 < n) (hk : k + n ≤ s.top)
    (hc : Tame s a c) (hd : Reg 3 f p)
    (hg : ∀ r, r ≤ k → J (r + 1) (s.pen (r + n) * b) (grad f) p)
    (z i j : Fin 4) :
    J k (s.loss * (a * b)) (commTerm z i j c f) p := by
  unfold commTerm
  apply J.add
  · apply cross_high (ContinuousLinearMap.lsmul ℝ ℝ) s 1 n (by omega)
    · exact fun r hr => (hc.get (r + 1) (by omega)).Z s.good z
    · exact fun r hr => ((hg r hr).apply j).Z s.good i
  · apply cross_high (ContinuousLinearMap.lsmul ℝ ℝ) s 0 n (by omega)
    · exact fun r hr => hc.get r (by omega)
    · exact fun r hr => (hg r hr).grad_comm s.good hd z i j

lemma ev_nhds_all {ι : Type*} [Finite ι] {u : Hy (V 4 → ι → Prop)}
    (h : ∀ i, Ev (∀ᶠ q in 𝓝 p, u q i)) :
    Ev (∀ᶠ q in 𝓝 p, ∀ i, u q i) := by
  simp only [Ev, eventually_all]
  exact h

variable {c : Hy (Fin 4 → Fin 4 → V 4 → ℝ)}

/-- Commuted wave estimate. `a` is cost for the coefficients (including `coneSq`);
`b` is cost for solution gradient. -/
private lemma j_operator (hc : ∀ i j, Tame s a (c i j)) (hd : Reg (s.top + 2) f p)
    (hg : Tame s b (grad f))
    (hop : J s.top (s.loss * (a * b)) (operator c f) p)
    (I : List (Fin 4)) (hk : k + I.length ≤ s.top) :
    J k (s.loss * (a * b)) (operator c (Zpow I f)) p := by
  induction I generalizing k with
  | nil => exact hop.of_le hk
  | cons z I ih =>
    rw [List.length_cons] at hk
    have hd3 := hd.Zpow (l := 3) I (by omega)
    have ht : J k (s.loss * (a * b))
        (fun q => ∑ i, ∑ j, commTerm z i j (c i j) (Zpow I f) q) p := by
      refine .sum fun i => .sum fun j => ?_
      apply j_commTerm (I.length + 1) (by omega) hk (hc i j) hd3
      intro r hr
      exact (hg.get (r + (I.length + 1)) (by omega)).grad_iter
        s.good (hd.of_le (by omega)) I (by omega)
    apply (((ih (k := k + 1) (by omega)).Z s.good z).sub ht).congr s.good
    have he : Ev (∀ᶠ q in 𝓝 p, ∀ i j, DifferentiableAt ℝ (c i j) q) :=
      ev_nhds_all fun i => ev_nhds_all fun j =>
        ((hc i j).high.reg s.good).diff (by omega)
    exact (he.and hd3.eventually).mono fun h => (h.1.and h.2).mono fun _ hh =>
      comm_operator hh.1 (by exact_mod_cast hh.2) z

end

/-! ### Perturbation in the frame

Let `B` have cost `a` in all components and `a*θ` in its longitudinal
part. Then `B : Hess` can be written using `Z i` derivatives on the gradient,
with coefficients of cost `t⁻¹*a`. Split derivatives into spatial boosts
and time derivative; by Hessian symmetry we can use such a boost if
either slot has one. For two time derivatives the longitudinal part
pays for the worse coefficient (inverse `Q`).
-/

private def boostWeight (p : V 4) (i : Fin 4) : ℝ :=
  if i = 0 then 0 else (t p)⁻¹

private def badWeight (p : V 4) (B : Mat 4 4) (i : Fin 4) : ℝ :=
  boostWeight p i * (B *ᵥ η p) i + (Q p)⁻¹ * η p i * bil B (η p) (η p)

private def coef (p : V 4) (B : Mat 4 4) (i j : Fin 4) : ℝ :=
  boostWeight p i * B j i - if j = 0 then badWeight p B i else 0

section

variable {p : V 4}

private lemma frame (hp : Inside p) (f : V 4 → E) (v : V 4) :
    ∑ i, v i • pd i f p =
    (∑ i, (boostWeight p i * v i) • Z i f p) - (v ⬝ᵥ η p) • pd 0 f p := by
  rw [dotProduct, Finset.sum_smul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases i using Fin.cases with
  | zero =>
    rw [boostWeight, ite_eq_left rfl, zero_mul, zero_smul, η, tx_zero,
      mul_neg_one, neg_smul, sub_neg_eq_add, zero_add]
  | succ i =>
    rw [pd_succ, hp.X_Z, smul_sub, boostWeight, ite_eq_right i.succ_ne_zero,
      mul_comm (t p)⁻¹, mul_smul, η, tx_succ, mul_smul]

private lemma frame_full (hp : Inside p) (f : V 4 → E) (B : Mat 4 4) :
    ∑ i, (B *ᵥ η p) i • pd i f p = ∑ i, badWeight p B i • Z i f p := by
  have e : pd 0 f p = -((Q p)⁻¹ • ∑ i, η p i • Z i f p) := by
    rw [Fin.sum_univ_succ, hp.pd_zero, ← smul_neg, neg_add, η,
      tx_zero, neg_one_smul, neg_neg, sub_eq_add_neg]
    simp only [tx_succ]
  rw [frame hp, dotProduct_comm, ← bil, e, smul_neg, sub_neg_eq_add,
    Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [badWeight, add_smul, mul_comm _ (bil ..)]
    simp only [mul_smul]

private lemma coef_identity (hp : Inside p) {f : V 4 → E}
    (hf : ContDiffAt ℝ 2 f p) (B : Mat 4 4) :
    wavePrincipal B f p = ∑ i, ∑ j, coef p B i j • Z i (pd j f) p := by
  have h (i : Fin 4) :
      ∑ j, B i j • pd i (pd j f) p =
      (∑ j, (boostWeight p j * B i j) • Z j (pd i f) p) -
        (B *ᵥ η p) i • pd i (pd 0 f) p := by
    have hij : ∑ j, B i j • pd i (pd j f) p = ∑ j, B i j • pd j (pd i f) p :=
      Finset.sum_congr rfl fun j _ => by rw [pd_comm hf i j]
    rw [hij, frame hp, pd_comm hf 0 i]
    rfl
  simp only [wavePrincipal, h, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, frame_full hp]
  simp only [coef, sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end

section

variable {p : Hy (V 4)} {s : Tiers p} {a b : Hy ℝ}

variable {B : Hy (V 4 → Mat 4 4)}

private lemma tame_coef (hB : Tame s a B)
    (hη : Tame s (a * θ p) (fun q => bil (B q) (η q) (η q))) (i j : Fin 4) :
    Tame s ((t p)⁻¹ * a) (fun q => coef q (B q) i j) := by
  have he := Tame.of_j (s := s) s.good.j_η
  have hw : Tame s (t p)⁻¹ (fun q => boostWeight q i) := by
    unfold boostWeight
    split
    · exact .zero
    · exact .of_j s.good.j_t_inv
  have hv : Tame s a (fun q => (B q *ᵥ η q) i) :=
    .sum fun k => (hB.entry i k).mul_one_right (he.apply k)
  have hb : Tame s ((t p)⁻¹ * a) (fun q => badWeight q (B q) i) := by
    apply (hw.mul hv).add
    have hq := Tame.of_j (s := s) s.good.j_Q_inv
    apply ((hq.mul_one_right (he.apply i)).mul hη).mono
    exact .of_ev_eq (s.good.ev.mono fun h => by
      rw [← t_mul_θ, mul_inv, mul_assoc, mul_comm a,
        inv_mul_cancel_left₀ h.θ_pos.ne'])
  unfold coef
  apply (hw.mul (hB.entry j i)).sub
  split
  · exact hb
  · exact .zero

/-- No high tier required. -/
def Tiers.flat (hp : Good p) (k : ℕ) : Tiers p where
  good := hp
  lo := k
  top := k
  order := le_rfl
  twice := by omega
  loss := 1
  one := .rfl

variable {f : Hy (V 4 → E)}

/-- Lower-order perturbation estimate, without commuting. -/
lemma j_wavePrincipal (hp : Good p) (hB : J k a B p)
    (hη : J k (a * θ p) (fun q => bil (B q) (η q) (η q)) p)
    (hd : Reg 2 f p) (hg : J (k + 1) b (grad f) p) :
    J k ((t p)⁻¹ * a * b) (fun q => wavePrincipal (B q) f q) p := by
  have h (i j : Fin 4) : J k ((t p)⁻¹ * a) (fun q => coef q (B q) i j) p :=
    (tame_coef (s := .flat hp k) (.of_j hB) (.of_j hη) i j).low
  have ht : J k ((t p)⁻¹ * a * b)
      (fun q => ∑ i, ∑ j, coef q (B q) i j • Z i (pd j f) q) p :=
    .sum fun i => .sum fun j => (h i j).smul ((hg.apply j).Z hp i)
  exact ht.congr hp <| (hp.still.and hd.eventually_two).mono fun h' =>
    (h'.1.and h'.2).mono fun _ hh => coef_identity hh.1 hh.2 _

lemma Good.j_coneSq (hp : Good p) : J k (coneSq p) coneSq p :=
  (((j_t p).mul hp.j_Q).congr_inside hp fun _ h => h.coneSq_eq).mono
    (.of_ev_eq (hp.ev.mono fun h => h.coneSq_eq.symm))

lemma Inside.coneSq_pos {q : V 4} (hq : Inside q) : 0 < coneSq q := by
  rw [hq.coneSq_eq]
  exact mul_pos hq.t_pos hq.Q_pos

private def weightedCoef (A : V 4 → Mat 4 4) (i j : Fin 4) (q : V 4) : ℝ :=
  coneSq q * coef q (A q - eta 4) i j

private lemma operator_identity {q : V 4} (hq : Inside q) {f : V 4 → E}
    (hf : ContDiffAt ℝ 2 f q) (A : V 4 → Mat 4 4) :
    operator (weightedCoef A) f q = coneSq q • wavePrincipal (A q) f q := by
  have h : wavePrincipal (A q - eta 4) f q =
      wavePrincipal (A q) f q - wavePrincipal (eta 4) f q := by
    simp only [wavePrincipal, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]
  simp only [operator, weightedCoef, mul_smul, ← Finset.smul_sum]
  rw [← coef_identity hq hf, h, ← smul_add, add_sub_cancel]

variable {A : Hy (V 4 → Mat 4 4)}

private lemma operator_iff (hp : Good p) (hd : Reg 2 f p) :
    J k (coneSq p * a) (operator (weightedCoef A) f) p ↔
    J k a (fun q => wavePrincipal (A q) f q) p := by
  constructor
  · intro h
    have hi := (hp.j_coneSq (k := k)).inv hp (hp.ev.mono fun h => h.coneSq_pos)
    apply ((hi.smul h).mono (b := a) _).congr hp
    · exact (hp.still.and hd.eventually_two).mono fun h' =>
        (h'.1.and h'.2).mono fun _ hh => by
          dsimp only
          rw [operator_identity hh.1 hh.2, inv_smul_smul₀ hh.1.coneSq_pos.ne']
    · exact .of_ev_eq (hp.ev.mono fun h => inv_mul_cancel_left₀ h.coneSq_pos.ne' _)
  · intro h
    exact (hp.j_coneSq.smul h).congr hp <|
      (hp.still.and hd.eventually_two).mono fun h' =>
        (h'.1.and h'.2).mono fun _ hh => operator_identity hh.1 hh.2 _

/-- Commuted perturbed wave estimate. Assume

* the principal matrix differs from flat at cost `a`, or `a * θ` for
  longitudinal part, tamely;
* cost `b` for field gradient, tamely;
* the high tier cost for the uncommuted source is `a * b / t` times loss.

Then the same cost holds for all the commuted sources.
-/
lemma j_commuted
    (hB : Tame s a (fun q => A q - eta 4))
    (hη : Tame s (a * θ p) (fun q => bil (A q - eta 4) (η q) (η q)))
    (hd : Reg (s.top + 2) f p) (hg : Tame s b (grad f))
    (hop : J s.top (s.loss * ((t p)⁻¹ * a * b)) (fun q => wavePrincipal (A q) f q) p)
    (I : List (Fin 4)) (hk : k + I.length ≤ s.top) :
    J k (s.loss * ((t p)⁻¹ * a * b)) (fun q => wavePrincipal (A q) (Zpow I f) q) p := by
  have hc (i j : Fin 4) : Tame s (coneSq p * ((t p)⁻¹ * a)) (weightedCoef A i j) :=
    (Tame.of_j s.good.j_coneSq).mul (tame_coef hB hη i j)
  have he : coneSq p * (s.loss * ((t p)⁻¹ * a * b)) ≐
      s.loss * (coneSq p * ((t p)⁻¹ * a) * b) :=
    .of_ev_eq (.of_forall fun {_} => by rw [mul_left_comm, ← mul_assoc (coneSq p)])
  have ht := (operator_iff s.good (hd.of_le (by omega))).mpr hop
  exact (operator_iff s.good (hd.Zpow I (by omega))).mp
    ((j_operator hc hd hg (ht.mono he.1) I hk).mono he.2)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR
