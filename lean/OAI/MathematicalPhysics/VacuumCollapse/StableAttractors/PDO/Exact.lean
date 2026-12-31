module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Time
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Impl.Kernels -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.RuleAux -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.Compose

-- internal

/-!
# Exact algebra

Via the jointly faithful representation by matrices on frequency lattices.
In particular, associativity holds for actual symbols. The `Ev` qualification on
identities is because of how symbol estimates work here: each *fixed* amount of smoothness
and corresponding estimates may hold only eventually.

Some identities here also work unconditionally (the first group, e.g. adjoint and
homogeneity laws). As usual that by itself says nothing about regularity or summability:
we use these with well-behaved symbols. Recall `rebase (τ - σ)` converts τ-symbol
to σ-symbol. Lemmas with `space`/`freq` handle multipliers depending on just the spatial
variables / just the frequency variables.
Identities on operators requiring Sobolev regularity are in `Bounds`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO

set_option autoImplicit false

public section
noncomputable section

open Torus
open Impl RuleAux -- internal

open scoped Matrix.Norms.Elementwise ComplexConjugate

variable {d : ℕ}

/-! ## Unconditional identities -/

lemma kernel_star (τ : ℝ) (a : Symb d) (k l : Z d) :
    kernel τ (fun z => conj (a z)) k l = conj (kernel (1 - τ) a l k) := /-impl-/ by
  have e : lat k + (1 - τ) • lat (l - k) = lat l + τ • lat (k - l) := by
    simp only [lat_sub, sub_smul, one_smul, smul_sub]; abel
  rw [kernel, kernel, hat_star, e, neg_sub]

lemma rebase_smul (τ : ℝ) (c : ℂ) (a : Symb d) :
    rebase τ (c • a) = c • rebase τ a := /-impl-/ by
  funext z
  simp only [rebase, Pi.smul_apply, smul_eq_mul, ← tsum_mul_left, hat_smul]
  exact tsum_congr (fun _ => mul_left_comm ..)

lemma comp_smul (τ : ℝ) (c : ℂ) (a b : Symb d) :
    comp τ a (c • b) = c • comp τ a b := /-impl-/ by
  funext z
  simp only [comp, Pi.smul_apply, smul_eq_mul, ← tsum_mul_left, hat_smul]
  exact tsum_congr (fun _ => by rw [mul_left_comm _ c, mul_left_comm _ c])

lemma smul_comp (τ : ℝ) (c : ℂ) (a b : Symb d) :
    comp τ (c • a) b = c • comp τ a b := /-impl-/ by
  funext z
  simp only [comp, Pi.smul_apply, smul_eq_mul, ← tsum_mul_left, hat_smul]
  exact tsum_congr (fun _ => by rw [mul_assoc c, mul_left_comm _ c])

lemma op_smul_left (τ : ℝ) (c : ℂ) (a : Symb d) (u : D d) :
    op τ (c • a) u = c • op τ a u := /-impl-/ by
  funext z
  simp only [op, kernel, Pi.smul_apply, smul_eq_mul, ← tsum_mul_left, hat_smul]
  exact tsum_congr (fun _ => mul_assoc ..)

lemma op_smul (τ : ℝ) (c : ℂ) (a : Symb d) (u : D d) :
    op τ a (c • u) = c • op τ a u := /-impl-/ by
  funext z
  simp only [op, Pi.smul_apply, smul_eq_mul, ← tsum_mul_left]
  exact tsum_congr (fun _ => mul_left_comm ..)

lemma rebase_star (τ : ℝ) (a : Symb d) :
    rebase τ (fun z => conj (a z)) =
      fun z => conj (rebase (-τ) a z) := /-impl-/ by
  funext z
  rw [rebase, rebase, Complex.conj_tsum, ← (Equiv.neg _).tsum_eq]
  refine tsum_congr (fun k => ?_)
  simp [hat_star, lat_neg, conj_wave]

lemma comp_star (τ : ℝ) (a b : Symb d) :
    comp τ (fun z => conj (b z)) (fun z => conj (a z)) =
      fun z => conj (comp (1 - τ) a b z) := /-impl-/ by
  funext z
  let e := (Equiv.prodComm (Z d) (Z d)).trans (Equiv.neg _)
  rw [comp, comp, Complex.conj_tsum, ← e.tsum_eq]
  refine tsum_congr (fun k => ?_)
  rw [mul_comm (hat a _ _)]
  simp [e, hat_star, lat_neg, conj_wave, lat_add, -neg_sub]

lemma rebase_freq (τ : ℝ) (f : X d → ℂ) :
    rebase τ (fun z => f z.2) = fun z => f z.2 := /-impl-/ by
  funext z
  rw [rebase, tsum_eq_single 0]
  · simp [hat_freq, lat_zero, wave_zero_left]
  · intro k hk; simp [hat_freq, hk]

lemma op_freq (τ : ℝ) (f : X d → ℂ) (u : D d) :
    op τ (fun z => f z.2) u = fun k => f (lat k) * u k := /-impl-/ by
  funext k
  rw [op, tsum_eq_single k]
  · simp [kernel, hat_freq, lat_zero]
  · intro l hl; simp [kernel, hat_freq, sub_ne_zero.mpr (Ne.symm hl)]

lemma op_space (τ : ℝ) (f : X d → ℂ) (u : D d) :
    op τ (fun z => f z.1) u = mulD (fc f) u := /-impl-/ by
  funext k
  rw [op, mulD, ← (Equiv.subLeft k).tsum_eq]
  simp only [kernel, hat, Equiv.subLeft_apply, sub_sub_cancel]

lemma op_one (τ : ℝ) (u : D d) : op τ 1 u = u := /-impl-/ by
  simpa using! op_freq τ (fun _ => 1) u

section
variable {ι κ ν : Type}

lemma rebaseM_smul (τ : ℝ) (c : ℂ) (a : Symb d (Matrix ι κ ℂ)) :
    rebaseM τ (c • a) = c • rebaseM τ a := /-impl-/
  entry_ext fun i j => rebase_smul τ c (entry a i j)

lemma compM_smul [Fintype κ] (τ : ℝ) (c : ℂ) (a : Symb d (Matrix ι κ ℂ))
    (b : Symb d (Matrix κ ν ℂ)) :
    compM τ a (c • b) = c • compM τ a b := /-impl-/ by
  refine entry_ext fun i k => ?_
  simp only [entry_comp, entry_smul, comp_smul, Finset.smul_sum]

lemma smul_compM [Fintype κ] (τ : ℝ) (c : ℂ) (a : Symb d (Matrix ι κ ℂ))
    (b : Symb d (Matrix κ ν ℂ)) :
    compM τ (c • a) b = c • compM τ a b := /-impl-/ by
  refine entry_ext fun i k => ?_
  simp only [entry_comp, entry_smul, smul_comp, Finset.smul_sum]

lemma opM_smul_left [Fintype κ] (τ : ℝ) (c : ℂ) (a : Symb d (Matrix ι κ ℂ)) (u : κ → D d) :
    opM τ (c • a) u = c • opM τ a u := /-impl-/ by
  funext i
  simp only [opM, entry_smul, op_smul_left, Pi.smul_apply, Finset.smul_sum]

lemma opM_smul [Fintype κ] (τ : ℝ) (c : ℂ) (a : Symb d (Matrix ι κ ℂ)) (u : κ → D d) :
    opM τ a (c • u) = c • opM τ a u := /-impl-/ by
  funext i
  simp only [opM, Pi.smul_apply, op_smul, Finset.smul_sum]

lemma rebaseM_star (τ : ℝ) (a : Symb d (Matrix ι κ ℂ)) :
    rebaseM τ (fun z => Matrix.conjTranspose (a z)) =
      fun z => Matrix.conjTranspose (rebaseM (-τ) a z) := /-impl-/
  entry_ext fun i j => rebase_star τ (entry a j i)

lemma compM_star [Fintype κ] (τ : ℝ) (a : Symb d (Matrix ι κ ℂ)) (b : Symb d (Matrix κ ν ℂ)) :
    compM τ (fun z => Matrix.conjTranspose (b z)) (fun z => Matrix.conjTranspose (a z)) =
      fun z => Matrix.conjTranspose (compM (1 - τ) a b z) := /-impl-/ by
  funext z
  ext k i : 2
  simp only [compM, Matrix.of_apply, Matrix.conjTranspose_apply, star_sum]
  exact Finset.sum_congr rfl fun j _ => congrFun (comp_star τ (entry a i j) (entry b j k)) z

lemma rebaseM_freq (τ : ℝ) (f : X d → Matrix ι κ ℂ) :
    rebaseM τ (fun z => f z.2) = fun z => f z.2 := /-impl-/
  entry_ext fun i j => rebase_freq τ (fun ξ => f ξ i j)

lemma opM_freq [Fintype κ] (τ : ℝ) (f : X d → Matrix ι κ ℂ) (u : κ → D d) :
    opM τ (fun z => f z.2) u = fun i k => ∑ j, f (lat k) i j * u j k := /-impl-/ by
  funext i k
  rw [opM, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => congrFun (op_freq τ (fun ξ => f ξ i j) (u j)) k

lemma opM_space [Fintype κ] (τ : ℝ) (f : X d → Matrix ι κ ℂ) (u : κ → D d) :
    opM τ (fun z => f z.1) u = fun i => ∑ j, mulD (fc fun x => f x i j) (u j) := /-impl-/ by
  funext i
  exact Finset.sum_congr rfl fun j _ => op_space τ (fun x => f x i j) (u j)

lemma opM_one [Fintype κ] [DecidableEq κ] (τ : ℝ) (u : κ → D d) :
    opM τ (1 : Symb d (Matrix κ κ ℂ)) u = u := /-impl-/ by
  simpa [Matrix.one_apply] using! opM_freq τ (fun _ => (1 : Matrix κ κ ℂ)) u

end

variable {ι κ ν σ' : Type} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype σ']

namespace Plan
variable {P : Plan d} {m n p : ℝ} {s t u : ℋ ℝ}

/-! ## Fourier coefficients -/
section
variable {a b : ℋ (Symb d)}

lemma S.hat_rebase (ha : P.S m s a) (τ : ℝ) :
    Ev (∀ ξ k, hat (PDO.rebase τ a) ξ k = hat a (ξ + τ • lat k) k) := /-impl-/
  Impl.hat_rebase ha τ

lemma S.hat_comp (ha : P.S m s a) (hb : P.S n t b) (τ : ℝ) :
    Ev (∀ ξ k, HasSum (fun l =>
      hat a (ξ + (1 - τ) • lat l) (k - l) * hat b (ξ - τ • lat (k - l)) l)
        (hat (PDO.comp τ a b) ξ k)) := /-impl-/
  Impl.hat_comp ha hb τ

lemma S.kernel_rebase (ha : P.S m s a) (τ σ : ℝ) :
    Ev (kernel σ (PDO.rebase (τ - σ) a) = kernel τ a) := /-impl-/ by
  simp_rw [← lat_zero_eq]
  exact (lat_rebase ha τ σ).mono fun h => congrFun h 0

lemma S.kernel_comp (ha : P.S m s a) (hb : P.S n t b) (τ : ℝ) :
    Ev (∀ k l, HasSum (fun j => kernel τ a k j * kernel τ b j l)
      (kernel τ (PDO.comp τ a b) k l)) := /-impl-/ by
  simp_rw [← lat_zero_eq]
  exact (lat_comp ha hb τ).mono fun h => h 0

end

variable {T : Clock} {q : ℕ∞}

lemma TS.continuous_kernel {a : ℋ (ℝ → Symb d)} (ha : P.TS T q m s a) (τ : ℝ) :
    Ev (∀ k l, ContinuousOn (fun t => kernel τ (a t) k l) T.dom) := /-impl-/ by
  evt [ha.joint 0 (by simp) [] le_top, T.isOpen] with h ho
  intro k l t ht
  simp only [kernel, ← mode_zero]
  exact (continuous_mode (a := a) ho h ht _ continuous_const).continuousWithinAt

lemma TS.hasDeriv_kernel {a : ℋ (ℝ → Symb d)} (ha : P.TS T q m s a) (hq : 1 ≤ q) (τ : ℝ) :
    Ev (∀ k l t, t ∈ T.dom →
      HasDerivAt (fun v => kernel τ (a v) k l) (kernel τ (PDO.dt a t) k l) t) := /-impl-/ by
  evt [Impl.Shift.step_mode ha hq] with h
  intro k l t ht
  simp only [kernel, ← mode_zero]
  exact h t ht _ _

/-! ## Algebra of symbols -/

section
variable {a a' b b' c : ℋ (Symb d)} {f : ℋ (X d → ℂ)}

lemma S.rebase_add (ha : P.S m s a) (ha' : P.S n t a') (τ : ℝ) :
    Ev (PDO.rebase τ (a + a') = PDO.rebase τ a + PDO.rebase τ a') := /-impl-/ by
  evt [hat_add ha ha', sum_rebase ha τ, sum_rebase ha' τ] with e h h'
  funext z
  rw [Pi.add_apply, ← ((h z).add (h' z)).tsum_eq]
  simp only [PDO.rebase, e, mul_add]

lemma S.rebase_zero (ha : P.S m s a) : Ev (PDO.rebase 0 a = a) := /-impl-/ by
  evt [hasSum_mode ha] with h
  exact funext fun z => by simpa [mode, PDO.rebase] using (h z).tsum_eq

lemma S.rebase_rebase (ha : P.S m s a) (τ σ : ℝ) :
    Ev (PDO.rebase τ (PDO.rebase σ a) = PDO.rebase (τ + σ) a) := /-impl-/ by
  evt [ha.hat_rebase σ] with e
  funext z
  rw [PDO.rebase]
  simp only [e]
  simp only [PDO.rebase, add_smul, add_assoc]

lemma S.op_rebase (ha : P.S m s a) (τ σ : ℝ) :
    Ev (op σ (PDO.rebase (τ - σ) a) = op τ a) := /-impl-/ by
  evt [ha.kernel_rebase τ σ] with h
  unfold op
  rw [h]

lemma S.add_comp (ha : P.S m s a) (ha' : P.S n t a') (hb : P.S p u b) (τ : ℝ) :
    Ev (PDO.comp τ (a + a') b = PDO.comp τ a b + PDO.comp τ a' b) := /-impl-/ by
  evt [hat_add ha ha', sum_comp ha hb τ, sum_comp ha' hb τ] with e h h'
  funext z
  rw [Pi.add_apply, ← ((h z).add (h' z)).tsum_eq]
  simp only [PDO.comp, e, add_mul, mul_add]

lemma S.comp_add (ha : P.S m s a) (hb : P.S n t b) (hb' : P.S p u b') (τ : ℝ) :
    Ev (PDO.comp τ a (b + b') = PDO.comp τ a b + PDO.comp τ a b') := /-impl-/ by
  evt [hat_add hb hb', sum_comp ha hb τ, sum_comp ha hb' τ] with e h h'
  funext z
  rw [Pi.add_apply, ← ((h z).add (h' z)).tsum_eq]
  simp only [PDO.comp, e, mul_add]

lemma S.one_comp (ha : P.S m s a) (τ : ℝ) :
    Ev (PDO.comp τ 1 a = a) := /-impl-/ by
  evt [hasSum_mode ha] with h
  exact funext fun z => by
    simpa only [one_mul, (h z).tsum_eq] using! comp_freq_left τ a (fun _ => 1) z

lemma S.comp_one (ha : P.S m s a) (τ : ℝ) :
    Ev (PDO.comp τ a 1 = a) := /-impl-/ by
  evt [hasSum_mode ha] with h
  exact funext fun z => by
    simpa only [one_mul, (h z).tsum_eq] using! comp_freq_right τ a (fun _ => 1) z

lemma S.rebase_comp (ha : P.S m s a) (hb : P.S n t b) (τ σ : ℝ) :
    Ev (PDO.rebase (τ - σ) (PDO.comp τ a b) =
      PDO.comp σ (PDO.rebase (τ - σ) a) (PDO.rebase (τ - σ) b)) := /-impl-/ by
  have ha' := ha.rebase (τ - σ)
  have hb' := hb.rebase (τ - σ)
  refine lat_ext ((ha.comp hb τ).rebase _) (ha'.comp hb' σ) σ ?_
  evt [lat_rebase (ha.comp hb τ) τ σ, lat_mm ha hb τ, lat_mm ha' hb' σ,
    lat_rebase ha τ σ, lat_rebase hb τ σ] with h₁ h₂ h₃ h₄ h₅
  funext ξ
  rw [h₁, h₂, h₃, h₄, h₅]

lemma S.comp_assoc (ha : P.S m s a) (hb : P.S n t b) (hc : P.S p u c) (τ : ℝ) :
    Ev (PDO.comp τ (PDO.comp τ a b) c = PDO.comp τ a (PDO.comp τ b c)) := /-impl-/
  assoc_comp ha hb hc τ

lemma S.rebase_space (hf : P.S m s (fun z => f z.1)) (τ : ℝ) :
    Ev (PDO.rebase τ (fun z => f z.1) = fun z => f z.1) := /-impl-/ by
  evt [hasSum_mode hf] with h
  exact funext fun z => (h z).tsum_eq

lemma S.space_comp (hf : P.S m s (fun z => f z.1)) (hb : P.S n t b) :
    Ev (PDO.comp 0 (fun z => f z.1) b = fun z => f z.1 * b z) := /-impl-/ by
  -- Only shift is in the frequency argument of the left factor; no effect.
  simp_rw [← Shift.cross_mix]
  evt [(Shift.cross 0).mix_zero hf hb] with h
  refine Eq.trans ?_ h
  funext z
  simp [Shift.mix, Shift.term, mode, hat, Shift.right]

lemma S.comp_freq (ha : P.S m s a) :
    Ev (∀ g : X d → ℂ, PDO.comp 0 a (fun z => g z.2) =
      fun z => a z * g z.2) := /-impl-/ by
  evt [hasSum_mode ha] with h
  intro g
  funext z
  rw [comp_freq_right]
  simp only [neg_zero, zero_smul, add_zero, tsum_mul_left, (h z).tsum_eq]
  exact mul_comm ..

end

section
variable {a a' : ℋ (Symb d (Matrix ι κ ℂ))} {b b' : ℋ (Symb d (Matrix κ ν ℂ))}
  {c : ℋ (Symb d (Matrix ν σ' ℂ))} {f : ℋ (X d → Matrix ι κ ℂ)}

lemma S.rebaseM_add (ha : P.S m s a) (ha' : P.S n t a') (τ : ℝ) :
    Ev (PDO.rebaseM τ (a + a') = PDO.rebaseM τ a + PDO.rebaseM τ a') := /-impl-/
  ev_entry fun i j => (ha.entry i j).rebase_add (ha'.entry i j) τ

lemma S.rebaseM_zero (ha : P.S m s a) : Ev (PDO.rebaseM 0 a = a) := /-impl-/
  ev_entry fun i j => (ha.entry i j).rebase_zero

lemma S.rebaseM_rebaseM (ha : P.S m s a) (τ σ : ℝ) :
    Ev (PDO.rebaseM τ (PDO.rebaseM σ a) = PDO.rebaseM (τ + σ) a) := /-impl-/
  ev_entry fun i j => (ha.entry i j).rebase_rebase τ σ

lemma S.opM_rebaseM (ha : P.S m s a) (τ σ : ℝ) :
    Ev (opM σ (PDO.rebaseM (τ - σ) a) = opM τ a) := /-impl-/ by
  evt [ev_all.mpr fun i => ev_all.mpr fun j => (ha.entry i j).op_rebase τ σ] with h
  funext u i
  exact Finset.sum_congr rfl fun j _ => congrFun (h i j) (u j)

lemma S.add_compM (ha : P.S m s a) (ha' : P.S n t a') (hb : P.S p u b) (τ : ℝ) :
    Ev (PDO.compM τ (a + a') b = PDO.compM τ a b + PDO.compM τ a' b) := /-impl-/ by
  refine ev_entry fun i k => ?_
  evt [ev_all.mpr fun j => (ha.entry i j).add_comp (ha'.entry i j) (hb.entry j k) τ] with h
  simp only [entry_comp, entry_add, h, Finset.sum_add_distrib]

lemma S.compM_add (ha : P.S m s a) (hb : P.S n t b) (hb' : P.S p u b') (τ : ℝ) :
    Ev (PDO.compM τ a (b + b') = PDO.compM τ a b + PDO.compM τ a b') := /-impl-/ by
  refine ev_entry fun i k => ?_
  evt [ev_all.mpr fun j => (ha.entry i j).comp_add (hb.entry j k) (hb'.entry j k) τ] with h
  simp only [entry_comp, entry_add, h, Finset.sum_add_distrib]

lemma S.one_compM [DecidableEq ι] (ha : P.S m s a) (τ : ℝ) :
    Ev (PDO.compM τ 1 a = a) := /-impl-/ by
  refine ev_entry fun i j => ?_
  evt [(ha.entry i j).one_comp τ] with h
  exact Eq.trans (by simpa using! diag_comp τ (fun _ => 1) a i j) h

lemma S.compM_one [DecidableEq κ] (ha : P.S m s a) (τ : ℝ) :
    Ev (PDO.compM τ a 1 = a) := /-impl-/ by
  refine ev_entry fun i j => ?_
  evt [(ha.entry i j).comp_one τ] with h
  exact Eq.trans (by simpa using! comp_diag τ (fun _ => 1) a i j) h

lemma S.rebaseM_compM (ha : P.S m s a) (hb : P.S n t b) (τ σ : ℝ) :
    Ev (PDO.rebaseM (τ - σ) (PDO.compM τ a b) =
      PDO.compM σ (PDO.rebaseM (τ - σ) a) (PDO.rebaseM (τ - σ) b)) := /-impl-/ by
  refine ev_entry fun i k => ?_
  evt [linear_sum (PDO.rebase (τ - σ)) (fun h g => h.rebase_add g _)
      (fun j => (ha.entry i j).comp (hb.entry j k) τ),
    ev_all.mpr fun j => (ha.entry i j).rebase_comp (hb.entry j k) τ σ] with hs h
  simp only [entry_comp, entry_rebase, hs, h]

lemma S.compM_assoc (ha : P.S m s a) (hb : P.S n t b) (hc : P.S p u c) (τ : ℝ) :
    Ev (PDO.compM τ (PDO.compM τ a b) c = PDO.compM τ a (PDO.compM τ b c)) := /-impl-/ by
  refine ev_entry fun i l => ?_
  evt [ev_all.mpr fun k =>
      linear_sum (fun x => PDO.comp τ x (PDO.entry c k l))
        (fun h g => h.add_comp g (hc.entry k l) τ)
        (fun j => (ha.entry i j).comp (hb.entry j k) τ),
    ev_all.mpr fun j =>
      linear_sum (PDO.comp τ (PDO.entry a i j))
        (fun h g => (ha.entry i j).comp_add h g τ)
        (fun k => (hb.entry j k).comp (hc.entry k l) τ),
    ev_all.mpr fun j => ev_all.mpr fun k =>
      (ha.entry i j).comp_assoc (hb.entry j k) (hc.entry k l) τ] with h₁ h₂ h
  simp only [entry_comp, h₁, h₂, h]
  exact Finset.sum_comm

lemma S.rebaseM_space (hf : P.S m s (fun z => f z.1)) (τ : ℝ) :
    Ev (PDO.rebaseM τ (fun z => f z.1) = fun z => f z.1) := /-impl-/ by
  exact ev_entry fun i j => S.rebase_space (f := fun x => f x i j) (hf.entry i j) τ

lemma S.space_compM (hf : P.S m s (fun z => f z.1)) (hb : P.S n t b) :
    Ev (PDO.compM 0 (fun z => f z.1) b = fun z => f z.1 * b z) := /-impl-/ by
  refine ev_entry fun i k => ?_
  evt [ev_all.mpr fun j => S.space_comp (f := fun x => f x i j)
    (hf.entry i j) (hb.entry j k)] with h
  funext z
  exact Finset.sum_congr rfl fun j _ => congrFun (h j) z

lemma S.compM_freq (ha : P.S m s a) :
    Ev (∀ g : X d → Matrix κ ν ℂ, PDO.compM 0 a (fun z => g z.2) =
      fun z => a z * g z.2) := /-impl-/ by
  refine Ev.forall_iff.mpr fun g => ev_entry fun i k => ?_
  evt [ev_all.mpr fun j => (ha.entry i j).comp_freq] with h
  funext z
  exact Finset.sum_congr rfl fun j _ => congrFun (h j (fun ξ => g ξ j k)) z

end

end Plan

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO
