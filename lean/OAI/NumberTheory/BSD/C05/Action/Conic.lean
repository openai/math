module

public import OAI.NumberTheory.BSD.C05.Action.Extract
public import OAI.NumberTheory.BSD.C05.Grid.Vol.Terminal
public import OAI.NumberTheory.BSD.C05.Env.Exist
import OAI.NumberTheory.BSD.C05.Action.Substitution
import OAI.NumberTheory.BSD.C04.Herm.Topology

/-!
# The conic limit

Use the substitution on a terminal family of the grid construction.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C05.Action.Conic
open ShaFiniteness Stage Doubling Filter Topology

variable {b ι : Type}

open Substitution

/-! ### Length calculation -/

def step (n : ℕ) : ℚ := ((n : ℚ) + 1)⁻¹

def γ (κ : ℝ) (n : ℕ) : ℝ := (step n : ℝ) / √κ

def ε (κ : ℝ) (n : ℕ) : ℝ := κ * γ κ n

def shell (κ : ℝ) (R : Herm b ℚ) (n : ℕ) : Herm b ℝ := 1 + γ κ n • R.cast ℝ

lemma step_pos (n) : 0 < step n := by unfold step; positivity

variable {κ : ℝ}

lemma γ_pos (h : 0 < κ) (n) : 0 < γ κ n :=
  div_pos (Rat.cast_pos.mpr (step_pos n)) (Real.sqrt_pos.mpr h)

lemma ε_pos (h : 0 < κ) (n) : 0 < ε κ n :=
  mul_pos h (γ_pos h n)

lemma second_eq (h : 0 < κ) (R : Herm b ℚ) (n : ℕ) :
    second (step n) (ε κ n) R = ε κ n • shell κ R n := by
  have e : ε κ n * γ κ n = (step n : ℝ)^2 := by
    rw [ε, mul_assoc, ← sq, γ, div_pow, Real.sq_sqrt h.le, mul_div_cancel₀ _ h.ne']
  rw [shell, smul_add, smul_smul, e, second]

lemma γ_lim (κ : ℝ) : Tendsto (γ κ) atTop (𝓝 0) := by
  unfold γ
  simpa [step] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const (√κ)

lemma shell_lim (κ : ℝ) (R : Herm b ℚ) :
    Tendsto (shell κ R) atTop (𝓝 1) := by
  unfold shell; simpa using (((γ_lim κ).smul_const (R.cast ℝ)).const_add 1)

variable [Finite b]

def recoil (κ : ℝ) (R : Herm b ℚ) (n : ℕ) : Herm b ℝ :=
  (γ κ n)⁻¹ • (1 - (shell κ R n)⁻¹)

lemma recoil_mat [f : Fintype b] (h : 0 < κ) (R : Herm b ℚ) (n : ℕ)
    (hd : IsUnit (shell κ R n).det) :
    (recoil κ R n).mat = (R.cast ℝ).mat * (shell κ R n)⁻¹.mat := by
  classical
  have e : (shell κ R n).mat = 1 + γ κ n • (R.cast ℝ).mat := by
    rw [shell, Herm.mat_add, Herm.mat_one, Herm.mat_smul]
  have p := Herm.mat_mul_inv hd
  rw [e, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, add_comm, ← eq_sub_iff_add_eq] at p
  rw [recoil, Herm.mat_smul, Herm.mat_sub, Herm.mat_one, ← p,
    inv_smul_smul₀ (γ_pos h n).ne']

lemma recoil_lim (h : 0 < κ) (R : Herm b ℚ) :
    Tendsto (recoil κ R) atTop (𝓝 (R.cast ℝ)) := by
  classical
  let := Fintype.ofFinite b
  have hd : (1 : Herm b ℝ).det ≠ 0 := by rw [Herm.det_one]; exact one_ne_zero
  have lh := shell_lim κ R
  have ev := (Herm.continuous_det.continuousAt.tendsto.comp lh).eventually (isOpen_ne.mem_nhds hd)
  have lim := Herm.continuous_mat.continuousAt.tendsto.comp
    ((Herm.continuousAt_inv hd).tendsto.comp lh)
  have l := lim.const_mul (R.cast ℝ).mat
  rw [Herm.inv_one, Herm.mat_one, Matrix.mul_one] at l
  rw [Herm.isEmbedding_mat.tendsto_nhds_iff]
  exact l.congr' (ev.mono fun n hn => (recoil_mat h R n (isUnit_iff_ne_zero.mpr hn)).symm)

def shadow (κ : ℝ) (i : b ↪ ι) (W : Herm ι ℚ) (R : Herm b ℚ) (n : ℕ) : Herm ι ℝ :=
  first i (γ κ n)⁻¹ W R - κ • (second (step n) (ε κ n) R)⁻¹.pad i

lemma shadow_lim (h : 0 < κ) (i : b ↪ ι) (W : Herm ι ℚ) (R : Herm b ℚ) :
    Tendsto (shadow κ i W R) atTop (𝓝 (W.cast ℝ)) := by
  have lim := ((Herm.continuous_pad i).continuousAt.tendsto.comp
    ((recoil_lim h R).sub_const (R.cast ℝ))).const_add (W.cast ℝ)
  rw [sub_self, Herm.pad_zero, add_zero] at lim
  refine lim.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [shadow, second_eq h, Herm.inv_smul, first, add_sub_assoc, ← Herm.pad_smul,
    ← Herm.pad_sub, smul_smul, ε, mul_inv, ← mul_assoc, mul_inv_cancel₀ h.ne', one_mul,
    recoil, smul_sub, sub_right_comm]

/-! ### Joint limit -/

/-- Joint ultrafilter at infinity and then sufficiently far along u. -/
def joint (u : Ultrafilter ℕ) : Ultrafilter (ℕ × ℕ) :=
  (Ultrafilter.of atTop).bind fun n => u.map (Prod.mk n)

lemma tendsto_joint {u : Ultrafilter ℕ} {f : ℕ × ℕ → ℝ} {g : ℕ → ℝ} {L : ℝ}
    (inner : ∀ n, Tendsto (fun m => f (n,m)) u (𝓝 (g n)))
    (outer : Tendsto g atTop (𝓝 L)) :
    Tendsto f (joint u) (𝓝 L) := by
  have o := outer.mono_left (Ultrafilter.of_le _)
  intro s hs
  obtain ⟨t, ht, ho, hL⟩ := mem_nhds_iff.mp hs
  change ∀ᶠ n in (Ultrafilter.of atTop : Ultrafilter ℕ), ∀ᶠ m in u, f (n,m) ∈ s
  exact (o.eventually (ho.mem_nhds hL)).mono fun n hn =>
    ((inner n).eventually (ho.mem_nhds hn)).mono fun _ hx => ht hx

variable [Finite ι]

def factor (b : Type) (κ : ℝ) (mass : ℕ → ℝ) (s : ℕ × ℕ) : ℝ :=
  (ε κ s.1 ^ Nat.card b)⁻¹ / mass s.2

lemma factor_pos (b : Type) (h : 0 < κ) {mass : ℕ → ℝ} (hm : ∀ n, 0 < mass n)
    (s : ℕ × ℕ) : 0 < factor b κ mass s :=
  div_pos (inv_pos.mpr (pow_pos (ε_pos h s.1) _)) (hm _)

lemma length (h : 0 < κ) (i : b ↪ ι) {mass : ℕ → ℝ}
    {v : ℕ → Herm ι ℝ → Herm b ℝ → ℝ} {u : Ultrafilter ℕ}
    (hv : ∀ A B, Tendsto (fun m => v m A B / mass m) u
      (𝓝 (B.delta * (A - κ • B⁻¹.pad i).delta)))
    (W : Herm ι ℚ) (R : Herm b ℚ) :
    Tendsto (fun s => factor b κ mass s *
      v s.2 (first i (γ κ s.1)⁻¹ W R) (second (step s.1) (ε κ s.1) R))
      (joint u) (𝓝 (W.delta : ℝ)) := by
  apply tendsto_joint (g := fun n => (shell κ R n).delta * (shadow κ i W R n).delta)
  · intro n
    have lim := (hv (first i (γ κ n)⁻¹ W R) (second (step n) (ε κ n) R)).const_mul
      (ε κ n ^ Nat.card b)⁻¹
    have len : (second (step n) (ε κ n) R).delta =
        ε κ n ^ Nat.card b * (shell κ R n).delta := by
      rw [second_eq h, Herm.delta_smul (ε_pos h n).le]
    rw [len, ← mul_assoc, inv_mul_cancel_left₀ (pow_pos (ε_pos h n) _).ne'] at lim
    exact lim.congr fun m => by rw [factor, div_mul_eq_mul_div, mul_div_assoc]
  · have l := (Herm.continuous_delta.continuousAt.tendsto.comp (shell_lim κ R)).mul
      (Herm.continuous_delta.continuousAt.tendsto.comp (shadow_lim h i W R))
    rw [Herm.delta_one, Herm.delta_cast, one_mul] at l
    exact l

/-! ### Passing to doubled systems -/

variable {A : Env} {P : Pad b A.C} {M : MarkAlg}

/-- Given terminal families in A, obtain in an extension the doubled
systems with drift equal to the identity. -/
public theorem conic [Env.ExtensionAPI]
    (T : Terminal M A.scalars P)
    (vol : ∀ r : ℝ, 0 < r → ∃ X : A.C.Obj, X.vol = r) :
    ∃ (B : Env) (I : Type) (u : Ultrafilter I) (e : A.Ext B u),
      HasClones (slots b) M (.id _) (P.post e.F) := by
  choose X hX using fun s => vol _ (factor_pos b T.κ_pos T.mass_pos s)
  choose D reg len using fun s : ℕ × ℕ =>
    finite_stage (step s.1) (γ T.κ s.1)⁻¹ (ε T.κ s.1)
      (step_pos _).ne' (T.D s.2) (T.reg s.2) (X s)
  obtain ⟨B, ⟨e⟩⟩ := A.extend (joint T.u)
  refine ⟨B, _, _, e, hasClones_limit e D reg ?_⟩
  intro t x
  simp_rw [len, hX]
  exact length T.κ_pos (t.firstLeft b b)
    (v := fun n w r => (((T.D n).tier t).cell ⟨⊥, rfl⟩ (.pair w r)).vol)
    (fun w r => T.limit t (.pair w r)) x.1 x.2

end OAI.NumberTheory.BSD.C05.Action.Conic
