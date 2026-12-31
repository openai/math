module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Trace
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Coefficient extraction

`cf n` reads the polynomial in logarithms at power `n`. Although its
behavior matters only on germs with sufficiently many orders of
expansion, it's convenient to extend it everywhere, keeping linearity
(rather than facing existence side conditions when combining sources).

Extract the leading coefficient by `Trace` uniqueness and linear
extension over ℝ; respect parity by symmetrizing in the auxiliary variable.
Use the *same* scalar map for all finite dimensional values, so the choice
is automatically natural (commutes with linear maps, hence in particular
componentwise extraction agrees). Then iterate by subtraction and division.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic

set_option autoImplicit false

open Filter Module Stab.Laser
open scoped Topology

private lemma leading_exists :
    ∃ l : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ),
      (∀ {f c}, Trace 0 f c → l f = c) ∧ (∀ f, l (fun b => f (-b)) = l f) := by
  let S : Submodule ℝ (ℝ → ℝ) := {
    carrier := {f | ∃ c, Trace 0 f c}
    zero_mem' := ⟨_, Trace.zero⟩
    add_mem' := by rintro _ _ ⟨_, h⟩ ⟨_, g⟩; exact ⟨_, h.add g⟩
    smul_mem' := by rintro _ _ ⟨_, h⟩; exact ⟨_, h.const_smul _⟩ }
  choose c hc using fun (f : S) => (show ∃ c, Trace 0 f.val c from f.property)
  let pick : S →ₗ[ℝ] (ℝ → ℝ) := {
    toFun := c
    map_add' f g := (hc _).unique ((hc f).add (hc g))
    map_smul' r f := (hc _).unique ((hc f).const_smul _) }
  obtain ⟨L, hL⟩ := pick.exists_extend
  have h {f p} (hf : Trace 0 f p) : L f = p :=
    (LinearMap.congr_fun hL (⟨f, _, hf⟩ : S)).trans ((hc _).unique hf)
  let neg : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ) := ⟨⟨fun f b => f (-b), by intros; rfl⟩, by intros; rfl⟩
  refine ⟨(2 : ℝ)⁻¹ • (L + L.comp neg), ?_, ?_⟩
  · intro f c hf
    change (2 : ℝ)⁻¹ • (L f + L (fun b => f (-b))) = _
    have hf' : Trace 0 (fun b => f (-b)) c := by simpa using hf.comp_neg
    rw [h hf, h hf', ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
  · intro f
    change (2 : ℝ)⁻¹ • (_ + L (fun b => f (- -b))) = _
    simp only [neg_neg]
    rw [add_comm]
    rfl

private def l := leading_exists.choose

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

private lemma test {x y : E} (h : ∀ φ : Dual ℝ E, φ x = φ y) : x = y :=
  (evalEquiv ℝ E).injective (LinearMap.ext h)

private lemma lead_exists (f : ℝ → E) (t : ℝ) :
    ∃ x, ∀ φ : Dual ℝ E, φ x = l (fun b => φ (f b)) t := by
  let L : Dual ℝ (Dual ℝ E) := {
    toFun := fun φ => l (fun b => φ (f b)) t
    map_add' φ ψ := congrFun (l.map_add (φ ∘ f) (ψ ∘ f)) t
    map_smul' r φ := congrFun (l.map_smul r (φ ∘ f)) t }
  exact ⟨(evalEquiv ℝ E).symm L, fun φ => apply_evalEquiv_symm_apply ℝ E φ L⟩

private def lead : (ℝ → E) →ₗ[ℝ] (ℝ → E) where
  toFun f t := (lead_exists f t).choose
  map_add' f g := funext fun t => test fun φ => by
    rw [(lead_exists (f+g) t).choose_spec]
    simp only [Pi.add_apply, map_add, (lead_exists _ _).choose_spec]
    exact congrFun (l.map_add (φ ∘ f) (φ ∘ g)) t
  map_smul' r f := funext fun t => test fun φ => by
    rw [(lead_exists (r • f) t).choose_spec]
    simp only [Pi.smul_apply, RingHom.id_apply, map_smul, (lead_exists _ _).choose_spec]
    exact congrFun (l.map_smul r (φ ∘ f)) t

private lemma test_lead (f : ℝ → E) (t : ℝ) (φ : Dual ℝ E) :
    φ (lead f t) = l (fun b => φ (f b)) t := (lead_exists f t).choose_spec φ

private lemma lead_trace {f c : ℝ → E} (hf : Trace 0 f c) : lead f = c := by
  refine funext fun t => test fun φ => ?_
  rw [test_lead]
  exact congrFun (leading_exists.choose_spec.1 (hf.clm φ.toContinuousLinearMap)) t

private lemma lead_neg (f : ℝ → E) : lead (fun b => f (-b)) = lead f := by
  refine funext fun t => test fun φ => ?_
  rw [test_lead, test_lead]
  exact congrFun (leading_exists.choose_spec.2 (φ ∘ f)) t

private lemma lead_map (L : E →ₗ[ℝ] F) (f : ℝ → E) :
    lead (fun b => L (f b)) = fun t => L (lead f t) := by
  refine funext fun t => test fun ψ => ?_
  rw [test_lead]
  exact (test_lead f t (ψ.comp L)).symm

private def reduce : (ℝ → E) →ₗ[ℝ] (ℝ → E) where
  toFun f b := b⁻¹ • (f b - lead f (Real.log b))
  map_add' f g := by ext; simp [add_sub_add_comm]
  map_smul' r f := by
    funext b
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply]
    rw [smul_comm r, smul_sub r]

private lemma reduce_apply (f : ℝ → E) (b : ℝ) :
    reduce f b = b⁻¹ • (f b - lead f (Real.log b)) := rfl

-- Seal the recursion; downstream defeq should never unroll it.

private opaque chain :
    {a : ℕ → (ℝ → E) →ₗ[ℝ] (ℝ → E) //
      a 0 = lead ∧ ∀ n f, a (n+1) f = a n (reduce f)} :=
  ⟨Nat.rec (motive := fun _ => (ℝ → E) →ₗ[ℝ] (ℝ → E))
    lead (fun _ c => c.comp reduce), rfl, fun _ _ => rfl⟩

public section

/-- Extract the nth log-polynomial coefficient (on inputs with expansion to that order). -/
def cf (n : ℕ) : (ℝ → E) →ₗ[ℝ] (ℝ → E) := chain.val n

private lemma cf_base : cf 0 = lead (E := E) := chain.property.1

private lemma cf_succ (n : ℕ) (f : ℝ → E) : cf (n+1) f = cf n (reduce f) :=
  chain.property.2 _ _

variable {n m d : ℕ} {f g c : ℝ → E}

lemma cf_trace (hf : Trace n f c) : cf n f = c := by
  induction n generalizing f with
  | zero => rw [cf_base]; exact lead_trace hf
  | succ n ih =>
    rw [cf_succ]
    refine ih ⟨hf.poly, Weak.cancel (m := 1) ?_⟩
    rw [Nat.add_comm 1]
    refine hf.err.congr ?_
    have h := lead_trace (Trace.trace_zero_iff.mpr (hf.weak.mono (by omega)))
    filter_upwards [self_mem_nhdsWithin] with b hb
    rw [reduce_apply, h, pow_one, sub_zero, smul_sub, smul_inv_smul₀ (show b ≠ 0 from hb),
      smul_smul, ← pow_succ']

lemma cf_weak (hf : Weak (n+1) f) : cf n f = 0 :=
  cf_trace (Trace.trace_zero_iff.mpr hf)

lemma cf_eq_of_weak_sub (h : Weak (n+1) (fun b => f b - g b)) : cf n f = cf n g :=
  sub_eq_zero.mp (((cf n).map_sub f g).symm.trans (cf_weak h))

lemma cf_congr (n : ℕ) (h : f =ᶠ[𝓝[≠] 0] g) : cf n f = cf n g := by
  apply cf_eq_of_weak_sub
  refine Weak.zero.congr ?_
  filter_upwards [h] with b hb
  rw [hb, sub_self]

lemma cf_monomial (n : ℕ) (hc : P1 d c) :
    cf n (fun b => b ^ n • c (Real.log b)) = c := cf_trace (.monomial n hc)

lemma cf_monomial_zero (hm : m ≠ n) (hc : P1 d c) :
    cf n (fun b => b ^ m • c (Real.log b)) = 0 := by
  induction n generalizing m with
  | zero => exact cf_weak ((Trace.monomial m hc).weak.mono (by omega))
  | succ n ih =>
    rw [cf_succ]
    cases m with
    | zero =>
      have hz : reduce (fun b => b ^ 0 • c (Real.log b)) = 0 := by
        funext b
        rw [reduce_apply, lead_trace (.monomial 0 hc), pow_zero, one_smul, sub_self, smul_zero]; rfl
      rw [hz, map_zero]
    | succ m =>
      refine (cf_congr n ?_).trans (ih (m := m) (by omega))
      have h := lead_trace (Trace.trace_zero_iff.mpr
        ((Trace.monomial (m+1) hc).weak.mono (by omega)))
      filter_upwards [self_mem_nhdsWithin] with b hb
      rw [reduce_apply, h, sub_zero, pow_succ', mul_smul, inv_smul_smul₀ (show b ≠ 0 from hb)]

lemma cf_zero (n : ℕ) : cf n (fun _ => (0 : E)) = fun _ => 0 :=
  (cf n).map_zero

lemma cf_add (n : ℕ) (f g : ℝ → E) :
    cf n (fun b => f b + g b) = fun t => cf n f t + cf n g t :=
  (cf n).map_add f g

lemma cf_neg (n : ℕ) (f : ℝ → E) :
    cf n (fun b => -f b) = fun t => -cf n f t :=
  (cf n).map_neg f

lemma cf_sub (n : ℕ) (f g : ℝ → E) :
    cf n (fun b => f b - g b) = fun t => cf n f t - cf n g t :=
  (cf n).map_sub f g

lemma cf_const_smul (n : ℕ) (r : ℝ) (f : ℝ → E) :
    cf n (fun b => r • f b) = fun t => r • cf n f t :=
  (cf n).map_smul r f

lemma cf_sum (n : ℕ) {ι : Type*} (s : Finset ι) (f : ι → ℝ → E) :
    cf n (fun b => ∑ i ∈ s, f i b) = fun t => ∑ i ∈ s, cf n (f i) t := by
  simp only [← Finset.sum_apply, map_sum]

lemma cf_map (n : ℕ) (L : E →ₗ[ℝ] F) (f : ℝ → E) :
    cf n (fun b => L (f b)) = fun t => L (cf n f t) := by
  induction n generalizing f with
  | zero => simpa only [cf_base] using lead_map L f
  | succ n ih =>
    have h : reduce (fun b => L (f b)) = fun b => L (reduce f b) := by
      funext b
      rw [reduce_apply, reduce_apply, lead_map, map_smul, map_sub]
    simp only [cf_succ, h, ih]

lemma cf_comp_neg (n : ℕ) (f : ℝ → E) :
    cf n (fun b => f (-b)) = fun t => ((-1 : ℝ)^n) • cf n f t := by
  induction n generalizing f with
  | zero => simpa only [cf_base, pow_zero, one_smul] using lead_neg f
  | succ n ih =>
    have h : reduce (fun b => f (-b)) = fun b => -reduce f (-b) := by
      funext b
      rw [reduce_apply, reduce_apply, lead_neg, Real.log_neg_eq_log, inv_neg, neg_smul, neg_neg]
    simp only [cf_succ, h, cf_neg, ih, pow_succ, mul_neg_one, neg_smul]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic
