module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntWeak
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntNorm -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Auer -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRepresent -- internal
import Mathlib.MeasureTheory.Function.L2Space

-- internal

/-!
# Testing criterion for weak Sobolev derivatives

`isWpds_of_test`: recognize L² weak derivatives one word at a time, via a dual
norm bound on test functions (`IsWpds.test_le` is the converse). In particular
`memH_of_test`: sufficient to check this condition for all words up to order n
(including the empty one). Input need only be locally integrable on the interior.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Filter MeasureTheory Set
open scoped ContDiff Topology

variable {d : ℕ} {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s t : Set (X d)} {f g f' g' : X d → E} {i : Fin d}
  {w v : List (Fin d)} {n : ℕ} {B : ℝ}

/-- `g` is the `w` derivative of `f` and is square integrable. -/
structure IsWpds (s : Set (X d)) (w : List (Fin d)) (f g : X d → E) : Prop where
  lp : MemLp g 2 (volIn s)
  ibp (φ : X d → ℝ) : WTest s φ →
    (∫ x, φ x • g x) = ((-1 : ℝ) ^ w.length) • ∫ x, pds w.reverse φ x • f x

lemma isWpds_nil [CompleteSpace E] (hf : LocallyIntegrableOn f (interior s)) :
    IsWpds s [] f g ↔ MemLp g 2 (volIn s) ∧ f =ᵐ[volIn s] g := /-impl-/ by
  constructor
  · intro h
    refine ⟨h.lp, ae_eq_of_wtest hf (locallyIntegrableOn_of_lp h.lp) fun φ ht => ?_⟩
    rw [h.ibp φ ht]
    simp
  · rintro ⟨h, he⟩
    refine ⟨h, fun φ ht => ?_⟩
    rw [← ht.congr he]
    simp

lemma isWpds_singleton :
    IsWpds s [i] f g ↔ IsWpd s i f g := /-impl-/ by
  constructor
  · exact fun h => IsWpd.of_wtest h.lp (fun φ ht => by simpa [pds_cons] using h.ibp φ ht)
  · intro h
    exact ⟨h.lp, fun φ ht => by simpa [pds_cons] using h.test ht⟩

lemma IsWpds.unique [CompleteSpace E] (h : IsWpds s w f g) (h' : IsWpds s w f g') :
    g =ᵐ[volIn s] g' := /-impl-/
  ae_eq_of_wtest (locallyIntegrableOn_of_lp h.lp) (locallyIntegrableOn_of_lp h'.lp)
    fun φ ht => (h.ibp φ ht).trans (h'.ibp φ ht).symm

lemma IsWpds.append_iff (h : IsWpds s w f g) :
    IsWpds s (v ++ w) f g' ↔ IsWpds s v g g' := /-impl-/ by
  constructor <;> intro h'
  all_goals
    refine ⟨h'.lp, fun φ ht => ?_⟩
    rw [h'.ibp φ ht, List.length_append, List.reverse_append, pds_append, pow_add,
      h.ibp _ (ht.pders _), smul_smul]

lemma IsWpds.cons_iff (h : IsWpds s w f g) :
    IsWpds s (i :: w) f g' ↔ IsWpd s i g g' := /-impl-/
  (h.append_iff (v := [i])).trans isWpds_singleton

lemma IsWpds.perm (h : IsWpds s w f g) (he : w.Perm v) : IsWpds s v f g := /-impl-/ by
  refine ⟨h.lp, fun φ ht => ?_⟩
  have eq : pds w.reverse φ = pds v.reverse φ :=
    funext fun _ => pds_perm ((List.reverse_perm w).trans
      (he.trans (List.reverse_perm v).symm)) ht.cAt
  rw [h.ibp φ ht, he.length_eq, eq]

lemma MemH.isWpds (hf : MemH n f s) (hw : w.length ≤ n) :
    IsWpds s w f (wpds s w f) := /-impl-/
  ⟨hf.lp_wpds hw, fun _ => hf.test hw⟩

lemma MemH.ae_perm [CompleteSpace E] (hf : MemH n f s)
    (hw : w.length ≤ n) (he : w.Perm v) : wpds s w f =ᵐ[volIn s] wpds s v f := /-impl-/
  ((hf.isWpds hw).perm he).unique (hf.isWpds (he.length_eq ▸ hw))

lemma memH_iff_isWpds [CompleteSpace E] (hf : LocallyIntegrableOn f (interior s)) :
    MemH n f s ↔ ∀ w : List (Fin d), w.length ≤ n → ∃ g, IsWpds s w f g := /-impl-/ by
  classical
  refine ⟨fun h w hw => ⟨_, h.isWpds hw⟩, fun h => ?_⟩
  choose! j hj using h
  have h0 := (isWpds_nil hf).mp (hj [] (by simp))
  exact WJet.mem (jet := j) ⟨h0.2.symm, h0.1,
    fun w hw i => (hj w hw.le).cons_iff.mp (hj (i::w) hw)⟩

-- begin internal

private lemma sign_norm (m : ℕ) (x : E) : ‖((-1 : ℝ)^m) • x‖ = ‖x‖ := by
  rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

-- end internal

lemma IsWpds.test_le (h : IsWpds s w f g) {φ} (ht : WTest s φ) :
    ‖∫ x, pds w.reverse φ x • f x‖ ≤ lpNorm g 2 (volIn s) * lpNorm φ 2 volume := /-impl-/ by
  rw [mul_comm]
  rw [← sign_norm w.length, ← h.ibp φ ht]
  exact ht.bound h.lp

-- begin internal
/- Prove a converse to `IsWpds.test_le`, for one scalar component at a time.
The graph language in `represent_graph` lets us apply Hahn–Banach from the subspace
of tests in L² without having to reason about extending a functional to a
closure, or set up any bundled linear maps on the space of tests itself. -/

private lemma represent_test (hf : LocallyIntegrableOn f (interior s)) (hB : 0 ≤ B)
    (h : ∀ φ, WTest s φ → ‖∫ x, pds w.reverse φ x • f x‖ ≤ B * lpNorm φ 2 volume)
    (L : E →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) :
    ∃ g : X d → ℝ, MemLp g 2 (volIn s) ∧ lpNorm g 2 (volIn s) ≤ B ∧
      ∀ φ, WTest s φ →
        (∫ x, φ x • g x) = L (((-1 : ℝ)^w.length) • ∫ x, pds w.reverse φ x • f x) := by
  let A (φ : X d → ℝ) := L (((-1 : ℝ)^w.length) • ∫ x, pds w.reverse φ x • f x)
  let R (x : Lp ℝ 2 (volume (α := X d))) (r : ℝ) :=
    ∃ φ, ∃ hφ : WTest s φ, hφ.lp.toLp φ = x ∧ A φ = r
  have h0 : R 0 0 := by
    refine ⟨fun _ => 0, wTest_zero, MemLp.toLp_zero _, ?_⟩
    simp [A, pds_zero]
  have ha : ∀ x r y t, R x r → R y t → R (x+y) (r+t) := by
    rintro _ _ _ _ ⟨φ, hφ, rfl, rfl⟩ ⟨ψ, hψ, rfl, rfl⟩
    refine ⟨_, hφ.add hψ, hφ.lp.toLp_add hψ.lp, ?_⟩
    have e : pds w.reverse (φ+ψ) = pds w.reverse φ + pds w.reverse ψ :=
      funext fun _ => pds_add _ hφ.cAt hψ.cAt
    simp only [A, e, Pi.add_apply, add_smul]
    rw [integral_add ((hφ.pders _).integrable hf) ((hψ.pders _).integrable hf),
      smul_add, map_add]
  have hs : ∀ x r (c : ℝ), R x r → R (c • x) (c • r) := by
    rintro _ _ c ⟨φ, hφ, rfl, rfl⟩
    refine ⟨_, hφ.smul c, hφ.lp.toLp_const_smul c, ?_⟩
    have e (x) : pds w.reverse (c • φ) x = c * pds w.reverse φ x :=
      pds_clm (c • ContinuousLinearMap.id ℝ ℝ) _ hφ.cAt
    simp only [A, e, mul_smul]
    rw [integral_smul, smul_comm, map_smul]
  have hb : ∀ x r, R x r → ‖r‖ ≤ B * ‖x‖ := by
    rintro _ _ ⟨φ, hφ, rfl, rfl⟩
    rw [norm_toLp]
    apply (L.le_of_opNorm_le hL _).trans
    rw [sign_norm, one_mul]
    exact h φ hφ
  obtain ⟨g, hg, hpair⟩ := represent_graph R h0 ha hs hB hb
  rw [norm_Lp] at hg
  refine ⟨g, (Lp.memLp g).restrict _,
    (mono_measure_lp (Lp.memLp g) Measure.restrict_le_self).trans hg, fun φ hφ => ?_⟩
  apply Eq.trans _ (hpair _ _ ⟨φ, hφ, rfl, rfl⟩)
  rw [L2.inner_def]
  exact integral_congr_ae (hφ.lp.coeFn_toLp.mono fun x hx => by
    simp only [hx, Real.inner_apply, smul_eq_mul])

-- end internal

variable [FiniteDimensional ℝ E]

lemma isWpds_of_test (hf : LocallyIntegrableOn f (interior s)) (hB : 0 ≤ B)
    (h : ∀ φ, WTest s φ → ‖∫ x, pds w.reverse φ x • f x‖ ≤ B * lpNorm φ 2 volume) :
    ∃ g, IsWpds s w f g ∧ lpNorm g 2 (volIn s) ≤ Module.finrank ℝ E * B := /-impl-/ by
  choose g hg hgb hgp using fun i => represent_test hf hB h (Auer.proj E i) (Auer.proj_le E i)
  let G x := ∑ i, Auer.incl E i (g i x)
  obtain ⟨hG, hGn⟩ := memH_of_decomp (f := G) (Auer.incl E)
    (fun i => memH_zero_iff.mpr (hg i)) (fun _ => rfl)
  refine ⟨G, ⟨hG.lp, fun φ ht => Auer.ext (fun i => ?_)⟩, ?_⟩
  · rw [← hgp i φ ht, ← (Auer.proj E i).integral_comp_comm
      (ht.integrable_lp hG.lp)]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      dsimp only [G]; rw [map_smul, Auer.proj_sum])
  · simp only [hNorm_order_zero] at hGn
    refine hGn.trans ((Finset.sum_le_sum (g := fun _ => B) (fun i _ => ?_)).trans_eq (by simp))
    exact (mul_le_mul (Auer.incl_le E i) (hgb i) lpNorm_nonneg zero_le_one).trans_eq (one_mul _)

lemma isWpd_of_test (hf : LocallyIntegrableOn f (interior s)) (hB : 0 ≤ B)
    (h : ∀ φ, WTest s φ → ‖∫ x, pd i φ x • f x‖ ≤ B * lpNorm φ 2 volume) :
    IsWpd s i f (wpd s i f) ∧ lpNorm (wpd s i f) 2 (volIn s) ≤ Module.finrank ℝ E * B := /-impl-/ by
  obtain ⟨g, hg, hb⟩ := isWpds_of_test (w := [i]) hf hB h
  rw [isWpds_singleton] at hg
  exact ⟨hg.choose, (mae_lp hg.ae).trans_le hb⟩

lemma memH_of_test (hf : LocallyIntegrableOn f (interior s)) (hB : 0 ≤ B)
    (h : ∀ w : List (Fin d), w.length ≤ n →
      ∀ φ, WTest s φ → ‖∫ x, pds w φ x • f x‖ ≤ B * lpNorm φ 2 volume) :
    MemH n f s ∧ hNorm n f s ≤ (Real.sqrt (hWords d n).card * Module.finrank ℝ E) * B := /-impl-/ by
  have H := fun w (hw : w.length ≤ n) =>
    isWpds_of_test (w := w) hf hB (h _ (by rwa [List.length_reverse]))
  have hmem := (memH_iff_isWpds hf).mpr (fun w hw =>
    (H w hw).imp fun _ hg => hg.1)
  rw [mul_assoc]
  refine ⟨hmem, hNorm_bound _ _ _ (fun w hw => ?_)⟩
  obtain ⟨g, hg, hb⟩ := H w hw
  exact (mae_lp ((hmem.isWpds hw).unique hg)).trans_le hb

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
