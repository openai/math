module

public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.Condition
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.Over

/-!
# External products of conditioned bases

For frames with projector identity, on the external product line
we take the frame with products of their sections.
The loss bounds multiply. In particular, to bound a coefficient
of a sum of external products, given a pointwise bound for the sum,
we can pass from evaluation functionals to coordinate functionals
one axis at a time using the factor frame bounds.

We ask for a section dimension input for the whole product;
this avoids needing a Künneth theorem here.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Frame

open AG AG.Space

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {X : ι → Space KB} {κ : ι → Type} [∀ i, Fintype (κ i)]

def external (F : ∀ i, Frame (X i) (κ i)) : Frame (pi X) (∀ i, κ i) :=
  ofSec fun k => ∏ i, (Space.proj X i).comap ((F i).sec (k i))

lemma external_sec (F : ∀ i, Frame (X i) (κ i)) (k) :
    (external F).sec k = ∏ i, (Space.proj X i).comap ((F i).sec (k i)) := rfl

namespace External

variable (F : ∀ i, Frame (X i) (κ i)) (a : (∀ i, κ i) → KB)

private def tensorVal (f : ∀ i, (X i).Fn →ₗ[KB] KB) : KB :=
  ∑ k, a k * ∏ i, f i ((F i).sec (k i))

private def fiber (f : ∀ i, (X i).Fn →ₗ[KB] KB) (i : ι) : (X i).Fn :=
  ∑ k, (a k * ∏ j ∈ Finset.univ.erase i, f j ((F j).sec (k j))) • (F i).sec (k i)

private lemma tensorVal_update (f : ∀ i, (X i).Fn →ₗ[KB] KB)
    (i : ι) (g : (X i).Fn →ₗ[KB] KB) :
    tensorVal F a (Function.update f i g) = g (fiber F a f i) := by
  rw [fiber, map_sum, tensorVal]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [map_smul, smul_eq_mul, mul_assoc,
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
  refine congrArg (_ * ·) (congrArg (· * _) (Finset.prod_congr rfl fun j hj => ?_))
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

private lemma tensorVal_eval (x : pi X (LR.self KB)) :
    tensorVal F a (fun i => (Fn.eval (x i)).toLinearMap) =
      (external F).synth a x := by
  rw [synth_apply, Fn.sum_apply, tensorVal]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Fn.smul_apply, external_sec, Fn.prod_apply]
  rfl

private def δ (i : ι) (j : κ i) : (X i).Fn →ₗ[KB] KB :=
  (LinearMap.proj j).comp (F i).coord

private lemma tensorVal_δ (h : ∀ i, (F i).Basis) (k : ∀ i, κ i) :
    tensorVal F a (fun i => δ F i (k i)) = a k := by
  classical
  have hδ (i) (j) : δ F i (k i) ((F i).sec j) = if k i = j then 1 else 0 :=
    show (F i).proj (k i) j = _ by rw [(h i).proj, Matrix.one_apply]
  simp [tensorVal, hδ, Fintype.prod_ite_zero, ← funext_iff]

variable {F a}
variable [∀ i, (X i).Group] [∀ i, (X i).ProperConnected] [∀ i, (X i).ValProper]
variable {L : ∀ i, Line (X i)} {M : Line (pi X)}
variable {r : RP} {v : Abs r} {C : ι → ℝ} {B : ℝ}

/-- Bound any external coefficient. -/
lemma coeff_bound (hM : M = ∑ i, (L i).pull (Space.proj X i))
    (hL : ∀ i, (L i).Canonical)
    (hF : ∀ i, (F i).For (L i)) (hb : ∀ i, (F i).Basis)
    (hc : ∀ i, (F i).Loss v (L i) (C i))
    (h : ∀ x, M.size v ((external F).synth a) x ≤ B)
    (k : ∀ i, κ i) : v.abs (a k) ≤ (∏ i, C i) * B := by
  suffices ∀ (S : Finset ι) (f : ∀ i, (X i).Fn →ₗ[KB] KB) (w : ι → ℝ),
      (∀ i, 0 < w i) →
      (∀ i ∈ S, f i = δ F i (k i) ∧ w i = 1) →
      (∀ i ∉ S, ∃ x, f i = (Fn.eval x).toLinearMap ∧ w i = (L i).gauge v x) →
      v.abs (tensorVal F a f) * (∏ i, w i) ≤ (∏ i ∈ S, C i) * B by
    simpa [tensorVal_δ _ _ hb] using
      this Finset.univ _ (fun _ => 1) (by simp) (fun _ _ => ⟨rfl, rfl⟩) (by simp)
  intro S
  induction S using Finset.induction_on with

  | empty =>
    intro f w _ _ hout
    choose x hf hw using fun i => hout i (Finset.notMem_empty i)
    rw [funext hf, funext hw, tensorVal_eval, Finset.prod_empty, one_mul]
    have hx := h x
    rw [hM, Line.size, Line.gauge_sum] at hx
    exact le_trans (le_of_eq (congrArg (_ * ·) (Finset.prod_congr rfl fun i _ =>
      ((hL i).gauge_pull Hom.Additive.proj v x).symm))) hx
  | @insert i S hi ih =>
    intro f w hw hin hout
    obtain ⟨he, hew⟩ := hin i (Finset.mem_insert_self ..)
    have hm : fiber F a f i ∈ (L i).sects :=
      Submodule.sum_mem _ fun _ _ => Submodule.smul_of_tower_mem _ _ ((hF i).sec_mem _)
    have hp : 0 < ∏ j, w j := Finset.prod_pos fun j _ => hw j
    have htensor : tensorVal F a f = (F i).coord (fiber F a f i) (k i) := by
      have e := tensorVal_update F a f i (f i)
      rw [Function.update_eq_self, he] at e
      exact e
    rw [htensor, Finset.prod_insert hi, mul_assoc, ← le_div_iff₀ hp, mul_div_assoc]
    refine (hc i).coord hm (fun x => ?_) (k i)
    rw [le_div_iff₀ hp, Line.size, mul_assoc]
    have prod :
        (∏ j, (Function.update w i ((L i).gauge v x)) j) =
        (L i).gauge v x * ∏ j, w j := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ w (Finset.mem_univ i), Function.update_self, hew, one_mul]

      exact congrArg (_ * ·) (Finset.prod_congr rfl fun j hj =>
        Function.update_of_ne (Finset.mem_erase.mp hj).1 ..)
    change v.abs ((Fn.eval x).toLinearMap (fiber F a f i)) * _ ≤ _
    rw [← tensorVal_update, ← prod]
    apply ih
    · intro j
      by_cases hj : j = i
      · subst j; rw [Function.update_self]; exact Line.gauge_pos ..
      · rw [Function.update_of_ne hj]
        exact hw j
    · intro j hj
      have hji : j ≠ i := by rintro rfl; contradiction
      rw [Function.update_of_ne hji, Function.update_of_ne hji]
      exact hin j (Finset.mem_insert_of_mem hj)
    · intro j hj
      by_cases hji : j = i
      · subst j; rw [Function.update_self, Function.update_self]
        exact ⟨x, rfl, rfl⟩
      rw [Function.update_of_ne hji, Function.update_of_ne hji]
      exact hout j (Finset.mem_insert.not.mpr (not_or.mpr ⟨hji, hj⟩))

end External

variable {F : ∀ i, Frame (X i) (κ i)} {K : NF}

lemma external_over [∀ i, (X i).GalStable]
    (h : ∀ i, (F i).Over K) (hb : (external F).Basis) :
    (external F).Over K :=
  hb.over fun _ => Fn.Over.prod fun i _ =>
    ((h i).sec_over _).comap (Hom.Over.proj i)

/-- The frame of products with the product loss bound. -/
lemma external_good [∀ i, (X i).Group] [∀ i, (X i).ProperConnected]
    [∀ i, (X i).ValProper]
    {L : ∀ i, Line (X i)} {M : Line (pi X)} [FiniteDimensional KB M.sects]
    (hM : M = ∑ i, (L i).pull (Space.proj X i))
    (hL : ∀ i, (L i).Canonical)
    (hF : ∀ i, (F i).For (L i)) (hb : ∀ i, (F i).Basis)
    (hdim : Module.finrank KB M.sects ≤ ∏ i, Fintype.card (κ i))
    {r : RP} {v : Abs r} {C : ι → ℝ}
    (hc : ∀ i, (F i).Loss v (L i) (C i)) :
    (external F).Basis ∧ (external F).For M ∧
      (external F).Loss v M (∏ i, C i) := by
  have hinj : Function.Injective (external F).synth := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun a ha => funext fun k => ?_)
    have h := External.coeff_bound hM hL hF hb hc (a := a)
      (fun _ => by rw [ha, Line.size_zero]) k
    rw [mul_zero] at h
    exact v.abs.eq_zero.mp (h.antisymm (v.abs.nonneg _))

  have hb' : (external F).Basis := basis_of_injective hinj
  have hfor : (external F).For M := by
    refine hb'.for_of_finrank (fun k => ?_) (by rw [Fintype.card_pi]; exact hdim)
    rw [hM, external_sec]
    exact Line.prod_mem _ _ fun i _ => Line.comap_mem _ _ ((hF i).sec_mem _)
  refine ⟨hb', hfor, Finset.prod_nonneg fun i _ => (hc i).nonneg, ?_, ?_⟩
  · intro k x
    rw [external_sec, hM, Line.size_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => Line.size_nonneg ..) (fun i _ => ?_)
    rw [(hL i).size_pull Hom.Additive.proj]
    exact (hc i).sec ..
  · intro s hs B h
    apply External.coeff_bound hM hL hF hb hc
    rwa [hfor.synth_coord hs]

end OAI.NumberTheory.BSD.RADCOM.Frame
