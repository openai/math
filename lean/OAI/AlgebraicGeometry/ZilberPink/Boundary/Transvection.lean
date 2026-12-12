module

import Mathlib.LinearAlgebra.Center
import Mathlib.Tactic.Module
public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed

/-!
# Symplectic transvections

Through `generated`: adapted (modified) proof from
MixedTate.Jets.Shimura.SiegelAxioms (there for the standard form).
Also gives the transitivity, center, connectedness and simplicity ingredients.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
open OAI.NumberTheory.Transcendence Groups
open Pink Matrix Set

variable {n : Type} [Fintype n] [DecidableEq n]
variable (S : Seed n)

def shear (v : n → ℂ) (t : ℂ) : Module.End ℂ (n → ℂ) :=
  1 + (t • S.E v).smulRight v

lemma shear_apply (v : n → ℂ) (t w) :
    S.shear v t w = w + (t * S.E v w) • v := rfl

lemma shear_injective (v t) : Function.Injective (S.shear v t) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have := congrArg (S.E v) hw
  rw [shear_apply, map_add, map_smul, S.alt, smul_zero, add_zero, map_zero] at this
  rwa [shear_apply, this, mul_zero, zero_smul, add_zero] at hw

/-- A transvection. -/
def T (v : n → ℂ) (t : ℂ) : GL n ℂ :=
  ofInj (S.shear v t) (S.shear_injective v t)

lemma run_T (v : n → ℂ) (t w) :
    run (S.T v t) w = w + (t * S.E v w) • v := by
  rw [T, run_ofInj, shear_apply]

lemma T_zero (v) : S.T v 0 = 1 :=
  run_ext fun w => by rw [run_one, S.run_T, zero_mul, zero_smul, add_zero]

lemma T_add (v t u) : S.T v (t+u) = S.T v t * S.T v u := by
  refine run_ext fun w => ?_
  rw [run_mul, S.run_T, S.run_T, S.run_T, map_add,map_smul,S.alt,
    smul_zero, add_zero,add_mul,add_smul]
  abel

lemma T_smul (c : ℂ) (v) (t) : S.T (c • v) t = S.T v (t*c^2) := by
  refine run_ext fun w => ?_
  rw [S.run_T,S.run_T,map_smul,LinearMap.smul_apply,smul_smul,smul_eq_mul]
  ring_nf

lemma T_mem (v t) : S.T v t ∈ S.D.sub := by
  apply S.mem_D.mpr
  intro x y
  simp only [S.run_T,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,S.alt, S.skew x v,Units.val_one]
  ring

lemma run_D {a} (ha : a ∈ S.D.sub) (v w) :
    S.E (run a v) (run a w) = S.E v w := by
  rw [S.mem_D.mp ha, Units.val_one, one_mul]

lemma conj_T {a} (ha : a ∈ S.D.sub) (v t) :
    a * S.T v t * a⁻¹ = S.T (run a v) t := by
  rw [mul_inv_eq_iff_eq_mul]
  refine run_ext fun w => ?_
  rw [run_mul, run_mul, S.run_T,S.run_T,map_add,map_smul,S.run_D ha]

omit [Fintype n] [DecidableEq n] in
lemma both (A B : (n → ℂ) →ₗ[ℂ] ℂ) (hA : ∃ v, A v ≠ 0) (hB : ∃ v, B v ≠ 0) :
    ∃ v, A v ≠ 0 ∧ B v ≠ 0 := by
  obtain ⟨v,hv⟩ := hA
  obtain ⟨w,hw⟩ := hB
  by_cases h : A w = 0
  · by_cases k : B v = 0
    · exact ⟨v+w, by simpa [h], by simpa [k]⟩
    · exact ⟨v,hv,k⟩
  · exact ⟨w,h,hw⟩

lemma T_move {v w} (h : S.E w v ≠ 0) :
    run (S.T (w-v) (S.E w v)⁻¹) v = w := by
  rw [S.run_T,map_sub,LinearMap.sub_apply,S.alt,sub_zero,
    inv_mul_cancel₀ h,one_smul,add_sub_cancel]

lemma move {v w : n → ℂ} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ a ∈ S.D.sub, run a v = w := by
  obtain ⟨z,hv',hw'⟩ := both _ _ (S.nondeg hv) (S.nondeg hw)
  rw [S.skew,neg_ne_zero] at hv'
  exact ⟨_, S.D.sub.mul_mem (S.T_mem (w-z) (S.E w z)⁻¹) (S.T_mem (z-v) (S.E z v)⁻¹),
    by rw [run_mul,S.T_move hv',S.T_move hw']⟩

variable {a : GL n ℂ}

def fixed (a : GL n ℂ) := LinearMap.ker (run a - 1)

lemma mem_fixed {v} : v ∈ fixed a ↔ run a v = v := sub_eq_zero

variable {N : Subgroup (GL n ℂ)}

/-- Symplectic transvections generate the symplectic group. -/
lemma generated (hT : ∀ v t, S.T v t ∈ N) (ha : a ∈ S.D.sub) : a ∈ N := by
  by_contra hn
  let s := {a : GL n ℂ | a ∈ S.D.sub ∧ a ∉ N}
  obtain ⟨_,⟨b,hb,rfl⟩,hmax⟩ := wellFounded_gt.has_min (fixed '' s)
    ⟨_,a,⟨ha,hn⟩,rfl⟩
  have max {c} (hc : c ∈ s) (le : fixed b ≤ fixed c) : fixed c = fixed b :=
    (le.eq_or_lt.resolve_right (hmax _ ⟨_,hc,rfl⟩)).symm
  -- A transvection parallel to v-cv can't decrease the fixed space.
  have more {c} (hc : c ∈ s) (v t) :
      S.T (v-run c v) t * c ∈ s ∧ fixed c ≤ fixed (S.T (v-run c v) t * c) := by
    refine ⟨⟨S.D.sub.mul_mem (S.T_mem _ _) hc.1, fun h => hc.2 ((N.mul_mem_cancel_left (hT ..)).mp h)⟩, ?_⟩
    intro w hw
    have eq := S.run_D hc.1 v w
    rw [mem_fixed.mp hw] at eq
    rw [mem_fixed,run_mul,mem_fixed.mp hw,S.run_T,map_sub,LinearMap.sub_apply,eq,
      sub_self,mul_zero,zero_smul,add_zero]
  -- Hence for a maximal counterexample c necessarily S.E(v,cv)=0.
  have van {c} (hc : c ∈ s) (le : fixed b ≤ fixed c) (v) : S.E v (run c v) = 0 := by
    by_contra hv
    obtain ⟨hd,hd'⟩ := more hc v (S.E v (run c v))⁻¹
    have : v ∈ fixed c := by
      apply le
      rw [← max hd (le.trans hd'), mem_fixed,run_mul,S.T_move hv]
    rw [mem_fixed.mp this] at hv
    exact hv (S.alt _)
  -- The new element itself must also satisfy the same vanishing.
  have : b = 1 := by
    refine run_ext fun v => ?_
    rw [run_one]
    by_contra he
    let u := v - run b v
    have hu := S.nondeg (show u ≠ 0 by exact sub_ne_zero.mpr (Ne.symm he))
    have hu' : ∃ w, S.E u (run b w) ≠ 0 := by
      obtain ⟨z,hz⟩ := hu
      obtain ⟨w,rfl⟩ := (run_bij b).2 z
      exact ⟨w,hz⟩
    obtain ⟨z,hz,(hz' : S.E u (run b z) ≠ 0)⟩ :=
      both (S.E u) ((S.E u).comp (run b)) hu hu'
    obtain ⟨hd,hd'⟩ := more hb v 1
    have := van hd hd' z
    rw [run_mul,S.run_T,one_mul,map_add,map_smul,van hb le_rfl,
      zero_add,smul_eq_mul,S.skew z] at this
    exact mul_ne_zero hz' (neg_ne_zero.mpr hz) this
  exact hb.2 (this.symm ▸ N.one_mem)

/-! ### Projective simplicity -/

/-- Transvection considered in D. -/
def td (v : n → ℂ) (t : ℂ) : S.D := ⟨_, S.T_mem v t⟩

lemma conj_td (d : S.D) (v t) :
    d * S.td v t * d⁻¹ = S.td (run d.val v) t :=
  Subtype.ext (S.conj_T d.property v t)

lemma commute_td (v s t) : Commute (S.td v s) (S.td v t) := by
  change _ * _ = _ * _
  refine Subtype.ext ?_
  change S.T _ _ * S.T _ _ = S.T _ _ * S.T _ _
  rw [← S.T_add, ← S.T_add, add_comm]

lemma run_td (v t w) : run (S.td v t).val w = w + (t * S.E v w) • v :=
  S.run_T _ _ _

variable {K : Type} [Group K]

lemma killed (f : S.D →* K) {v} (hv : v ≠ 0)
    (h : ∀ t, f (S.td v t) = 1) (d : S.D) : f d = 1 := by
  let L := f.ker.map S.D.sub.subtype
  have all (w t) : S.T w t ∈ L := by
    by_cases hw : w = 0
    · rw [show S.T w t = 1 from run_ext fun u => by rw [hw, S.run_T, run_one, smul_zero, add_zero]]
      exact L.one_mem
    obtain ⟨a,ha,rfl⟩ := S.move hv hw
    let b : S.D := ⟨a,ha⟩
    refine ⟨S.td (run b.val v) t, ?_, rfl⟩
    change _ ∈ f.ker
    rw [← S.conj_td, f.mem_ker, map_mul, map_mul, h, map_inv, mul_one, mul_inv_cancel]
  obtain ⟨d',hd,e⟩ := S.generated all d.property
  rw [← Subtype.ext e]
  exact hd

lemma commute_forces (f : S.D →* K) (hf : ∃ d, f d ≠ 1)
    {u v} (h : ∀ s t, Commute (f (S.td u s)) (f (S.td v t))) :
    S.E u v ≠ 1 := by
  intro e
  let d := S.td u (-1/2) * (S.td v (-1) * S.td u 1)
  have e' : S.E v u = -1 := by rw [S.skew, e]
  have hd : run d.val v = (2:ℂ) • v := by
    rw [show d = _ * (_ * _) from rfl, Subgroup.coe_mul, Subgroup.coe_mul,
      run_mul, run_mul]
    simp only [S.run_td,map_add,map_smul,S.alt,e,e',smul_eq_mul]
    module
  have hc (t) : Commute (f d) (f (S.td v t)) := by
    rw [show d = _ * (_ * _) from rfl, map_mul, map_mul]
    exact (h _ _).mul_left (((S.commute_td ..).map f).mul_left (h _ _))
  obtain ⟨g,hg⟩ := hf
  refine hg (S.killed f (v := v) ?_ ?_ g)
  · intro hz; rw [hz,map_zero] at e; exact zero_ne_one e
  intro z
  let t := z / 3
  have hr : S.td (run d.val v) t = S.td v t * S.td v z := by
    rw [hd]
    refine Subtype.ext ?_
    change S.T _ _ = S.T _ _ * S.T _ _
    rw [S.T_smul, ← S.T_add, show t*2^2=t+z by dsimp [t]; ring]
  apply mul_left_cancel (a := f (S.td v t))
  rw [← map_mul, ← hr, ← S.conj_td, map_mul, map_mul, (hc t).eq, map_inv,
    mul_inv_cancel_right, mul_one]

lemma exists_orth {v w} (h : LinearIndependent ℂ ![v,w]) :
    ∃ u, S.E u v = 1 ∧ S.E u w = 0 := by
  have hw : w ≠ 0 := h.ne_zero 1
  obtain ⟨x,hx⟩ : ∃ x, S.E w x = 1 := by
    obtain ⟨x,hx⟩ := S.nondeg hw
    exact ⟨_ , show S.E w ((S.E w x)⁻¹ • x) = 1 by
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hx]⟩
  have : v + (- S.E v x) • w ≠ 0 := by
    intro e
    exact one_ne_zero (LinearIndependent.pair_iff.mp h 1 (- S.E v x) (by rwa [one_smul])).1
  obtain ⟨y,hy⟩ := S.nondeg this
  rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at hy
  let z := y - (S.E w y) • x
  have hwz : S.E z w = 0 := by
    rw [S.skew z]
    dsimp only [z]
    rw [map_sub,map_smul,hx,smul_eq_mul,mul_one,sub_self,neg_zero]
  have hvz : S.E z v ≠ 0 := by
    rw [S.skew z, neg_ne_zero]
    dsimp only [z]
    rwa [map_sub,map_smul,smul_eq_mul,sub_eq_add_neg,mul_comm,← neg_mul]
  refine ⟨(S.E z v)⁻¹ • z, ?_⟩
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hwz]
  exact ⟨inv_mul_cancel₀ hvz,mul_zero _⟩

/-- Projective simplicity mechanism: any (abstract) nontrivial hom from Sp
is projectively injective in the sense only scalars can go to the center. -/
lemma scalar_of_commute (f : S.D →* K) (hf : ∃ d, f d ≠ 1)
    (d : S.D) (hd : ∀ d', Commute (f d) (f d')) :
    ∃ t, S.incl d = S.scal t := by
  have h (v) : ¬ LinearIndependent ℂ ![v, run d.val v] := by
    intro hv
    obtain ⟨u,e,e'⟩ := S.exists_orth hv
    refine S.commute_forces f hf (fun s t => ?_) e
    have : f (S.td (run d.val v) t) = f (S.td v t) := by
      rw [← S.conj_td, map_mul, map_mul, map_inv, (hd _).eq, mul_inv_cancel_right]
    rw [← this]
    refine Commute.map ?_ f
    change _ * _ = _ * _
    rw [← mul_inv_eq_iff_eq_mul, S.conj_td, S.run_td, e', mul_zero, zero_smul, add_zero]
  obtain ⟨z,hz⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent h
  have hv (v) : run d.val v = z • v := by rw [hz]; rfl
  have : z ≠ 0 := by
    intro e
    have := S.nonempty
    obtain ⟨v,hv'⟩ := exists_ne (0 : n → ℂ)
    exact hv' (run_inj d.val (by rw [hv,e,zero_smul,map_zero]))
  exact ⟨Units.mk0 z this, run_ext_sub fun v => by rw [S.run_scal]; exact hv _⟩

end OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
