module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Control
import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.NumberTheory.ModularForms.NormTrace

/-!
Modular forms and cusp forms; level conventions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

open UpperHalfPlane CongruenceSubgroup Filter
open scoped ModularForm MatrixGroups Manifold Topology

variable {f g : ℍ → ℂ} {k k' : ℤ} {Γ Γ' : Subgroup SL(2,ℤ)} {N M : ℕ}

theorem gamma_le_gamma1 (N) : Gamma N ≤ Gamma1 N := by
  intro γ h
  obtain ⟨a,-,c,d⟩ := Gamma_mem.mp h
  exact (Gamma1_mem _ _).mpr ⟨a,d,c⟩

theorem gamma_le_gamma0 (N) : Gamma N ≤ Gamma0 N :=
  (gamma_le_gamma1 _).trans (Gamma1_in_Gamma0 N)

theorem gamma_mono (h : M ∣ N) : Gamma N ≤ Gamma M := by
  intro γ hγ
  obtain ⟨a,b,c,d⟩ := Gamma_mem.mp hγ
  let r : ZMod N →+* ZMod M := ZMod.castHom h _
  have hx {x y : ZMod N} (e : x = y) : r x = r y := congrArg _ e
  simpa only [Gamma_mem,map_zero,map_one,map_intCast] using
    And.intro (hx a) (And.intro (hx b) (And.intro (hx c) (hx d)))

theorem gamma0_mono (h : M ∣ N) : Gamma0 N ≤ Gamma0 M := by
  intro γ hγ
  simpa only [Gamma0_mem,map_zero,map_intCast] using
    congrArg (ZMod.castHom h (ZMod M)) (Gamma0_mem.mp hγ)

open ModularGroup (T coe_T coe_T_zpow)

theorem slash_T (f : ℍ → ℂ) (k n : ℤ) :
    f ∣[k] (T^n) = fun z => f ((n:ℝ) +ᵥ z) := by
  funext z
  rw [ModularForm.SL_slash_apply, modular_T_zpow_smul, ModularGroup.denom_apply]
  simp [coe_T_zpow]

theorem slash_T_eq_iff (f : ℍ → ℂ) (k n : ℤ) :
    f ∣[k] (T^n) = f ↔ Period n f := by
  rw [slash_T]
  exact funext_iff

variable {ι : Type*} {s : Finset ι} {F : ι → ℍ → ℂ}
namespace Invariant

theorem mono (hf : Invariant Γ k f) (h : Γ' ≤ Γ) : Invariant Γ' k f :=
  fun _ hg => hf _ (h hg)

theorem const (c : ℂ) : Invariant Γ 0 (fun _ => c) :=
  fun γ _ => ModularForm.is_invariant_const γ c

theorem zero : Invariant Γ k 0 := fun _ _ => SlashAction.zero_slash _ _

theorem add (hf : Invariant Γ k f) (hg : Invariant Γ k g) : Invariant Γ k (f+g) := by
  intro γ h
  rw [SlashAction.add_slash,hf _ h,hg _ h]

theorem smul (hf : Invariant Γ k f) (c : ℂ) : Invariant Γ k (c • f) := by
  intro γ h
  rw [ModularForm.SL_smul_slash,hf _ h]

theorem neg (hf : Invariant Γ k f) : Invariant Γ k (-f) := by
  intro γ h
  rw [SlashAction.neg_slash,hf _ h]

theorem sub (hf : Invariant Γ k f) (hg : Invariant Γ k g) : Invariant Γ k (f-g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem mul (hf : Invariant Γ k f) (hg : Invariant Γ k' g) :
    Invariant Γ (k+k') (f*g) := by
  intro γ h
  rw [ModularForm.mul_slash_SL2,hf _ h,hg _ h]

theorem sum (h : ∀ i ∈ s, Invariant Γ k (F i)) :
    Invariant Γ k (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem slash_fix (hf : Invariant Γ k f) {γ δ : SL(2,ℤ)} (h : γ * δ * γ⁻¹ ∈ Γ) :
    (f ∣[k] γ) ∣[k] δ = f ∣[k] γ := by
  rw [← SlashAction.slash_mul, ← inv_mul_cancel_right (γ*δ) γ,
    SlashAction.slash_mul,hf _ h]

theorem slash_gamma (hf : Invariant (Gamma N) k f) (γ : SL(2,ℤ)) :
    Invariant (Gamma N) k (f ∣[k] γ) :=
  fun _ h => hf.slash_fix ((Gamma_normal N).conj_mem _ h γ)

theorem exists_period_slash [Γ.FiniteIndex] (hf : Invariant Γ k f) (γ : SL(2,ℤ)) :
    ∃ n : ℕ, 0 < n ∧ Period n (f ∣[k] γ) := by
  obtain ⟨n,hn,-,h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.FiniteIndex.index_ne_zero (H := Γ)) (γ*T*γ⁻¹)
  rw [conj_pow, ← zpow_natCast] at h
  exact ⟨n,hn,by simpa using (slash_T_eq_iff _ _ _).mp (hf.slash_fix h)⟩

theorem period (hf : Invariant (Gamma N) k f) : Period N f := by
  have h : T ^ (N:ℤ) ∈ Gamma N := by
    simpa using ModularGroup_T_pow_mem_Gamma N N dvd_rfl
  simpa using (slash_T_eq_iff _ _ _).mp (hf _ h)

theorem period_one' (hf : Invariant (Gamma1 N) k f) : Period 1 f := by
  simpa using (slash_T_eq_iff _ _ 1).mp (hf _ (by simp [coe_T]))

theorem period_one (hf : Invariant (Gamma0 N) k f) : Period 1 f :=
  (hf.mono (Gamma1_in_Gamma0 N)).period_one'

end Invariant

namespace IsForm

theorem zero : IsForm Γ k 0 := ⟨Controlled.zero,Invariant.zero⟩

theorem add (hf : IsForm Γ k f) (hg : IsForm Γ k g) : IsForm Γ k (f+g) :=
  ⟨hf.controlled.add hg.controlled,hf.invariant.add hg.invariant⟩

theorem smul (hf : IsForm Γ k f) (c : ℂ) : IsForm Γ k (c • f) :=
  ⟨hf.controlled.smul c,hf.invariant.smul c⟩

theorem neg (hf : IsForm Γ k f) : IsForm Γ k (-f) :=
  ⟨hf.controlled.neg,hf.invariant.neg⟩

theorem sub (hf : IsForm Γ k f) (hg : IsForm Γ k g) : IsForm Γ k (f-g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem sum (h : ∀ i ∈ s, IsForm Γ k (F i)) :
    IsForm Γ k (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

def submodule (Γ : Subgroup SL(2,ℤ)) (k : ℤ) : Submodule ℂ (ℍ → ℂ) where
  carrier := {f | IsForm Γ k f}
  zero_mem' := zero
  add_mem' := add
  smul_mem' c _ h := smul h c

theorem const (c : ℂ) : IsForm Γ 0 (fun _ => c) :=
  ⟨Controlled.const c,Invariant.const c⟩

theorem one : IsForm Γ 0 1 := const 1

theorem mul (hf : IsForm Γ k f) (hg : IsForm Γ k' g) : IsForm Γ (k+k') (f*g) :=
  ⟨hf.controlled.mul hg.controlled,hf.invariant.mul hg.invariant⟩

theorem pow (hf : IsForm Γ k f) (n : ℕ) : IsForm Γ (k*n) (f^n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => simpa [mul_add,pow_succ] using ih.mul hf

theorem mono (hf : IsForm Γ k f) (h : Γ' ≤ Γ) : IsForm Γ' k f :=
  ⟨hf.controlled,hf.invariant.mono h⟩

theorem slash_gamma (hf : IsForm (Gamma N) k f) (γ : SL(2,ℤ)) :
    IsForm (Gamma N) k (f ∣[k] γ) :=
  ⟨hf.controlled.slash k γ,hf.invariant.slash_gamma γ⟩

theorem qseries (hf : IsForm (Gamma N) k f) [NeZero N] :
    QSeries N f (qcoef N f) :=
  hf.controlled.qseries (by exact_mod_cast NeZero.pos N) hf.invariant.period

theorem qseries_one (hf : IsForm (Gamma0 N) k f) : QSeries 1 f (qcoef 1 f) :=
  hf.controlled.qseries zero_lt_one hf.invariant.period_one

variable [Γ.FiniteIndex]

theorem bounded (hf : IsForm Γ k f) (γ : SL(2,ℤ)) :
    IsBoundedAtImInfty (f ∣[k] γ) := by
  obtain ⟨n,hn,h⟩ := hf.invariant.exists_period_slash γ
  exact (hf.controlled.slash k γ).bounded (by exact_mod_cast hn) h

def ofBdd (h : MDiff f) (hi : Invariant Γ k f)
    (hb : ∀ γ : SL(2,ℤ), IsBoundedAtImInfty (f ∣[k] γ)) :
    ModularForm Γ k where
  toFun := f
  holo' := h
  slash_action_eq' := by
    rintro _ ⟨γ,hγ,rfl⟩
    exact hi γ hγ
  bdd_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    exact (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr fun γ _ => hb γ

def toModularForm (hf : IsForm Γ k f) : ModularForm Γ k :=
  ofBdd hf.controlled.holo hf.invariant hf.bounded

@[simp] theorem coe_toModularForm (hf : IsForm Γ k f) :
    (hf.toModularForm : ℍ → ℂ) = f := rfl

theorem zero_of_neg (hf : IsForm Γ k f) (hk : k < 0) : f = 0 :=
  congrArg (fun f : ModularForm Γ k => (f : ℍ → ℂ))
    (ModularForm.isZero_of_neg_weight hk hf.toModularForm)

theorem eq_const (hf : IsForm Γ 0 f) : ∃ c, f = fun _ => c :=
  ModularForm.eq_const_of_weight_zero hf.toModularForm


open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound (Poly) in
theorem of_modularForm (F : ModularForm Γ k) : IsForm Γ k F := by
  rcases lt_or_ge k 0 with hk|hk
  · rw [ModularForm.isZero_of_neg_weight hk F]
    exact zero
  lift k to ℕ using hk
  refine ⟨⟨F.holo',?_⟩,fun γ h => F.slash_action_eq' _ ⟨γ,h,rfl⟩⟩
  obtain ⟨C,hC⟩ := ModularFormClass.exists_bound (Int.natCast_nonneg k) F
  refine ((Poly.const radius |C|).mul ((Poly.const _ 1).add
    (Controlled.poly_inv_im.pow k))).of_le' fun z => ?_
  rw [abs_norm]
  refine (hC z).trans ?_
  rw [one_div,zpow_natCast, ← inv_pow]
  have h := inv_pos.mpr z.im_pos
  exact mul_le_mul (le_abs_self C) (max_le (by simp; positivity) (by simp))
    (by positivity) (abs_nonneg _)

theorem of_bounded (h : MDiff f) (hi : Invariant Γ k f)
    (hb : ∀ γ : SL(2,ℤ), IsBoundedAtImInfty (f ∣[k] γ)) :
    IsForm Γ k f :=
  of_modularForm (ofBdd h hi hb)

end IsForm

namespace Vanishing

theorem vanishes (hf : Vanishing k f) : IsZeroAtImInfty f := by
  simpa using hf 1

theorem zero : Vanishing k 0 := by
  intro γ; rw [SlashAction.zero_slash]; exact tendsto_const_nhds

theorem add (hf : Vanishing k f) (hg : Vanishing k g) : Vanishing k (f+g) := by
  intro γ; rw [SlashAction.add_slash]
  exact ZeroAtFilter.add (hf γ) (hg γ)

theorem neg (hf : Vanishing k f) : Vanishing k (-f) := by
  intro γ; rw [SlashAction.neg_slash]
  exact ZeroAtFilter.neg (hf γ)

theorem smul (hf : Vanishing k f) (c : ℂ) : Vanishing k (c • f) := by
  intro γ; rw [ModularForm.SL_smul_slash]
  exact ZeroAtFilter.smul c (hf γ)

theorem sum (h : ∀ i ∈ s, Vanishing k (F i)) : Vanishing k (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem mul [Γ.FiniteIndex] (hf : Vanishing k f) (hg : IsForm Γ k' g) :
    Vanishing (k+k') (f*g) := by
  intro γ
  rw [ModularForm.mul_slash_SL2]
  exact ZeroAtFilter.mul_boundedAtFilter (hf γ) (hg.bounded γ)

end Vanishing

namespace IsCuspForm

theorem zero : IsCuspForm Γ k 0 := ⟨IsForm.zero,Vanishing.zero⟩

theorem add (hf : IsCuspForm Γ k f) (hg : IsCuspForm Γ k g) : IsCuspForm Γ k (f+g) :=
  ⟨hf.form.add hg.form,hf.vanishing.add hg.vanishing⟩

theorem smul (hf : IsCuspForm Γ k f) (c : ℂ) : IsCuspForm Γ k (c • f) :=
  ⟨hf.form.smul c,hf.vanishing.smul c⟩

theorem neg (hf : IsCuspForm Γ k f) : IsCuspForm Γ k (-f) :=
  ⟨hf.form.neg,hf.vanishing.neg⟩

theorem sub (hf : IsCuspForm Γ k f) (hg : IsCuspForm Γ k g) : IsCuspForm Γ k (f-g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem sum (h : ∀ i ∈ s, IsCuspForm Γ k (F i)) :
    IsCuspForm Γ k (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

def submodule (Γ : Subgroup SL(2,ℤ)) (k : ℤ) : Submodule ℂ (ℍ → ℂ) where
  carrier := {f | IsCuspForm Γ k f}
  zero_mem' := zero
  add_mem' := add
  smul_mem' c _ h := smul h c

theorem mono (hf : IsCuspForm Γ k f) (h : Γ' ≤ Γ) : IsCuspForm Γ' k f :=
  ⟨hf.form.mono h,hf.vanishing⟩

variable [Γ.FiniteIndex]

theorem mul (hf : IsCuspForm Γ k f) (hg : IsForm Γ k' g) : IsCuspForm Γ (k+k') (f*g) :=
  ⟨hf.form.mul hg,hf.vanishing.mul hg⟩

def toCuspForm (hf : IsCuspForm Γ k f) : CuspForm Γ k where
  __ := hf.form.toModularForm
  zero_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    exact (OnePoint.isZeroAt_iff_forall_SL2Z hc).mpr fun γ _ => hf.vanishing γ

@[simp] theorem coe_toCuspForm (hf : IsCuspForm Γ k f) :
    (hf.toCuspForm : ℍ → ℂ) = f := rfl

theorem of_cuspForm (F : CuspForm Γ k) : IsCuspForm Γ k F :=
  ⟨IsForm.of_modularForm (ModularFormClass.modularForm F),
    fun γ => CuspFormClass.zero_at_infty_slash F γ⟩

theorem bound_two (hf : IsCuspForm Γ 2 f) : ∃ C, ∀ z, ‖f z‖ * z.im ≤ C := by
  obtain ⟨C,hC⟩ := CuspFormClass.exists_bound hf.toCuspForm
  refine ⟨C,fun z => (le_div_iff₀ z.im_pos).mp ?_⟩
  simpa using hC z

end IsCuspForm

open scoped OnePoint

theorem vanishing_iff :
    Vanishing k f ↔ ∀ c : OnePoint ℝ, IsCusp c 𝒮ℒ → c.IsZeroAt f k := by
  constructor
  · exact fun h _ hc => (OnePoint.isZeroAt_iff_forall_SL2Z hc).mpr fun γ _ => h γ
  · intro h γ
    exact h _ (isCusp_SL2Z_iff'.mpr ⟨γ,rfl⟩) _ rfl

theorem Vanishing.slash_rat (hf : Vanishing k f) (g : GL (Fin 2) ℚ) :
    Vanishing k (f ∣[k] (g.map (Rat.castHom ℝ))) := by
  rw [vanishing_iff] at *
  intro c hc
  rw [← OnePoint.IsZeroAt.smul_iff]
  apply hf
  obtain ⟨c',rfl⟩ := isCusp_SL2Z_iff.mp hc
  refine isCusp_SL2Z_iff.mpr ⟨g • c',?_⟩
  rw [← Rat.coe_castHom, OnePoint.map_smul]

theorem QSeries.vanishes_iff {w : ℝ} {a : ℕ → ℂ} (h : QSeries w f a) (hw : 0 < w) :
    IsZeroAtImInfty f ↔ a 0 = 0 := by
  refine ⟨tendsto_nhds_unique (h.limit hw), fun h0 => ?_⟩
  simpa [IsZeroAtImInfty,ZeroAtFilter,h0] using h.limit hw


theorem invariant_gamma1_iff :
    Invariant (Gamma1 N) k f ↔ Invariant (Gamma N) k f ∧ Period 1 f := by
  refine ⟨fun h => ⟨h.mono (gamma_le_gamma1 N),h.period_one'⟩,?_⟩
  rintro ⟨hi,hp⟩ γ hγ
  obtain ⟨a,d,c⟩ := (Gamma1_mem _ _).mp hγ
  let b := γ 0 1
  have h : γ * (T ^ b)⁻¹ ∈ Gamma N := by
    rw [← zpow_neg]
    simp [b,coe_T_zpow,Matrix.mul_apply,Fin.sum_univ_two,a,c,d]
  rw [← inv_mul_cancel_right γ (T^b),SlashAction.slash_mul,hi _ h,slash_T_eq_iff]
  simpa using hp.int_mul b

theorem Invariant.gamma1_mem (hf : Invariant (Gamma1 N) k f)
    (γ : SL(2,ℤ)) (hc : γ ∈ Gamma0 N) (hd : (γ 1 1 : ZMod N) = 1) :
    f ∣[k] γ = f := by
  apply hf
  exact (Gamma1_mem _ _).mpr ((Gamma1_to_Gamma0_mem ⟨γ,hc⟩).mp hd)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
