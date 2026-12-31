module

public import OAI.NumberTheory.Langlands.ED.Code.Infinite
public import OAI.NumberTheory.Langlands.ED.Code.UnaryProof.Generate

/-!
# Theta interpolation matrices
-/

@[expose] public section

noncomputable section

/-!
## Theta interpolation determinant

The interpolation matrix is a translated evaluation matrix, up to
nonzero row factors. Its determinant is a section at infinite level
and its zero set is known exactly by finite-code duality. Thus it is
a translated theta up to a nonzero scalar.
-/

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix hiding zpow_mul one_zpow
open Filter

namespace UnaryProof

namespace Interp

variable {ι : Type} [Fintype ι]

lemma det_iff_injective {K V : Type} [Field K] [AddCommGroup V] [Module K V] [DecidableEq ι]
    (b : Module.Basis ι K V) (L : V →ₗ[K] ι → K) :
    (of fun i j => L (b j) i).det ≠ 0 ↔ Function.Injective L := by
  have e : (of fun i j => L (b j) i).mulVec = L ∘ b.equivFun.symm := by
    funext x i
    rw [mulVec,dotProduct, Function.comp_apply,b.equivFun_symm_apply,map_sum,Finset.sum_apply]
    exact Finset.sum_congr rfl (fun j _ => by rw [map_smul,of_apply,mul_comm]; rfl)
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← mulVec_injective_iff_isUnit,e]
  refine ⟨fun h x y he => ?_,fun h => h.comp b.equivFun.symm.injective⟩
  apply b.equivFun.injective
  apply h
  simpa using he

variable [Division] [TorsionData]

lemma det_mem [TorsionLaws] [DecidableEq ι] {M : P → Matrix ι ι K0} (r : ι → ℚ)
    (h : ∀ i j, (fun y => M y i j) ∈ unary (r i)) :
    (fun y => (M y).det) ∈ unary (∑ i, r i) := by
  have e : (fun y => (M y).det) =
      ∑ σ : Equiv.Perm ι, ((σ.sign : ℤ) : K0) • ∏ i, fun y => M y i (σ i) := by
    funext y
    rw [← det_transpose,det_apply']
    simp [Finset.sum_apply,Finset.prod_apply]
  rw [e]
  exact Submodule.sum_mem _ (fun σ _ => Submodule.smul_mem _ _
    (tower_prod (f := fun i y => M y i (σ i)) (fun i _ => h i _)))

variable [Phases]

def table {d : ℤ} {u : P} (b : Module.Basis ι K0 (code d u)) (t : ι → P) (y : P) :
    Matrix ι ι K0 :=
  of (fun i j => interpolate d u (t i) (b j).val y)

variable [PhaseLaws] {d : ℤ} {u : P}

lemma deck_eq (hd : 0 < d) {f} (hf : f ∈ code d u) (t y) {l} (hl : Period l) :
    interpolate d u (t+l) f y = multiplier d u l t * interpolate d u t f y := by
  have hp : (d:P) ≠ 0 := by exact_mod_cast hd.ne'
  have em : multiplier d u l (t + y/d) = multiplier d u l t * phase l y := by
    rw [multiplier,mul_add,mul_div_cancel₀ _ hp,add_right_comm,phase_add_right,multiplier,mul_assoc]
  rw [interpolate_apply, add_right_comm, (mem_code.mp hf).1 _ _ hl, em, interpolate_apply,
    add_right_comm t l, phase_add_left]
  field_simp [phase_ne]

variable [TorsionLaws] [Compatible]

lemma card (hd : 0 < d) (b : Module.Basis ι K0 (code d u)) :
    d = Fintype.card ι := by
  rw [← Module.finrank_eq_card_basis b,(full hd _).finrank]
  omega

lemma entry_mem (hd : 0 < d) {f} (hf : f ∈ code d u) (t) :
    interpolate d u t f ∈ unary (1/d) := by
  have h := (mem_code.mp (shift hf t)).2
  apply (tower_scale_iff (by exact_mod_cast hd.ne' : (d:ℚ) ≠ 0)).mp
  have hp : (d:P) ≠ 0 := by exact_mod_cast hd.ne'
  have hq : (d:ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have e : (fun x => interpolate d u t f ((d:ℚ)*x)) =
      untwist (u+d*t) (fun x => f (x+t)) := by
    funext x
    rw [Rat.cast_intCast,interpolate_apply,mul_div_cancel_left₀ _ hp,
      ← phase_int_mul,mul_add,mul_div_cancel₀ _ hp,untwist_apply,add_comm t,add_comm _ u]
  rwa [e,show (d:ℚ)^2*(1/d) = d by field_simp]

lemma det_zero [DecidableEq ι] (hd : 0 < d) (b : Module.Basis ι K0 (code d u))
    {t : ι → P} (ht : Function.Injective (red ∘ t)) (y) :
    (table b t y).det = 0 ↔ Period (y+(u + ∑ i, t i)) := by
  let L : code d u →ₗ[K0] ι → K0 :=
    { toFun := fun f i => interpolate d u (t i) f.val y
      map_add' := fun _ _ => funext fun _ => add_div ..
      map_smul' := fun _ _ => funext fun _ => mul_div_assoc .. }
  let z i := t i + y/d
  have e (f g) : L f = L g ↔ eval d u z f = eval d u z g := by
    simp [funext_iff,L,z,interpolate_apply,div_left_inj' (phase_ne _ _)]
  have hz : Function.Injective (red ∘ z) := fun i j he => ht (by simpa [z] using he)
  have hi : Function.Injective L ↔ Function.Injective (eval d u z) := by
    simp only [Function.Injective,e]
  have hs : u + ∑ i, z i = y + (u + ∑ i, t i) := by
    have hp : (d:P) ≠ 0 := by exact_mod_cast hd.ne'
    rw [show z = fun i => t i + y/d by rfl, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, ← natCast_zsmul, ← card hd b,zsmul_eq_mul,mul_div_cancel₀ _ hp]
    abel
  have k := det_iff_injective b L
  rw [hi,eval_iff u hz (card hd b), hs] at k
  exact not_iff_not.mp k

lemma determinant [DecidableEq ι] (hd : 0 < d) (b : Module.Basis ι K0 (code d u))
    {t : ι → P} (ht : Function.Injective (red ∘ t)) :
    ∃ c : K0, c ≠ 0 ∧ ∀ y,
      (table b t y).det = c * thetaBar (u + ∑ i, t i) y := by
  have h := det_mem (M := table b t) (fun _ => 1/d)
    (fun i j => entry_mem hd (b j).property (t i))
  rw [Finset.sum_const,Finset.card_univ,← natCast_zsmul,← card hd b,zsmul_eq_mul,
    mul_div_cancel₀ _ (by exact_mod_cast hd.ne')] at h
  obtain ⟨c,e⟩ := tower_rigid h (fun y => (det_zero hd b ht y).mpr)
  refine ⟨c,?_,fun y => congrFun e y⟩
  rintro rfl
  obtain ⟨y,hy⟩ := ((gen_add (u + ∑ i, t i)).eventually gen_not_period).exists
  rw [zero_smul] at e
  exact hy ((det_zero hd b ht y).mp (congrFun e y))

end Interp

end UnaryProof

end OAI.NumberTheory.Langlands.ED.Code

/-!
## Interpolation matrix splitting

Any two maximal minors on row sets differing in one position are
translated theta sections with disjoint zeros. They generate in width
> 2 and we conclude by Cramer's rule.
-/

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix hiding zpow_mul one_zpow
open Filter

namespace UnaryProof

namespace Interp

variable {ι κ : Type} [Fintype κ]

lemma cramer_rows {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [DecidableEq κ] (b : Module.Basis κ K V) (R : κ → V →ₗ[K] K) (M : Matrix κ κ K)
    (h : ∀ i j, M i j = R i (b j)) (L : V →ₗ[K] K) (f : V) :
    ∑ i, (M.updateRow i (L ∘ b)).det * R i f = L f * M.det := by
  let a i := (M.updateRow i (L ∘ b)).det
  have e : ∑ i, a i • R i = M.det • L := by
    apply b.ext
    intro j
    have k := congrFun (mulVec_cramer Mᵀ (L ∘ b)) j
    rw [det_transpose,mulVec,dotProduct] at k
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    refine Eq.trans (Finset.sum_congr rfl ?_) k
    intro i _
    rw [cramer_transpose_apply,transpose_apply,h,mul_comm]
  rw [mul_comm (L f)]
  simpa [LinearMap.sum_apply,a] using LinearMap.congr_fun e f

variable [Phases] [Division] [TorsionData] {d : ℤ} {u : P}

def minor [DecidableEq κ] (b : Module.Basis κ K0 (code d u)) (t : κ → P)
    (L : code d u →ₗ[K0] K0) (i : κ) (y : P) :=
  ((table b t y).updateRow i (L ∘ b)).det

lemma minor_sum [DecidableEq κ] (b : Module.Basis κ K0 (code d u)) (t : κ → P)
    (L : code d u →ₗ[K0] K0) (f : code d u) (y : P) :
    ∑ i, minor b t L i y * interpolate d u (t i) f.val y = L f * (table b t y).det := by
  let R i : code d u →ₗ[K0] K0 :=
    { toFun := fun g => interpolate d u (t i) g.val y
      map_add' := fun _ _ => add_div ..
      map_smul' := fun _ _ => mul_div_assoc .. }
  exact cramer_rows b R (table b t y) (fun _ _ => rfl) L f

variable [PhaseLaws] [TorsionLaws] [Compatible]

lemma minor_mem [DecidableEq κ] (hd : 0 < d) (b : Module.Basis κ K0 (code d u)) (t : κ → P)
    (L : code d u →ₗ[K0] K0) (i : κ) :
    minor b t L i ∈ unary (1 - 1/d) := by
  let r (k : κ) : ℚ := 1/(d:ℚ) - if k = i then 1/(d:ℚ) else 0
  have e : ∑ k, r k = 1 - 1/d := by
    unfold r
    rw [Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, ← natCast_zsmul, ← card hd b, zsmul_eq_mul,
      mul_div_cancel₀ _ (by exact_mod_cast hd.ne'), Fintype.sum_ite_eq']
  unfold minor
  rw [← e]
  apply det_mem
  intro k j
  by_cases hk : k = i
  · subst k
    simp [r]
    convert Submodule.smul_mem _ (L (b j)) tower_one using 1
    funext _; simp
  · simpa [r,hk,table] using entry_mem hd (b j).property (t k)

lemma split_square (hd : 0 < d) (b : Module.Basis κ K0 (code d u))
    {t : κ → P} (ht : Function.Injective (red ∘ t))
    (L : code d u →ₗ[K0] K0) {r : ℚ} {g} (hg : g ∈ unary (r-1)) :
    ∃ a : κ → P → K0, (∀ i, a i ∈ unary (r-1/d)) ∧ ∀ f : code d u,
      ∑ i, a i * interpolate d u (t i) f.val =
        L f • (thetaBar (u + ∑ i, t i) * g) := by
  classical
  obtain ⟨c,hc,e⟩ := determinant hd b ht
  let h := c⁻¹ • g
  have hh : h ∈ unary (r-1) := Submodule.smul_mem _ _ hg
  refine ⟨fun i => h * minor b t L i,fun i => ?_, fun f => ?_⟩
  · simpa only [show r-1+(1-1/d) = r-1/d by ring] using tower_mul hh (minor_mem hd b t L i)
  · funext y
    rw [Finset.sum_apply]
    simp only [Pi.mul_apply,mul_assoc]
    rw [← Finset.mul_sum,minor_sum,e]
    simp only [h,Pi.smul_apply, smul_eq_mul,Pi.mul_apply]
    field_simp

lemma split_sub [Fintype ι] (hd : 0 < d) (b : Module.Basis κ K0 (code d u))
    {t : ι → P} (ht : Function.Injective (red ∘ t))
    {z : κ → ι} (hz : Function.Injective z)
    (L : code d u →ₗ[K0] K0) {r : ℚ} {g} (hg : g ∈ unary (r-1)) :
    ∃ a : ι → P → K0, (∀ i, a i ∈ unary (r-1/d)) ∧ ∀ f : code d u,
      ∑ i, a i * interpolate d u (t i) f.val =
        L f • (thetaBar (u + ∑ i, t (z i)) * g) := by
  classical
  obtain ⟨a,ha,e⟩ := split_square hd b (t := t ∘ z) (ht.comp hz) L hg
  refine ⟨fun i => ∑ j, if z j = i then a j else 0, fun i => ?_,fun f => ?_⟩
  · exact Submodule.sum_mem _ (fun j _ => by split; exact ha j; exact Submodule.zero_mem _)
  · simp_rw [Finset.sum_mul,ite_mul,zero_mul]
    rw [Finset.sum_comm]
    simpa using e f

lemma splitting [Fintype ι] (hd : 0 < d)
    {t : ι → P} (ht : Function.Injective (red ∘ t)) (hi : d < Fintype.card ι)
    (L : code d u →ₗ[K0] K0) {r : ℚ} (hr : 2 < r) {g} (hg : g ∈ unary r) :
    ∃ a : ι → P → K0, (∀ i, a i ∈ unary (r-1/d)) ∧ ∀ f : code d u,
      ∑ i, a i * interpolate d u (t i) f.val = (L f) • g := by
  classical
  have := (full hd u).finite
  let b := Module.finBasisOfFinrankEq K0 _ (full hd u).finrank
  have hc : Fintype.card (Option (Fin d.toNat)) ≤ Fintype.card ι := by
    rw [Fintype.card_option,Fintype.card_fin]
    omega
  obtain ⟨z⟩ := Function.Embedding.nonempty_of_card_le hc
  let j₀ : Fin d.toNat := ⟨0,by omega⟩
  let z₁ := fun j => z (some j)
  let z₂ := fun j => z (if j = j₀ then none else some j)
  have h₁ : Function.Injective z₁ := fun _ _ h => Option.some.inj (z.injective h)
  have h₂ : Function.Injective z₂ := by
    intro i j h
    have e := z.injective h
    split_ifs at e <;> simp_all only [Option.some.injEq]
  have hn : red (u + ∑ j, t (z₁ j)) ≠ red (u + ∑ j, t (z₂ j)) := by
    have e : ∑ j ∈ Finset.univ.erase j₀, t (z₁ j) =
        ∑ j ∈ Finset.univ.erase j₀, t (z₂ j) :=
      Finset.sum_congr rfl (fun j hj => by simp [z₁,z₂,(Finset.mem_erase.mp hj).1])
    conv_lhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), e]
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    simp only [map_add, ne_eq, add_left_inj, add_right_inj]
    intro h
    have he := z.injective (ht h)
    simp at he
  obtain ⟨g₁,hg₁,g₂,hg₂,he⟩ := generate hn hr hg
  obtain ⟨a₁,ha₁,e₁⟩ := split_sub hd b ht h₁ L hg₁
  obtain ⟨a₂,ha₂,e₂⟩ := split_sub hd b ht h₂ L hg₂
  refine ⟨fun i => a₁ i + a₂ i, fun i => add_mem (ha₁ i) (ha₂ i),fun f => ?_⟩
  simp only [add_mul,Finset.sum_add_distrib,e₁,e₂]
  rw [← smul_add, ← he]

end Interp

end UnaryProof

end OAI.NumberTheory.Langlands.ED.Code
