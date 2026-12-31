module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.Aperture
public import OAI.Analysis.AsymptoticField.Chain
public import OAI.Analysis.AsymptoticField.Matrix
import OAI.Analysis.AsymptoticField.DirectionalDerivative

/-!
# Homogeneous differential operators on solenoidal germs

Calculus for Paper IV CO: canonical coordinates for the operator acting
on a solenoidal test field, and two key identities of symbol calculus.

* `Op.proj` leaves the action on solenoidal germs unchanged.
* `Scalar.act_coord`: commuting a differential operator past
  multiplication by a coordinate differentiates its symbol.
* `Scalar.euler`: Euler identity on homogeneous functions and derivatives.

Symbols, algebra and norm estimates first, then actual calculus on 𝓡.
-/

open OAI.Analysis NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade.MaterialKernel
open scoped Matrix

variable {j : ℕ}

section Algebra
variable {R E : Type*}

/-! ### Symbols -/

namespace Multi

theorem count_injective : Function.Injective (count (j := j)) :=
  fun _ _ h => Sym.ext (Multiset.ext.mpr (congrFun h))

@[simp] theorem count_cons (k : Fin 3) (m : Multi j) (i : Fin 3) :
    count (k ::ₛ m) i = m.count i + if i = k then 1 else 0 :=
  Multiset.count_cons i k m

@[simp] theorem count_nil (i : Fin 3) : count Sym.nil i = 0 :=
  Multiset.count_zero i

theorem count_of_notMem {m : Multi j} {i : Fin 3} (h : i ∉ m) : m.count i = 0 :=
  Multiset.count_eq_zero.mpr h

theorem sum_count (m : Multi j) : ∑ i, m.count i = j :=
  (Multiset.sum_count_eq_card (fun _ _ => Finset.mem_univ _)).trans m.prop

variable [CommMonoid R]

@[simp] theorem mono_cons (i : Fin 3) (m : Multi j) (ξ : Fin 3 → R) :
    mono (i ::ₛ m) ξ = ξ i * m.mono ξ := by
  simp [mono, Sym.coe_cons]

@[simp] theorem mono_nil (ξ : Fin 3 → R) : mono Sym.nil ξ = 1 := by
  simp [mono]

theorem mono_eq_prod (m : Multi j) (ξ : Fin 3 → R) :
    m.mono ξ = ∏ i, ξ i ^ m.count i :=
  (m.val.prod_map_eq_finprod ξ).trans (finprod_eq_prod_of_fintype _)

end Multi

section
variable [Zero E]

@[simp] theorem pshift_cons (i : Fin 3) (a : Multi j → E) (m : Multi j) :
    pshift i a (i ::ₛ m) = a m := by
  simp [pshift]

theorem pshift_of_notMem {i : Fin 3} {m : Multi (j + 1)} (h : i ∉ m) (a : Multi j → E) :
    pshift i a m = 0 :=
  dite_eq_right h

theorem pshift_sum {F : Type*} [AddCommMonoid F] (i : Fin 3) (a : Multi j → E)
    (f : Multi (j + 1) → E → F) (hf : ∀ m, f m 0 = 0) :
    ∑ m, f m (pshift i a m) = ∑ m, f (i ::ₛ m) (a m) := by
  refine (Fintype.sum_of_injective (i ::ₛ ·) (fun _ _ => (Sym.cons_inj_right ..).mp) _ _
    ?_ (fun m => by rw [pshift_cons])).symm
  intro m hm
  have h : i ∉ m := fun h => hm ⟨_, Sym.cons_erase h⟩
  rw [pshift_of_notMem h, hf]

@[simp] theorem pshift_zero (i : Fin 3) : pshift i (0 : Multi j → E) = 0 :=
  funext fun m => by simp [pshift]

end

theorem pshift_add [AddMonoid E] (i : Fin 3) (a b : Multi j → E) :
    pshift i (a + b) = pshift i a + pshift i b := by
  funext m
  by_cases h : i ∈ m <;> simp [pshift, h]

theorem pshift_smul [Zero E] [SMulZeroClass R E] (i : Fin 3) (c : R) (a : Multi j → E) :
    pshift i (c • a) = c • pshift i a := by
  funext m
  by_cases h : i ∈ m <;> simp [pshift, h]

section
variable [AddCommMonoid E]

theorem pshift_pdiff (i : Fin 3) (a : Multi (j + 1) → E) (m : Multi (j + 1)) :
    pshift i (pdiff i a) m = m.count i • a m := by
  by_cases h : i ∈ m
  · obtain ⟨l, rfl⟩ := Sym.exists_cons_of_mem h
    simp [pdiff]
  · rw [pshift_of_notMem h, m.count_of_notMem h, zero_smul]

theorem sum_pshift_pdiff (a : Multi (j + 1) → E) :
    ∑ i : Fin 3, pshift i (pdiff i a) = (j + 1) • a := by
  funext m
  rw [Finset.sum_apply, Pi.smul_apply]
  simp_rw [pshift_pdiff]
  rw [← Finset.sum_smul, m.sum_count]

end

section
variable [CommSemiring R] [AddCommMonoid E] [Module R E]

@[simp] theorem psym_zero (ξ : Fin 3 → R) : psym (0 : Multi j → E) ξ = 0 := by
  simp [psym]

theorem psym_smul (c : R) (a : Multi j → E) (ξ : Fin 3 → R) :
    psym (c • a) ξ = c • psym a ξ := by
  simp [psym, Finset.smul_sum, smul_comm c]

theorem psym_pshift (i : Fin 3) (a : Multi j → E) (ξ : Fin 3 → R) :
    psym (pshift i a) ξ = ξ i • psym a ξ := by
  unfold psym
  rw [pshift_sum i a (fun m e => m.mono ξ • e) (by simp)]
  simp [mul_smul, Finset.smul_sum]

end

theorem psym_sub [CommRing R] [AddCommGroup E] [Module R E]
    (a b : Multi j → E) (ξ : Fin 3 → R) :
    psym (a - b) ξ = psym a ξ - psym b ξ := by
  simp [psym, smul_sub, Finset.sum_sub_distrib]

/-! ### Canonical representatives -/

section
variable [CommRing R]

namespace Op

@[simp] theorem canon_zero : Canon (0 : Op R j) :=
  fun _ _ _ => rfl

theorem Canon.add {a b : Op R j} (ha : a.Canon) (hb : b.Canon) : (a + b).Canon := by
  intro m h i
  simp [ha m h, hb m h]

theorem Canon.neg {a : Op R j} (ha : a.Canon) : (-a).Canon := by
  intro m h i
  simp [ha m h]

theorem Canon.sub {a b : Op R j} (ha : a.Canon) (hb : b.Canon) : (a - b).Canon :=
  sub_eq_add_neg a b ▸ ha.add hb.neg

theorem Canon.smul (c : R) {a : Op R j} (ha : a.Canon) : (c • a).Canon := by
  intro m h i
  simp [ha m h]

@[simp] theorem canon_zero_order (a : Op R 0) : a.Canon := by
  intro m h
  rw [m.eq_nil_of_card_zero] at h
  exact (Sym.notMem_nil _ h).elim

@[simp] theorem proj_zero_order (a : Op R 0) : a.proj = a :=
  rfl

theorem proj_apply (a : Op R (j + 1)) (m : Multi (j + 1)) (i k : Fin 3) :
    a.proj m i k = a m i k - pshift k (fun l => a (2 ::ₛ l) i 2) m :=
  rfl

@[simp] theorem canon_proj (a : Op R j) : a.proj.Canon := by
  cases j with
  | zero => simp
  | succ j =>
    intro m h i
    obtain ⟨l, rfl⟩ := Sym.exists_cons_of_mem h
    rw [proj_apply, pshift_cons, sub_self]

theorem Canon.proj_eq {a : Op R j} (ha : a.Canon) : a.proj = a := by
  cases j with
  | zero => rfl
  | succ j =>
    ext m i k
    have h : (fun l : Multi j => a (2 ::ₛ l) i 2) = 0 :=
      funext fun l => ha _ (Sym.mem_cons_self ..) i
    rw [proj_apply, h, pshift_zero, Pi.zero_apply, sub_zero]

@[simp] theorem proj_proj (a : Op R j) : a.proj.proj = a.proj :=
  a.canon_proj.proj_eq

@[simp] theorem proj_zero : (0 : Op R j).proj = 0 :=
  canon_zero.proj_eq

theorem proj_add (a b : Op R j) : (a + b).proj = a.proj + b.proj := by
  cases j with
  | zero => rfl
  | succ j =>
    ext m i k
    by_cases h : k ∈ m <;> simp [proj_apply, pshift, h, add_sub_add_comm]

theorem proj_smul (c : R) (a : Op R j) : (c • a).proj = c • a.proj := by
  cases j with
  | zero => rfl
  | succ j =>
    ext m i k
    by_cases h : k ∈ m <;> simp [proj_apply, pshift, h, mul_sub]

/-- Canonical projection as a linear map. -/
def projLinear : Op R j →ₗ[R] Op R j where
  toFun := proj
  map_add' := proj_add
  map_smul' := proj_smul

theorem psym_apply (a : Op R j) (ξ : Fin 3 → R) (i k : Fin 3) :
    psym a ξ i k = psym (fun m => a m i k) ξ := by
  simp [psym, Matrix.sum_apply]

/-- The canonical projection preserves action on divergence-free jets. -/
theorem sum_proj_mulVec (a : Op R (j + 1)) (v : Multi (j + 1) → Fin 3 → R)
    (hv : ∀ l : Multi j, ∑ k : Fin 3, v (k ::ₛ l) k = 0) :
    ∑ m, a.proj m *ᵥ v m = ∑ m, a m *ᵥ v m := by
  funext i
  let b (l : Multi j) := a (2 ::ₛ l) i 2
  have h1 (k : Fin 3) : ∑ m, pshift k b m * v m k = ∑ l, b l * v (k ::ₛ l) k :=
    pshift_sum k b (fun m e => e * v m k) (by simp)
  simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, proj_apply, sub_mul,
    Finset.sum_sub_distrib]
  suffices ∑ m, ∑ k, pshift k b m * v m k = 0 by rw [this, sub_zero]
  rw [Finset.sum_comm]
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hv, mul_zero]
  exact Finset.sum_const_zero

end Op

namespace Scalar

@[simp] theorem canon_proj (p : Scalar R j) : p.proj.Canon :=
  p.toOp.canon_proj

/-- The scalar inclusion in canonical coordinates. -/
def projLinear : Scalar R j →ₗ[R] Op R j :=
  let incl : Scalar R j →ₗ[R] Op R j :=
    { toFun := toOp
      map_add' := fun _ _ => funext fun _ => (Matrix.diagonal_add _ _).symm
      map_smul' := fun c _ => funext fun _ => Matrix.diagonal_smul c _ }
  Op.projLinear.comp incl

theorem proj_sub (p q : Scalar R j) : (p - q).proj = p.proj - q.proj :=
  map_sub projLinear p q

@[simp] theorem proj_zero : (0 : Scalar R j).proj = 0 :=
  map_zero projLinear

@[simp] theorem first_toOp (p : Scalar R j) : p.toOp.first = p := by
  funext m
  simp [toOp, Op.first]

@[simp] theorem first_proj (p : Scalar R j) : p.proj.first = p := by
  cases j with
  | zero => exact p.first_toOp
  | succ j =>
    funext m
    by_cases h : (0 : Fin 3) ∈ m <;>
      simp [proj, Op.first, Op.proj_apply, pshift, toOp, h]

end Scalar
end

/-! ### Norm -/

open scoped Matrix.Norms.Elementwise

@[simp] theorem norm_pshift [SeminormedAddCommGroup E] (i : Fin 3) (a : Multi j → E) :
    ‖pshift i a‖ = ‖a‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg a)).mpr fun m => ?_
    by_cases h : i ∈ m
    · rw [pshift, dite_eq_left h]
      exact norm_le_pi_norm a _
    · simp [pshift_of_notMem h, norm_nonneg]
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun m => ?_
    simpa using norm_le_pi_norm (pshift i a) (i ::ₛ m)

section
variable [SeminormedAddCommGroup R]

theorem Op.norm_entry_le (a : Op R j) (m : Multi j) (i k : Fin 3) : ‖a m i k‖ ≤ ‖a‖ :=
  (a m).norm_entry_le_entrywise_sup_norm.trans (norm_le_pi_norm a m)

theorem Op.norm_first_le (a : Op R j) : ‖a.first‖ ≤ ‖a‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun m => a.norm_entry_le m 0 0

@[simp] theorem Scalar.norm_toOp (p : Scalar R j) : ‖p.toOp‖ = ‖p‖ := by
  have h (m : Multi j) : ‖p.toOp m‖ = ‖p m‖ := by
    rw [Scalar.toOp, Matrix.norm_diagonal, pi_norm_const]
  apply le_antisymm <;> refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun m => ?_
  · rw [h]; exact norm_le_pi_norm _ _
  · rw [← h]; exact norm_le_pi_norm _ _

end

variable [NormedCommRing R] [IsUltrametricDist R]

theorem Op.norm_proj_le (a : Op R j) : ‖a.proj‖ ≤ ‖a‖ := by
  cases j with
  | zero => exact le_rfl
  | succ j =>
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun m =>
      (Matrix.norm_le_iff (norm_nonneg _)).mpr fun i k => ?_
    rw [Op.proj_apply]
    refine AsymptoticField.um_sub (a.norm_entry_le _ _ _) ?_
    refine (norm_le_pi_norm _ m).trans ?_
    rw [norm_pshift]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun l => a.norm_entry_le _ _ _

@[simp] theorem Scalar.norm_proj (p : Scalar R j) : ‖p.proj‖ = ‖p‖ := by
  apply le_antisymm
  · exact p.toOp.norm_proj_le.trans_eq p.norm_toOp
  · simpa using p.proj.norm_first_le

end Algebra

/-! ### Action on functions -/

open AsymptoticField Set Filter
open scoped FastNormed FastCol FastMatrix Matrix.Norms.Elementwise Topology

variable [Scale]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {x : AsymptoticVector3} {f g : AsymptoticVector3 → E}

@[simp] theorem md_nil (f : AsymptoticVector3 → E) (x) : md Sym.nil f x = f x := by
  simp [md, cds_nil]

theorem md_congr (h : f =ᶠ[𝓝 x] g) (m : Multi j) :
    md m f x = md m g x :=
  cds_congr_nhds h _

variable {E₀ : ℕ → Type} [Model E E₀]

theorem regularAt_md (hf : RegularAt f x) (m : Multi j) : RegularAt (md m f) x :=
  hf.cds _

theorem md_add (hf : RegularAt f x) (hg : RegularAt g x) (m : Multi j) :
    md m (fun y => f y + g y) x = md m f x + md m g x :=
  hf.cdr.cds_add hg.cdr _

theorem md_sub (hf : RegularAt f x) (hg : RegularAt g x) (m : Multi j) :
    md m (fun y => f y - g y) x = md m f x - md m g x :=
  hf.cdr.cds_sub hg.cdr _

theorem md_smul (hf : RegularAt f x) (c : 𝓡) (m : Multi j) :
    md m (fun y => c • f y) x = c • md m f x :=
  hf.cdr.cds_const_smul c _

theorem md_affine (a : AsymptoticVector3) (c : 𝓡) (hf : RegularAt f (a + c • x)) (m : Multi j) :
    md m (fun y => f (a + c • y)) x = c ^ j • md m f (a + c • x) := by
  refine (CDR.cds_comp_affine a (c • ContinuousLinearMap.id 𝓡 AsymptoticVector3)
    (x := x) hf.cdr _).trans ?_
  simpa [md, Function.comp_def] using hf.cdr.cds_smul_dirs (m.val.toList.map asymptoticUnitVec) c

theorem md_clm {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    (hf : RegularAt f x) (L : E →L[𝓡] Y) (m : Multi j) :
    md m (fun y => L (f y)) x = L (md m f x) :=
  hf.cdr.cds_clm L _

theorem md_sum {ι : Type} {s : Finset ι} {f : ι → AsymptoticVector3 → E}
    (hf : ∀ i ∈ s, RegularAt (f i) x) (m : Multi j) :
    md m (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, md m (f i) x :=
  cds_sum (fun i h => (hf i h).cdr) _

section
variable [ModelVectorSpace E E₀]

theorem md_cons (hf : RegularAt f x) (i) (m : Multi j) :
    md (i ::ₛ m) f x = dirDerivWithin univ (asymptoticUnitVec i) (md m f) x := by
  have hp : (i ::ₛ m).val.toList.Perm (i :: m.val.toList) := by
    apply Multiset.coe_eq_coe.mp
    simp [Sym.coe_cons, ← Multiset.cons_coe]
  exact hf.cds_perm (hp.map asymptoticUnitVec)

theorem md_comm (hf : RegularAt f x) (v : AsymptoticVector3) (m : Multi j) :
    md m (dirDerivWithin univ v f) x = dirDerivWithin univ v (md m f) x :=
  (congrFun (cds_append univ f (m.val.toList.map asymptoticUnitVec) [v]) x).symm.trans
    (hf.cds_perm List.perm_append_comm)

theorem md_cons' (hf : RegularAt f x) (i) (m : Multi j) :
    md (i ::ₛ m) f x = md m (dirDerivWithin univ (asymptoticUnitVec i) f) x := by
  rw [md_cons hf, md_comm hf]

/-! ### Coordinate commutator -/

private theorem md_coord_step (hf : RegularAt f x) (i k : Fin 3) (m : Multi j) :
    md (k ::ₛ m) (fun y => y i • f y) x =
      asymptoticUnitVec k i • md m f x + md m
        (fun y => y i • dirDerivWithin univ (asymptoticUnitVec k) f y) x := by
  have hd : RegularAt (fun y => asymptoticUnitVec k i • f y) x := (RegularAt.const _).smul hf
  rw [← md_smul hf, ← md_add hd ((RegularAt.id.apply i).smul (hf.cd _)),
    md_cons' ((RegularAt.id.apply i).smul hf)]
  refine md_congr ?_ m
  filter_upwards [hf.eventually] with y hy
  rw [(RegularAt.id.apply i).cdr.dirDerivWithin_smul hy.cdr,
    RegularAt.id.cdr.dirDerivWithin_apply, dirDerivWithin_id_univ]

private theorem md_coord_of_notMem (hf : RegularAt f x) (i : Fin 3) (m : Multi j) (hi : i ∉ m) :
    md m (fun y => y i • f y) x = x i • md m f x := by
  induction j generalizing f with
  | zero => simp [m.eq_nil_of_card_zero]
  | succ j ih =>
    obtain ⟨k, l, rfl⟩ := m.exists_eq_cons_of_succ
    simp only [Sym.mem_cons, not_or] at hi
    rw [md_coord_step hf, ih (hf.cd _) l hi.2, ← md_cons' hf]
    simp [asymptoticUnitVec, hi.1]

private theorem md_coord_cons (hf : RegularAt f x) (i : Fin 3) (m : Multi j) :
    md (i ::ₛ m) (fun y => y i • f y) x =
      x i • md (i ::ₛ m) f x + (m.count i + 1) • md m f x := by
  have he : asymptoticUnitVec i i = (1 : 𝓡) := by simp [asymptoticUnitVec]
  induction j generalizing f with
  | zero =>
    rw [md_coord_step hf, he, one_smul, md_cons' hf, add_comm, m.eq_nil_of_card_zero]
    simp
  | succ j ih =>
    rw [md_coord_step hf, he, one_smul, md_cons' hf, add_comm]
    by_cases hi : i ∈ m
    · obtain ⟨l, rfl⟩ := Sym.exists_cons_of_mem hi
      rw [ih (hf.cd _)]
      simp [← md_cons' hf, add_assoc, add_smul, two_smul]
    · rw [md_coord_of_notMem (hf.cd _) i m hi, m.count_of_notMem hi]
      simp

theorem md_coord (hf : RegularAt f x) (i : Fin 3) (m : Multi (j + 1)) :
    md m (fun y => y i • f y) x = x i • md m f x +
      pshift i (fun l : Multi j => (l.count i + 1) • md l f x) m := by
  by_cases hi : i ∈ m
  · obtain ⟨l, rfl⟩ := Sym.exists_cons_of_mem hi
    rw [md_coord_cons hf, pshift_cons]
  · rw [md_coord_of_notMem hf i m hi, pshift_of_notMem hi, add_zero]

theorem Scalar.act_coord (p : CScalar (j + 1)) (hf : RegularAt f x) (i : Fin 3) :
    p.act (fun y => y i • f y) x = x i • p.act f x + Scalar.act (pdiff i p) f x := by
  unfold Scalar.act
  simp_rw [md_coord hf, smul_add]
  rw [Finset.sum_add_distrib, Finset.smul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => smul_comm ..) ?_
  rw [pshift_sum i _ (fun m e => p m • e) (by simp)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [pdiff, smul_comm, smul_assoc]

end

/-! ### Euler -/

theorem md_homogeneous (hf : RegularAt f x) (m : Multi j) (d : ℕ) (c : 𝓡) (hc : c ≠ 0)
    (hg : RegularAt f (c • x))
    (h : ∀ᶠ y in 𝓝 x, f (c • y) = (c ^ d)⁻¹ • f y) :
    md m f (c • x) = (c ^ (d + j))⁻¹ • md m f x := by
  have he := md_affine (x := x) (f := f) 0 c (by simpa using hg) m
  simp only [zero_add] at he
  rw [md_congr h, md_smul hf] at he
  rw [pow_add, mul_inv_rev, mul_smul, he, inv_smul_smul₀ (pow_ne_zero _ hc)]

theorem dirDerivWithin_radial [ModelVectorSpace E E₀] (hf : RegularAt f x) (d : ℕ)
    (h : ∀ᶠ c : 𝓡 in 𝓝 1, f (c • x) = (c ^ d)⁻¹ • f x) :
    dirDerivWithin univ x f x = (-(d : 𝓡)) • f x := by
  have hl : dirDerivWithin univ (1 : 𝓡)
    (fun c : 𝓡 => cdVia f (c • x)) 1 = dirDerivWithin univ x f x := by
    chain_cd <;> simp [hf]
  refine hl.symm.trans ((dirDerivWithin_congr_near h 1).trans ?_)
  chain_cd <;> simp

theorem md_euler [ModelVectorSpace E E₀] (hf : RegularAt f x) (m : Multi j) (d : ℕ)
    (h : ∀ᶠ c : 𝓡 in 𝓝 1, ∀ᶠ y in 𝓝 x, f (c • y) = (c ^ d)⁻¹ • f y) :
    ∑ i, x i • md (i ::ₛ m) f x = (-((d + j : ℕ) : 𝓡)) • md m f x := by
  simp_rw [md_cons hf, ← dirDerivWithin_eq_sum_asymptoticUnitVec]
  refine dirDerivWithin_radial (regularAt_md hf _) _ ?_
  have hc : Tendsto (fun c : 𝓡 => c • x) (𝓝 1) (𝓝 x) := by
    have ht : Continuous (fun c : 𝓡 => c • x) := continuous_id.smul continuous_const
    simpa using ht.tendsto 1
  filter_upwards [h, hc.eventually hf.eventually, eventually_ne_nhds one_ne_zero] with c h' hr hn
  exact md_homogeneous hf _ _ _ hn hr h'

theorem Scalar.act_shift (p : CScalar j) (i) :
    Scalar.act (pshift i p) f x = ∑ m, p m • md (i ::ₛ m) f x :=
  pshift_sum i p (fun m c => c • md m f x) (by simp)

theorem Scalar.euler [ModelVectorSpace E E₀] (p : CScalar j) (hf : RegularAt f x) (d : ℕ)
    (h : ∀ᶠ c : 𝓡 in 𝓝 1, ∀ᶠ y in 𝓝 x, f (c • y) = (c ^ d)⁻¹ • f y) :
    ∑ i, x i • Scalar.act (pshift i p) f x = (-((d + j : ℕ) : 𝓡)) • p.act f x := by
  simp_rw [p.act_shift, Finset.smul_sum]
  rw [Finset.sum_comm, Scalar.act, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp_rw [← smul_comm (p m), ← Finset.smul_sum]
  rw [md_euler hf m d h]

/-! ### Action on vector- and matrix-valued fields -/

section
variable {v : AsymptoticVector3 → AsymptoticVector3} {A : AsymptoticVector3 → AsymptoticMatrix3}

theorem md_apply (hf : RegularAt v x) (m : Multi j) (i) :
    md m (fun y => v y i) x = md m v x i :=
  hf.cdr.cds_apply _ _

theorem md_transpose (hf : RegularAt A x) (m : Multi j) :
    md m (fun y => (A y)ᵀ) x = (md m A x)ᵀ :=
  md_clm hf ⟨(Matrix.transposeLinearEquiv ..).toLinearMap,
    continuous_id.matrix_transpose⟩ _

theorem md_col (hf : RegularAt A x) (m : Multi j) (k) :
    md m (fun y => (A y).col k) x = (md m A x).col k := by
  change _ = (md m A x)ᵀ k
  rw [← md_transpose hf]
  exact hf.transpose.cdr.cds_apply ..

theorem Op.col_actMat (a : COp j) (hf : RegularAt A x) (k) :
    (a.actMat A x).col k = a.act (fun y => (A y).col k) x := by
  unfold Op.actMat Op.act
  simp_rw [md_col hf]
  funext i
  rw [Finset.sum_apply, Matrix.col_apply, Matrix.sum_apply]
  rfl

theorem md_div (hf : RegularAt v x) (m : Multi j) :
    md m (cdiv univ v) x = ∑ i : Fin 3, md (i ::ₛ m) v x i := by
  unfold cdiv
  rw [md_sum (fun i _ => (hf.cd (asymptoticUnitVec i)).apply i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [md_cons' hf, md_apply (hf.cd _)]

theorem Op.act_proj (a : COp j) (hf : RegularAt v x) (hd : ∀ᶠ y in 𝓝 x, cdiv univ v y = 0) :
    a.proj.act v x = a.act v x := by
  cases j with
  | zero => rfl
  | succ j =>
    refine a.sum_proj_mulVec _ fun m => ?_
    rw [← md_div hf]
    exact cds_zero_near hd _

theorem Op.actMat_proj (a : COp j) (hf : RegularAt A x)
    (hd : ∀ i, ∀ᶠ y in 𝓝 x, cdiv univ (fun z => (A z).col i) y = 0) :
    a.proj.actMat A x = a.actMat A x := by
  ext k i
  change (a.proj.actMat A x).col i k = (a.actMat A x).col i k
  rw [a.proj.col_actMat hf, a.col_actMat hf, a.act_proj (hf.col _) (hd i)]

theorem Scalar.actMat_proj (p : CScalar j) (hf : RegularAt A x)
    (hd : ∀ i, ∀ᶠ y in 𝓝 x, cdiv univ (fun z => (A z).col i) y = 0) :
    p.proj.actMat A x = p.act A x := by
  rw [Scalar.proj, Op.actMat_proj _ hf hd, Op.actMat, Scalar.act]
  refine Finset.sum_congr rfl fun m _ => ?_
  ext i k
  exact Matrix.diagonal_mul _ _ _ _

end

section Slices

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]

theorem dirDerivWithin_slice_md [ModelVectorSpace X X₀] [ModelVectorSpace E E₀]
    {F : X × AsymptoticVector3 → E} {p : X} (hf : RegularAt F (p, x))
    (v : X) (m : Multi j) :
    dirDerivWithin univ v (fun z => md m (fun y => F (z, y)) x) p =
      md m (fun y => dirDerivWithin univ v (fun z => F (z, y)) p) x :=
  hf.cds_swap [v] _

end Slices
end StableCascade.MaterialKernel

end

end OAI.MathematicalPhysics.NavierStokes
