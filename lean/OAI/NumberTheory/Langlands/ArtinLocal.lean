module

public import OAI.NumberTheory.Langlands.ArtinAPI
public import OAI.NumberTheory.Langlands.ArtinFamily
public import OAI.NumberTheory.Langlands.ParamFamily.EulerAPI
import OAI.NumberTheory.Langlands.Param.EulerRoots
import OAI.NumberTheory.Langlands.Param.Artin
import OAI.NumberTheory.Langlands.LocalChar.LocalCharArch
import OAI.NumberTheory.Langlands.ArchFactors

public section

open NumberField Filter

namespace OAI.NumberTheory.Langlands

open Langlands

open Langlands.WeilDegree

variable {F : Type} [Field F] [NumberField F]
variable (P : Param (AbsGal F)) (χ : HeckeChar F)

lemma artinEuler_roots (v : FinPlace F) (φ : LocalWeil v.Comp) (h : deg φ = 1) :
    (artinEuler P χ).roots v = (artinInv P χ v).roots φ := by
  rw [artinEuler, ParamFamily.euler_roots, artinFamily_finite, ← Param.sp_zero,
    Param.eulerRoots_of_frob _ φ⁻¹ (by rw [deg_inv, h]), Param.eulerPart_sp_zero,
    Param.fixed_dual, Param.roots_dual_eq, inv_inv, artinInv]

lemma artinFamily_artin (v : FinPlace F) :
    ((artinFamily P χ).finite v).artin = artinExponent P χ v := by
  rw [artinFamily_finite, ← Param.sp_zero, Param.artin_sp_zero, Param.dim_dual,
    dim_artinLocal, ← Param.dim_fixed, Param.fixed_dual, Param.dim_dual,
    Param.swan_dual, artinExponent, artinInv]

lemma eventually_artinInv :
    ∀ᶠ v in cofinite, artinInv P χ v = artinLocal P χ v.toPlace :=
  (eventually_artinLocal_trivialOn P χ).mono fun _ h ↦ h.fixed

lemma eventually_artinExponent :
    ∀ᶠ v in cofinite, artinExponent P χ v = 0 := by
  filter_upwards [artinFamily_almostUnramified P χ] with v h
  rw [← artinFamily_artin, h.artin]

open Langlands.LocalWeil

section Arch

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
variable (A : Param (AbsGal K)) (ψ : LocalChar K)

private lemma root_sq {a} (ha : a ∈ A.roots (AbsGal.archConj K)) : a ^ 2 = 1 := by
  have hm : a ^ 2 ∈ (A.roots (AbsGal.archConj K)).map (· ^ 2) :=
    Multiset.mem_map.mpr ⟨a,ha,rfl⟩
  have hs : AbsGal.archConj K ^ 2 = 1 := by
    simpa [AbsGal.arch_inv, ← sq] using mul_inv_cancel (AbsGal.archConj K)
  rw [← Param.roots_pow, hs, Param.roots_one_group] at hm
  exact (Multiset.mem_replicate.mp hm).2

variable (m : ℤ) (s : ℂ)

private noncomputable def line (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K]
    (m : ℤ) (s a : ℂ) : Param (LocalWeil K) :=
  (LocalChar.arch K (if a * (-1)^m = 1 then 0 else 1) s).toParam

private lemma line_neg (hr : absDegree K = 1) (a : ℂ) (ha : a ^ 2 = 1) (z : ℂˣ) :
    (line K m s a).char (ofComplex K z * j K) =
    a * (LocalChar.arch K m s).toParam.char (ofComplex K z * j K) := by
  have hh : (a * (-1)^m)^2 = 1 := by
    rw [mul_pow, ha, ← zpow_natCast, ← zpow_mul, mul_comm m, zpow_mul]
    norm_num
  simp only [line, LocalChar.char_toParam, map_mul, Units.val_mul,
    LocalChar.arch_classGeom_j_real hr, LocalChar.arch_classGeom_ofComplex_real hr]
  rw [mul_left_comm a]
  rcases sq_eq_one_iff.mp hh with h|h <;> rw [h] <;> norm_num

private lemma split (hr : absDegree K = 1) :
    (A.comp (toGalois K)).dual * (LocalChar.arch K m s).toParam =
    ((A.roots (AbsGal.archConj K)).map (line K m s)).sum := by
  ext w
  have happ (u : Multiset (LocalWeil K → ℂ)) : u.sum w = (u.map (· w)).sum :=
    map_multiset_sum (Pi.evalAddMonoidHom _ w) _
  rw [Param.char_multiset_sum, happ, Multiset.map_map, Multiset.map_map,
    Param.char_mul, Pi.mul_apply, Param.char_dual, Param.char_comp, map_inv, AbsGal.arch_inv]
  clear happ
  cases w using arch_cases with
  | pos z =>
    simp [Function.comp_def, line, LocalChar.arch_classGeom_ofComplex_real hr]
  | neg _ z =>
    rw [map_mul, toGalois_ofComplex, toGalois_j, one_mul, ← Param.sum_roots]
    simp only [Function.comp_def]
    rw [Multiset.map_congr rfl (fun a ha ↦ line_neg m s hr a (root_sq A ha) z),
      Multiset.sum_map_mul_right]
    simp

private lemma line_shift (hr : absDegree K = 1) (a : ℂ) :
    (line K m s a).shifts = {s + if a * (-1)^m = 1 then 0 else 1} := by
  rw [line, LocalChar.shifts_toParam, LocalChar.shifts, ite_eq_left hr, LocalChar.shift]
  split_ifs <;> simp [LocalChar.weight_arch_of, hr]

private lemma real (hr : absDegree K = 1) :
    ((A.comp (toGalois K)).dual * ψ.toParam).shifts =
    (A.roots (AbsGal.archConj K)).map
      (fun a ↦ ψ.param + if a * (-1)^ψ.weight = 1 then 0 else 1) := by
  conv_lhs => rw [← ψ.arch_weight_param, split _ _ _ hr]
  rw [Param.shifts_multiset_sum, Multiset.map_map]
  simp only [Function.comp_def, line_shift _ _ hr]
  generalize A.roots _ = u
  induction u using Multiset.induction <;> simp_all

private lemma complex (hc : absDegree K = 2) :
    ((A.comp (toGalois K)).dual * ψ.toParam).shifts = A.dim • ψ.shifts := by
  have he : (A.comp (toGalois K)).dual * ψ.toParam = A.dim • ψ.toParam := by
    ext
    simp [AbsGal.eq_one_of_complex hc]
  rw [he, Param.shifts_nsmul, LocalChar.shifts_toParam]

end Arch

lemma artinEuler_arch_real (v : InfinitePlace F) (hv : absDegree v.Comp = 1) :
    (artinEuler P χ).arch v = (P.roots (artinConj v)).map (artinShift χ v) := by
  rw [artinEuler, ParamFamily.euler_arch, artinFamily_infinite, artinLocal, Param.dual_mul,
    Param.dual_dual, ← Param.comp_comp, real _ _ hv, Param.roots_comp]
  rfl

lemma artinEuler_arch_complex (v : InfinitePlace F) (hv : absDegree v.Comp = 2) :
    (artinEuler P χ).arch v = P.dim • (χ.localComponent v.toPlace).shifts := by
  rw [artinEuler, ParamFamily.euler_arch, artinFamily_infinite, artinLocal, Param.dual_mul,
    Param.dual_dual, ← Param.comp_comp, complex _ _ hv, Param.dim_comp]

open Langlands.ParamFamily

variable [EulerTheory]

lemma artinEuler_tempered (hχ : χ.IsUnitary) : (artinEuler P χ).Tempered :=
  eulerLaws.tempered (artinFamily_compatibleDim P χ) (artinFamily_unitary P χ hχ)

lemma artinEuler_zero : artinEuler 0 χ = 1 := by
  rw [artinEuler, artinFamily_zero, eulerLaws.euler_zero]

lemma artinEuler_add (Q : Param (AbsGal F)) :
    artinEuler (P + Q) χ = artinEuler P χ * artinEuler Q χ := by
  rw [artinEuler, artinFamily_add]
  exact eulerLaws.euler_add (artinFamily_almostUnramified ..) (artinFamily_almostUnramified ..)

lemma artinEuler_conductor :
    (artinEuler P χ).conductor = |(discr F : ℝ)| ^ P.dim *
      ∏ᶠ v : FinPlace F, (v.q : ℝ) ^ artinExponent P χ v := by
  rw [artinEuler, eulerLaws.conductor_eq (artinFamily_almostUnramified ..)]
  simp only [artinFamily_dim, artinFamily_artin]

end OAI.NumberTheory.Langlands
