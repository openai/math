module

public import OAI.NumberTheory.Langlands.ArchBlock.WeightParam
public import OAI.NumberTheory.Langlands.Param.ArchIndC
public import OAI.NumberTheory.Langlands.LocalWeil.ArchTime
import OAI.NumberTheory.Langlands.Param.IndMore

/-!
# Archimedean blocks as parameters
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open Param ArchBlock LocalWeil

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] {P Q : Param (LocalWeil K)}

theorem Param.ext_arch (h : P.comp (ofComplex K) = Q.comp (ofComplex K))
    (h' : absDegree K = 1 → ∀ z, P.char (ofComplex K z * j K) = Q.char (ofComplex K z * j K)) :
    P = Q := by
  apply Param.ext
  funext w
  induction w using arch_cases with
  | pos z => exact congrArg (fun A => Param.char A z) h
  | neg d z => exact h' d z

namespace ArchBlock

variable {b : ArchBlock}

theorem comp_weightParam_star (a) : (weightParam a).comp starHom = weightParam (flipWeight a) := by
  ext
  simp [weightChar_star]

theorem char_sum_weightParam (m : Multiset (ℤ × ℂ)) (z) :
    (m.map weightParam).sum.char z = (m.map (weightChar · z)).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons _ _ ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons,
      char_add, Pi.add_apply, char_weightParam, ih]

theorem matches_iff :
    b.Matches K P ↔ P.comp (ofComplex K) = (b.weights.map weightParam).sum ∧
      ∀ z, P.char (ofComplex K z * j K) = b.jChar z := by
  unfold Matches
  apply and_congr_left'
  constructor
  · intro h
    ext z
    rw [char_sum_weightParam]
    exact h z
  · intro h z
    change (P.comp (ofComplex K)).char z = _
    rw [h, char_sum_weightParam]
    rfl

theorem Matches.comp (h : b.Matches K P) :
    P.comp (ofComplex K) = (b.weights.map weightParam).sum := (matches_iff.mp h).1

theorem Matches.unique (h : b.Matches K P) (h' : b.Matches K Q) : P = Q :=
  ext_arch (h.comp.trans h'.comp.symm) (fun _ z => (h.2 z).trans (h'.2 z).symm)

theorem Matches.eq_param (h : b.Matches K P) (hd : b.degree = absDegree K) :
    P = b.param K := h.unique (matches_param_of_exists K b hd ⟨_, h⟩)

theorem matches_complex_iff (hc : absDegree K = 2) (m : ℤ) (s : ℂ) :
    (complex m s).Matches K P ↔ P.comp (ofComplex K) = weightParam (m, s) := by
  simp only [matches_iff, weights, Multiset.map_singleton, Multiset.sum_singleton,
    j_of_complex hc, mul_one]
  refine and_iff_left_of_imp (fun h z => ?_)
  change (P.comp (ofComplex K)).char z = _
  simp [h, jChar, complexChar, weights]

private theorem matches_complex (hc : absDegree K = 2) (m : ℤ) (s : ℂ) :
    (complex m s).Matches K ((weightParam (m, s)).ind (ofComplex K)) :=
  (matches_complex_iff hc _ _).mpr (comp_ind_ofComplex_complex _ hc)

private theorem matches_plane (hr : absDegree K = 1) (k : ℕ+) (s : ℂ) :
    (plane k s).Matches K ((weightParam (k.val, s)).ind (ofComplex K)) := by
  refine matches_iff.mpr ⟨?_, char_ind_ofComplex_neg _ hr⟩
  simp [comp_ind_ofComplex_real _ hr, comp_weightParam_star, weights, flipWeight]

set_option backward.isDefEq.respectTransparency.types false in
private theorem matches_pos (s : ℂ) : (real 0 s).Matches K ((1 : Param (LocalWeil K)).twist s) := by
  constructor <;> intro z <;>
    simp [complexChar, jChar, weights, weightChar, HasTime.time_mul]

private theorem matches_neg (hr : absDegree K = 1) (s : ℂ) :
    ∃ P, (real 1 s).Matches K P := by
  let A := (1 : Param (LocalWeil K)).twist s
  have ha : (real 0 s).Matches K A := matches_pos s
  have hcomp : A.comp (ofComplex K) = weightParam (0, s) := by simpa [weights] using ha.comp
  obtain ⟨P, h⟩ := le_ind_comp A (goodInd_ofComplex K)
  rw [hcomp] at h
  refine ⟨P, matches_iff.mpr ⟨?_, fun z => ?_⟩⟩
  · apply add_left_cancel (a := A.comp (ofComplex K))
    rw [← comp_add, ← h, comp_ind_ofComplex_real _ hr, hcomp, comp_weightParam_star]
    simp [weights, flipWeight]
  · apply add_left_cancel (a := A.char (ofComplex K z * j K))
    rw [← Pi.add_apply, ← char_add, ← h, char_ind_ofComplex_neg _ hr, ha.2]
    simp [jChar, complexChar, weights]

theorem matches_param (hd : b.degree = absDegree K) : b.Matches K (b.param K) := by
  apply matches_param_of_exists _ _ hd
  cases b with
  | complex m s => exact ⟨_, matches_complex hd.symm m s⟩
  | plane k s => exact ⟨_, matches_plane hd.symm k s⟩
  | real e s =>
    fin_cases e
    · exact ⟨_, matches_pos s⟩
    · exact matches_neg hd.symm s

section
variable (hd : b.degree = absDegree K)
include hd

theorem matches_iff_eq : b.Matches K P ↔ P = b.param K :=
  ⟨fun h => h.eq_param hd, fun h => h ▸ matches_param hd⟩

theorem comp_param :
    (b.param K).comp (ofComplex K) = (b.weights.map weightParam).sum :=
  (matches_param hd).comp

theorem char_param_ofComplex (z) : (b.param K).char (ofComplex K z) = b.complexChar z :=
  (matches_param hd).1 z

theorem char_param_neg (z) : (b.param K).char (ofComplex K z * j K) = b.jChar z :=
  (matches_param hd).2 z

theorem char_param_j : (b.param K).char (j K) = b.jChar 1 := by
  simpa using char_param_neg hd 1

theorem dim_param : (b.param K).dim = b.dim := by
  rw [← dim_comp (b.param K) (ofComplex K), comp_param hd]
  simp

end

section
variable (hc : absDegree K = 2)
include hc

theorem comp_param_complex (m : ℤ) (s : ℂ) :
    ((complex m s).param K).comp (ofComplex K) = weightParam (m, s) :=
  (matches_complex_iff hc _ _).mp (matches_param hc.symm)

theorem ind_complex (m : ℤ) (s : ℂ) :
    (weightParam (m, s)).ind (ofComplex K) = (complex m s).param K :=
  (matches_complex hc m s).eq_param hc.symm

end

section
variable (hr : absDegree K = 1)
include hr

theorem comp_param_real (e : Fin 2) (s : ℂ) :
    ((real e s).param K).comp (ofComplex K) = weightParam (0, s) := by
  rw [comp_param (b := real e s) hr.symm]
  simp [weights]

theorem comp_param_plane (k : ℕ+) (s : ℂ) :
    ((plane k s).param K).comp (ofComplex K) =
      weightParam (k.val, s) + weightParam (-(k.val : ℤ), s) := by
  rw [comp_param (b := plane k s) hr.symm]
  simp [weights]

theorem char_param_real_neg (e : Fin 2) (s : ℂ) (z : ℂˣ) :
    ((real e s).param K).char (ofComplex K z * j K) =
      weightChar (0, s) z * (-1)^e.val := by
  rw [char_param_neg (b := real e s) hr.symm]
  simp [jChar, complexChar, weights]

theorem char_param_plane_neg (k : ℕ+) (s : ℂ) (z : ℂˣ) :
    ((plane k s).param K).char (ofComplex K z * j K) = 0 :=
  char_param_neg (b := plane k s) hr.symm z

theorem ind_real (s : ℂ) :
    (weightParam (0, s)).ind (ofComplex K) = (real 0 s).param K + (real 1 s).param K := by
  apply ext_arch
  · simp [comp_ind_ofComplex_real _ hr, comp_weightParam_star, flipWeight, comp_param_real hr]
  · intro _ z
    simp [char_ind_ofComplex_neg _ hr, char_param_real_neg hr]

theorem ind_plane (k : ℕ+) (s : ℂ) :
    (weightParam (k.val, s)).ind (ofComplex K) = (plane k s).param K :=
  (matches_plane hr k s).eq_param hr.symm

theorem ind_plane_neg (k : ℕ+) (s : ℂ) :
    (weightParam (-(k.val : ℤ), s)).ind (ofComplex K) = (plane k s).param K := by
  apply ext_arch
  · simp [comp_ind_ofComplex_real _ hr, comp_weightParam_star, flipWeight, comp_param_plane hr,
      add_comm]
  · simp [char_ind_ofComplex_neg _ hr, char_param_plane_neg hr]

theorem ind_plane_of_ne_zero (m : ℤ) (hne : m ≠ 0) (s : ℂ) :
    (weightParam (m, s)).ind (ofComplex K) =
      (plane ⟨m.natAbs, Int.natAbs_pos.mpr hne⟩ s).param K := by
  rcases lt_or_gt_of_ne hne with h | h
  · erw [← ind_plane_neg hr]
    simp [abs_of_neg h]
  · erw [← ind_plane hr]
    simp [abs_of_pos h]

theorem param_radial (s : ℂ) :
    (real 0 s).param K = (1 : Param (LocalWeil K)).twist s :=
  ((matches_pos s).eq_param hr.symm).symm

end

end ArchBlock
end OAI.NumberTheory.Langlands
