module

public import OAI.NumberTheory.Langlands.WD.PureOps
public import OAI.NumberTheory.Langlands.WD.CenteredTensor
public import OAI.NumberTheory.Langlands.WD.ClassTwist
public import OAI.NumberTheory.Langlands.FRep.FRepSimple

/-!
# Twists, centered strings, complex purity
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open WeilDegree

variable {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]

namespace WeilDegree

theorem unramChar_qCpow (a : ℂ) (g : W) :
    unramChar W (qCpow W a) g = (q W : ℂ) ^ (deg g * a) := by
  rw [mul_comm, ← coe_qCpow, qCpow_mul_intCast, Units.val_zpow_eq_zpow_val]
  rfl

theorem weightNorm_qCpow (a : ℂ) :
    Scale.complex.hasNorm (qCpow W a) (weightNorm W (2 * a.re)) := by
  change ‖(qCpow W a : ℂ)‖ = _
  rw [norm_qCpow, weightNorm, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

end WeilDegree

namespace FRep

variable (X : FRep ℂ W) (a : ℂ)

theorem roots_normTwist (g : W) :
    (X.normTwist a).roots g =
      (X.roots g).map ((q W : ℂ) ^ (deg g * a) * ·) := by
  rw [normTwist, unram, roots_twist, unramChar_qCpow]

theorem char_normTwist (g : W) :
    (X.normTwist a).char g = (q W : ℂ) ^ (deg g * a) * X.char g := by
  rw [normTwist, unram, char_twist, unramChar_qCpow]

@[simp] theorem semisimple_normTwist : (X.normTwist a).Semisimple ↔ X.Semisimple :=
  semisimple_twist ..

variable {X} {w : ℝ}

theorem fss_normTwist (hx : X.OpenKer) :
    (X.normTwist a).fss (hx.normTwist _) = (X.fss hx).normTwist a :=
  fss_twist hx _ (isOpen_ker_unramChar ..)

@[simp] theorem weighs_normTwist :
    (X.normTwist a).Weighs Scale.complex w ↔ X.Weighs Scale.complex (w - 2 * a.re) :=
  weighs_unram (weightNorm_qCpow a)

theorem Weighs.normTwist (h : X.Weighs Scale.complex w) :
    (X.normTwist a).Weighs Scale.complex (w + 2 * a.re) :=
  h.unram (weightNorm_qCpow a)

end FRep

namespace WD

variable (A B : WD ℂ W) (a : ℂ) {w : ℝ}

theorem gr_twist (j : ℤ) : (A.twist a).gr j = (A.gr j).normTwist a :=
  A.gr_unram ..

theorem top_twist (m : ℕ) : (A.twist a).top m = (A.top m).normTwist a :=
  A.top_unram ..

@[simp] theorem split_twist_iff : (A.twist a).Split ↔ A.Split :=
  split_unram_iff _

theorem fss_twist : (A.twist a).fss = A.fss.twist a :=
  A.fss_unram _

@[simp] theorem fss_twist_iff : (A.twist a).Fss ↔ A.Fss :=
  A.fss_unram_iff _

theorem U_twist (x : A) : (A.twist a).U x = A.U x :=
  A.U_unram _ x

@[simp] theorem cpure_twist : (A.twist a).CPure w ↔ A.CPure (w - 2 * a.re) :=
  pureFor_unram (weightNorm_qCpow a)

theorem cpure_iff_zero : A.CPure w ↔ (A.twist (-w / 2)).CPure 0 := by
  rw [cpure_twist]; simp; ring_nf

variable {A B}

theorem PureFor.twist (h : A.CPure w) :
    (A.twist a).CPure (w + 2 * a.re) :=
  h.unram (weightNorm_qCpow a)

theorem Fss.twist (h : A.Fss) : (A.twist a).Fss := h.unram _

theorem Split.twist (h : A.Split) : (A.twist a).Split := (split_twist_iff ..).mpr h

namespace Class

@[simp] theorem cpure_twist (x : Class ℂ W) :
    (x.twist a).PureFor Scale.complex w ↔ x.PureFor Scale.complex (w - 2 * a.re) :=
  pureFor_unram (weightNorm_qCpow a)

end Class

section

variable {X : FRep ℂ W} (hx : X.OpenKer) (m : ℕ)

@[simp] theorem split_centered : (centered X hx m).Split := split_string ..

theorem fss_centered :
    (centered X hx m).fss = centered (X.fss hx) hx.fss m := by
  rw [centered, fss_string, centered]
  apply string_congr
  exact FRep.fss_normTwist ..

@[simp] theorem fss_centered_iff :
    (centered X hx m).Fss ↔ X.Semisimple :=
  (fss_string_iff ..).trans (FRep.semisimple_normTwist ..)

@[simp] theorem cpure_centered :
    (centered X hx m).CPure w ↔ X.Weighs Scale.complex w := by
  rw [CPure, centered, pureFor_string, FRep.weighs_normTwist]
  simp; ring_nf

end

variable (A B)

/-- Primitive quotient recentered to weight w. -/
def centerTop (m : ℕ) : FRep ℂ W :=
  (A.top m).normTwist (m / 2)

theorem openKer_centerTop (m : ℕ) : (A.centerTop m).OpenKer :=
  (A.openKer_top m).normTwist _

@[simp] theorem dim_centerTop (m : ℕ) : (A.centerTop m).dim = (A.top m).dim := rfl

theorem normTwist_centerTop (m : ℕ) :
    (A.centerTop m).normTwist (-m / 2) = A.top m := by
  rw [centerTop, FRep.normTwist_normTwist, ← add_div, add_neg_cancel, zero_div,
    FRep.normTwist_zero]

@[simp] theorem iso_centerTop_iff (m : ℕ) :
    (A.centerTop m).Iso (B.centerTop m) ↔ (A.top m).Iso (B.top m) :=
  FRep.iso_normTwist_iff ..

theorem centerTop_fss (m : ℕ) :
    A.fss.centerTop m = (A.centerTop m).fss (A.openKer_centerTop m) := by
  rw [centerTop, top_fss]
  exact (FRep.fss_normTwist ..).symm

theorem centerTop_twist (m : ℕ) :
    (A.twist a).centerTop m = (A.centerTop m).normTwist a := by
  rw [centerTop, centerTop, top_twist, FRep.normTwist_normTwist,
    FRep.normTwist_normTwist, add_comm]

theorem centerTop_comp {W' : Type} [Group W'] [TopologicalSpace W'] [WeilDegree W']
    (f : W' →* W) (hf : Compatible f) (m : ℕ) :
    (A.comp f hf).centerTop m = (A.centerTop m).comp f := by
  rw [centerTop, centerTop, top_comp, FRep.comp_normTwist _ _ hf]

theorem centerTop_dual (m : ℕ) :
    (A.dual.centerTop m).Iso (A.centerTop m).dual := by
  rw [centerTop, centerTop, FRep.dual_normTwist]
  refine ((A.top_dual m).normTwist _).trans ?_
  rw [← FRep.normTwist_intCast, FRep.normTwist_normTwist]
  push_cast
  rw [show -(m:ℂ) + m/2 = -(m/2) by ring]

theorem centerTop_prod (m : ℕ) :
    ((A.prod B).centerTop m).Iso ((A.centerTop m).prod (B.centerTop m)) :=
  (A.top_prod B m).normTwist _

theorem centerTop_centered_ite (X : FRep ℂ W) (hx : X.OpenKer) (m n : ℕ) :
    ((centered X hx m).centerTop n).Iso (if n = m then X else 0) := by
  rw [centerTop, centered]
  refine ((top_string_ite _ _ m n).normTwist _).trans ?_
  split
  · subst n
    rw [FRep.normTwist_normTwist, ← add_div, neg_add_cancel, zero_div, FRep.normTwist_zero]
  · simp

theorem centerTop_centered (X : FRep ℂ W) (hx : X.OpenKer) (m : ℕ) :
    ((centered X hx m).centerTop m).Iso X := by
  simpa using centerTop_centered_ite X hx m m

theorem model_centered (n : ℕ) :
    A.model n = pi fun m : Fin n => centered (A.centerTop m) (A.openKer_centerTop m) m :=
  congrArg pi (funext fun _ => string_eq_centered ..)

variable {A B}

theorem Iso.centerTop (h : A.Iso B) (m : ℕ) :
    (A.centerTop m).Iso (B.centerTop m) :=
  (h.top m).normTwist _

theorem Split.iso_centered (h : A.Split) {b : ℕ} (hb : A.N ^ b = 0) :
    A.Iso (WD.pi fun m : Fin b => centered (A.centerTop m) (A.openKer_centerTop m) m) := by
  rw [← model_centered]
  exact h.iso_model hb

theorem Split.iso_iff_centerTop (h : A.Split) (h' : B.Split) :
    A.Iso B ↔ ∀ m, (A.centerTop m).Iso (B.centerTop m) := by
  simp only [iso_centerTop_iff]
  exact h.iso_iff_top h'

theorem fss_iff_centerTop :
    A.Fss ↔ A.Split ∧ ∀ m, (A.centerTop m).Semisimple := by
  simp only [centerTop, FRep.semisimple_normTwist]
  exact fss_iff_split

theorem Fss.centerTop (h : A.Fss) : ∀ m, (A.centerTop m).Semisimple :=
  (fss_iff_centerTop.mp h).2

theorem cpure_iff_centerTop :
    A.CPure w ↔ ∀ m, (A.centerTop m).Weighs Scale.complex w := by
  rw [CPure, pureFor_iff_top]
  refine forall_congr' fun m => ?_
  rw [centerTop, FRep.weighs_normTwist]
  simp; ring_nf

theorem PureFor.centerTop (h : A.CPure w) : ∀ m, (A.centerTop m).Weighs Scale.complex w :=
  cpure_iff_centerTop.mp h

namespace Class

def centerTop (x : Class ℂ W) (m : ℕ) : FRep.Class ℂ W := (x.out.centerTop m).cl

variable (A) (m : ℕ)

@[simp] theorem centerTop_cl : A.cl.centerTop m = (A.centerTop m).cl :=
  (A.out_cl.centerTop m).cl

variable (x y : Class ℂ W)

@[simp] theorem centerTop_add :
    (x+y).centerTop m = x.centerTop m + y.centerTop m := by
  cases x; cases y
  rw [← cl_prod, centerTop_cl, centerTop_cl, centerTop_cl, ← FRep.cl_prod]
  exact (centerTop_prod ..).cl

@[simp] theorem dim_centerTop : (x.centerTop m).dim = (x.top m).dim := by
  cases x; simp

@[simp] theorem centerTop_zero : (0 : Class ℂ W).centerTop m = 0 := by
  rw [← FRep.Class.dim_eq_zero]
  simp

def centerTopHom : Class ℂ W →+ FRep.Class ℂ W :=
  ⟨⟨(centerTop · m), centerTop_zero m⟩, centerTop_add m⟩

@[simp] theorem centerTop_sum {ι : Type*} (S : Finset ι) (f : ι → Class ℂ W) :
    (∑ i ∈ S, f i).centerTop m = ∑ i ∈ S, (f i).centerTop m :=
  map_sum (centerTopHom m) f S

end Class

theorem centerTop_pi {ι : Type} [Finite ι] (Z : ι → WD ℂ W) (m : ℕ) :
    ((pi Z).centerTop m).Iso (FRep.pi fun i => (Z i).centerTop m) := by
  let := Fintype.ofFinite ι
  simp only [← FRep.cl_eq_iff, ← Class.centerTop_cl, cl_pi, Class.centerTop_sum, FRep.cl_pi]

/-! ### Conjugation symmetry in weight zero -/

open scoped ComplexConjugate

private theorem roots_tate_inv {j : ℤ} {X : FRep ℂ W}
    (h : X.Weighs Scale.complex (0 - j)) (ho : X.OpenKer) (g : W) :
    (X.tateWeil j).roots g⁻¹ = (X.roots g).map conj := by
  rw [FRep.roots_inv, FRep.roots_tateWeil, Multiset.map_map]
  refine Multiset.map_congr rfl fun x hx => ?_
  have hx' : ‖x‖ ^ 2 = ((q W : ℝ) ^ (deg g * j))⁻¹ := by
    have he : ‖x‖ = (q W : ℝ) ^ (deg g * (0 - (j : ℝ)) / 2) := h.hasNorm ho hx
    rw [he, ← Real.rpow_mul_natCast (q_real_pos W).le, ← Real.rpow_intCast,
      ← Real.rpow_neg (q_real_pos W).le, Int.cast_mul]
    congr 1
    push_cast
    ring
  apply inv_eq_of_mul_eq_one_right
  rw [mul_assoc, Complex.mul_conj, ← Complex.sq_norm, hx']
  push_cast
  exact mul_inv_cancel₀ (zpow_ne_zero _ (cast_q_ne_zero W))

theorem PureFor.roots_gr_neg_inv (h : A.CPure 0) (j : ℤ) (g : W) :
    (A.gr (-j)).roots g⁻¹ = ((A.gr j).roots g).map conj := by
  rw [(A.gr_neg j).roots]
  exact roots_tate_inv (h j) (A.openKer_gr j) g

private theorem map_conj_sum {ι : Type} (S : Finset ι) (f : ι → Multiset ℂ) :
    (∑ i ∈ S, f i).map conj = ∑ i ∈ S, (f i).map conj := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Multiset.map_add, ih]

theorem PureFor.roots_inv (h : A.CPure 0) (g : W) :
    A.r.roots g⁻¹ = (A.r.roots g).map conj := by
  rw [A.roots_eq_gr A.N_pow_dim, A.roots_eq_gr A.N_pow_dim, map_conj_sum]
  symm
  refine Finset.sum_nbij' (- ·) (- ·) ?_ ?_ (by simp) (by simp) fun j _ =>
    (h.roots_gr_neg_inv j g).symm
  all_goals simp only [Finset.mem_Ioo]; intro; omega

theorem PureFor.roots_ker_inv (h : A.CPure 0) (g : W) :
    A.ker.roots g⁻¹ = (A.coinv.roots g).map conj := by
  rw [A.roots_ker A.N_pow_dim, A.roots_coinv A.N_pow_dim, map_conj_sum]
  refine Finset.sum_congr rfl fun m _ => roots_tate_inv ?_ (A.openKer_top _) g
  simpa using h.top m

theorem PureFor.char_inv (h : A.CPure 0) (g : W) :
    A.r.char g⁻¹ = conj (A.r.char g) := by
  rw [← FRep.sum_roots, ← FRep.sum_roots, h.roots_inv, map_multiset_sum]

theorem PureFor.char_ker_inv (h : A.CPure 0) (g : W) :
    A.ker.char g⁻¹ = conj (A.coinv.char g) := by
  rw [← FRep.sum_roots, ← FRep.sum_roots, h.roots_ker_inv, map_multiset_sum]

end WD
end OAI.NumberTheory.Langlands
