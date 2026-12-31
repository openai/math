module

public import OAI.NumberTheory.Langlands.AG.QC.Line.PowIso
public import OAI.NumberTheory.Langlands.AG.QC.Sec.TensorSec
public import OAI.NumberTheory.Langlands.AG.QC.Sec.Functions

/-!
# Powers of line sections

The basic formula is `Frame.coeff_powSec`; a power section is defined via
this property, not recursively.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace QC.Line

variable {k : Type} [CommRing k] {X Y : Space k}
  {A : CommAlgCat.{0} k} {x : X A}

lemma Frame.coeff_eval_map {L : Line X} (e : L.Frame x) (s : L.sheaf.Sec)
    {B} {y : X B} (φ : A ⟶ B) (h : X.map φ x = y) :
    (e.map φ h).coeff (s.eval y) = φ (e.coeff (s.eval x)) := by
  rw [← s.naturality φ h, Frame.coeff_map]

/-- Power of a section. -/
def powSec (L : Line X) (s : L.sheaf.Sec) (n : ℕ) :
    (L.pow n).sheaf.Sec :=
  L.ofHomogeneous n (fun e => e.coeff (s.eval _) ^ n)
    (by intros; rw [Frame.coeff_eval_map, map_pow])
    (by intros; rw [Frame.coeff_scale, mul_pow, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val])

@[simp] lemma Frame.coeff_powSec {L : Line X} (e : L.Frame x)
    (s : L.sheaf.Sec) (n : ℕ) :
    (e.pow n).coeff ((L.powSec s n).eval x) = e.coeff (s.eval x) ^ n := by
  rw [powSec, coeff_ofHomogeneous]

variable (L : Line X) (s : L.sheaf.Sec)

lemma powSec_zero : L.powSec s 0 = (1 : (unit X).Sec) := by
  apply pow_sec_ext
  intro B y e
  rw [e.coeff_powSec]
  exact _root_.pow_zero _

lemma powSec_one : L.powSec s 1 = s := by
  apply pow_sec_ext
  intro B y e
  rw [e.coeff_powSec]
  exact _root_.pow_one _

lemma zero_powSec (n : ℕ) (hn : n ≠ 0) : L.powSec 0 n = 0 := by
  apply pow_sec_ext
  intros
  simp [hn]

lemma pull_powSec (n : ℕ) (f : Y ⟶ X) :
    (L.powSec s n).pull f = (L.pull f).powSec (s.pull f) n := by
  symm
  apply pow_sec_ext
  intro B y e
  erw [e.coeff_powSec]
  let d : L.Frame (f.app y) := ⟨e.coeffL⟩
  exact (d.coeff_powSec s n).symm

lemma map_powIso_powSec (M : Line X) (f : L.sheaf ≅ M.sheaf) (n : ℕ) :
    (L.powSec s n).map (L.powIso M f n).hom = M.powSec (s.map f.hom) n := by
  apply L.sec_ext_frame
  intro B y e
  let d : M.Frame y := e.transport f
  have h : e.To d f.hom := Frame.To.transport ..
  apply (d.pow n).coeff_injective
  rw [Sec.eval_map, (h.pow n).coeff, e.coeff_powSec, d.coeff_powSec, Sec.eval_map, h.coeff]

lemma powSec_add (m n : ℕ) :
    L.powSec s (m + n) = ((L.powSec s m).tensor (L.powSec s n)).map
      (L.powAddIso' m n (m + n : ℕ) (Nat.cast_add ..).symm).hom := by
  apply pow_sec_ext
  intro B y e
  rw [Sec.eval_map, e.coeff_powAddIso'_hom, Sec.eval_tensor, Frame.coeff_mul]
  simp only [Frame.coeff_powSec, pow_add]

lemma powSec_mul (m n : ℕ) :
    L.powSec s (m * n) = ((L.pow m).powSec (L.powSec s m) n).map
      (L.powMulIso' m n (m * n : ℕ) (Nat.cast_mul ..).symm).hom := by
  apply pow_sec_ext
  intro B y e
  rw [Sec.eval_map, e.coeff_powMulIso'_hom]
  simp only [Frame.coeff_powSec, pow_mul]

lemma mul_powSec (M : Line X) (t : M.sheaf.Sec) (n : ℕ) :
    (L.mul M).powSec (s.tensor t) n =
      ((L.powSec s n).tensor (M.powSec t n)).map (L.mulPowIso M n).hom := by
  refine Sec.ext_local fun B _ y => ?_
  obtain ⟨e⟩ := Frame.nonempty L y
  obtain ⟨d⟩ := Frame.nonempty M y
  apply ((e.mul d).pow n).coeff_injective
  rw [Sec.eval_map, (e.to_mulPowIso d n).coeff, Frame.coeff_powSec]
  rw [Sec.eval_tensor, Sec.eval_tensor, Frame.coeff_mul, Frame.coeff_mul]
  simp only [Frame.coeff_powSec, mul_pow]

lemma one_powSec (a : (unit X).Sec) (n : ℕ) :
    (one X).powSec a n = (a ^ n).map (onePowIso X n).hom := by
  refine Sec.ext fun B y => ((Frame.one y).pow n).coeff_injective ?_
  rw [Sec.eval_map, (Frame.to_onePowIso y n).coeff, Frame.coeff_powSec, Sec.eval_pow]
  rfl

lemma scale_powSec (a : (unit X).Sec) (n : ℕ) :
    L.powSec (s.map (a.scaleEnd _)) n = (L.powSec s n).map ((a ^ n).scaleEnd _) := by
  apply pow_sec_ext
  intros
  simp [mul_pow]

lemma smul_powSec (a : k) (n : ℕ) :
    L.powSec (a • s) n = a ^ n • L.powSec s n := by
  apply pow_sec_ext
  intros
  simp [mul_pow]

variable {L}

lemma Frame.vec_pow_eq (e : L.Frame x) (h : e.vec = s.eval x) (n : ℕ) :
    (e.pow n).vec = (L.powSec s n).eval x :=
  (e.pow n).coeff_injective (by simp [← h])

end QC.Line
end OAI.NumberTheory.Langlands.AG
