module

public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Ticket
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Service.Basic
import OAI.NumberTheory.BSD.RADCOM.C11.World.RawTest
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Pencil.Twist
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Side
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Variance
import OAI.NumberTheory.BSD.RADCOM.C05.EI.Probe
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.Layer
import OAI.NumberTheory.BSD.RADCOM.HMat.Basic

/-!
# Ticket laws
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL
open Energy OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} [C.Tensor] [C.Linear KB] [C.Length] [C.Complete]
  {D : Desk C} (p : Ticket D)

private lemma beta_smul {I : Type} [Fintype I] [DecidableEq I]
    (β : Beta) (q : ℝ) (x : I → ℝ) : β.sq (q • x) = q^2 • β.sq x :=
  Form.sq_smul (v := β.dims I) q () x

namespace Ticket

lemma g_false (x) : p.lot.g false x = (p.h x).means p.c := rfl

lemma g_true (y) : p.lot.g true y = (p.d y).means p.c := rfl

lemma h_gram (x) : (p.h x).betweenV p.c = p.lot.gram false false x x := by
  simp only [Deg.betweenV, sq]
  rfl

lemma d_gram (y) : (p.d y).betweenV p.c = p.lot.gram true true y y := by
  simp only [Deg.betweenV, sq]
  rfl

omit [C.Length] [C.Complete] in
lemma h_eq (β : Beta) (x) :
    p.h x = (D.r.realLetter β).single.test (β.sq (QMat.coord (p.X x))) := by
  rw [h, ← Quat.realLetter_test_coord _ β]
  rfl

omit [C.Length] [C.Complete] in
lemma h_smul (q : ℝ) (x) : p.h (q • x) = q^2 • p.h x := by
  rw [h_eq _ 1, h_eq _ 1 x, map_smul, map_smul, beta_smul, Deg.test_smul]

omit [C.Length] [C.Complete] in
lemma test_smul (q : ℝ) (y) : p.test (q • y) = q^2 • p.test y := by
  rw [test, map_smul, beta_smul]; rfl

omit [C.Length] [C.Complete] in
lemma test_nonneg (y) : 0 ≤ p.test y := Beta.sq_nonneg _ _

omit [C.Complete] in
lemma d_smul (q : ℝ) (y) : p.d (q • y) = q^2 • p.d y := by
  rw [d, test_smul, Deg.test_smul]; rfl

omit [C.Length] [C.Complete] in
lemma e_smul (q : ℝ) (x y) : p.e (q • x) (q • y) = q^4 * p.e x y := by
  rw [e, map_smul, map_smul]
  simp [e]
  ring

lemma d_chain (y) : (p.d y).ChainReg p.c ↔ p.sec.ChainReg p.c :=
  ⟨fun h => ⟨h.lo,h.hi⟩, fun h => ⟨h.lo,h.hi⟩⟩

private lemma means_smul (d : Deg D.W.Lat ℝ) (q : ℝ) (a) :
    (q • d).means p.c a = q * d.means p.c a := by
  simp only [Deg.means_def, Deg.deg_smul, smul_eq_mul]
  ring

lemma g_smul (i) (q : ℝ) (x a) :
    p.lot.g i (q • x) a = q^2 * p.lot.g i x a := by
  cases i
  · rw [g_false, g_false, h_smul, means_smul]
  · rw [g_true, g_true, d_smul, means_smul]

lemma gram_smul (i j) (q : ℝ) (x y) :
    p.lot.gram i j (q • x) (q • y) = q^4 * p.lot.gram i j x y := by
  simp only [Lot.gram, Lot.avg, Finset.mul_sum, g_smul]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

lemma dReg {p : Ticket D} (hp : p.Valid) (y) : (p.d y).ChainReg p.c :=
  (p.d_chain _).mpr hp.d

section
variable [C.Rectangle] {β : Beta} {G : Guard C} (hD : D.Valid β G)
include hD

lemma h_base (x) : (p.h x).EBase := by
  rw [h_eq _ β]
  exact hD.raw.ei_letter_single.toEBase.test (β.sq_nonneg _)

lemma h_top (x) : (p.h x).deg ⊤ = 0 :=
  Words.ZeroTotal.letter hD.raw.total _ _

variable {p} (hp : p.Valid)
include hp

lemma Valid.vh_nonneg (x) : 0 ≤ p.vh x :=
  (p.h_base hD x).withinV_nonneg (hp.h x)

lemma Valid.vh_smul (q : ℝ) (x) :
    p.vh (q • x) = ((q^4 : ℝ) : EReal) * p.vh x := by
  rw [vh, h_smul, (p.h_base hD x).withinV_smul (hp.h x) (sq_nonneg _), ← pow_mul]
  rfl

end

variable [C.Ab] [SectionBasic]

lemma d_base (y) : (p.d y).EBase :=
  D.g.price_base _ (p.test_nonneg _)

variable {p} (hp : p.Valid)
include hp

lemma Valid.d_top (y) : (p.d y).deg ⊤ = 0 :=
  D.g.top_of_zero (hp.flat y)

lemma Valid.vd_nonneg (y) : 0 ≤ p.vd y :=
  (p.d_base y).withinV_nonneg (dReg hp _)

lemma Valid.vd_smul (q : ℝ) (y) :
    p.vd (q • y) = ((q^4 : ℝ) : EReal) * p.vd y := by
  rw [vd, d_smul, (p.d_base y).withinV_smul (dReg hp _) (sq_nonneg _), ← pow_mul]
  rfl

lemma Valid.lot [C.Rectangle] {β} {G : Guard C} (hD : D.Valid β G) :
    p.lot.Valid where
  nonneg := p.c.mass_nonneg
  sum := p.c.sum_mass.trans hD.raw.rk
  mean i x := by
    cases i
    · exact ((p.h x).sum_mass_smul_means (p.h_base hD x).deg_bot p.c).trans (p.h_top hD _)
    · exact ((p.d x).sum_mass_smul_means (p.d_base x).deg_bot p.c).trans (hp.d_top _)

end Ticket
end OAI.NumberTheory.BSD.RADCOM.C11.CAL
