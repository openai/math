module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso.Chord
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Film
public import OAI.NumberTheory.Langlands.Low.Gear
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso.Flat
import OAI.CategoryTheory.Langlands.ReductionTail
import OAI.CategoryTheory.Langlands.ReductionTensor
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Tone specialization from the disk film
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
variable {N : Ac.{0}} [Tensor N] {S : WireSys N} {F : TFun N (FB C)}
  {p : ℕ} [Fact p.Prime] {X Y : N}

open Cyc

variable (f : Film p S F) (z : K p)

theorem rk_cut {t : ℝ} (ht : 0 ≤ t) (x : S.pred X) :
    rk (f.cut z t x) = t * rk x := by
  have hr : rk (f.genCut z x) = rk x := (f.view z).rk_app x
  change rk (genRed t (f.genCut z x)) = _
  rw [rk_genRed, max_eq_left ht, hr]

private theorem gen_cyl (x : S.pred X) (Y : N) :
    f.genCut z (S.ten.cyl Y x) =
      ((gen C).map (F.mul X Y).hom).push
        ((f.genCut z x).tensor (⊤ : Sb (gen C (F Y)))) := by
  erw [Sb.tensor_top]
  refine ((f.view z).app_cyl Y x).trans ?_
  change (aid _ ≫ₐ (gen C).map (F.mul X Y).hom).push _ = _
  rw [Mor.aid_seq]
  rfl

variable [Subsingleton (Eval C)]

def tone {t : ℝ} (ht : 0 < t) : Tone S (Low.port F ht).sys where
  sp x := f.cut z t x
  sp_bot {X} := by
    have h : f.genCut z (⊥ : S.pred X) = ⊥ := (f.view z).app_bot
    change genRed t (f.genCut z _) = ⊥
    rw [h, genRed_bot]
  sp_top {X} := by
    have h : f.genCut z (⊤ : S.pred X) = ⊤ := (f.view z).app_top
    change genRed t (f.genCut z _) = ⊤
    rw [h, genRed_top]
  inc g x y h :=
    (push_genRed_le t (f.genCut z x) (F.map g)).trans
      (genRed_mono t ((f.view z).spec.inc g h))
  rk_sp x := by
    change rk (f.cut z t x) / t = rk x
    rw [rk_cut f z ht.le, mul_div_cancel_left₀ _ ht.ne']
  sp_cyl Y {X} x := by
    change genRed t (f.genCut z (S.ten.cyl Y x)) =
      (Low.port F ht).cyl Y (genRed t (f.genCut z x))
    rw [gen_cyl, genRed_push (F.mul X Y).hom_isIso.strictMono, genRed_tensor,
      genRed_top, Low.port_cyl]
  flat x := by exact port_flat ht F (f.genCut z x)

include f in
theorem low_rank (X : N) : Low.rank F X = S.mass X := by
  rw [← (tone f 0 one_pos).mass, (Low.port _ _).mass_eq, Low.port_rank]

include f in
theorem len_win {t : ℝ} (ht : 0 ≤ t) (X : N) :
    len C (win t (F X)) = t * S.mass X := by
  simpa only [max_eq_left ht, low_rank f] using! Low.len_eval F t X

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso
