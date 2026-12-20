module

public import OAI.NumberTheory.BSD.C06.Pair.Trial
public import OAI.NumberTheory.BSD.C07.Pair.BoardAPI
import OAI.NumberTheory.BSD.C06.Pair.Estimate
import OAI.NumberTheory.BSD.C04.Herm.Order

/-!
# Lengths at trial width: Board calculation
-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.C06.Pair.Source.Valid

open ShaFiniteness Stage Obj
open HeckeWeil.AR
open scoped HeckeWeil.AR.DualLen
open C07 MeasureTheory
open RankCircuits.EC (Geo)

variable [RFClosed] [BoardAPI] {S : ArithSys} {E : Geo} {c : Color} {ι : Type} [Fintype ι]
variable {D : Source S E c ι} (hD : D.Valid)
variable {δ s : ℚ} (x : Single δ s) {a b : ι → ℚ} {M : Finset ι}
variable (h : Ready δ M a b)
include h

include hD in
public lemma rank : (D.board x a b).obj.rank =
    (x.B.m * ∏ i, ((s • a) i : ℝ)) * (∏ i, (((x.r*s) • b) i : ℝ)) := by
  rw [(D.board x a b).rank hD.base (hD.board x h).pos, one_mul, (D.frame x h).pd.delta]
  rw [show (D.board x a b).a = .diag _ from rfl, Herm.det_diag, Rat.cast_prod]
  rw [mul_comm _ (D.board x a b).B.m]
  rfl

omit [BoardAPI] in
private lemma frac_eq (D : Source S E c ι) :
    (fun z => ∏ i : M, diagFrac ((D.board x a b).span (.axis i))
      ((D.board x a b).c i) x.l x.e z) =
    fun z => ∏ i ∈ M, x.fraction (a i) (b i) z := by
  funext z
  rw [← Finset.prod_attach M]
  apply Finset.prod_congr (by simp)
  intro i _
  rw [D.span x h]
  change diagFrac ↑(s * a i) ↑(x.r*s * b i) _ _ z = _
  push_cast
  rfl

include hD
private lemma len_diags : len (D.diags x a b M) =
    (D.board x a b).obj.rank / x.B.m *
      ∫ z, ∏ i ∈ M, x.fraction (a i) (b i) z ∂x.B.vol := by
  have e := ((hD.board x h).diags_len_generic
    (D.frame x h) Subtype.val_injective 0 (l:=fun _ => x.l) (e:=fun _ => x.e)
    (fun _ => x.slope) (fun i => (D.e_lt_crit x h i.property).le)).len
  rw [DCut.total_dcut] at e
  rw [← frac_eq x h D]
  exact e

public lemma estimate_diags [DecidableEq ι] :
    len (D.diags x a b M) / x.unit (Fintype.card ι) ∈ Set.Icc
      ((1-4*(δ:ℝ)) ^ M.card * signal δ M a b)
      ((1+4*(δ:ℝ)) ^ M.card * signal δ M a b) := by
  rw [hD.len_diags x h, hD.rank x h, x.scaled_ambient]
  convert x.estimate x.B.vol (by rw [Box.vol_real_univ]; exact x.B.m_pos) x.B.ae_vol M h.left h.right using 1
  rw [Box.vol_real_univ]
  have := (x.unit_pos (Fintype.card ι)).ne'
  field_simp

end OAI.NumberTheory.BSD.C06.Pair.Source.Valid
