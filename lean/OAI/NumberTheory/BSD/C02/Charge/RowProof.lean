module

public import OAI.NumberTheory.BSD.C02.Charge.RowFacts
public import OAI.NumberTheory.BSD.C02.Model.BoxFacts
import OAI.NumberTheory.BSD.C02.Charge.Separation

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02.RingPrism

public theorem rowFacts_proof [BoxFacts] : RowFacts where
  col_nonneg P := fun r d => P.col_nonneg_avg r d
  col_le_of_snapKer P := fun r d r' d' => P.col_le_of_snapKer_avg r d r' d'
  col_mono P := fun r d d' => P.col_mono_avg r d d'
  col_zero P := fun r d => P.col_zero_avg r d
  col_sub_le P := fun r d d' => P.col_sub_le_avg r d d'
  col_abs_sub_le P := fun r d d' => P.col_abs_sub_le_avg r d d'
  col_continuous P := fun r => P.col_continuous_avg r
  col_discrete P := fun r n => P.col_discrete_avg r n
  col_le_elim P := fun r d r' d' => P.col_le_elim_avg r d r' d'
  col_unitRows P := fun k => P.col_unitRows_avg k
  col_shift P := fun k r d h => P.col_shift_avg k r d h
  col_le_width P := fun k r d h => P.col_le_width_avg k r d h
  col2_symm P := fun k r d r' d' => P.col2_symm_avg k r d r' d'
  colG_lip P := fun k r d r' d' => P.colG_lip_avg k r d r' d'
  colG_lip_rows P := fun k r d r' d' => P.colG_lip_rows_avg k r d r' d'
  colG_zero P := fun k r d r' d' hr hr' => P.colG_zero_avg k r d r' d' hr hr'
  colG_self P := fun k r d hr => P.colG_self_avg k r d hr
  colG_nonneg P := fun k r d r' d' hr hr' => fun _ => P.colG_nonneg_all k r d r' d' hr hr' _
  colG_antitone P := fun k r d r' d' hr hr' => fun _ h => P.colG_anti_all k r d r' d' hr hr' h
  colG_discrete P := fun k r n r' n' hr hr' => P.colG_discrete_avg k r r' hr hr' n n'
  exists_rows P := fun k n => P.exists_rows_sep k n

end OAI.NumberTheory.BSD.C02.RingPrism
