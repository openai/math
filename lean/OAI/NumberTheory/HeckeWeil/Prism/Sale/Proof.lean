module

public import OAI.NumberTheory.HeckeWeil.Prism.Sale.Routes
public import OAI.NumberTheory.HeckeWeil.Prism.Sale.Laws

namespace OAI.NumberTheory.HeckeWeil.Prism.SaleProof

open T

public instance [WidthRules] [Price.ScoreRules] : SaleAPI where
  rules P := {
    sale_finite := sale_finite P
    sale_bot := sale_bot P
    sale_one := sale_one P
    sale_shift := sale_shift P
    sale_mul := sale_mul P
    sale_prod := sale_prod P
    sale_atom := sale_atom P
    sale_match := sale_match P
    sale_push := sale_push P
    sale_face := sale_face P
    sale_cut := sale_cut P
    sale_sum_le := sale_sum_le P
    sale_chord := sale_chord P
  }

end OAI.NumberTheory.HeckeWeil.Prism.SaleProof
