module
public import OAI.NumberTheory.HeckeWeil.T.Score.Joint
public import OAI.NumberTheory.HeckeWeil.T.Score.Transfer
public import OAI.NumberTheory.HeckeWeil.T.Score.Symmetry
public import OAI.NumberTheory.HeckeWeil.T.Score.Continuous
public import OAI.NumberTheory.HeckeWeil.T.ScoreAPI

/-!
# Scored rule kit
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open scoped Classical

instance : ScoreAPI where
  scores := {
    score_eq_bot := fun P => fun hv => P.sc_eq_bot hv
    scoreReal_mk := fun P => fun hv => fun s => fun ht => P.coe_sc hv s ht
    score_const := fun P => fun _ => P.sc_const _
    score_const_layout := fun P => fun L => fun c => fun T => by
      rw [P.sc_const, P.rules.vval_view]; rfl
    score_atom := fun P => fun e => fun s => fun T => by rw [P.sc_atom, Tariff.marks]
    score_delta := fun P => fun _ => fun _ => fun T => fun x => fun h => by
      conv_lhs => rw [show T = Pi.single x (T x) by ext y; by_cases e : y = x <;> simp [e, h]]
      exact P.sc_single ..
    score_congr := fun P => fun hv => fun hw => fun _ => fun _ => P.sc_match_sep hv hw
    score_face := fun P => fun _ => fun hs => fun hw => fun nn => fun hf => P.sc_face hs hw nn hf
    score_box := fun P => fun _ => fun _ => fun T => fun h => P.sc_box h _ T
    score_tmul := fun P => fun _ => fun hs => fun _ => fun ht => P.sc_prod hs ht
    score_smul := fun P => fun _ => fun hs => P.sc_smul hs
    score_shift := fun P => fun _ => fun hs => fun c => fun T =>
      P.sc_shift (hs.add (.const c)) hs T (fun _ _ => rfl)
    score_le := fun P => fun _ => fun hs => fun ht => P.sc_shift_le hs ht
    score_direct := fun P => fun _ => fun hs => fun hu => fun hv => fun _ => fun hd =>
      P.sc_direct hu hv hs hd
    score_sum_le := fun P => fun _ => fun hs => fun hu => fun hv => P.sc_sum_le hu hv hs
    score_ghz := fun P => fun hu => fun s => fun T => by
      rename_i X _ _
      let := Fintype.ofFinite X
      exact P.ghz_score hu s T
    score_move := fun P => fun _ => fun hs => fun f => fun g => fun T => by
      rw [freight_fin]; exact P.sc_move _ hs f g T
    score_convex := fun P => fun hv => fun hs => fun ht => P.real_convex hv hs ht
    score_joint := fun P => fun hc => fun hv => fun hs => fun ht => P.real_joint hc hv hs ht
    score_transl := fun P => fun hc => fun hv => fun hs => P.sc_transl hc hv hs
    score_bound := fun hv => Price.bounded_sc _ hv
    score_mv := fun P => fun hs => fun ht => P.sc_mv hs ht
    score_expand := fun P => fun _ => fun hs => P.sc_expand hs }
  score_hom := fun H => fun hv => H.sc_hom hv

end OAI.NumberTheory.HeckeWeil.T
