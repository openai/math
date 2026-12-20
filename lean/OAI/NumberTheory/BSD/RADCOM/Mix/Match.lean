module
public import OAI.NumberTheory.BSD.RADCOM.Mix.Transfer
public import OAI.NumberTheory.BSD.RADCOM.Mix.Width
public import OAI.NumberTheory.BSD.RADCOM.Mix.EnergySpec
public import OAI.NumberTheory.BSD.RADCOM.C13.MatchDefs
import OAI.NumberTheory.BSD.RADCOM.HMat.DetBasic

/-! Mixed systems as input to matching. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet C13

variable {a : ℕ} {b : Frame a} {Q R : HMat ℕ}

lemma Frame.OK.matchFrame (hq : b.OK Q) (hr : b.OK R)
    (he : Q.onSet b.mark = R.onSet b.mark)
    (hem : b.mark = ∅ → Q = R) :
    Match.Frame b.mark b.aux (R-Q) where
  disjoint := hq.valid.disj
  color := hq.valid.color_axes
  width := hr.width.sub hq.width
  marker := by rw [HMat.onSet_sub, he, sub_self]
  markerless h := by rw [hem h, sub_self]

variable {T : Tower} {W : Coh} (M : Mix T W a) [W.Here] [M.Laws] [M.Energy]

lemma matchInput (hb : b.Valid) : Match.Input b.mark b.aux (M.pen b) where
  toEx := M.ex hb
  supp := M.supp hb
  dom := M.dom hb
  bun := M.all_bundle hb
  rank := by
    refine ⟨1, fun q h => ?_⟩
    rw [M.rank (hb.ok_diag.rat_smul h), ← Rat.cast_smul_eq_qsmul ℝ, HMat.smul_restr,
      HMat.restr_diagId, HMat.det_smul, HMat.det_one,
      abs_of_pos (by exact_mod_cast h)]
    simp

lemma matchesExists [T.Laws] [Match.Service]
    (sat : W.IsoSat W.place)
    (hq : b.OK Q) (hr : b.OK R) (he : Q.onSet b.mark = R.onSet b.mark)
    (hem : b.mark = ∅ → Q = R) (p : W.IsoSatParams) :
    ∃ f, Match.Matches b.mark b.aux (R-Q) W.place p (fun _ : Unit => M.pen b) f :=
  Match.Service.compare (hq.matchFrame hr he hem) W.extended sat p _
    (fun _ => M.matchInput hq.valid)

end OAI.NumberTheory.BSD.RADCOM.Mix
