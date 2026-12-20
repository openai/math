module

public import OAI.NumberTheory.ShaFiniteness.Direct.Restr
import OAI.NumberTheory.ShaFiniteness.Flags.CutAdd

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

universe u
variable {L : Type u} [RankLat L] (C : L)

variable [FlagTheory.{u}]

theorem restr_ind (U : Obj (F L)) :
    restr C (ind U) = ind (meetSub C U) := (push_meetSub C).push_ind U

theorem restr_inf (f g : F L) : restr C (f ⊓ g) = restr C f ⊓ restr C g := by
  apply cut_ext
  intro t
  rw [cut_restr, cut_inf, cut_inf, cut_restr, cut_restr]
  refine Subtype.ext (show C ⊓ (cut f t ⊓ cut g t) = (C ⊓ cut f t) ⊓ (C ⊓ cut g t) from ?_)
  rw [inf_inf_inf_comm, inf_idem]

theorem restr_gap (f g : F L) : gap (restr C f) (restr C g) ≤ gap f g := by
  simpa only [one_mul] using!
    ((push_meetSub C).gap_push_le (Y := F (Set.Iic C)) f g)

theorem lipschitz_restr : LipschitzWith 1 (restr C) := by
  simpa only [Real.sqrt_one, Real.toNNReal_one] using!
    ((push_meetSub C).lipschitz_push (X := F L) (Y := F (Set.Iic C)))

theorem len_restr (f : F L) : len (restr C f) = pair (ind C) f := by
  rw [pair_comm, ← integral_layer_pair, len_eq_cut]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with t
  simp only [layer, pair_ind, top_inf_eq, tailLen, cut_restr]
  rw [inf_comm (cut f t)]
  rfl

/-- Restriction is super-additive. -/
theorem cadd_restr_le (f g : F L) :
    cadd (restr C f) (restr C g) ≤ restr C (cadd f g) := by
  rw [le_iff_cut]
  refine fun t => le_cut_of_forall_lt fun s h => (cut_cadd_le _ _ h).trans (iSup_le fun a => ?_)
  rw [cut_restr, cut_restr, cut_restr]
  change (C ⊓ cut f a) ⊓ (C ⊓ cut g (s - a)) ≤ C ⊓ cut (cadd f g) s
  rw [inf_inf_inf_comm, inf_idem]
  exact inf_le_inf_left _ (by simpa using inf_le_cut_cadd f g a (s - a))

end OAI.NumberTheory.BSD.RADCOM
