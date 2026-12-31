module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Aim
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.SliceUL

/-!
# Compactness of frames
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script Grid Filter Topology

namespace Compact

variable [Serre.Available.{0}] {I : Type} (U : UFrame I)
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  {μ : Type} {A : Anch}
  {g : ∀ i, Grid (C i) (Context A μ)} (F : ∀ i, Frame (g i) 1)

include F
omit [Serre.Available] in
lemma ok (c) : (U.ranked C).ok (fun i => (g i).obj c) :=
  (U.ranked_ok ..).mpr ⟨_, .of_forall fun i => ((F i).rect.length c).le⟩

abbrev grid := ul (U.ranked C) g (ok U F)

abbrev Lim := SliceLimit (U.ranked C) g (ok U F)

lemma piece (c) : Lim U F (fun i => (g i).piece c) ((grid U F).piece c) := SliceLimit.piece ..

lemma rect : Rect (grid U F) 1 where
  length c := by
    rw [← rank_piece]
    apply tendsto_nhds_unique (piece U F c).rank
    exact tendsto_const_nhds.congr fun i => ((F i).rect.rank_piece c).symm
  inf := ul_meet _ _ _ (fun i => (F i).rect.inf)

lemma ex_box (z : Stamp μ) : ∃ T, Lim U F (fun i => (F i).box z) T :=
  SliceLimit.exists_of_bound _ _ _ _ (.of_forall fun i => (F i).bound z.1 z.2)

def box (z) := (ex_box U F z).choose

lemma box_lim (z) : Lim U F (fun i => (F i).box z) (box U F z) := (ex_box U F z).choose_spec

lemma term_lim (t : Term μ) :
    Lim U F (fun i => t.eval (F i).box) (t.eval (box U F)) := by
  induction t with
  | box => exact box_lim ..
  | bot => exact SliceLimit.bot ..
  | inf _ _ h k => exact h.inf k
  | sup _ _ h k => exact h.sup k

def frame : Frame (grid U F) 1 where
  rect := rect U F
  box := box U F
  empty p := (box_lim ..).eq (piece ..) (.of_forall fun i => (F i).empty p)
  anchor p t a := tendsto_nhds_unique ((box_lim U F _).inf (piece ..)).rank
    (tendsto_const_nhds.congr fun i => ((F i).anchor p t a).symm)
  obey h := (term_lim ..).le (term_lim ..) (.of_forall fun i => (F i).obey h)

lemma defect {S T} (l : Lim U F S T) (a) :
    Tendsto (fun i => (F i).rect.defect a (S i)) U.f (𝓝 ((rect U F).defect a T)) := by
  obtain ⟨c, h⟩ := l.bound
  have k : ∀ᶠ i in U.f, S i ≤ (g i).piece c.base.full :=
    h.mono fun i hi => hi.trans ((g i).piece_mono c.le_full)
  unfold Rect.defect
  rw [(rect U F).cut_eq_inf_piece a (l.le (piece ..) k)]
  refine l.rank.sub ((l.inf (piece ..)).rank.congr' ?_)
  filter_upwards [k] with i hi
  rw [(F i).rect.cut_eq_inf_piece _ hi]

end Compact
end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
