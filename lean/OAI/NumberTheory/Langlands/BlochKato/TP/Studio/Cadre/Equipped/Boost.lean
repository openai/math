module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Plot

/-! # Splitting over pro boxes -/

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {D : Cadre K} {R : Rates K}

namespace Studio.Cadre.Equipped

variable (h : D.Equipped R) (u : Chords)
variable {i : ℕ} {a p : Pole K} {v d w : ℕ →₀ Pole K}
include h

lemma boost_compat (l : d ≤ v) :
    (D.chordTower u d).Compat (D.chordTower u v) (fun _ _ => D.boxRise _ d v) := by
  constructor
  intro m n im inu g x
  refine Subtype.ext ?_
  rw [h.box_rise l]
  exact congrArg (D.map (u.red g)) (h.box_rise l x)

lemma shear_compat (s : BoxSplit D.b i a p v d w) :
    (D.chordTower u v).Compat (D.chordTower u d) (fun _ _ => D.boxCut _ v d w) :=
  ⟨fun g x => (h.box_cut_nat s (u.red g) x).symm⟩

lemma boost_proj (l : d ≤ v) (m) [NeZero m] (x) :
    (D.chordTower u v).proj m (D.boost u d v x) =
    D.boxRise _ d v ((D.chordTower u d).proj m x) :=
  (h.boost_compat u l).proj_map m x

lemma shear_proj (s : BoxSplit D.b i a p v d w) (m) [NeZero m] (x) :
    (D.chordTower u d).proj m (D.shear u v d w x) =
    D.boxCut _ v d w ((D.chordTower u v).proj m x) :=
  (h.shear_compat u s).proj_map m x

lemma boost_val (l : d ≤ v) (m) [NeZero m] (x) :
    ((D.chordTower u v).proj m (D.boost u d v x)).val =
    ((D.chordTower u d).proj m x).val := by
  rw [h.boost_proj u l,h.box_rise l]

lemma boost_refl (x) : D.boost u d d x = x :=
  BellTower.ext _ fun m _ => Subtype.ext (h.boost_val u le_rfl m x)

lemma boost_trans (l : d ≤ v) (k : v ≤ w) (x) :
    D.boost u v w (D.boost u d v x) = D.boost u d w x := by
  refine BellTower.ext _ fun m _ => Subtype.ext ?_
  rw [h.boost_val u k,h.boost_val u l,h.boost_val u (l.trans k)]

variable (s : BoxSplit D.b i a p v d w)
include s

lemma shear_mem (m) [NeZero m] (x) :
    ((D.chordTower u v).proj m x).val - ((D.chordTower u d).proj m (D.shear u v d w x)).val ∈
      D.X (u.atM m) w := by
  rw [h.shear_proj u s]
  exact h.box_cut s _

lemma shear_add (x) :
    D.boost u d v (D.shear u v d w x) + D.boost u w v (D.shear u v w d x) = x := by
  refine BellTower.ext _ fun m _ => Subtype.ext ?_
  rw [_root_.map_add,Submodule.coe_add,h.boost_val u s.le,h.boost_val u s.symm.le,
    h.shear_proj u s,h.shear_proj u s.symm]
  exact h.box_cut_add s _

lemma shear_pair (x y) :
    D.shear u v d w (D.boost u d v x + D.boost u w v y) = x := by
  refine BellTower.ext _ fun m _ => ?_
  rw [h.shear_proj u s,h.box_cut_iff s,_root_.map_add,Submodule.coe_add,h.boost_val u s.le,
    h.boost_val u s.symm.le,add_sub_cancel_left]
  exact ((D.chordTower u w).proj m y).property

end Studio.Cadre.Equipped
end OAI.NumberTheory.Langlands.BlochKato.TP
