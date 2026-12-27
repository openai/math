module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Audition
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.BoxOffice


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.P2.Tape
open SharedCat H

variable {A : Arith} {F : Level} {X Y Z : A.C}

variable [Shifts A] [H.Good A] {T : Tape A} [T.Good] [T.Detection] [Neutral X]

namespace Booth

variable {i : Booth A F} {x : Cut X} {U V : T.ChoirLine X} {M : Subobject X}

lemma OnStage.loss (h : i.OnStage T x U) (c : T.Core F x) (r : Rational x)
    (k : i.Cast V M) {b} (hb : i.d.cost ≤ b) :
    Tendsto (fun a => dirDist (T.Γ a x) (V a)) atTop (𝓝 (dirDist (U b) (V b))) := by
  rw [(h.cast c r).dir k hb]
  have lo := h.error.const_sub (dirDist (U i.d.cost) (V i.d.cost))
  rw [sub_zero] at lo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop i.d.cost] with a ha
    rw [← (h.cast c r).dir k ha, sub_le_iff_le_add']
    refine (dirDist_triangle ..).trans (add_le_add le_rfl ?_)
    rw [act, dirDist_sup, sup_of_le_left (k.lower ha), dirDist_of_le (k.lower ha), zero_add]
  · filter_upwards [eventually_ge_atTop i.d.cost] with a ha
    rw [← (h.cast c r).dir k ha]
    exact dirDist_mono (le_sup_left.trans (h.core ha)) le_rfl

lemma OnStage.exact (h : i.OnStage T x U) (c : T.Core F x) (r : Rational x) :
    i.ExactCast U (i.value x) where
  toCast := h.cast c r
  tight {a} ha := by
    refine le_antisymm ?_ ((h.cast c r).bound ha)
    have k := i.exact_base (X := X) T
    rw [value, colength_sup, ← k.tight ha, ← dirDist_add_dirDist le_top ((h.cast c r).lower ha)]
    have l := k.toCast.limit c r (h.loss c r k.toCast ha)
    linarith only [l]

lemma ExactCast.loss (k : i.ExactCast V M) (c : T.Core F x) (r : Rational x) :
    Tendsto (fun a => dirDist (T.Γ a x) (V a)) atTop (𝓝 (dgap (sat x) M)) := by
  obtain ⟨U,h⟩ := i.curtain c
  have z := h.loss c r k.toCast le_rfl
  rw [(h.exact c r).gap k le_rfl, value, dgap, sup_assoc, sup_of_le_right k.local_le] at z
  exact z

lemma ExactCast.close (k : i.ExactCast V M) (j : T.Judged F V M) (c : T.Core F x)
    (r : Rational x) (a) : T.deficit V M x a = 0 :=
  j.close k.toCast.full c r (k.loss c r) (Eventually.of_forall fun _ => le_rfl) a

end Booth

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
