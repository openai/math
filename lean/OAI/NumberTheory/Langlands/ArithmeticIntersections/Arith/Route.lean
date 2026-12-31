module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Voyage
public import OAI.NumberTheory.Langlands.ArithPort
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
import OAI.NumberTheory.Langlands.ArithPortBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimNeutral

/-! # Voyages through rank-one neutrals -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Filter
open scoped Ac

variable {I : Type} {U : UFrame I} {R S : Arith}
  (p : Passage U (fun _ => R) S)
  {A B : I → R.Bundle} {X Y : S.Bundle}

theorem bridge_exists_neutral_one (h : ∀ i, (A i).Neutral ∧ (A i).rank = 1) :
    ∃ X, Nonempty (Bridge p A X) :=
  ⟨_, ⟨p.bridge (UI.of_neutral
    ⟨1,Eventually.of_forall fun i => (h i).2.le⟩ (Eventually.of_forall fun i => (h i).1))⟩⟩

variable {p} (a : Bridge p A X) (b : Bridge p B Y)

include a in
theorem Bridge.unit_properties (h : ∀ i, (A i).Neutral ∧ (A i).rank = 1) :
    X.Neutral ∧ X.rank = 1 :=
  ⟨a.neutral (Eventually.of_forall fun i => (h i).1), tendsto_nhds_unique a.tendsto_rank
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (h i).2.symm))⟩

theorem exists_voyage {P : ∀ i, BPort (A i) (B i) → Prop}
    (ha : ∀ i, (A i).Neutral ∧ (A i).rank = 1)
    (hb : ∀ i, (B i).Neutral ∧ (B i).rank = 1)
    (h : ∀ᶠ i in U.f, ∃ r, P i r) : ∃ u, a.Voyage b P u := by
  let q i (D : R.Bundle) := ∃ e, P i (.mk D.inB e)
  obtain ⟨C,hc⟩ := Bridge.all_ae (P := q) (h.mono (by
    rintro i ⟨r,hr⟩
    obtain ⟨_,_,rfl⟩ := r.exists_mk
    exact ⟨_,_,hr⟩))
  have ht : ∀ᶠ i in U.f, (C i).Neutral ∧ (C i).rank = 1 := by
    filter_upwards [hc] with i hi
    obtain ⟨e,_⟩ := hi
    have pos : 0 < (A i).rank := (ha i).2.symm ▸ zero_lt_one
    refine ⟨Port.passive_neutral (ha i).1 pos (hb i).1 (R.obj.iso e), ?_⟩
    rw [Port.passive_rank (B := B i) (D := C i) pos (R.obj.iso e), (ha i).2, (hb i).2, div_one]
  have u : UI U C := UI.of_neutral ⟨1,ht.mono fun _ x => x.2.le⟩ (ht.mono fun _ x => x.1)
  exact Bridge.voyage (p.bridge u) a b hc

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
