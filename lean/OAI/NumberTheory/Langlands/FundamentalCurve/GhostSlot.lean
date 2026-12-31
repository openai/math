module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ghost
public import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.JetMap
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.JetSpectator
import OAI.NumberTheory.Langlands.FundamentalCurve.Slots.Grade
import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.LiftArrows
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion

/-!
# Transport clash vanishing back to tape slots
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

namespace Point

variable {R : Arith} (x : Point R)
    {X Y Z X' Y' Z' : R.C} {f : Mor X Y} {g : Mor X Z}
    {f' : Mor X' Y'} {g' : Mor X' Z'}

theorem clash_pull {i : Mor X X'} (hi : i.Epic)
    (hf : i.pull f'.ker = f.ker) (hg : i.pull g'.ker = g.ker) :
    x (f.clash g) = x (f'.clash g') := by
  unfold Mor.clash
  exact x.iso ((f.ker ⊔ g.ker).proj_epic.iso (hi.seq (f'.ker ⊔ g'.ker).proj_epic) (by
    rw [Sb.ker_proj, Mor.ker_seq, Sb.ker_proj, hi.pull_sup, hf, hg]))

theorem clash_square {i : Mor X X'} {j : Mor Y Y'} {k : Mor Z Z'}
    (hi : i.Epic) (hj : j.Monic) (hk : k.Monic)
    (hf : f ≫ₐ j = i ≫ₐ f') (hg : g ≫ₐ k = i ≫ₐ g') :
    x (f.clash g) = x (f'.clash g') :=
  x.clash_pull hi (by rw [← Mor.ker_seq, ← hf, hj.ker_seq])
    (by rw [← Mor.ker_seq, ← hg, hk.ker_seq])

end Point

namespace HStage.JetLaws

variable {R : Arith} [R.NeutralTensor] {W : WireClass R} {S : HStage R W}
    {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    {l : t.Label G} {s : Sample P G}
    {w : ℝ} {A E D : Profile G}

theorem clash_unit (h : S.JetLaws S l s) (x : Point S.H)
    (da : (S.slots l).GOK w A D) (de : (S.slots l).GOK w E D) :
    let U := (S.F.bundle (tUnit W.N)).obj
    x (((S.slots l).gres w 0 D 0 A).clash ((S.slots l).gres w 0 D 0 E)) =
    x (((S.jetRes S l s w 0 D 0 A).app U).clash ((S.jetRes S l s w 0 D 0 E).app U)) := by
  intro U
  let Y := tUnit W.N
  have xu : x U = 1 := by
    rw [x.probe.bundle, one_mul, S.rk_wire]
    exact R.rk_unit
  have v := h.slots.valid.toValid
  have hd := v.gzero da.right
  have cov {B} (db : (S.slots l).GOK w B D) :
      let b := v.gzero db.left
      (tLeft U).Covers
        ((h.hasJet hd).baseIso Y).iso.inv ((h.hasJet b).baseIso Y).iso.inv
        ((S.slots l).gres w 0 D 0 B) ((S.jetRes S l s w 0 D 0 B).app U) := by
    intro b
    exact covers_of_inv _ _ (h.res hd b le_rfl db.le Y)
  refine Eq.trans ?_ (x.iso ((cov da).clash (cov de) (S.H.exact_left U)))
  exact ((x.tensor ..).trans (by rw [xu, one_mul])).symm

theorem eval_clash (h : S.JetLaws S l s) (x : Point S.H)
    (da : (S.slots l).GOK w A D) (de : (S.slots l).GOK w E D)
    (n : W.OK (t.T w)) (hw : D.mass < w) (hl : l.HasSlots) :
    let U := (S.F.bundle (tUnit W.N)).obj
    x ((S.eval l w A n).clash (S.eval l w E n)) =
    x (((S.jetRes S l s w 0 D 0 A).app U).clash ((S.jetRes S l s w 0 D 0 E).app U)) := by
  have hw0 := D.mass_nonneg.trans hw.le
  have v := h.slots.valid.toValid
  have hd := v.gzero da.right
  refine Eq.trans ?_ (h.clash_unit x da de)
  symm
  refine Eq.trans (x.clash_square (v.inc_zero_isIso w D).epic
      (v.inc_zero_isIso w A).monic (v.inc_zero_isIso w E).monic
      (v.gres_inc hd (v.gzero da.left) le_rfl da.le)
      (v.gres_inc hd (v.gzero de.left) le_rfl de.le)) ?_
  symm
  exact x.clash_pull (h.slots.eval_epic hl da.right hw n)
    (by rw [← Mor.ker_seq, h.slots.eval_res hl da hw0])
    (by rw [← Mor.ker_seq, h.slots.eval_res hl de hw0])

end HStage.JetLaws

end OAI.NumberTheory.Langlands.FundamentalCurve
