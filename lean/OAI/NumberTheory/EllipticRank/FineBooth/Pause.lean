module

public import OAI.NumberTheory.EllipticRank.FineBooth.Stake

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze

namespace Film
open NSA Growth ScaleSeq Arena Square HX HX.Obj VF

set_option synthInstance.maxSize 4096
variable {z : Archive} [PlaceAPI]

private theorem force_fixed (s : Shift z) {x y : (V z).Pt} {X : Slate z}
    (h : Held x) (b : X.box amplitude)
    (better : stake x X y ≤ stake x (X.seg (s.pilot.move X) (1/2)) (y.seg (s.act y) (1/2))) :
    s.act y = y := by
  have w : 0 < weight := by rtrop
  have e : (s.act y).d x = y.d x := by simpa only [h s] using s.act.d y x
  have d := y.d_seg_sq (s.act y) x (t:=1/2) (by norm_num) (by norm_num)
  rw [e] at d
  unfold stake at better
  rw [Pt.d_comm x,Pt.d_comm x] at better
  symm
  rw [← Pt.d_eq_zero]
  cash [toll_mid b s]

def Fixed (X : Slate z) :=
  ∃ y, (V z).Projects X y ∧ Held y

theorem Minimizes.fixed {x : (V z).Pt} {X} (m : Minimizes x X) (h : Held x) : Fixed X := by
  obtain ⟨b,y,p,opt⟩ := m
  exact ⟨y,p,fun s => force_fixed s h b
    (opt _ (b.seg (b.move s.pilot) _) _ (p.seg (p.act s.pilot) (by rtrop)))⟩

theorem Fixed.ready {X : Slate z} (f : Fixed X) (b : X.box amplitude)
    (c : highCost z X ≤ z.main.G.res (Q 3000)) : VF.Ready z X := by
  obtain ⟨y,p,u⟩ := f
  refine ⟨b,c,?_⟩
  intro P ok ht a
  let s : Shift z := ⟨P,ok,ht,a⟩
  have k : y.leak s.pilot.hom y = 0 := by
    rw [Arena.Obj.leak_eq_owe _ (by rfl)]
    change (s.act y).owe y 0 = 0
    simp [u s]
  have h := (V z).reads_iff.mp (p.leak_left s.pilot.hom p rfl)
  rw [k,s.hom] at h
  change S.Tiny ((_ / z.High.unit).val - _) at h
  rw [z.unit_High] at h
  change (QS _).Tiny (X.leak (z.main.ver hiSlot s.mat) X).val
  rtrop only [h]
