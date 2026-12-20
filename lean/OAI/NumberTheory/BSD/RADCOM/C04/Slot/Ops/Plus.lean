module
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.RFDefs
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.LawMap
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cross
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Joint
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Local
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Rank
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Sharp
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Plus
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.RedPlus
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Semi
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Grid
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Plus

/-!
# Restrictions: sums and zero
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

open Arr Coh

theorem Arr.Iso.copair_plus {C : Sheet} {f g f' g' : C.Arr}
    (h : (f.copair g).Iso) (h' : (f'.copair g').Iso)
    (t : f.tgt = g.tgt) (t' : f'.tgt = g'.tgt) :
    ((f ⊞ f').copair (g ⊞ g')).Iso := by
  let a := Stack.pair f.src g.src
  let b := Stack.pair f'.src g'.src
  let s := Stack.pair (f.src ⊞ f'.src) (g.src ⊞ g'.src)
  have e : s.part = (a.pointPlus b).part := funext (by rintro (_|_) <;> rfl)
  have eq : (f ⊞ f').copair (g ⊞ g') =
      (f.copair g ⊞ f'.copair g') ⊚ s.compare (a.pointPlus b) := by
    refine s.inc_ext (X := f.tgt ⊞ f'.tgt) (by wt) (by wt) fun i ↦ ?_
    rw [comp_assoc, s.compare_inc _ e, Stack.pointPlus_inc]
    rwₒ [plus_comp_plus]
    cases i <;> simp [s, a, b, t, t']
  rw [eq]
  exact (h.plus h').comp (s.iso_compare _ e) (by wt)

namespace Table

variable {W : Coh}

theorem mult_plus (X Y : W.C.Radial) : (X ⊞ Y).mult = X.mult + Y.mult := W.r_plus ..

theorem ρ_plus (F G : W.C.RF) : (F ⊞ G).ρ = F.ρ + G.ρ := W.r_plus ..

variable {P : GoodSet} {F G : W.C.RF} {K : ℝ}

theorem Bound.plus (f : F.Bound K) (g : G.Bound K) : (F ⊞ G).Bound K := by
  intro B w
  rw [S_plus, W.d_plus, ρ_plus, add_mul, add_mul]
  exact add_le_add (f B w) (g B w)

theorem Bound.zero (K : ℝ) : (0 : W.C.RF).Bound K := by
  intro B w
  rw [ρ_zero, zero_mul, zero_mul]
  exact W.d_zero.le

theorem IsTape.plus {X Y : W.C.Radial} (x : X.IsTape P) (y : Y.IsTape P) :
    (X ⊞ Y).IsTape P where
  toRadialLaws := x.toRadialLaws.plus y.toRadialLaws
  neutral w := (x.neutral w).plus (y.neutral w)
  rank w := by
    change W.r (X.obj w ⊞ Y.obj w) = _
    rw [W.r_plus, x.rank, y.rank, mult_plus, add_mul]
  two hp hq ne _ _ hu hv :=
    (x.two hp hq ne hu hv).copair_plus (y.two hp hq ne hu hv) (by wt) (by wt)

variable [W.Here]

theorem BaseRF.plus (f : F.BaseRF P) (g : G.BaseRF P) : (F ⊞ G).BaseRF P where
  toRFLaws := f.toRFLaws.plus g.toRFLaws
  tape := f.tape.plus g.tape
  bundle_S B w := (f.bundle_S B w).plus (g.bundle_S B w)
  rank_S B w := by rw [S_plus, W.r_plus, f.rank_S, g.rank_S, ρ_plus, add_mul]
  period := by
    intro p hp t ι _ A part
    let w := t * logPrime p
    let s := (F.slots A w).pointPlus (G.slots A w)
    let s' := (F ⊞ G).slots A w
    have eq : (F ⊞ G).joint A w = s.compare s' ⊚ (F.joint A w ⊞ G.joint A w) := by
      refine s'.pr_ext (X := F.T w ⊞ G.T w) (by wt) (by wt) fun i ↦ ?_
      rw [← comp_assoc, s.pr_compare s' rfl]
      unfold s s'
      rwₒ [(f.valid.plus g.valid).pr_joint, Stack.pointPlus_pr, plus_comp_plus,
        f.valid.pr_joint, g.valid.pr_joint, eval_plus]
    rw [eq]
    exact Place.LocalIso.comp (.of_iso _ (s.iso_compare s' rfl))
      ((f.period hp part).plus (g.period hp part)) (by wt)

theorem BaseRF.defect_plus (f : F.BaseRF P) (g : G.BaseRF P) (B : Box) (w : ℝ) :
    (F ⊞ G).defect B w = F.defect B w + G.defect B w := by
  unfold defect evalKer
  rw [S_plus, W.d_plus, T_plus, eval_plus, W.η.arr_plusT, ker_plus,
    (W.η.arr_on (f.valid.eval B w)).src, (W.η.arr_on (g.valid.eval B w)).src,
    ((f.bundle_T w).reg_ker (f.valid.eval B w).src).deg_box
      ((g.bundle_T w).reg_ker (g.valid.eval B w).src)]
  abel

theorem PeriodRF.plus (f : F.PeriodRF P) (g : G.PeriodRF P) : (F ⊞ G).PeriodRF P where
  toBaseRF := f.toBaseRF.plus g.toBaseRF
  other B _ _ hp hq ne _ _ hu := (f.other B hp hq ne hu).plus (g.other B hp hq ne hu)

theorem SharpRF.plus (f : F.SharpRF P) (g : G.SharpRF P) : (F ⊞ G).SharpRF P where
  toPeriodRF := f.toPeriodRF.plus g.toPeriodRF
  sharp B _ hp _ _ hu := (f.sharp B hp hu).plus (g.sharp B hp hu)

variable {p : Nat.Primes} {d : ℝ} {B A : Box}

theorem IsCross.plus {m n} (hm : F.IsCross p d B A m) (hn : G.IsCross p d B A n)
    (f : F.BaseRF P) (g : G.BaseRF P) :
    (F ⊞ G).IsCross p d B A (fun w ↦ m w ⊞ n w) where
  on w := by
    rwₒ [S_plus, S_plus, (W.place p).red_plus, (W.place p).red_plus]
    exact (hm.on w).plus (hn.on w)
  eval w := by
    have := hm.on w
    have := hn.on w
    rwₒ [eval_plus, eval_plus, (W.place p).redArr_plus, (W.place p).redArr_plus,
      plus_comp_plus, hm.eval, hn.eval]
  rad q u v := by
    have := hm.on u
    have := hm.on v
    have := hn.on u
    have := hn.on v
    rwₒ [slot_plus, slot_plus, rad_plus, rad_plus, (W.place p).redArr_plus, (W.place p).redArr_plus,
      plus_comp_plus, plus_comp_plus, hm.rad, hn.rad]

theorem WeakRF.plus (f : F.WeakRF P) (g : G.WeakRF P) : (F ⊞ G).WeakRF P where
  toSharpRF := f.toSharpRF.plus g.toSharpRF
  bound := by
    obtain ⟨a,ha⟩ := f.bound
    obtain ⟨b,hb⟩ := g.bound
    exact ⟨max a b, (ha.mono (le_max_left ..)).plus (hb.mono (le_max_right ..))⟩
  crossing hp _ hd _ _ align :=
    Filter.Eventually.of_forall ((f.isCross hp hd align.cross).plus (g.isCross hp hd align.cross)
      f.toBaseRF g.toBaseRF).ker

theorem WeakRF.cross_plus (f : F.WeakRF P) (g : G.WeakRF P)
    (hp : p ∈ P) (hd : 0 ≤ d) (x : Box.Cross p d B A) (w : ℝ) :
    (F ⊞ G).cross p d B A w = F.cross p d B A w ⊞ G.cross p d B A w :=
  congrFun ((f.plus g).cross_unique hp hd
    ((f.isCross hp hd x).plus (g.isCross hp hd x) f.toBaseRF g.toBaseRF)) w

theorem IsRF.plus (f : F.IsRF P) (g : G.IsRF P) : (F ⊞ G).IsRF P where
  toWeakRF := f.toWeakRF.plus g.toWeakRF
  full B := by
    rw [funext (f.defect_plus g.toBaseRF B)]
    simpa only [add_zero] using (f.full B).add (g.full B)

private theorem triv {C : Sheet} {a : C.Arr}
    (s : a.src.full = ⊥) (t : a.tgt.full = ⊥) : a.Iso :=
  ⟨le_bot_iff.mp (a.ker_le_full.trans s.le),
    le_antisymm a.im_le_full (t.le.trans bot_le)⟩

omit [W.Here] in
theorem IsTape.zero (P : GoodSet) : (0 : W.C.Radial).IsTape P where
  toRadialLaws := .zero P
  neutral _ := W.neutral_zero
  rank _ := by rw [mult_zero, zero_mul]; exact W.r_zero
  two _ _ _ _ _ _ _ := by
    refine triv ?_ Ob.full_zero
    change ((0 : W.C.Ob) ⊞ 0).full = ⊥
    rw [← Ob.box_full_full, Ob.full_zero, Ob.box_bot_bot]

theorem BaseRF.zero (P : GoodSet) : (0 : W.C.RF).BaseRF P where
  toRFLaws := .zero P
  tape := IsTape.zero P
  bundle_S _ _ := W.bundle_zero
  rank_S _ _ := by rw [ρ_zero, zero_mul]; exact W.r_zero
  period := by
    intro p _ t ι _ A _
    refine Place.LocalIso.of_iso _ (triv Ob.full_zero ?_)
    let s := (0 : W.C.RF).slots A (t * logPrime p)
    change s.total.full = ⊥
    have e : (fun i ↦ (s.part i).full) = fun _ ↦ ⊥ := funext fun _ ↦ Ob.full_zero
    rw [← s.box_full, e, s.box_bot]

theorem PeriodRF.zero (P : GoodSet) : (0 : W.C.RF).PeriodRF P where
  toBaseRF := .zero P
  other _ _ _ _ _ _ _ _ _ := Place.LocalIso.of_iso _ (triv Ob.full_zero Ob.full_zero)

theorem SharpRF.zero (P : GoodSet) : (0 : W.C.RF).SharpRF P where
  toPeriodRF := .zero P
  sharp B p _ _ _ hu :=
    ⟨.of_iso ⟨rfl, rfl⟩ W.bundle_zero (triv Ob.full_zero Ob.full_zero),
      B.lowDepth_nonneg .., B.lowDepth_le_highDepth _ (sub_nonneg.mpr hu),
      (im_le_full _).trans (Ob.full_zero.le.trans bot_le),
      ((W.place p).power_le ..).trans (Ob.full_zero.le.trans bot_le)⟩

theorem WeakRF.zero (P : GoodSet) : (0 : W.C.RF).WeakRF P where
  toSharpRF := .zero P
  bound := ⟨0, .zero _⟩
  crossing _ _ _ _ _ _ := Filter.Eventually.of_forall fun _ ↦ le_rfl

theorem defect_zero (B : Box) (w : ℝ) : (0 : W.C.RF).defect B w = 0 := by
  have e : (0 : W.C.RF).evalKer B w = ⊥ := by
    apply le_bot_iff.mp
    refine (ker_le_full _).trans ?_
    rw [W.η.src_arr]
    change (W.η.ob 0).full ≤ ⊥
    rw [W.η.ob_zero, Ob.full_zero]
  change W.d 0 + W.deg 0 _ = _
  rw [e, W.bundle_zero.deg_bot, W.d_zero, add_zero]

theorem IsRF.zero (P : GoodSet) : (0 : W.C.RF).IsRF P where
  toWeakRF := .zero P
  full B := by rw [funext (defect_zero B)]; exact tendsto_const_nhds

end Table
end OAI.NumberTheory.BSD.RADCOM.Sheet
