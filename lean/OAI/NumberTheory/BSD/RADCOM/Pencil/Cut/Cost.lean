module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.CostDefs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.MonoBin
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Slope
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Bundle
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntervalIntegral
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleSplit
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawTail

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet

variable {W : Coh} [W.Metric]

namespace Coh

variable {A B : W.C.Ob} {U V : W.G.Cut}

lemma Reg.put_post_le (x : W.Reg A U) (t) :
    (W.slope (W.post A U)).put t ≤ (W.slope A).put t := by
  rw [x.slope_post, slope, ← x.bundle.fullOn.seg]
  exact x.leftSeg.put_mono x.rightSeg t

lemma Reg.call_pre_le (x : W.Reg A U) (t) :
    (W.slope (W.pre A U)).call t ≤ (W.slope A).call t := by
  rw [x.slope_pre, slope, ← x.bundle.fullOn.seg]
  exact x.leftSeg.call_mono x.rightSeg t

lemma Bundle.d_le_call_zero (a : W.Bundle A) :
    W.d A ≤ (W.slope A).call 0 := by
  rw [← a.slope_moment, SLaw.moment_eq]
  exact sub_le_self _ (SLaw.put_nonneg _ _)

lemma Bundle.d_eq_call_zero (a : W.Bundle A) (hp : (W.slope A).put 0 = 0) :
    W.d A = (W.slope A).call 0 := by
  rw [← a.slope_moment, SLaw.moment_eq, hp, sub_zero]

lemma Reg.qdeg_le_call (x : W.Reg A U) :
    W.qdeg A U ≤ (W.slope (W.post A U)).call 0 :=
  x.d_post.ge.trans x.bundle_post.d_le_call_zero

lemma Reg.qdeg_eq_call (x : W.Reg A U) (hp : (W.slope A).put 0 = 0) :
    W.qdeg A U = (W.slope (W.post A U)).call 0 :=
  x.d_post.symm.trans (x.bundle_post.d_eq_call_zero
    (le_antisymm ((x.put_post_le _).trans hp.le) (SLaw.put_nonneg _ _)))

lemma Reg.qdeg_nonneg (x : W.Reg A U) (hp : (W.slope A).put 0 = 0) :
    0 ≤ W.qdeg A U := by
  rw [x.qdeg_eq_call hp]
  exact SLaw.call_nonneg _ _

lemma Reg.deg_le_d (x : W.Reg A U) (hp : (W.slope A).put 0 = 0) :
    W.deg A U ≤ W.d A :=
  sub_nonneg.mp (x.qdeg_nonneg hp)

lemma tailLE_expands {f g} (hf : W.Integral A B f) (hg : W.Integral A B g)
    (he : Expands (W.η.ob A) f g) :
    (W.slope A).TailLE (W.slope B) := by
  intro t
  rw [hf.left.slope_Ici, hf.right.slope_Ici]
  exact (he (Length.loc W.G) trivial (hf.left.hi_le_full t)).trans
    ((Length.loc W.G).mono trivial (sup_le (hf.map_hi t) (hg.map_hi t)))

lemma qdeg_le_expands [W.Strict] {f g} (hf : W.Integral A B f) (hg : W.Integral A B g)
    (x : W.Reg A U) (y : W.Reg B V) (mf : f.map U ≤ V) (mg : g.map U ≤ V)
    (he : Expands ((W.η.ob A).quot U) (f.quotMap U V) (g.quotMap U V))
    (hp : (W.slope B).put 0 = 0) :
    W.qdeg A U ≤ W.qdeg B V := by
  rw [← x.eta_post] at he
  rw [y.qdeg_eq_call hp]
  exact x.qdeg_le_call.trans
    ((tailLE_expands (hf.quotMap x y mf) (hg.quotMap x y mg) he).callLE _)

end Coh

lemma Sheet.Expands.quot_smaller {C : Sheet} [C.Coker] {A B D : C.Ob} {f g : C.Arr}
    {U V V' : C.Cut} (he : Expands D (f.quotMap U V) (g.quotMap U V))
    (hf : f :ₒ A ⟶ B) (hg : g :ₒ A ⟶ B) (le : V' ≤ V)
    (mf : f.map U ≤ V') (mg : g.map U ≤ V') :
    Expands D (f.quotMap U V') (g.quotMap U V') := by
  have mi : B.id.map V' ≤ V := by rw [Ob.map_id]; exact inf_le_left.trans le
  apply Expands.of_postcomp (h := B.id.quotMap V' V)
  rw [← Arr.quotMap_comp (by rw [hf.tgt]; wt) mf mi,
    ← Arr.quotMap_comp (by rw [hg.tgt]; wt) mg mi,
    Arr.id_comp hf.tgt, Arr.id_comp hg.tgt]
  exact he

namespace Pen

variable {T : Tower} {F : Pen T W.C} {X : HMat ℕ → W.G.Cut} {u v d : HMat ℕ}

omit [W.Metric] in
lemma RegCut.cutDeg_eq (x : F.RegCut X) (hu : u ∈ F.dom) :
    F.cutDeg X u = W.d ((F.pre X).obj u) :=
  (x hu).d_pre.symm

omit [W.Metric] in
lemma RegCut.qdeg_eq (x : F.RegCut X) (hu : u ∈ F.dom) :
    F.qdeg X u = W.d ((F.post X).obj u) :=
  (x hu).d_post.symm

namespace LexCut
variable (x : F.gen.LexCut X) (h : F.Separated) (r : F.RegCut X)
include x h r

/-- If a pencil carries a lex cut into a smaller target cut, and
the target bundle has nonnegative slopes, then source cost is at
most target cost with respect to the smaller cut. -/
lemma qdeg_le_of_pencil [W.Strict] [T.BasicLaws] (hu : u ∈ F.dom) (hv : v ∈ F.dom)
    (hd : (v-u).Step) {s t} (hp : T.Pencil (v-u) s t)
    {Y} (y : W.Reg (F.obj v) Y) (hy : Y ≤ X v)
    (ms : (F.gen.map u v s).map (X u) ≤ Y)
    (mt : (F.gen.map u v t).map (X u) ≤ Y)
    (hp0 : (W.slope (F.obj v)).put 0 = 0) :
    F.qdeg X u ≤ W.qdeg (F.obj v) Y := by
  have hi (s) : W.Integral (F.obj u) (F.obj v) (F.gen.map u v s) :=
    W.integral_eta (r.bun hu) (r.bun hv) (F.map_on ..)
  have hon := (h.width hv).sub (h.width hu)
  have e := (x.quot h.gen).expands hu hon.on hd hp
  rw [add_sub_cancel, quot_map, quot_map] at e
  exact W.qdeg_le_expands (hi s) (hi t) (r hu) y ms mt
    (e.quot_smaller (F.gen.map_on ..) (F.gen.map_on ..) hy ms mt) hp0

variable [Steps] [T.Laws]

lemma qdeg_le (hu : u ∈ F.dom) (hv : v ∈ F.dom) (le : u ≤ v)
    (hp : (W.slope (F.obj v)).put 0 = 0) :
    F.qdeg X u ≤ F.qdeg X v := by
  refine (r hu).qdeg_le_call.trans (le_trans ?_ ((r hv).qdeg_eq_call hp).ge)
  exact ((x.sat r).quot h).call_mono r.post 0 hu hv le

lemma both_le (hu : u ∈ F.dom) (hv : v ∈ F.dom) (le : u ≤ v)
    (eq : W.r (F.obj u) = W.r (F.obj v)) :
    F.cutDeg X u ≤ F.cutDeg X v ∧ F.qdeg X u ≤ F.qdeg X v := by
  have hp : (F.pre X).Separated := h.sub (x.sat r).toStable
  have hq : (F.post X).Separated := (x.sat r).quot h
  have sum (w) (hw : w ∈ F.dom) :
      W.r ((F.pre X).obj w) + W.r ((F.post X).obj w) = W.r (F.obj w) := by
    change W.r (W.pre _ _) + W.r (W.post _ _) = _
    rw [(r hw).r_pre, (r hw).r_post, add_sub_cancel]
  have eq' := (sum _ hu).trans (eq.trans (sum _ hv).symm)
  rw [r.cutDeg_eq hu, r.cutDeg_eq hv, r.qdeg_eq hu, r.qdeg_eq hv]
  refine ⟨hp.d_le r.pre hu hv le ?_, hq.d_le r.post hu hv le ?_⟩ <;>
    linarith only [eq', hp.r_mono hu hv le, hq.r_mono hu hv le]

/-- Compare two costs via a common upper bound. If the rank doesn't
grow from v to w and put at v vanishes, the loss is at most the increase
in ambient degree along that step. -/
lemma qdeg_bound {w} (hu : u ∈ F.dom) (hv : v ∈ F.dom) (hw : w ∈ F.dom)
    (lu : u ≤ w) (lv : v ≤ w) (eq : W.r (F.obj v) = W.r (F.obj w))
    (hp : (W.slope (F.obj v)).put 0 = 0) :
    F.qdeg X u ≤ F.qdeg X v + (W.d (F.obj w) - W.d (F.obj v)) := by
  have hp' := le_antisymm ((h.put_anti r.bun hv hw lv eq 0).trans hp.le) (SLaw.put_nonneg _ _)
  refine (x.qdeg_le h r hu hw lu hp').trans ?_
  change W.d _ - F.cutDeg X w ≤ W.d _ - F.cutDeg X v + _
  linarith only [(x.both_le h r hv hw lv eq).1]

end LexCut

end Pen
end OAI.NumberTheory.BSD.RADCOM
