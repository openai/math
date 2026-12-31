module

public import OAI.Geometry.PlaneColoring.Pipes.Basic
public import Mathlib.Topology.MetricSpace.Perfect
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Continuum of candidate cuts

In the simultaneous interpolation of angles, an indicator of an open subset of ℝ can
jump from one to zero. We bound the number of candidate cuts for such a jump from
below.
-/

@[expose] public section

noncomputable section

open Set Filter _root_.Topology Cardinal

namespace OAI.Geometry.PlaneColoring.Pipes.Interpolation

def Left (u : Set ℝ) (x : ℝ) : Prop :=
  ∀ a < x, (Ioo a x ∩ u).Nonempty

def Right (u : Set ℝ) (x : ℝ) : Prop :=
  ∀ b > x, (Ioo x b ∩ u).Nonempty

def other (u : Set ℝ) : Set ℝ := interior uᶜ

def cuts (u : Set ℝ) : Set ℝ :=
  {x | Left u x ∧ Right (other u) x}

variable {u : Set ℝ} {x a b : ℝ}

private lemma cut_between (hu : IsOpen u) (ab : a < b) (ha : a ∈ u) (hb : b ∈ other u) :
    (Ioo a b ∩ cuts u).Nonempty := by
  let S := u ∩ Iio b
  have aS : a ∈ S := ⟨ha,ab⟩
  have ne : S.Nonempty := ⟨_,aS⟩
  have bound : b ∈ upperBounds S := fun _ h => (mem_Iio.mp h.2).le
  let x := sSup S
  have sup : IsLUB S x := isLUB_csSup ne ⟨_,bound⟩
  have n : x ∉ S := by
    intro hx
    obtain ⟨c,d,⟨cx,xd⟩,sub⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp ((hu.inter isOpen_Iio).mem_nhds hx)
    obtain ⟨z,xz,zd⟩ := exists_between xd
    exact xz.not_ge (sup.1 (sub ⟨cx.trans xz,zd⟩))
  have xc : x ∈ closure u := closure_mono inter_subset_left (sup.mem_closure ne)
  have bn : b ∉ closure u := by simpa [other, interior_compl] using hb
  have xb : x < b := (sup.2 bound).lt_of_ne (ne_of_mem_of_not_mem xc bn)
  refine ⟨x, ⟨(sup.1 aS).lt_of_ne (ne_of_mem_of_not_mem aS n),xb⟩, ?_, ?_⟩
  · intro c cx
    obtain ⟨y,hy,h⟩ := sup.exists_between' n cx
    exact ⟨y,h,hy.1⟩
  · intro c xc
    obtain ⟨y,xy,hy⟩ := exists_between (lt_min xc xb)
    have sub : Ioo x b ⊆ other u := by
      refine interior_maximal ?_ isOpen_Ioo
      exact fun z hz h => hz.1.not_ge (sup.1 ⟨h,hz.2⟩)
    exact ⟨y, ⟨xy,(lt_min_iff.mp hy).1⟩, sub ⟨xy,(lt_min_iff.mp hy).2⟩⟩

private lemma cuts_preperfect (hu : IsOpen u)
    (h : ∀ x ∈ Ioo a b, Left (other u) x ∨ Right u x) :
    Preperfect (Ioo a b ∩ cuts u) := by
  rw [preperfect_iff_nhds]
  rintro x ⟨hx,l,r⟩ v hv
  obtain ⟨c,d,⟨cx,xd⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem hv (isOpen_Ioo.mem_nhds hx))
  rcases h x hx with hl|hr
  · obtain ⟨i,⟨ci,ix⟩,hi⟩ := l c cx
    obtain ⟨j,⟨ij,jx⟩,hj⟩ := hl i ix
    obtain ⟨y,⟨iy,yj⟩,hy⟩ := cut_between hu ij hi hj
    have yx := yj.trans jx
    have s := sub ⟨ci.trans iy,yx.trans xd⟩
    exact ⟨y,⟨s.1,s.2,hy⟩,yx.ne⟩
  · obtain ⟨j,⟨xj,jd⟩,hj⟩ := r d xd
    obtain ⟨i,⟨xi,ij⟩,hi⟩ := hr j xj
    obtain ⟨y,⟨iy,yj⟩,hy⟩ := cut_between hu ij hi hj
    have xy := xi.trans iy
    have s := sub ⟨cx.trans xy,yj.trans jd⟩
    exact ⟨y,⟨s.1,s.2,hy⟩,xy.ne'⟩

/-- A nonempty preperfect S in ℝ has closure of cardinality continuum;
and if S includes its bilateral limit points, then it itself has this cardinality. -/
private lemma continuum_of_dense {S : Set ℝ} (ne : S.Nonempty) (perf : Preperfect S)
    (both : ∀ x, Left S x → Right S x → x ∈ S) : 𝔠 ≤ #S := by
  have size : 𝔠 ≤ #(closure S) := by
    obtain ⟨f,sub,-,inj⟩ := perf.perfect_closure.exists_nat_bool_injection ne.closure
    let g (a : ℕ → Bool) : closure S := ⟨f a, sub ⟨_, rfl⟩⟩
    have hinj : Function.Injective g := fun _ _ h => inj (congrArg Subtype.val h)
    simpa [mk_arrow] using mk_le_of_injective hinj
  have count : (closure S \ S).Countable := by
    refine ((countable_setOfPred_isolated_left_within (s := closure S)).union
      (countable_setOfPred_isolated_right_within (s := closure S))).mono ?_
    rintro x ⟨hx,n⟩
    by_cases l : 𝓝[closure S ∩ Iio x] x = ⊥
    · exact .inl ⟨hx,l⟩
    by_cases r : 𝓝[closure S ∩ Ioi x] x = ⊥
    · exact .inr ⟨hx,r⟩
    exfalso
    apply n
    apply both
    · have : (𝓝[closure S ∩ Iio x] x).NeBot := ⟨l⟩
      intro c cx
      obtain ⟨y,cy,hy,yx⟩ := nonempty_of_mem (f := 𝓝[closure S ∩ Iio x] x)
        (inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds cx)) self_mem_nhdsWithin)
      exact mem_closure_iff.mp hy _ isOpen_Ioo ⟨cy,yx⟩
    · have : (𝓝[closure S ∩ Ioi x] x).NeBot := ⟨r⟩
      intro c xc
      obtain ⟨y,yc,hy,xy⟩ := nonempty_of_mem (f := 𝓝[closure S ∩ Ioi x] x)
        (inter_mem (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds xc)) self_mem_nhdsWithin)
      exact mem_closure_iff.mp hy _ isOpen_Ioo ⟨xy,yc⟩
  rw [← mk_sdiff_add_mk (subset_closure (s := S))] at size
  by_contra! lt
  have : Countable ↑(closure S \ S) := count
  exact size.not_gt (Cardinal.add_lt_of_lt aleph0_lt_continuum.le
    (mk_le_aleph0.trans_lt aleph0_lt_continuum) lt)

private lemma cuts_both (x : ℝ) (l : Left (Ioo a b ∩ cuts u) x) (r : Right (Ioo a b ∩ cuts u) x) :
    x ∈ Ioo a b ∩ cuts u := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨i,⟨_,ix⟩,⟨ai,_⟩,_⟩ := l _ (sub_one_lt x)
    obtain ⟨j,⟨xj,_⟩,⟨_,jb⟩,_⟩ := r _ (lt_add_one x)
    exact ⟨ai.trans ix,xj.trans jb⟩
  · intro c cx
    obtain ⟨y,⟨cy,yx⟩,_,ly,_⟩ := l c cx
    obtain ⟨z,⟨cz,zy⟩,hz⟩ := ly c cy
    exact ⟨z,⟨cz,zy.trans yx⟩,hz⟩
  · intro c xc
    obtain ⟨y,⟨xy,yc⟩,_,_,ry⟩ := r c xc
    obtain ⟨z,⟨yz,zc⟩,hz⟩ := ry c yc
    exact ⟨z,⟨xy.trans yz,zc⟩,hz⟩

def phases (u : Set ℝ) (a b : ℝ) : Set Phase :=
  (fun x : ℝ => (x : Phase)) '' (Ioo a b ∩ cuts u)

/-- If the jump could be missed by left and right generic samples,
there is a continuum of opportunities for the jump. -/
lemma phases_large (hu : IsOpen u) (ab : a < b) (l : Right u a) (r : Left (other u) b)
    (h : ∀ x ∈ Ioo a b, Left (other u) x ∨ Right u x) :
    𝔠 ≤ #(phases u a b) := by
  obtain ⟨i,⟨ai,ib⟩,hi⟩ := l b ab
  obtain ⟨j,⟨ij,jb⟩,hj⟩ := r i ib
  obtain ⟨x,⟨ix,xj⟩,hx⟩ := cut_between hu ij hi hj
  let c := max a (x - 1/2)
  let d := min b (x + 1/2)
  have sub : Ioo c d ⊆ Ioo a b := Ioo_subset_Ioo (le_max_left ..) (min_le_left ..)
  have d1 : d ≤ c + 1 := by
    have : x - 1/2 ≤ c := le_max_right ..
    exact (show d ≤ x + 1/2 from min_le_right ..).trans (by linarith)
  have xd : x ∈ Ioo c d :=
    ⟨max_lt (ai.trans ix) (by linarith), lt_min (xj.trans jb) (by linarith)⟩
  let S := Ioo c d ∩ cuts u
  have size : 𝔠 ≤ #S := continuum_of_dense ⟨x,xd,hx⟩
    (cuts_preperfect hu (fun y hy => h y (sub hy))) cuts_both
  have short : S ⊆ Ico c (c+1) := fun y hy => ⟨hy.1.1.le, hy.1.2.trans_le d1⟩
  have inj : InjOn (fun y : ℝ => (y : Phase)) S := fun _ hy _ hz =>
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (short hy) (short hz)).mp
  rw [← mk_image_eq_of_injOn _ _ inj] at size
  exact size.trans (mk_le_mk_of_subset (image_mono (inter_subset_inter_left _ sub)))

end OAI.Geometry.PlaneColoring.Pipes.Interpolation
