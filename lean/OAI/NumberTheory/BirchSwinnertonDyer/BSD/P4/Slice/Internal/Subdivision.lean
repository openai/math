module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice.Face
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Rename

/-!
# Proof: sector actions imply subdivision
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice.Internal

open P3.Stars CategoryTheory Limits
universe v u

variable {ι : Type} {p : Aster ι Unit → Prop}
variable {C : Type u} [Category.{v} C]

section pullback

variable [Preadditive C] {X : Slice p C} (l : X.Laws)
variable {a b c d : Test p} {s : Set (ι → ℝ)}
include l

private lemma patch (f : a.Clip b s) (g : a ≤ c)
    (h : b ≤ d) (k : c.Clip d s)
    {Z : C} {x : Z ⟶ X.obj b} {y : Z ⟶ X.obj c}
    (w : x ≫ X.arr h = y ≫ X.arr k.le) :
    ∃ z, z ≫ X.arr f.le = x ≫ X.cut b s ∧
      z ≫ X.arr g = y ≫ X.cut c s := by
  let z := x ≫ X.inv f ≫ X.cut a s
  have fixed : z ≫ X.cut a s = z := by
    unfold z; rw [Category.assoc,Category.assoc,l.cut_idem f.sector]
  have left : z ≫ X.arr f.le = x ≫ X.cut b s := by
    unfold z
    rw [Category.assoc,Category.assoc,l.cut_arr f.le f.sector,
      l.inv_arr_assoc,l.cut_idem f.sector']
  refine ⟨z,left,l.arr_ext k ?_ ?_ ?_⟩
  · rw [Category.assoc,l.arr_cut g f.sector,← Category.assoc,fixed]
  · rw [Category.assoc,l.cut_idem k.sector]
  · rw [Category.assoc,l.arr_arr,l.arr_trans f.le h,← Category.assoc,left,
      Category.assoc,l.cut_arr h f.sector',← Category.assoc,w,
      Category.assoc,l.arr_cut k.le k.sector,← Category.assoc]

private lemma cut_square (f : a.Clip b s) (g : a.Clip c sᶜ)
    (h : b.Clip d sᶜ) (k : c.Clip d s) :
    IsPullback (X.arr f.le) (X.arr g.le) (X.arr h.le) (X.arr k.le) := by
  apply IsPullback.mk'
  · rw [l.arr_arr,l.arr_arr]
  · intro Z x y wf wg
    refine l.cut_ext f.sector ?_ ?_
    · rw [← l.arr_inv f,← Category.assoc,wf,Category.assoc]
    · rw [← l.arr_inv g,← Category.assoc,wg,Category.assoc]
  · intro Z x y w
    obtain ⟨u,u₁,u₂⟩ := patch l f g.le h.le k w
    obtain ⟨v,v₂,v₁⟩ := patch l g f.le k.le h w.symm
    refine ⟨u+v,?_,?_⟩
    · rw [Preadditive.add_comp,u₁,v₁,← Preadditive.comp_add,
        l.cut_compl f.sector',add_sub_cancel,Category.comp_id]
    · rw [Preadditive.add_comp,u₂,v₂,← Preadditive.comp_add,
        l.cut_compl k.sector,add_sub_cancel,Category.comp_id]

end pullback

private lemma split_sector (c : BinaryCut ι Unit) :
    ∃ s, IsSector c.parent.face s ∧
      (∀ t ∈ s, c.v () (t c.i - t c.parent.root) ≤ c.u () (t c.i - t c.parent.root)) ∧
      (∀ t ∈ sᶜ, c.u () (t c.i - t c.parent.root) ≤ c.v () (t c.i - t c.parent.root)) := by
  let U := {y | c.v () y < c.u () y}
  have hU : TotallyBounded U :=
    (IsCompact.totallyBounded (c.u ()).compact).subset
      (fun y hy => subset_tsupport _ (((c.v ()).nonneg y).trans_lt hy).ne')
  obtain ⟨d,pos,sep⟩ := c.sep
  obtain ⟨A,hA,fin,cov⟩ := Metric.finite_approx_of_totallyBounded hU d pos
  refine ⟨⋃ y ∈ A, {t | t c.i - t c.parent.root ∈ Metric.ball y d},?_,?_,?_⟩
  · rw [← fin.coe_toFinset]
    simp only [Finset.mem_coe,Real.ball_eq_Ioo]
    exact IsSector.biUnion (fun _ _ => .Ioo c.leaf.1 c.parent.root_mem _ _)
  · intro t ht
    obtain ⟨y,hy,h⟩ := Set.mem_iUnion₂.mp ht
    change t c.i - t c.parent.root ∈ Metric.ball y d at h
    rw [Metric.mem_ball,Real.dist_eq] at h
    exact le_of_not_gt (fun lt => h.not_ge (sep _ _ _ lt (hA hy)))
  · intro t ht
    refine le_of_not_gt fun gt => ht ?_
    obtain ⟨y,hy,h⟩ := Set.mem_iUnion₂.mp (cov gt)
    exact Set.mem_iUnion₂.mpr ⟨y,hy,h⟩

private lemma clip_one {A B : Aster ι Unit} {ha : p A} {hb : p B}
    {i : ι} {s : Set (ι → ℝ)}
    (hf : A.face = B.face) (hr : A.root = B.root) (hs : IsSector A.face s)
    (away : ∀ j ≠ i, B.wind j = A.wind j)
    (h : B.wind i ≤ A.wind i)
    (same : ∀ t ∈ s, B.wind i () (t i - t A.root) = A.wind i () (t i - t A.root)) :
    Test.Clip (p := p) ⟨A,ha⟩ ⟨B,hb⟩ s where
  sub := hf.le
  center := hr
  wind j _ := by
    by_cases eq : j = i
    · subst j; exact h ()
    · exact le_of_eq (congrFun (away j eq) ())
  face := hf
  sector := hs
  plateau t ht j _ := by
    change B.wind j () _ = A.wind j () _
    by_cases eq : j = i
    · subst j; exact same t ht
    · rw [away j eq]

theorem subdivision [Preadditive C] {X : Slice p C} (l : X.Laws) :
    Subdivision l.system where
  empty a ha := l.isZero (a := a) (by
    refine Set.eq_empty_of_forall_notMem ?_
    intro t ht
    obtain ⟨x,hx,-⟩ := (a.val.positive_iff (t := t) (g := fun _ => ())).mp ht
    rw [ha] at hx; exact hx)
  pullback c hc := by
    obtain ⟨s,hs,hL,hR⟩ := split_sector c
    refine cut_square l (s := s)
      (a := ⟨_,hc.parent⟩) (b := ⟨_,hc.left⟩)
      (c := ⟨_,hc.right⟩) (d := ⟨_,hc.meet⟩) ?_ ?_ ?_ ?_
    · refine clip_one (i := c.i) rfl rfl hs
        (fun _ ne => c.parent.setWind_wind_of_ne ne _) ?_ ?_
      · rw [BinaryCut.left,Aster.setWind_wind_self]; exact c.u_le
      · intro t ht
        rw [BinaryCut.left,Aster.setWind_wind_self,c.hi,max_eq_left (hL t ht)]
    · refine clip_one (i := c.i) rfl rfl hs.compl
        (fun _ ne => c.parent.setWind_wind_of_ne ne _) ?_ ?_
      · rw [BinaryCut.right,Aster.setWind_wind_self]; exact c.v_le
      · intro t ht
        rw [BinaryCut.right,Aster.setWind_wind_self,c.hi,max_eq_right (hR t ht)]
    · refine clip_one (i := c.i) rfl rfl hs.compl ?_ ?_ ?_
      · intro j ne
        rw [BinaryCut.meet,BinaryCut.left,Aster.setWind_wind_of_ne _ ne,
          Aster.setWind_wind_of_ne _ ne]
      · rw [BinaryCut.meet,BinaryCut.left,Aster.setWind_wind_self,Aster.setWind_wind_self]
        exact c.both_u
      · intro t ht
        rw [BinaryCut.meet,BinaryCut.left,Aster.setWind_wind_self,Aster.setWind_wind_self,c.lo]
        exact min_eq_left (hR t ht)
    · refine clip_one (i := c.i) rfl rfl hs ?_ ?_ ?_
      · intro j ne
        rw [BinaryCut.meet,BinaryCut.right,Aster.setWind_wind_of_ne _ ne,
          Aster.setWind_wind_of_ne _ ne]
      · rw [BinaryCut.meet,BinaryCut.right,Aster.setWind_wind_self,Aster.setWind_wind_self]
        exact c.both_v
      · intro t ht
        rw [BinaryCut.meet,BinaryCut.right,Aster.setWind_wind_self,Aster.setWind_wind_self,c.lo]
        exact min_eq_right (hL t ht)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice.Internal
