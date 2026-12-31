module

public import OAI.NumberTheory.Langlands.AG.MassPush
import OAI.NumberTheory.Langlands.AG.PointEq

/-! Local degree after proper pushforward. -/

public section
namespace OAI.NumberTheory.Langlands.AG
open CategoryTheory Space Set

private lemma fst_inj {k : Type} [Field k] {X Z : Space k} (g : X ⟶ Z) (c : pt k ⟶ Z) :
    Function.Injective (ptMap (pb.fst g c)) := by
  have : Mono (pb.fst g c) :=
    ⟨fun _ _ h => (pb.isPullback g c).hom_ext h (Subsingleton.elim ..)⟩
  exact injective_ptMap _

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  [ChowModelAPI k] [CycleAPI k] [FlatBasic k]
  {X Y Z : Space k} [Good X] [Good Y] [Good Z]

omit [CycleAPI k] [FlatBasic k] in
private lemma localDegree_pb {b : CH Z} {n} (hb : Duality b n)
    (g : X ⟶ Z) (c : pt k ⟶ Z) (x : pt k ⟶ X) (hx : x ≫ g = c)
    (a : CH X) (z : (pb g c).Pt) (hz : ptMap (pb.fst g c) z = bpt x) :
    localDegree g x a b =
      massAt z ((Op.fromClass b c (ptClass k)).act (pb.isPullback g c).flip a) := by
  subst c
  have h : z = bpt (fiberBpt g x) := by
    apply fst_inj
    rw [hz,← bpt_comp]
    rfl
  rw [localDegree_act hb,h]

universe u

lemma localDegree_push {f : X ⟶ Y} (hf : BProper f) {g : Y ⟶ Z}
    {y : pt k ⟶ Y} (hy : IsolatedAt g y)
    {ι : Type u} [Fintype ι] (x : ι → (pt k ⟶ X))
    (hx : ∀ i, x i ≫ f = y) (hi : Function.Injective (bpt ∘ x))
    (hs : ptMap f ⁻¹' {bpt y} = range (bpt ∘ x))
    (a : CH X) {b : CH Z} {n} (hb : Duality b n) :
    localDegree g y (push f a) b = ∑ i, localDegree (f ≫ g) (x i) a b := by
  let c := y ≫ g
  have s := pb.isPullback (f ≫ g) c
  have t := pb.isPullback g c
  let r := t.lift (pb.fst (f ≫ g) c ≫ f) (pb.snd ..) (by rw [Category.assoc,s.w])
  have rf : r ≫ pb.fst .. = _ := t.lift_fst ..
  have rs : r ≫ pb.snd .. = _ := t.lift_snd ..
  have q : IsPullback (pb.fst ..) r f (pb.fst ..) :=
    .of_bot (by rw [rs]; exact s) rf.symm t
  have : Good (pb g c) := (BRep.of_good g) t
  have : Good (pb (f ≫ g) c) := (BRep.of_good _) s
  let y' := fiberBpt g y
  have ey : ptMap (pb.fst g c) (bpt y') = bpt y := by rw [← bpt_comp]; rfl
  have ho : IsOpen ({bpt y'} : Set (pb g c).Pt) := by
    obtain ⟨u,uOp,mem,uniq⟩ := hy
    suffices ptMap (pb.fst g c) ⁻¹' u = {bpt y'} from
      this ▸ uOp.preimage (continuous_ptMap _)
    refine Set.Subset.antisymm ?_ (singleton_subset_iff.mpr (show _ ∈ _ by simpa [ey]))
    intro z hz
    apply fst_inj g c
    rw [ey]
    apply uniq _ hz
    rw [← ptMap_comp,t.w,ptMap_comp,eq_basePt (ptMap _ z)]
    exact (bpt_comp y g)
  have v (i) : x i ≫ (f ≫ g) = c := by rw [← Category.assoc,hx]
  let x' i : pt k ⟶ pb (f ≫ g) c := pb.lift (x i) (𝟙 _) (by simp [v])
  have ex i : ptMap (pb.fst ..) (bpt (x' i)) = bpt (x i) := by rw [← bpt_comp]; rfl
  have inj : Function.Injective (bpt ∘ x') := by
    intro i j h
    apply hi
    simp only [Function.comp_apply,← ex]
    exact congrArg _ h
  have pre : ptMap r ⁻¹' {bpt y'} = range (bpt ∘ x') := by
    ext z
    rw [mem_preimage,mem_singleton_iff,← (fst_inj g c).eq_iff,ey,
      ← ptMap_comp,rf,ptMap_comp]
    rw [← mem_singleton_iff,← mem_preimage,hs]
    constructor
    · rintro ⟨i,e⟩
      exact ⟨i,fst_inj _ _ ((ex i).trans e)⟩
    · rintro ⟨i,rfl⟩
      exact ⟨i,(ex i).symm⟩
  rw [localDegree_pb hb g c y rfl _ _ ey, Op.natural _ s.flip t.flip hf rfl rs rf,
      massAt_push (hf.base q) ho x' inj pre]
  exact Finset.sum_congr rfl (fun i _ => (localDegree_pb hb _ c _ (v i) _ _ (ex i)).symm)

lemma localDegree_push_one {f : X ⟶ Y} (hf : BProper f) {g : Y ⟶ Z}
    {y : pt k ⟶ Y} (hy : IsolatedAt g y)
    (x : pt k ⟶ X) (hx : x ≫ f = y)
    (hs : ∀ z, ptMap f z = bpt y → z = bpt x)
    (a : CH X) {b : CH Z} {n} (hb : Duality b n) :
    localDegree g y (push f a) b = localDegree (f ≫ g) x a b := by
  rw [localDegree_push hf hy (fun _ : Unit => x) (fun _ => hx)
    (fun _ _ _ => Subsingleton.elim ..) _ a hb]
  · simp
  · refine Set.Subset.antisymm (fun z h => ⟨(),(hs z h).symm⟩) ?_
    rintro _ ⟨_,rfl⟩
    rw [mem_preimage,Function.comp_apply,← bpt_comp,hx]
    exact rfl

lemma localDegree_push_zero {f : X ⟶ Y} (hf : BProper f) {g : Y ⟶ Z}
    {y : pt k ⟶ Y} (hy : IsolatedAt g y)
    (hs : bpt y ∉ range (ptMap f))
    (a : CH X) {b : CH Z} {n} (hb : Duality b n) :
    localDegree g y (push f a) b = 0 := by
  rw [localDegree_push hf hy Empty.elim (fun i => i.elim)
    (fun i _ _ => i.elim) _ a hb]
  · simp
  · refine Set.Subset.antisymm (fun z h => (hs ⟨z,h⟩).elim) ?_
    rintro _ ⟨i,_⟩
    exact i.elim

end OAI.NumberTheory.Langlands.AG
