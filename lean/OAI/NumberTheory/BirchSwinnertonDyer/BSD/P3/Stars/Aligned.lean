module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.AbelianJoin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Proof.OmitProof

/-!
# The bottom cohomology on an aligned join
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open _root_.CategoryTheory CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

open SharedCat HomologicalComplex

attribute [local instance] Abelian.hasFiniteBiproducts

variable [LinearOrder ι] [Abelian C] {ℓ : ℝ} {bw : ι → ℝ}

section Edge

variable {J K : Finset ι} (d : ℤ)
  {x y z : Mix J K} (hx : x ≤ z) (hy : y ≤ z)
  {i k : ι} (lx : x.label = {i}) (ly : y.label = {k})
  (ne : i ≠ k) (lz : z.label = {i,k})

include hx hy lx ly ne lz in
private lemma faces_pair [DecidableEq (Mix J K)] :
    (((Mix.cell J K).offset d).faces z) ⊆ {x,y} := by
  intro w m
  rw [Cell.mem_faces] at m
  have h := Cell.le _ m
  have a : w.label ⊆ {i,k} := lz ▸ Mix.label_mono h
  have g := Cell.step _ m
  change (w.label.card:ℤ) + d + 1 = z.label.card + d at g
  rw [lz, Finset.card_pair ne] at g
  obtain ⟨j,e⟩ := Finset.card_eq_one.mp (show w.label.card = 1 by omega)
  rw [e, Finset.singleton_subset_iff, Finset.mem_insert, Finset.mem_singleton] at a
  rw [Finset.mem_insert, Finset.mem_singleton]
  rcases a with rfl|rfl
  · exact .inl (Mix.label_injOn z h hx (e.trans lx.symm))
  · exact .inr (Mix.label_injOn z h hy (e.trans ly.symm))


include hx hy lx ly ne lz in
private lemma echo (X : Mix J K ⥤ C) {T}
    (f : ∀ x, T ⟶ X.obj x)
    (hf : ((Mix.cell J K).offset d).δ X f z = 0) :
    f x ≫ X.map (homOfLE hx) = f y ≫ X.map (homOfLE hy) := by
  classical
  let c := (Mix.cell J K).offset d
  have xy : x ≠ y := by rintro rfl; exact ne (by simpa using lx.symm.trans ly)
  have a : c.inc x z = Cube.sign k {i} := by
    change (Mix.cell ..).inc x z = _
    rw [Mix.cell_inc hx,lx,lz,Finset.pair_comm]
    exact Cube.inc_insert _ _ (by simpa using ne.symm)
  have b : c.inc y z = -Cube.sign k {i} := by
    have m : Cube.sign i {k} = -Cube.sign k {i} := by
      simpa [Cube.sign] using Cube.sign_anticomm ∅ k i (by simp) (by simp) ne.symm
    change (Mix.cell ..).inc y z = _
    rw [Mix.cell_inc hy,ly,lz, ← m]
    exact Cube.inc_insert _ _ (by simpa)
  rw [Cell.δ_eq_sum _ _ _ _ _ (faces_pair d hx hy lx ly ne lz),
    Finset.sum_pair xy, Cell.edge_of_le _ _ hx, Cell.edge_of_le _ _ hy,
    Preadditive.comp_zsmul, Preadditive.comp_zsmul, a,b,
    neg_smul, ← sub_eq_add_neg, sub_eq_zero] at hf
  simpa only [smul_smul, Cube.sign_sq, one_smul]
    using congrArg (Cube.sign k {i} • ·) hf

end Edge

namespace Join.View

variable {A : Sample p} {X : Subtype p ⥤ C} {j : Join A A}
  (R : j.View X) (d : ℤ)
variable {T : C} (f : ∀ x, T ⟶ R.diagram.obj x)
  (hf : ∀ z, ((Mix.cell _ _).offset d).δ R.diagram f z = 0)

include hf in
private lemma agree {x y z : Mix A.block A.block} (hx : x ≤ z) (hy : y ≤ z)
    {i k : ι} (lx : x.label = {i}) (ly : y.label = {k})
    (ne : i ≠ k) (lz : z.label = {i,k})
    (P : Subtype p) (a : (j.art z).Sends P.val) :
    f x ≫ (R.read x).proj P (j.mono hx _ a) =
      f y ≫ (R.read y).proj P (j.mono hy _ a) := by
  have e := echo d hx hy lx ly ne lz R.diagram f (hf z)
  erw [← (R.read x).res_proj (R.read z) (j.mono hx) P a,
    ← (R.read y).res_proj (R.read z) (j.mono hy) P a,
    ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) e

omit [Abelian C] in
private lemma from_source (s : FaceIx A.block) (P : Subtype p)
    (a : (j.art (Mix.source _ _ s)).Sends P.val) (h : A.stars.obj s ≤ P) :
    (R.read _).proj P a = R.sourceIso.hom.app s ≫ X.map (homOfLE h) :=
  ((R.read _).proj_map (homOfLE h) ((Thread.le_const ..).mp (j.art_source s).le)).symm

omit [Abelian C] in
private lemma from_target (s : FaceIx A.block) (P : Subtype p)
    (a : (j.art (Mix.target _ _ s)).Sends P.val) (h : A.stars.obj s ≤ P) :
    (R.read _).proj P a = R.targetIso.hom.app s ≫ X.map (homOfLE h) :=
  ((R.read _).proj_map (homOfLE h) ((Thread.le_const ..).mp (j.art_target s).le)).symm

lemma tape_mono {B : Subtype p} {J : Finset ι} (t : Tape B J)
    (large : t.Large ℓ bw) (ac : AcyclicInsert X ℓ bw)
    (i : ι) (hi : ({i} : Finset ι) ⊆ J) (r : Fin (t.len+1))
    (h : B ≤ (t.thread ⟨_,hi⟩).piece r) :
    Mono (X.map (homOfLE h)) := by
  let e : Insertion p {i} :=
    ⟨B.val, t.w r, t.disjoint.mono_right hi, fun _ l => t.good_piece r _ (l.trans hi)⟩
  exact Proof.vertex_mono i (e.diagram X)
    (ac e (fun k a => large.piece r k (hi a)) 0 (by simp))

variable (al : j.Aligned) (large : j.Large ℓ bw)
  (ac : AcyclicInsert X ℓ bw) (size : 2 ≤ A.block.card)

include al large ac size


include hf in
private lemma compare_vertex (s : FaceIx A.block) (single : s.val.card = 1) :
    f (Mix.source _ _ s) ≫ R.sourceIso.hom.app s =
      f (Mix.target _ _ s) ≫ R.targetIso.hom.app s := by
  obtain ⟨k,ek⟩ := Finset.card_eq_one.mp single
  obtain ⟨i,ib,ni⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne s.2.1
    (fun e => by have := congrArg Finset.card e; omega))
  have ne : i ≠ k := by simpa [ek] using ni
  let t : Subsets (A.block \ s.val) :=
    ⟨{i}, Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨ib,ni⟩)⟩
  let z := Mix.row A.block s t
  let x := Mix.source A.block A.block
    ⟨{i},Finset.singleton_subset_iff.mpr ib, Finset.singleton_nonempty _⟩
  let pair := Mix.fold le_rfl le_rfl z
  have label : z.label = {i,k} := by change {i} ∪ s.val = _; simp [ek]
  have sp : s ≤ pair := Finset.subset_union_right

  -- The pure and mixed edges both send to this piece.
  obtain ⟨r,a⟩ := al s t single (Finset.card_singleton _)
  let P := ((j.tape s).thread t).piece r
  have send : (j.art z).Sends P.val := by
    rw [show j.art z = _ from j.art_row s t]
    exact Thread.sends_piece _ r
  have send' : (j.art (Mix.source _ _ pair)).Sends P.val := by
    rw [j.art_source, Thread.const_sends]
    exact a
  have h : A.stars.obj s ≤ P := (leOfHom (A.stars.map (homOfLE sp))).trans a
  have pure := R.agree d f hf (x:=x) (y:=Mix.source _ _ s) (z:=Mix.source _ _ pair)
    ⟨Finset.subset_union_left,le_rfl⟩ ⟨sp,le_rfl⟩ rfl ek ne label P send'
  have mixed := R.agree d f hf (x:=x) (y:=Mix.target _ _ s) (z:=z)
    ⟨le_rfl,Finset.empty_subset _⟩ ⟨Finset.empty_subset _,le_rfl⟩ rfl ek ne label P send
  have e := pure.symm.trans mixed
  erw [R.from_source s P _ h, R.from_target s P _ h] at e
  have : Mono (X.map (homOfLE h)) := tape_mono (j.tape s) (large s) ac i t.2 r h
  erw [← cancel_mono (X.map (homOfLE h)), Category.assoc, Category.assoc]
  exact e

lemma aligned_cycles :
    cyclesMap (R.source d) (1+d) = cyclesMap (R.target d) (1+d) := by
  rw [← cancel_mono (iCycles _ _), cyclesMap_i, cyclesMap_i]
  refine A.π_ext d X (fun s e => ?_)
  unfold source target Sample.π
  erw [Category.assoc, Cell.FaceMap.resWith_π, ← Category.assoc]
  conv_rhs =>
    erw [Category.assoc, Cell.FaceMap.resWith_π, ← Category.assoc]
  let c := (Mix.cell A.block A.block).offset d
  apply R.compare_vertex d (fun x => (R.cochain d).iCycles _ ≫ c.π R.diagram (1+d) x)
    _ al large ac size s (by omega)
  intro z
  erw [← Cell.comp_δ, ← Cell.d_π, ← Category.assoc, iCycles_d, zero_comp]

/-- On a large aligned self-join, source and target projections agree on
bottom cohomology (both jointly lifted). -/
lemma aligned_legs :
    homologyMap (R.source d) (1+d) = homologyMap (R.target d) (1+d) := by
  rw [← cancel_epi (homologyπ _ _), homologyπ_naturality, homologyπ_naturality,
    R.aligned_cycles d al large ac size]

end Join.View

variable {A : Sample b.Valid} {X : Subtype b.Valid ⥤ C}

/-- At the bottom, stationary transfer to yourself is the identity. -/
lemma Station.transfer_self (σ : Station A ℓ bw) (d : ℤ)
    (x : LargeIso A ℓ bw d (homologyFunctor C _ (1+d)) X)
    (ac : AcyclicInsert X ℓ bw) (size : 2 ≤ A.block.card) :
    σ.transfer x A = 𝟙 _ := by
  obtain ⟨j,k,h,l,g,a⟩ := σ.aligned
  obtain ⟨R,iso⟩ := x k l
  rw [← cancel_epi ((homologyFunctor C _ (1+d)).map (R.source d)),
    σ.transfer_of_arrow x h R g, Category.comp_id]
  exact (R.aligned_legs d a l ac size).symm

lemma FaceLimit.bottom [HasLimitsOfSize.{0,0} C] [AB5StarOfSize.{0,0} C]
    (F : FaceLimit X) (d : ℤ) (σ : Station A ℓ bw) (hx : Tests13 X ℓ bw)
    (size : 3 ≤ A.block.card) :
    IsIso (homologyMap (F.eval d A) (1+d)) := by
  have x := hx.largeIso (A:=A) (.long b) d (1+d) (by omega)
  exact ⟨_, F.back_section d _ σ x,
    (F.back_eval d _ σ x A.test).trans (σ.transfer_self d x hx.insert (by omega))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
