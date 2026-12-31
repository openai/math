module

public import OAI.NumberTheory.Langlands.AG.EssentialAPI.Essential
public import OAI.NumberTheory.Langlands.AG.Stack
public import OAI.NumberTheory.Langlands.AG.GD.Cart
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.FlatDefs
public import OAI.NumberTheory.Langlands.AG.GD.GlassAPI.Glass
public import OAI.NumberTheory.Langlands.AG.EtaleModelAPI.EtaleModel
import OAI.NumberTheory.Langlands.AG.GD.Conjugate
import OAI.NumberTheory.Langlands.AG.Locally
import OAI.NumberTheory.Langlands.AG.SpaceBase
import OAI.NumberTheory.Langlands.AG.ChowBuild
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback
import OAI.NumberTheory.Langlands.AG.SpaceScheme

/-!
# A criterion for essential support

Take a groupoid, cartesian over another with a single orbit locally.
We want a WK class on a given closed invariant support so even the ordinary
charge doesn't come from any strictly smaller closed invariant support.

We can restrict to a slice at the center (`Glows.of_restrict`); action
groupoid for the symmetry group of the center (`Center.trivialize`).
If working on a classifier, can then use glass and essential support APIs
under good hypotheses on the base and symmetry group.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Langlands

/-! ## Essential charges through equivariant presentations -/

namespace OAI.NumberTheory.Langlands.AG

open Set _root_.CategoryTheory Langlands.AG Space

variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {H : GD Y}
  {f : X ⟶ Y} {s t : Set Y.Pt}

lemma GD.Stable.bridge (hs : H.Stable s) (f : X ⟶ Y) :
    ptMap (pb.fst H.src f ≫ H.tgt) ⁻¹' s =
      ptMap (pb.snd H.src f) ⁻¹' (ptMap f ⁻¹' s) := by
  ext x
  simp only [mem_preimage, ptMap_comp]
  rw [← hs, ← ptMap_comp, pb.condition, ptMap_comp]

lemma GD.Stable.reflect (hs : H.Stable s) (ht : H.Stable t)
    (dense : ZarSurj (pb.fst H.src f ≫ H.tgt))
    (sub : ptMap f ⁻¹' s ⊆ ptMap f ⁻¹' t) : s ⊆ t := by
  have cover : s ⊆ range (ptMap (pb.fst H.src f ≫ H.tgt)) := fun _ _ => dense.fpqc.pt _
  rw [← preimage_subset_preimage_iff cover, hs.bridge, ht.bridge]
  exact preimage_mono sub

open GD

namespace WK

lemma restrictDense [StackAPI k] (hs : H.Stable s)
    (dense : ZarSurj (pb.fst H.src f ≫ H.tgt)) :
    Function.Bijective (pullG (H.restrictMap f) (t := s) (Subset.refl _)) := by
  let F := H.restrictMap f
  have ff : F.FF := H.ff_restrict f
  let u := pb.fst H.src f
  let j := u ≫ H.tgt
  let v := pb.snd H.src f
  let R := H.restrictMap j
  -- pull back to the space of arrows out of X
  have bij := StackAPI.restrict H dense.fpqc (hs.bridge f)
  obtain ⟨N,T,e⟩ := ff.lift_conjugate R v u (fun z => ⟨z.2,rfl⟩)
  have composite : ptMap (v ≫ f) ⁻¹' s ⊆ ptMap v ⁻¹' (ptMap f ⁻¹' s) := by
    intro x hx
    simpa [ptMap_comp] using hx
  have through z :
      pullG R (hs.bridge f).subset z =
        pullG N (Subset.refl _) (pullG F (t := s) (Subset.refl _) z) := by
    rw [← pullG_eq T composite, pullG_trans _ _ (Subset.refl _) (Subset.refl _)]
  refine ⟨fun _ _ h => bij.injective ((through _).trans
    ((congrArg _ h).trans (through _).symm)), ?_⟩
  -- N has a section using identity arrows
  let i : X ⟶ pb H.src f := pb.lift (f ≫ H.id) (𝟙 X)
    (hom_ext fun _ x => H.src_id _)
  have over : i ≫ j = f := hom_ext fun _ x => H.tgt_id _
  let L := F.lift i over
  let r := (H.restrict f).refl
  let U : Transform (r.trans F) (L.trans R) := .ofEq over.symm rfl
  have arrows : (L.trans N).arr = r.arr :=
    ff.transform_unique (N := L.trans N) (T.pre L) U (congrArg (i ≫ ·) e)
  have sup : ptMap i ⁻¹' (ptMap v ⁻¹' (ptMap f ⁻¹' s)) ⊆ ptMap f ⁻¹' s := by
    intro x hx
    change ptMap v (ptMap i x) ∈ ptMap f ⁻¹' s at hx
    rw [← ptMap_comp] at hx
    exact over_id hx
  have left (x : WK (ptMap f ⁻¹' s) (H.restrict f).steps) :
      pullG L sup (pullG N (Subset.refl _) x) = x := by
    let t : Transform (L.trans N) r := .ofEq rfl arrows
    erw [← pullG_trans _ _ _ _ over_id, pullG_eq t _ over_id]
    exact pullG_refl _ _
  intro x
  obtain ⟨y,hy⟩ := bij.surjective (pullG N (Subset.refl _) x)
  exact ⟨y, (left _).symm.trans ((congrArg _ ((through y).symm.trans hy)).trans (left x))⟩

end WK

variable [ChowBM k] [Biv (Space k)] [ChowCharge k]

/-- Some equivariant WK class has essential support on ordinary charge:
doesn't come from any properly smaller stable closed support. -/
def Glows (H : GD Y) (s : Set Y.Pt) : Prop :=
  ∃ x : WK s H.steps, ∀ {t}, IsClosed t → H.Stable t →
    ∀ (h : t ⊆ s) (z : SupOp t), SupOp.enlarge h z = EO.op (EO.charge x) → s ⊆ t

lemma Glows.of_restrict [WK.StackAPI k] [BMLaws (Space k)] [CycleAPI k] [ChargeAPI k]
    (cl : IsClosed s) (st : H.Stable s) (dense : ZarSurj (pb.fst H.src f ≫ H.tgt))
    (h : Glows (H.restrict f) (ptMap f ⁻¹' s)) : Glows H s := by
  obtain ⟨x,e⟩ := h
  obtain ⟨y,rfl⟩ := (WK.restrictDense st dense).surjective x
  refine ⟨y, ?_⟩
  intro t tc ts sub z eqn
  refine st.reflect ts dense (e (tc.preimage (continuous_ptMap f))
    (ts.preimage (H.restrictMap f)) (preimage_mono sub) (SupOp.pull f rfl z) ?_)
  rw [← SupOp.pull_enlarge tc cl sub _ _ rfl, eqn,
    ← EO.pull_charge cl _ rfl, EO.op_pull]
  rfl

end OAI.NumberTheory.Langlands.AG

/-! ## Centering a cartesian action on a single orbit -/

namespace OAI.NumberTheory.Langlands.AG.GD

open Set _root_.CategoryTheory Langlands.AG Space

variable {k : Type} [Field k] {X Y Z : Space k}

/-- Arrow group at a base point is affine charted. -/
def Center (H : GD Y) (y : pt k ⟶ Y) : Prop :=
  ZarSurj (prod.lift H.src H.tgt) ∧
  ∃ (B : CommAlgCat.{0} k) (j : Spec B ⟶ H.arr),
    IsPullback j (toPt _) (prod.lift H.src H.tgt) (prod.lift y y) ∧ Charted (Spec B)

variable {G : GD X} {H : GD Y} {f : X ⟶ Y} {i : Z ⟶ X}
  {y : pt k ⟶ Y} {F : G.Map H f}

lemma Center.dense (h : H.Center y) (cart : F.Cart) (sq : IsPullback i (toPt _) f y) :
    ZarSurj (pb.fst G.src i ≫ G.tgt) := by
  intro A x
  refine (h.1 (f.app x, y.app ())).mono ?_
  rintro B v ⟨a,e⟩
  have e₁ : H.src.app a = f.app (X.map v x) :=
    (congrArg Prod.fst e).trans (f.naturality v x).symm
  have e₂ : H.tgt.app a = y.app () :=
    (congrArg Prod.snd e).trans (y.naturality v ()).symm
  obtain ⟨b,rfl,ex⟩ := cart.sq.exists_app _ _ e₁
  obtain ⟨z,ez,-⟩ := sq.exists_app _ _ ((F.tgt b).symm.trans e₂)
  exact ⟨⟨(_,z),(G.src_inv b).trans ez.symm⟩,(G.tgt_inv b).trans ex⟩

private lemma flat (B : CommAlgCat.{0} k) : Flat (toPt (Spec B)) := by
  have h : Flat (Spec.map (fromBase B)) := locally_spec.mpr
    (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat k B))
  exact h.comp ((OpenImm.of_isIso (ptIso k).inv).locally RingHom.Flat)

lemma Center.trivialize [ChartedAPI k]
    (h : H.Center y) (cart : F.Cart) (sq : IsPullback i (toPt _) f y)
    (chart : Charted Z) :
    Charted (G.restrict i).arr ∧ Flat (G.restrict i).src ∧
    ∃ (B : CommAlgCat.{0} k) (u : (G.restrict i).arr ⟶ Spec B),
      IsIso (prod.lift (G.restrict i).src u) := by
  obtain ⟨B,j,c,cB⟩ := h.2
  let w := (G.restrictMap i).arr ≫ F.arr
  have eq {A} (z : Z A) : f.app (i.app z) = y.app () :=
    Space.hom_ext_iff.mp sq.w A z
  have both : w ≫ prod.lift H.src H.tgt =
      toPt _ ≫ prod.lift y y := hom_ext fun _ a =>
    Prod.ext
      ((F.src a.val).trans ((congrArg f.app a.edge.src).trans (eq _)))
      ((F.tgt a.val).trans ((congrArg f.app a.edge.tgt).trans (eq _)))
  let v := c.lift w (toPt _) both
  have e {A} (a : (G.restrict i).arr A) : j.app (v.app a) = F.arr.app a.val :=
    Space.hom_ext_iff.mp (c.lift_fst _ _ both) A a
  let k' := prod.lift (G.restrict i).src v
  have : IsIso k' := by
    rw [Space.isIso_iff_bijective]
    intro A
    constructor
    · intro a b E
      have left : a.left = b.left := congrArg Prod.fst E
      have cap : v.app a = v.app b := congrArg Prod.snd E
      have val : a.val = b.val := cart.sq.app_ext (by rw [← e, ← e, cap])
        (by rw [a.edge.src,b.edge.src,left])
      exact Restrict.Arrow.ext left
        (sq.app_ext (by rw [← a.edge.tgt, ← b.edge.tgt,val]) rfl) val
    · rintro ⟨z,t⟩
      have E := Space.hom_ext_iff.mp c.w A t
      obtain ⟨a,l,r⟩ := cart.sq.exists_app (j.app t) (i.app z)
        ((congrArg Prod.fst E).trans (eq z).symm)
      have tz : f.app (G.tgt.app a) = y.app () := by
        rw [← F.tgt, l]
        exact congrArg Prod.snd E
      obtain ⟨z',r',-⟩ := sq.exists_app _ _ tz
      exact ⟨⟨z,z',a,r,r'.symm⟩,Prod.ext rfl (c.app_ext ((e _).trans l) rfl)⟩
  refine ⟨.of_iso (asIso k') (chart.prod cB), ?_, B,v,this⟩
  have pr : Flat (prod.fst : Z ×ₛ Spec B ⟶ Z) :=
    (flat B).base (prod.isPullback ..).flip
  have left : Flat k' := (OpenImm.of_isIso k').locally RingHom.Flat
  exact left.comp pr

end OAI.NumberTheory.Langlands.AG.GD

/-! ## Projecting essential classes -/

namespace OAI.NumberTheory.Langlands.AG

open Set _root_.CategoryTheory Langlands.AG Space

variable {k : Type} [Field k]
  (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
  [ChowBM k] [Biv (Space k)] [ChowCharge k]

structure BrightSupport {E : Space k} (G : GD E) (t : Set E.Pt) : Prop where
  projector : ∃ (Z : Space k) (f : Z ⟶ E),
    ZarSurj (pb.fst G.src f ≫ G.tgt) ∧
    SmoothAtlas p Z ∧ Charted (G.restrict f).arr ∧ Flat (G.restrict f).src ∧
    Function.Bijective (WK.pullG (G.restrictMap f) (t := t) (Subset.refl _))
  glows {s : Set E.Pt} : s ⊆ t → IsClosed s → G.Stable s → Glows G s

variable {p}
  [WK.StackAPI k] [BMLaws (Space k)] [CycleAPI k] [ChargeAPI k]
  [GD.GlassAPI k] [EssentialAPI k]
  [Orientation k] [ChartedAPI k] [BranchGeometryAPI k]
  [EtaleModelAPI k] [FlatBasic k] [QPFlatAPI k] [SmoothModelAPI k]

lemma IsClassifier.bright {E Z X Y : Space k} {i : Z ⟶ E} {m : Z ⟶ X}
    {q : E ⟶ X} (h : IsClassifier m i q)
    {G : GD E} {H : GD Y} (r : X ⟶ Y) {F : G.Map H (q ≫ r)} (cart : F.Cart)
    (st : G.Stable (range (ptMap i)))
    {y : pt k ⟶ Y} (center : H.Center y) (base : PerfectQP (pb r y))
    {d : ℕ} (smooth : SmoothModel p (pb r y) d) :
    BrightSupport p G (range (ptMap i)) := by
  let v := pb.fst r y
  let f := pb.fst q v
  have sq : IsPullback f (toPt _) (q ≫ r) y :=
    (pb.isPullback q v).paste_vert (pb.isPullback ..)
  have dense := center.dense cart sq
  have c := h.base (pb.isPullback i f) (pb.isPullback ..) rfl
  obtain ⟨chart,B,u,a,b,surj,j⟩ := c.charted base
  have atlas : SmoothAtlas p (pb q v) :=
    have := a.charted.isPerfect p
    ⟨chart,B,u,inferInstance,_,b,surj,(a.bsmooth base j).smoothModel smooth⟩
  obtain ⟨arr,flat,triv⟩ := center.trivialize cart sq chart
  refine ⟨⟨_,f,dense,atlas,arr,flat,WK.restrictDense st dense⟩,?_⟩
  intro s sub cl stab
  refine Glows.of_restrict cl stab dense ?_
  have tf : ptMap f ⁻¹' s ⊆ range (ptMap (pb.snd i f)) := by
    rw [(pb.isPullback ..).flip.range_ptMap]
    exact preimage_mono sub
  obtain ⟨J,keep,fg,van⟩ := GD.GlassAPI.ideal _ chart arr triv c.toIsEnvelope base tf
    (cl.preimage (continuous_ptMap _)) (stab.preimage (G.restrictMap _))
  obtain ⟨x,g⟩ := EssentialAPI.essential p atlas flat keep fg van
  exact ⟨x,fun cls _ => g cls⟩

end OAI.NumberTheory.Langlands.AG
