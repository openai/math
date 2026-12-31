module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Location
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ClosedPoint
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Spatial
import OAI.NumberTheory.Langlands.AG.Noetherian
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-! # Local finite sheets for proper étale maps -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space Site Set Function

namespace Pages

variable {X Y U : Spc}

abbrev Leaf (f : X ⟶ Y) (p : etale.Pt Y) :=
  {x : etale.space p.probe ⟶ X // x ≫ f = p.x}

def Leaf.point {f : X ⟶ Y} {p} (x : Leaf f p) : etale.Pt X :=
  ⟨p.probe, x.val⟩

def mark {f : X ⟶ Y} {u : U ⟶ Y} (s : U ⟶ X) (e : s ≫ f = u)
    (p : etale.Pt U) : Leaf f (p.map u) :=
  ⟨p.x ≫ s, by erw [Category.assoc,e]; rfl⟩

lemma leaf_exists {f : X ⟶ Y} (p : etale.Pt Y)
    (h : ∃ q, Pt.map q f = p) : Nonempty (Leaf f p) := by
  obtain ⟨q,rfl⟩ := h
  exact ⟨⟨q.x,rfl⟩⟩

variable [Concrete]

omit [Concrete] in
lemma section_chart {f : X ⟶ Y} {s : Y ⟶ X} (hf : etale.Chart f) (e : s ≫ f = 𝟙 _) :
    etale.Chart s := etale.cancel hf (e.symm ▸ etale.id _)

lemma on_section {f : X ⟶ Y} {s : Y ⟶ X}
    (hf : etale.Chart f) (e : s ≫ f = 𝟙 _) (p : etale.Pt X)
    (h : p.loc ∈ range (ptMap s)) :
    p.x ≫ f ≫ s = p.x := by
  obtain ⟨q,rfl⟩ := etale.map_lift (section_chart hf e) p h
  change q.x ≫ (s ≫ f) ≫ s = _
  rw [e]
  rfl

open TopologicalSpace

lemma finite {f : X ⟶ Y} (hp : Proper f) (hf : etale.Chart f) (p : etale.Pt Y) :
    Finite (Leaf f p) := by
  let sq := pb.isPullback f p.x
  have := (hp.base sq).finiteType.noetherian
  have hc := etale.base_change sq.flip hf
  let s (i : Leaf f p) := sq.lift i.val (𝟙 _) i.prop
  have e i : s i ≫ _ = _ := sq.lift_snd i.val _ i.prop
  let U i := range (ptMap (s i))
  obtain ⟨t,h⟩ := (NoetherianSpace.isCompact _).elim_finite_subcover U
    (fun i => (etale.isOpenMap_ptMap (section_chart hc (e i))).isOpen_range)
    (Subset.refl _)
  apply Finite.of_surjective (Subtype.val : (↑t : Type _) → Leaf f p)
  intro i
  let q : etale.Pt _ := (⟨p.probe,𝟙 _⟩ : etale.Pt _).map (s i)
  have hm : q.loc ∈ U i := by unfold q; rw [Pt.loc_map]; exact mem_range_self _
  obtain ⟨j,hj⟩ := mem_iUnion.mp (h (mem_iUnion.mpr ⟨i,hm⟩))
  obtain ⟨hj,hm'⟩ := mem_iUnion.mp hj
  refine ⟨⟨j,hj⟩,Subtype.ext ?_⟩
  have a : (s i ≫ pb.snd _ _) ≫ s j = s i := on_section hc (e j) q hm'
  rw [e,Category.id_comp] at a
  exact (sq.lift_fst _ _ j.prop).symm.trans
    ((congrArg (· ≫ pb.fst _ _) a).trans (sq.lift_fst _ _ i.prop))

omit [Concrete] in
lemma Leaf.loc {f : X ⟶ Y} {p} (x : Leaf f p) :
    ptMap f x.point.loc = p.loc := by
  have eq : x.point.map f = p := by cases p; unfold point; exact congrArg _ x.prop
  rw [← Pt.loc_map,eq]

private lemma leaf_open {f : X ⟶ Y} (hf : etale.Chart f) (p)
    {b : Set X.Pt} (hb : IsOpen b) (h : p.loc ∈ ptMap f '' b) :
    ∃ i : Leaf f p, i.point.loc ∈ b := by
  obtain ⟨x,hx,e⟩ := h
  let j := (X.onSet b).ι
  have r : range (ptMap j) = b := range_ptMap_onSet _
  obtain ⟨y,rfl⟩ := r.ge hx
  have c : etale.Chart (j ≫ f) := etale.comp (Spatial.chart (openImm_onSet hb)) hf
  obtain ⟨q,rfl⟩ := etale.map_lift c p ⟨y,by simpa using e⟩
  refine ⟨⟨q.x ≫ j,rfl⟩,?_⟩
  change (q.map j).loc ∈ _
  rw [Pt.loc_map]
  exact r.le (mem_range_self _)

variable {I : Type*}

omit [Concrete] in
private lemma unique_clopen [Finite I] {T : Type*} [TopologicalSpace T]
    (a : I → Set T) (h : ∀ i, IsClopen (a i)) :
    IsClopen {x | ∃! i, x ∈ a i} := by
  have e : {x | ∃! i, x ∈ a i} = ⋃ i, a i ∩ (⋃ j, ⋃ (_ : j ≠ i), a j)ᶜ := by
    ext x
    simp only [mem_ofPred_eq,mem_iUnion,mem_inter_iff,mem_compl_iff,not_exists, ExistsUnique]
    grind
  rw [e]
  exact isClopen_iUnion_of_finite (fun i => (h i).inter
    (isClopen_iUnion_of_finite (fun j => isClopen_iUnion_of_finite (fun _ => h j))).compl)

private lemma stable [Finite I] {f : X ⟶ Y} (hp : Proper f) (hf : etale.Chart f)
    (s : I → (Y ⟶ X)) (e : ∀ i, s i ≫ f = 𝟙 _) (p)
    (h : Bijective (fun i => mark (s i) (e i) p)) :
    p.Near (fun u => ∀ q, Bijective (fun i => mark (s i) (e i) (Pt.map q u))) := by
  let a i := range (ptMap (s i))
  let b := {x | ∃! i, x ∈ a i}
  have hb : IsClopen b := unique_clopen a (fun i => by
    have o := etale.isOpenMap_ptMap (section_chart hf (e i))
    have c := (closed_section hp.separated (e i)).pt.isClosed_range
    exact ⟨c,o.isOpen_range⟩)
  have iff q (x : Leaf f q) i : x.point.loc ∈ a i ↔ mark (s i) (e i) q = x := by
    constructor
    · intro g
      apply Subtype.ext
      change q.x ≫ s i = x.val
      refine (congrArg (· ≫ s i) x.prop.symm).trans ?_
      exact on_section hf (e i) x.point g
    · rintro rfl
      change (q.map (s i)).loc ∈ _
      rw [Pt.loc_map]
      exact mem_range_self _
  have bi q : Bijective (fun i => mark (s i) (e i) q) ↔ ∀ x : Leaf f q, x.point.loc ∈ b := by
    change _ ↔ ∀ x : Leaf f q, ∃! i, x.point.loc ∈ a i
    simp only [iff]
    exact bijective_iff_existsUnique _
  apply (p.near_iff_loc {q | Bijective (fun i => mark (s i) (e i) q)}).mpr
  refine ⟨(ptMap f '' bᶜ)ᶜ,(hp.universallyClosed.isClosedMap bᶜ hb.compl.1).isOpen_compl.mem_nhds
    (fun h' => ?_), fun q hq => (bi q).mpr (fun x => ?_)⟩
  · obtain ⟨x,hx⟩ := leaf_open hf p hb.compl.2 h'
    exact hx ((bi p).mp h x)
  · by_contra hx
    exact hq ⟨_,hx,x.loc⟩

omit [Concrete] in
private lemma leaf_pb (f : X ⟶ Y) (u : U ⟶ Y) (p) :
    ∃ E : Leaf (pb.snd f u) p ≃ Leaf f (p.map u),
      ∀ i, (E i).val = i.val ≫ pb.fst _ _ := by
  let sq := pb.isPullback f u
  let j (i : Leaf (pb.snd f u) p) : Leaf f (p.map u) :=
    ⟨i.val ≫ pb.fst _ _, by erw [Category.assoc,sq.w,← Category.assoc]; exact congrArg (· ≫ u) i.prop⟩
  refine ⟨Equiv.ofBijective j ?_, fun _ => rfl⟩
  exact ⟨fun i k e => Subtype.ext (sq.hom_ext (congrArg Subtype.val e) (i.prop.trans k.prop.symm)),
    fun i => ⟨⟨sq.lift _ _ i.prop,sq.lift_snd ..⟩,Subtype.ext (sq.lift_fst ..)⟩⟩

private lemma stable' [Finite I] {f : X ⟶ Y} (hp : Proper f) (hf : etale.Chart f)
    {u : U ⟶ Y} (s : I → (U ⟶ X)) (e : ∀ i, s i ≫ f = u) (p)
    (h : Bijective (fun i => mark (s i) (e i) p)) :
    p.Near (fun v => ∀ q, Bijective (fun i => mark (s i) (e i) (Pt.map q v))) := by
  let sq := pb.isPullback f u
  let t i := sq.lift (s i) (𝟙 _) (e i)
  have et i : t i ≫ _ = _ := sq.lift_snd (s i) (𝟙 _) (e i)
  have iff p' : Bijective (fun i => mark (s i) (e i) p') ↔
      Bijective (fun i => mark (t i) (et i) p') := by
    obtain ⟨E,g⟩ := leaf_pb f u p'
    refine Iff.trans ?_ (E.bijective.of_comp_iff' (fun i => mark (t i) (et i) p'))
    apply Iff.of_eq; congr 1
    funext i
    apply Subtype.ext
    erw [comp_apply,g]
    exact congrArg (p'.x ≫ ·) (sq.lift_fst ..).symm
  simp only [iff] at h ⊢
  exact stable (hp.base sq) (etale.base_change sq.flip hf) t et p h

lemma split {f : X ⟶ Y} (hp : Proper f) (hf : etale.Chart f)
    (u : U ⟶ Y) (p : etale.Pt U) :
    p.Near (fun {V} v => ∃ s : Leaf f (p.map u) → (V ⟶ X),
      ∃ e : ∀ i, s i ≫ f = v ≫ u,
        ∀ q, Bijective (fun i => mark (s i) (e i) q)) := by
  classical
  let T := Leaf f (p.map u)
  have : Finite T := finite hp hf _
  let := Fintype.ofFinite T
  let n (i : T) : etale.Nhd p.x :=
    ⟨_,_, etale.fst u hf, pb.lift p.x i.val i.prop.symm,rfl⟩
  let O := Finset.univ.image n
  let M := IsFiltered.sup O ∅
  let g (i : T) : n i ⟶ M := IsFiltered.toSup _ _
    (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  let s i := (g i).map ≫ pb.snd u f
  have e i : s i ≫ f = M.u ≫ u :=
    (congrArg ((g i).map ≫ ·) (pb.condition u f).symm).trans
      (congrArg (· ≫ u) (g i).over)
  let t : etale.Pt M.U := ⟨p.probe,M.t⟩
  have et i : t.x ≫ s i = i.val :=
    congrArg (· ≫ pb.snd _ _) (g i).under
  have h : Bijective (fun i => mark (s i) (e i) t) := by
    refine ⟨fun i j hij => Subtype.ext ((et i).symm.trans ((congrArg Subtype.val hij).trans (et j))),
      fun x => ?_⟩
    exact ⟨⟨x.val,x.prop.trans (congrArg (· ≫ u) M.w)⟩,Subtype.ext (et _)⟩
  obtain ⟨W,v,hv,hq,q,eq⟩ := stable' hp hf s e t h
  refine ⟨_,_,etale.comp hv M.chart,
    ⟨fun i => v ≫ s i, fun i => congrArg (v ≫ ·) (e i), hq⟩, q,?_⟩
  change (q.map v).map _ = _
  rw [eq]
  exact (congrArg (Pt.mk p.probe) M.w)

lemma constant_positive [ConnectedSpace Y.Pt] {f : X ⟶ Y} (hp : Proper f)
    (hf : etale.Chart f) (surj : Surjective (ptMap f)) :
    ∃ d, 0 < d ∧ ∀ p, Nat.card (Leaf f p) = d := by
  have lc : IsLocallyConstant (fun p => Nat.card (Leaf f p)) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr (fun p => Pt.eventually_iff.mpr ?_)
    obtain ⟨U,u,hu,⟨s,e,h⟩,q,eq⟩ := split hp hf (𝟙 _) p
    exact ⟨U,u,hu,fun r => (Nat.card_congr (Equiv.ofBijective _ (h r))).symm,q,eq⟩
  obtain ⟨p⟩ := (inferInstance : Nonempty (etale.Pt Y))
  have := leaf_exists p (etale.map_lift hf p (surj _))
  have := finite hp hf p
  exact ⟨Nat.card (Leaf f p), Nat.card_pos, fun q => lc.apply_eq_of_preconnectedSpace q p⟩

end Pages

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
