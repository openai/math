module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceTate.Transport
import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.FFChar
import OAI.NumberTheory.Transcendence.Geo.Point.Section
import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Dim
public import OAI.NumberTheory.Transcendence.Deep.PBC.ExcSpec
public import OAI.NumberTheory.Transcendence.Deep.Et.SchPairLES
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Spec
import OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Projective
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-!
# Descent to the singular model

Finite f : X → Y iso off a bad locus, preserving a closed boundary.
Preimage of boundary is an irreducible curve upstairs meeting the good locus.
We descend relative H² classes trivial on curve tests. All coefficients Z/n.

* On a projective curve X, vanishing on curve tests implies absolute
  vanishing. Resolve one component, isomorphic (on field-valued points)
  onto a nonempty open of X over that open. Use proper excision; fiber
  product of resolved component with closed complement is finite as its
  image misses generic point in resolved component and it embeds. Finish by
  Noetherian induction.
* Likewise, induced map between boundaries is surjective on H¹ pullbacks,
  by proper excision and finiteness in the corner.
* Enlarge bad locus to include the boundary of Y. Preimage is a proper
  closed subset of X, hence absolute class vanishes there by first bullet.
  So descend absolutely to Y with zero restriction to boundary.
* Finally correct to equality of relative classes using second bullet.

No purity needed here. Uses `EtExcision` (for torsion regardless of
characteristic) and `SchPair` LES.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceTate

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence



open Et Limits Order Mu OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces

namespace Singular

variable {X Y Z : Scheme.{0}} {K : Type} [Field K]

def Over (f : X ⟶ Y) (S : Set Y) : Prop :=
  ∀ {K : Type} [Field K] (y : Sp K ⟶ Y), y default ∈ S → ∃! x, x ≫ f = y

lemma closed_pt (i : Z ⟶ Y) [IsClosedImmersion i] (y : Sp K ⟶ Y)
    (h : y default ∈ Set.range i) : ∃ z, z ≫ i = y :=
  IsClosedImmersion.exists_lift_of_reduced y i
    (Set.range_subset_iff.mpr fun x => Subsingleton.elim (default : Sp K) x ▸ h)

lemma iso (f : X ⟶ Y) (U : Y.Opens) [IsIso (f ∣_ U)] : Over f U := by
  intro K _ y hy
  obtain ⟨x,h⟩ := f.lift_restrict_iso U inferInstance y
    (fun a => Subsingleton.elim (default : Sp K) a ▸ hy)
  refine ⟨x,h.w.trans (Category.id_comp _),fun z (hz : z ≫ f = y) => ?_⟩
  obtain ⟨g,e,t⟩ := h.exists_lift z (𝟙 _) (hz.trans (Category.id_comp _).symm)
  rw [Category.comp_id] at t
  rw [← e,t,Category.id_comp]


lemma Over.exc {f : X ⟶ Y} [IsProper f] {S} (h : Over f S)
    (i : Z ⟶ Y) [IsClosedImmersion i] (hs : (Set.range i)ᶜ ⊆ S) :
    IsExcision i f := by
  refine .inl ⟨inferInstance,inferInstance,fun y hy => ?_⟩
  have : y.hom default ∈ S := hs (fun hz => by
    obtain ⟨z,e⟩ := closed_pt i y.hom hz
    exact hy ⟨⟨z⟩,Scheme.pt.ext e⟩)
  obtain ⟨x,t,w⟩ := h y.hom this
  exact ⟨⟨x⟩,Scheme.pt.ext t,fun z (e : f.pt z = y) =>
    Scheme.pt.ext (w _ (congrArg Scheme.pt.hom e))⟩

lemma boundary {P Q : SchPair} (f : P.Hom Q)
    (pre : f.map ⁻¹' Q.boundary = P.boundary) {S} (h : Over f.map S) :
    Over f.bound (Q.inc ⁻¹' S) := by
  intro K _ y hy
  obtain ⟨x,e,g⟩ := h (y ≫ Q.inc) hy
  change x ≫ _ = _ at e
  obtain ⟨z,t⟩ := closed_pt P.inc x (by
    rw [P.range_inc,← pre,Set.mem_preimage,← Scheme.Hom.comp_apply,e]
    exact Q.inc_mem _)
  refine ⟨z, show z ≫ _ = _ from (cancel_mono Q.inc).mp ?_, ?_⟩
  · rw [Category.assoc,f.bound_inc,← Category.assoc,t,e]
  · rintro w (hw : w ≫ _ = _)
    rw [← cancel_mono P.inc,t]
    refine g _ ?_
    change _ ≫ _ = _
    rw [Category.assoc,← f.bound_inc,← Category.assoc,hw]


lemma closed_model {S : Set Y} (h : IsClosed S) :
    ∃ (Z : Scheme.{0}) (i : Z ⟶ Y), IsClosedImmersion i ∧
      Set.range i = S ∧ (IsIrreducible S → IsIntegral Z) := by
  let P : SchPair := ⟨Y,S,h⟩
  refine ⟨_,P.inc,inferInstance,P.range_inc,fun hs => ?_⟩
  have : IrreducibleSpace P.boundary := isIrreducible_iff_irreducibleSpace.mp hs
  have : IrreducibleSpace P.B :=
    P.boundHomeo.symm.surjective.irreducibleSpace P.boundHomeo.symm.continuous
  exact isIntegral_of_irreducibleSpace_of_isReduced _

variable {k : Type} [Field k] [IsAlgClosed k]


attribute [local instance] IsProjective.of_isClosedImmersion IsProjective.isProper

omit [IsAlgClosed k] in
lemma noeth (s : Y ⟶ Sp k) [LocallyOfFiniteType s] [QuasiCompact s] :
    AlgebraicGeometry.IsNoetherian Y :=
  have := LocallyOfFiniteType.isLocallyNoetherian s
  { toCompactSpace := (quasiCompact_iff_compactSpace s).mp inferInstance }

lemma remove [Resolution.Available] (pos : 0 < ringChar k)
    (s : Y ⟶ Sp k) [IsProjective s] [Nonempty Y] :
    ∃ (C : Scheme.{0}) (f : C ⟶ Y) (U : Set Y), IsOpen U ∧
      IsProjective f ∧ Smooth (f ≫ s) ∧ IsIntegral C ∧
      krullDim C ≤ krullDim Y ∧ Over f U ∧
      (∃ x, f x ∈ U) := by
  have : AlgebraicGeometry.IsNoetherian Y := noeth s
  have h := irreducibleComponent_mem_irreducibleComponents (Classical.ofNonempty : Y)
  obtain ⟨S,op,⟨y,hy⟩,sub⟩ :=
    TopologicalSpace.NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _ h
  obtain ⟨B,i,_,e,g⟩ := closed_model (isClosed_of_mem_irreducibleComponents _ h)
  have := g h.1
  rw [← e] at sub
  obtain ⟨C,r,_,_,sm,_,V,⟨v,hv⟩,_,_⟩ := Resolution.projective pos (i ≫ s)
  let U := S ∩ (i '' (V : Set B)ᶜ)ᶜ
  refine ⟨C,r ≫ i,U,op.inter (i.isClosedMap _ V.isOpen.isClosed_compl).isOpen_compl,
    inferInstance,by rwa [Category.assoc],inferInstance,
    (Dim.birational (i ≫ s) r V ⟨_,hv⟩).trans_le (Dim.sub i), ?_,?_⟩

  · intro K _ t ht
    obtain ⟨z,rfl⟩ := closed_pt i t (sub ht.1)
    have hz : z default ∈ V := by
      by_contra a
      exact ht.2 ⟨_,a,rfl⟩
    simpa only [← Category.assoc,cancel_mono] using iso r V z hz
  · refine ⟨genericPoint C,?_⟩
    rw [Scheme.Hom.comp_apply,r.apply_genericPoint]
    obtain ⟨b,rfl⟩ := sub hy
    refine ⟨((genericPoint_specializes b).map i.continuous).mem_open op hy,?_⟩
    rintro ⟨t,ht,a⟩
    obtain rfl := i.isClosedEmbedding.injective a
    exact ht ((genericPoint_specializes v).mem_open V.isOpen hv)

variable {n : ℕ}

lemma low (s : X ⟶ Sp k) [LocallyOfFiniteType s] [QuasiCompact s]
    (h : krullDim X ≤ 0) (n : ℕ) (i : ℤ) (hi : i ≠ 0) :
    Subsingleton (cohom (ZMod n) X i) := by
  have := noeth s
  have := Dim.finite h
  have : LocallyQuasiFinite s := .of_finite_preimage_singleton _ (fun _ => Set.toFinite _)
  have : IsFinite s := .of_locallyQuasiFinite _
  have := IsTuft.of_integral s (isStrictCenter_field default)
  exact cohom_tuft _ hi

variable [EtExcision.{0}]

lemma step (s : Y ⟶ Sp k) [LocallyOfFiniteType s] [QuasiCompact s]
    (f : X ⟶ Y) [IsProper f] [IrreducibleSpace X] (dim : krullDim X ≤ 1)
    {U : Set Y} (o : IsOpen U) (h : Over f U) (ne : ∃ x, f x ∈ U)
    (n : ℕ) [NeZero n] :
    Function.Surjective (pullH (ZMod n) f 1) ∧
    ∃ (Z : Scheme.{0}) (i : Z ⟶ Y), IsClosedImmersion i ∧ Set.range i ≠ Set.univ ∧
      ∀ y : cohom (ZMod n) Y 2, pullH _ f 2 y = 0 → pullH _ i 2 y = 0 → y = 0 := by
  obtain ⟨Z,i,_,e,_⟩ := closed_model o.isClosed_compl
  have m := EtExcision.isCart (A := ZMod n) (IsPullback.of_hasPullback i f)
    (h.exc i (by rw [e,compl_compl])) isAddTorsion_of_finite

  obtain ⟨x,hx⟩ := ne
  have hg : f (genericPoint X) ∉ Set.range i := by
    rw [e,Set.notMem_compl_iff]
    exact ((genericPoint_specializes x).map f.continuous).mem_open o hx
  have gd := Dim.drop (n := 0) (by simpa using dim) (pullback.snd i f) (by
    rintro ⟨w,t⟩
    apply hg
    rw [← t,← Scheme.Hom.comp_apply,← pullback.condition]
    exact Set.mem_range_self _)
  have v := low (pullback.snd i f ≫ f ≫ s) gd n 1 one_ne_zero
  constructor
  · intro a
    obtain ⟨b,_,t⟩ := (m.mid_exact (i := 1) 0 a).mp (v.elim ..)
    exact ⟨b,t⟩
  · refine ⟨Z,i,inferInstance,fun g => hg (g.symm ▸ Set.mem_univ _),fun y zf zi => ?_⟩
    obtain ⟨t,e⟩ := (m.left_exact (show (1:ℤ)+1=2 from rfl) y).mp ⟨zi,zf⟩
    have tz : t = 0 := v.elim _ _
    rw [tz,map_zero] at e
    exact e.symm


variable [Resolution.Available] {P Q : SchPair}

lemma vanish (pos : 0 < ringChar k) (p : P.X ⟶ Sp k) [IsProjective p]
    [NeZero n] (v : P.H (ZMod n) 2) (zero : CurveZero p v)
    (S : TopologicalSpace.Closeds P.X) :
    ∀ {Y : Scheme.{0}} (j : Y ⟶ P.X) [IsClosedImmersion j],
      Set.range j = S → krullDim Y ≤ 1 →
      pullH _ j 2 (P.π _ 2 v) = 0 := by
  have := noeth p
  induction S using WellFoundedLT.induction with
  | ind S ih =>
    intro Y j _ e dim
    cases isEmpty_or_nonempty Y
    · exact (low (j ≫ p) (krullDim_eq_bot.le.trans bot_le) n 2 (by decide)).elim ..
    obtain ⟨C,f,U,o,_,sm,_,d,h,ne⟩ := remove pos (j ≫ p)
    obtain ⟨Z,i,_,proper,det⟩ := (step (j ≫ p) f (d.trans dim) o h ne n).2
    refine det _ ?_ ?_
    · rcases (d.trans dim).eq_or_lt with de|dl
      · rw [← LinearMap.comp_apply, ← pullH_comp]
        have : IsSFT (f ≫ j ≫ p) := { }
        exact zero (SFT.mk C (f ≫ j ≫ p)) (f ≫ j) (Category.assoc f j p)
          (show IsProjective (f ≫ j ≫ p) from inferInstance) sm
          (show IsIntegral C from inferInstance) de
      · refine (low (f ≫ j ≫ p) ?_ n 2 (by decide)).elim ..
        refine (WithBot.le_coe_iff (b := (0:ℕ∞))).mpr fun a eq => ?_
        have : a < 1 := (WithBot.lt_coe_iff (b := (1:ℕ∞))).mp dl a eq
        exact le_of_not_gt fun hp => this.not_ge (Order.one_le_iff_pos.mpr hp)
    · rw [← LinearMap.comp_apply, ← pullH_comp]
      refine ih ⟨_,(i ≫ j).isClosedEmbedding.isClosed_range⟩ ?_ _ rfl ((Dim.sub i).trans dim)
      change Set.range (i ≫ j) ⊂ (S : Set P.X)
      rw [← e]
      refine ⟨?_,fun g => proper (Set.eq_univ_of_forall fun y => ?_)⟩
      · rintro _ ⟨z,rfl⟩
        exact ⟨i z,rfl⟩
      · obtain ⟨z,hz⟩ := g (Set.mem_range_self y)
        exact ⟨z,j.isClosedEmbedding.injective hz⟩


omit [Resolution.Available] [EtExcision.{0}] in
lemma support (i : X ⟶ Z) [IsClosedImmersion i]
    (j : Y ⟶ Z) [IsClosedImmersion j] (e : Set.range i = Set.range j)
    [IrreducibleSpace Y] :
    krullDim X ≤ krullDim Y ∧ IrreducibleSpace X := by
  let h := i.isClosedEmbedding.isEmbedding.toHomeomorph.trans
    ((Homeomorph.setCongr e).trans j.isClosedEmbedding.isEmbedding.toHomeomorph.symm)
  refine ⟨krullDim_le_of_strictMono h ?_,
    h.symm.surjective.irreducibleSpace h.symm.continuous⟩
  intro a b ab
  exact lt_of_le_not_ge (Specializes.map ab.le h.continuous)
    (fun g => ab.not_ge (h.isInducing.specializes_iff.mp g))


omit [Resolution.Available] [EtExcision.{0}] in
lemma correct [EtIntegralBC.{0}] (f : P.Hom Q) (v : P.H (ZMod n) 2)
    (w : cohom (ZMod n) Q.X 2)
    (hw : pullH _ f.map 2 w = P.π _ 2 v)
    (vw : pullH _ Q.inc 2 w = 0)
    (sur : Function.Surjective (pullH (ZMod n) f.bound 1)) :
    ∃ u, f.pull (ZMod n) 2 u = v := by
  obtain ⟨u,rfl⟩ := (Q.exact_π_inc _ 2 w).mp vw
  have h : (1:ℤ)+1 = 2 := rfl
  obtain ⟨a,ha⟩ := (P.exact_boundary_π _ h (v - f.pull _ 2 u)).mp
    (by rw [map_sub,f.π_pull (ZMod n),hw,sub_self])
  obtain ⟨b,rfl⟩ := sur a
  exact ⟨Q.boundaryMap _ h b + u, by rw [map_add,f.pull_boundary (ZMod n),ha,sub_add_cancel]⟩

public lemma descend [EtIntegralBC.{0}] [FFAlg k]
    (p : P.X ⟶ Sp k) (q : Q.X ⟶ Sp k)
    [IsProjective p] [IsIntegral P.X] (dim : krullDim P.X = 2)
    [IsSFT q] {D : Scheme.{0}} (j : D ⟶ P.X) [IsClosedImmersion j]
    (range : Set.range j = P.boundary) [IsIntegral D] (curve : krullDim D = 1)
    (f : P.Hom Q) [IsFinite f.map]
    (pre : f.map ⁻¹' Q.boundary = P.boundary)
    (hiso : ∃ V : Q.X.Opens, IsIso (f.map ∣_ V) ∧ ∃ x ∈ P.boundary, f.map x ∈ V)
    (hn : (n : k) ≠ 0) (v : P.H (ZMod n) 2) (zero : CurveZero p v) :
    ∃ u, f.pull (ZMod n) 2 u = v := by
  have : NeZero n := ⟨fun h => hn (by rw [h,Nat.cast_zero])⟩
  obtain ⟨V,_,x,hx,hv⟩ := hiso
  have over : Over f.map V := iso f.map V
  have : IsProper (f.bound ≫ Q.inc) := by rw [f.bound_inc]; infer_instance
  have := IsProper.of_comp f.bound Q.inc
  obtain ⟨bd,_⟩ := support P.inc j (P.range_inc.trans range.symm)
  have sur := (step (Q.inc ≫ q) f.bound (bd.trans_eq curve)
    (V.isOpen.preimage Q.inc.continuous) (boundary f pre over)
    (by
      obtain ⟨b,rfl⟩ := show x ∈ Set.range P.inc from P.range_inc.symm ▸ hx
      exact ⟨b,by rw [Set.mem_preimage, ← Scheme.Hom.comp_apply,f.bound_inc]; exact hv⟩) n).1
  obtain ⟨Z,i,_,e,_⟩ := closed_model (Q.closed.union V.isOpen.isClosed_compl)
  have m := EtExcision.isCart (A := ZMod n) (IsPullback.of_hasPullback i f.map)
    (over.exc i (by rw [e,Set.compl_union,compl_compl]; exact Set.inter_subset_right))
    isAddTorsion_of_finite

  let η := genericPoint P.X
  have good : f.map η ∉ Set.range i := by
    rw [e]
    rintro (hb|hn)
    · have hm : η ∈ Set.range j := by rw [range,← pre]; exact hb
      have all : Set.range (𝟙 P.X) = Set.range j :=
        Set.Subset.antisymm (fun y _ =>
          (genericPoint_specializes y).mem_closed j.isClosedEmbedding.isClosed_range hm)
          (fun y _ => ⟨y,rfl⟩)
      have := (support _ _ all).1
      rw [dim,curve] at this
      exact absurd this (by decide)
    · exact hn (((genericPoint_specializes x).map f.map.continuous).mem_open V.isOpen hv)
  let g := pullback.snd i f.map
  have d := Dim.drop (n := 1) dim.le g (by
    rintro ⟨w,wη⟩
    apply good
    unfold η
    rw [← wη,← Scheme.Hom.comp_apply,← pullback.condition]
    exact Set.mem_range_self _)
  have t := vanish (ff_prime k).pos p v zero
    ⟨_,g.isClosedEmbedding.isClosed_range⟩ g rfl d
  obtain ⟨w,hw,ew⟩ := (m.mid_exact (i := 2) 0 (P.π _ 2 v)).mp
    (by rw [map_zero]; exact t.symm)
  refine correct f v w ew ?_ sur
  obtain ⟨z,hz⟩ := IsClosedImmersion.exists_lift_of_reduced Q.inc i (by
    rw [Q.range_inc,e]
    exact Set.subset_union_left)
  change pullH _ i 2 w = 0 at hw
  rw [← hz, pullH_comp, LinearMap.comp_apply,hw,map_zero]

end Singular
end OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceTate
