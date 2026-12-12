import OAI.Geometry.DiskEmbedding.TorusMarkings

/-!
Narrowing the exit tori exposes extra annuli. Collar maps across these annuli extend a marked
boundary identification to a torus model of the stage.
-/

namespace OAI.Geometry.DiskEmbedding

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open Replication HandleStages TowerReduction OAI.Topology.Shrinking

variable {ι : Type} [Finite ι] {p : AttachingChart}

abbrev boundaryMarking (a : Stage p ι) : MarkedBoundary ι Ambient where
  carrier := a.side
  outer x y := torusPoint p x y 1
  inner i x y := torusPoint (a.exit i) x y 1

abbrev outerHalf := Icc ((1 : ℝ)/2) 1

structure RecessedStage (a : Stage p ι) where
  collarBase : Set Ambient
  side_subset : a.side ⊆ collarBase
  exit_subset i : attachingImage (a.exit i) ⊆ collarBase
  exit_disjoint_side i : Disjoint ((a.exit i) '' HandleStages.openAttachingRegion) a.side
  collar : Ambient×ℝ→Ambient
  cont : ContinuousOn collar (collarBase×ˢouterHalf)
  inj : InjOn collar (collarBase×ˢouterHalf)
  mapsTo : MapsTo collar (collarBase×ˢouterHalf) a.carrier
  at_one : ∀b ∈ collarBase, collar (b, 1) = b
  exit_condition i : ∀t ∈ collarBase×ˢouterHalf, collar t ∈ attachingImage (a.exit i) → t.2 = 1
  collar_outer : ∀x y t, t ∈ outerHalf→ collar (torusPoint p x y 1, t) = torusPoint p x y t
  outer_condition : ∀v ∈ collarBase×ˢouterHalf, collar v ∈ attachingImage p→ ∃x y, v.1 = torusPoint p x y 1

namespace RecessedStage
variable {a : Stage p ι} (k : RecessedStage a)

abbrev circle (w : Topology.Cell.SquareCircle) := circleVal (squareCircleHomeo w)

lemma outerHalf_subset {x} (u : x ∈ outerHalf) : x ∈ Ioc 0 1 :=
  ⟨lt_of_lt_of_le (by norm_num) u.1, u.2⟩

lemma one_mem_outerHalf : (1 : ℝ) ∈ outerHalf := ⟨by norm_num, le_rfl⟩

lemma circle_injective : Injective circle := Subtype.val_injective.comp squareCircleHomeo.injective

variable {r t b e : ℝ}
attribute [local simp] norm_circleVal

lemma polarPoint_mem (x y : Topology.Cell.SquareCircle) (u : r ∈ outerHalf) :
    polarPoint (squareCircleHomeo x) (squareCircleHomeo y) r ∈ HandleStages.attachingRegion 1 := by
 simp [polarPoint, abs_of_pos (outerHalf_subset u).1, u.2]

lemma torusPoint_mem (p : AttachingChart) (x y : Topology.Cell.SquareCircle) (u : r ∈ outerHalf) :
    torusPoint p x y r ∈ attachingImage p :=
 ⟨_, polarPoint_mem x y u, rfl⟩

lemma torusPoint_inj {q : AttachingChart} {x y z w : Topology.Cell.SquareCircle} (v : r ∈ outerHalf)
    (u : t ∈ outerHalf)
     (d : torusPoint q x y r = torusPoint q z w t) : x = z ∧ y = w ∧ r = t := by
 obtain ⟨h, g⟩ :=
   Prod.ext_iff.mp (q.regularEmbeddingOn.inj (polarPoint_mem x y v) (polarPoint_mem z w u) d)
 change r • circleVal (squareCircleHomeo y) = t • circleVal (squareCircleHomeo w) at g
 have j := congrArg Norm.norm g
 rw[norm_smul_of_nonneg (outerHalf_subset v).1.le, norm_smul_of_nonneg (outerHalf_subset u).1.le,
     norm_circleVal, norm_circleVal, mul_one, mul_one] at j
 subst t
 exact ⟨circle_injective h, circle_injective (smul_right_injective _ (outerHalf_subset v).1.ne' g),
     rfl⟩

lemma mem_boundaryTorus (x y : Topology.Cell.SquareCircle) :
    (circleVec x, y) ∈ Replication.boundaryTorus :=
  (Replication.mem_boundaryTorus _).mpr (norm_circleVec x)

private abbrev exitRadius (r b : ℝ) := 1-b*(1-r)

private abbrev collarTime (r b : ℝ) := 1-(1-b)*(1-r)

abbrev unitIntervalSet := Icc (0 : ℝ) 1

private lemma exitRadius_mem (v : r ∈ outerHalf) (u : b ∈ unitIntervalSet) :
    exitRadius r b ∈ outerHalf := by
 unfold exitRadius
 constructor <;> nlinarith[v.1, v.2, u.1, u.2]

private lemma collarTime_mem (v : r ∈ outerHalf) (u : b ∈ unitIntervalSet) :
    collarTime r b ∈ outerHalf := by
 exact exitRadius_mem v (b := 1-b) ⟨by linarith[u.2], by linarith[u.1]⟩

private abbrev annulusRadius (b : ℝ) := 1-b/2

lemma annulusRadius_mem (u : b ∈ unitIntervalSet) : annulusRadius b ∈ outerHalf :=
  ⟨by dsimp[annulusRadius];linarith[u.2], by dsimp[annulusRadius];linarith[u.1]⟩

abbrev annulusPoint (x y : Topology.Cell.SquareCircle) (b : ℝ) : TorusChart :=
  (annulusRadius b•circleVec x, y)

lemma norm_annulusPoint (x y) (d : b ∈ unitIntervalSet) :
    ‖(annulusPoint x y b).1‖ = annulusRadius b := by
 dsimp only [annulusPoint];rw[norm_smul_of_nonneg (outerHalf_subset (annulusRadius_mem d)).1.le, norm_circleVec, mul_one]

lemma mem_annulus (x y) (d : b ∈ unitIntervalSet) : annulusPoint x y b ∈ TorusFamily.collar :=
  (TorusFamily.mem_collar _).mpr ((norm_annulusPoint x y d).symm ▸ annulusRadius_mem d)

lemma annulusPoint_inj {x y z w : Topology.Cell.SquareCircle} (a : b ∈ unitIntervalSet)
    (d : t ∈ unitIntervalSet)
    (v : annulusPoint x y b = annulusPoint z w t) : x = z ∧ y = w ∧ b = t := by
 obtain ⟨f, s⟩ := Prod.ext_iff.mp v
 have q := norm_annulusPoint x y a
 rw[v, norm_annulusPoint _ _ d] at q
 obtain rfl:b=t:=by unfold annulusRadius at q;linarith
 exact ⟨circleVec_injective (smul_right_injective _ (outerHalf_subset (annulusRadius_mem a)).1.ne'
       f), s, rfl⟩

abbrev AnnulusCoord := Topology.Cell.SquareCircle×Topology.Cell.SquareCircle×ℝ

abbrev annulusDomain : Set AnnulusCoord := univ×ˢuniv×ˢunitIntervalSet

abbrev annulusMap (z : AnnulusCoord) := annulusPoint z.1 z.2.1 z.2.2

lemma image_annulusMap : annulusMap '' annulusDomain = TorusFamily.collar := by
 apply Subset.antisymm
 · rintro _ ⟨⟨x, y, b⟩, ⟨-, -, d⟩, rfl⟩
   exact mem_annulus x y d
 rintro ⟨m, y⟩ u
 have v : ‖m‖ ∈ outerHalf := (TorusFamily.mem_collar _).mp u
 let w := norm_pos_iff.mp (outerHalf_subset v).1
 let x := squareSphereHomeo.symm (Topology.Cell.RadialHomeomorphism.dir w)
 have pa : m = ‖m‖ • circleVec x := Topology.Cell.RadialHomeomorphism.norm_smul_dir w
 let t := 2*(1-‖m‖)
 exact ⟨(x, y, t), ⟨mem_univ _, mem_univ _,
    ⟨by dsimp[t];linarith[v.2],by dsimp[t];linarith[v.1]⟩⟩,
   Prod.ext
    (Eq.trans (congrArg (· • circleVec x) (show annulusRadius t = ‖m‖ by dsimp [annulusRadius,t];ring)) pa.symm) rfl⟩

@[fun_prop] lemma continuous_annulusMap : Continuous annulusMap := by
  unfold annulusMap annulusPoint annulusRadius;fun_prop

private abbrev exitCollarPoint (i : ι) (x y : Topology.Cell.SquareCircle) (b r : ℝ) : Ambient×ℝ :=
     (torusPoint (a.exit i) x y (exitRadius r b), collarTime r b)

abbrev exitCollarMap (a : Stage p ι) (i : ι) (z : AnnulusCoord×ℝ) : Ambient×ℝ :=
   exitCollarPoint (a := a) i z.1.1 z.1.2.1 z.1.2.2 z.2

omit [Finite ι] in
lemma continuousOn_exitCollarMap (i : ι) :
    ContinuousOn (exitCollarMap a i) (annulusDomain×ˢouterHalf) := by
 apply ContinuousOn.prodMk
 · apply (a.exit i).regularEmbeddingOn.continuousOn.comp'
   · change ContinuousOn (fun z : AnnulusCoord×ℝ => (circle z.1.1,
           exitRadius z.2 z.1.2.2 • circle z.1.2.1)) _
     unfold exitRadius;fun_prop
   intro z u; exact polarPoint_mem _ _ (exitRadius_mem u.2 u.1.2.2)
 unfold collarTime;fun_prop

variable (i : ι)

omit [Finite ι] in
lemma exitCollarPoint_mem (x y) (d : b ∈ unitIntervalSet) (t : r ∈ outerHalf) :
    (exitCollarPoint (a := a) i x y b r).1 ∈ attachingImage (a.exit i) :=
 torusPoint_mem (a.exit i) x y (exitRadius_mem t d)

omit [Finite ι] in
lemma mapsTo_exitCollarMap :
    MapsTo (exitCollarMap a i) (annulusDomain×ˢouterHalf) (k.collarBase×ˢouterHalf) := fun _ u =>
   ⟨k.exit_subset _ (exitCollarPoint_mem _ _ _ u.1.2.2 u.2), collarTime_mem u.2 u.1.2.2⟩

omit [Finite ι] in
lemma injOn_exitCollarMap {B : Set ℝ} (d : B ⊆ Ico (1/2) 1) :
  InjOn (exitCollarMap a i) (annulusDomain×ˢB) := by
 rintro ⟨⟨x, y, b⟩, r⟩ ⟨⟨-, -, l⟩, m⟩ ⟨⟨z, w, t⟩, s⟩ ⟨⟨-, -, u⟩, n⟩ eq
 obtain ⟨j, g⟩ := Prod.ext_iff.mp eq
 obtain ⟨rfl, rfl, f⟩ := torusPoint_inj (exitRadius_mem (Ico_subset_Icc_self (d m)) l)
                            (exitRadius_mem (Ico_subset_Icc_self (d n)) u) j
 change collarTime r b = collarTime s t at g
 unfold exitRadius at f; unfold collarTime at g
 obtain rfl:r=s:=by linarith
 obtain rfl:b=t:=by nlinarith [(d n).2]
 rfl

variable (C : TorusFamily ι)

section stitching
variable {B : Set ℝ} (d : B ⊆ Ico (1/2) 1) (u : IsCompact B)

private lemma heights_subset (d : B ⊆ Ico (1/2) 1) : B ⊆ outerHalf := d.trans Ico_subset_Icc_self

lemma compact_annulusDomain : IsCompact annulusDomain :=
 isCompact_univ.prod (isCompact_univ.prod isCompact_Icc)

lemma injOn_annulusMap : InjOn annulusMap annulusDomain := by
 rintro ⟨x, y, b⟩ ⟨-, -, l⟩ ⟨z, w, t⟩ ⟨-, -, u⟩ v
 obtain ⟨rfl, rfl, rfl⟩ := annulusPoint_inj l u v
 rfl

private abbrev modelCollarMap (i : ι) : AnnulusCoord×ℝ→TorusChart×ℝ :=
  Prod.map (C.e i ∘ annulusMap) id

lemma mapsTo_solid : MapsTo annulusMap annulusDomain solidTorus :=
 mapsTo_iff_image_subset.mpr (by rw [image_annulusMap];exact TorusFamily.collar_sub)

def exitCollarGraph : Topology.CompactGraph ((C.e i '' TorusFamily.collar) ×ˢ B)
    (exitCollarMap a i '' (annulusDomain ×ˢ B)) := Topology.CompactGraph.ofImages
 (compact_annulusDomain.prod u)
 (modelCollarMap C i) (exitCollarMap a i)
 ((C.cont i).comp continuous_annulusMap.continuousOn mapsTo_solid |>.prodMap
     continuous_id.continuousOn)
 ((continuousOn_exitCollarMap i).mono (Set.prod_mono_right (heights_subset d)))
 (by rw[modelCollarMap, prodMap_image_prod, image_comp, image_annulusMap, image_id])
 rfl
 (fun _ v _ w =>
   (((C.inj i).comp injOn_annulusMap mapsTo_solid).prodMap (injOn_id B)).eq_iff v w |>.trans
     (((injOn_exitCollarMap _ d).eq_iff v w)).symm)

variable (a)

omit [Finite ι] in
lemma mem_exit (z : AnnulusCoord×ℝ) (h : z ∈ annulusDomain×ˢouterHalf) :
    (exitCollarMap a i z).1 ∈ attachingImage (a.exit i) :=
 exitCollarPoint_mem _ _ _ h.1.2.2 h.2

omit [Finite ι] in
lemma exitGraphs_agree (j : ι) :
    Topology.CompactGraph.Agrees (exitCollarGraph (a := a) i C d u)
      (exitCollarGraph (a := a) j C d u) := by
 by_cases n : i = j
 · subst j; intro;intros;exact (exitCollarGraph i C d u).eq_iff (by assumption) (by assumption)

 rintro _ _ _ _ ⟨m, b, rfl, rfl⟩ ⟨v, e, rfl, rfl⟩
 constructor
 · intro t; exact (n (C.index_point_unique i (mapsTo_solid b.1) (mapsTo_solid e.1) (Prod.ext_iff.mp t).1).1).elim
 intro t
 exact (disjoint_left.mp (a.disjoint_exits n)
     (congrArg Prod.fst t ▸ mem_exit a i _ ⟨b.1, heights_subset d b.2⟩)
     (mem_exit a j _ ⟨e.1, heights_subset d e.2⟩)).elim

abbrev exitCollars (a : Stage p ι) (B : Set ℝ):=⋃i, exitCollarMap a i '' (annulusDomain×ˢB)

def collarGraph :
    Topology.CompactGraph ((⋃i, C.e i '' TorusFamily.collar) ×ˢ B) (exitCollars a B) :=
 (Topology.CompactGraph.finiteUnion finite_univ (fun i => exitCollarGraph (a := a) i C d u)
     (fun i _ j _ => exitGraphs_agree ..)).cast
   (by simp [iUnion_prod_const]) (by simp [exitCollars])

variable {a C}

abbrev sideGraph (P : Topology.CompactGraph C.complement a.side) :=
      P.prod (Topology.CompactGraph.refl u)

variable (P : Topology.CompactGraph C.complement a.side)
  (q : ∀ (i : ι) (x y : Topology.Cell.SquareCircle), P.rel (C.e i (circleVec x, y))
      (torusPoint (a.exit i) x y 1))

@[simp] lemma annulusPoint_zero(x y) : annulusPoint x y 0 = (circleVec x, y) := by
  simp [annulusPoint, annulusRadius]

lemma annulusPoint_one (x y) : annulusPoint x y 1 = ((1/2 : ℝ)•circleVec x, y) :=
  Prod.ext (congrArg (·•circleVec x) (show annulusRadius 1 = 1/2 by dsimp[annulusRadius];norm_num)) rfl

omit [Finite ι] in
@[simp] lemma exitCollarPoint_zero (x y r) :
    exitCollarPoint (a:=a) i x y 0 r=(torusPoint (a.exit i) x y 1,r):=by simp [exitCollarPoint,exitRadius,collarTime]

omit [Finite ι] in
lemma exitCollarPoint_one (x y r) :
    exitCollarPoint (a:=a) i x y 1 r=(torusPoint (a.exit i) x y r,1):=by simp[exitCollarPoint,exitRadius,collarTime]

include q k in
lemma graphs_agree :
   (sideGraph u P).Agrees (collarGraph a C d u) := by
 rintro m l _ _ e ⟨j, -, ⟨⟨x, y, b⟩, r⟩, ⟨⟨-, -, v⟩, t⟩, rfl, rfl⟩
 change _ = (C.e j (annulusPoint x y b), r) ↔ _ = exitCollarPoint j x y b r
 have g (h : b = 0) :
     (sideGraph u P).rel (C.e j (annulusPoint x y b), r) (exitCollarPoint (a := a) j x y b r) := by
   rw[h, annulusPoint_zero, exitCollarPoint_zero]
   exact ⟨q .., Topology.CompactGraph.refl_rel.mpr ⟨t, rfl⟩⟩

 by_cases h : b = 0
 · exact (sideGraph u P).eq_iff e (g h)
 constructor
 · rintro rfl
   have m :=
     (C.mem_complement_iff j (TorusFamily.collar_sub (mem_annulus x y v))).mp
       ((sideGraph u P).mem_dom e).1
   apply False.elim ∘ h
   have t := (norm_annulusPoint x y v).symm.trans ((Replication.mem_boundaryTorus _).mp m)
   unfold annulusRadius at t; linarith

 rintro rfl
 have w : exitRadius r b < 1 :=
   sub_lt_self _ (mul_pos (lt_of_le_of_ne v.1 (Ne.symm h)) (by linarith[(d t).2]))
 exact (disjoint_left.mp (k.exit_disjoint_side j)
      (mem_image_of_mem _ (mem_openAttachingRegion ⟨(outerHalf_subset (exitRadius_mem (heights_subset d t) v)).1, w⟩))
      ((sideGraph u P).mem_ran e).1).elim

abbrev collarDomain (a : Stage p ι) (B : Set ℝ) := a.side ×ˢ B ∪ exitCollars a B

include d in
omit [Finite ι] in
lemma domain_subset : collarDomain a B ⊆ k.collarBase×ˢouterHalf := by
 apply union_subset (prod_mono k.side_subset (heights_subset d))
 apply iUnion_subset
 rintro i _ ⟨_, b, rfl⟩
 exact k.mapsTo_exitCollarMap _ ⟨b.1, heights_subset d b.2⟩

def combinedGraph (q : ∀ (i : ι) (x y : Topology.Cell.SquareCircle), P.rel (C.e i (circleVec x, y))
      (torusPoint (a.exit i) x y 1)) :
    Topology.CompactGraph (C.narrow.complement×ˢB) (collarDomain a B) :=
  ((sideGraph u P).paste _ (graphs_agree k d u P q)).cast (by rw[C.complement_narrow, union_prod])
    rfl

include d
omit [Finite ι] in
lemma mem_attaching_band {x : Ambient} (t : x ∈ k.collar '' collarDomain a B)
    (h : x ∈ attachingImage p) :
    ∃s ∈ B, ∃b y, x = torusPoint p b y s := by
 obtain ⟨v, w, rfl⟩ := t
 obtain ⟨x, y, r⟩ := k.outer_condition v (k.domain_subset d w) h
 have lot : v.2 ∈ B := by
   rcases w with m|m
   · exact m.2
   obtain ⟨j, q, e, rfl⟩ := mem_iUnion.mp m
   exact (disjoint_left.mp (a.disjoint_attaching j)
       (r.symm ▸ torusPoint_mem p x y one_mem_outerHalf) (mem_exit _ _ _ ⟨e.1, heights_subset d e.2⟩)).elim
 refine ⟨_, lot, x, y, ?_⟩
 refine Eq.trans ?_ (k.collar_outer x y _ (heights_subset d lot))
 exact congrArg k.collar (Prod.ext r rfl)

omit [Finite ι] in
lemma mem_exit_band (i : ι) {x : Ambient} (t : x ∈ k.collar '' collarDomain a B)
    (h : x ∈ attachingImage (a.exit i)) :
    ∃s ∈ B, ∃b y, x = torusPoint (a.exit i) b y s := by
 obtain ⟨⟨v, q⟩, w, rfl⟩ := t
 obtain rfl : q = 1 := k.exit_condition i _ (k.domain_subset d w) h
 rw[k.at_one _ (k.domain_subset d w).1] at h ⊢
 rcases w with m|m
 · exact (lt_irrefl _ (d m.2).2).elim
 obtain ⟨j, ⟨⟨x, y, b⟩, s⟩, ⟨f, g⟩, r⟩ := mem_iUnion.mp m

 obtain rfl : i = j := Classical.byContradiction fun n => disjoint_left.mp (a.disjoint_exits n) h
     (congrArg Prod.fst r ▸ mem_exit a j _ ⟨f, heights_subset d g⟩)
 obtain rfl : b = 1 := by
   have l : collarTime s b = 1 := congrArg Prod.snd r
   unfold collarTime at l
   nlinarith [(d g).2, f.2.2.2]

 exact ⟨s, g, x, y, congrArg Prod.fst (r.symm.trans (exitCollarPoint_one _ _ _ _))⟩

end stitching

section Score
variable {C} {T : HeightInterval} (d : RadiusParam T)
variable (q : RealizesMarking (boundaryMarking a) C) (v : 1/2 ≤ d.r T.left)

include q k v in
lemma exists_torusModel :
    ∃x : Stage.TorusModel C.narrow d a, x.patch = k.collar '' collarDomain a (d.r '' T.full) := by
 obtain ⟨P, w, e⟩ := q.exists_graph
 change ∀i x y, P.rel (C.e i (circleVec x, y)) (torusPoint (a.exit i) x y 1) at e
 let B := d.r '' T.full
 have u : IsCompact B := isCompact_Icc.image_of_continuousOn d.cont
 have t : B ⊆ Ico (1/2) 1 := by
   rintro _ ⟨s, r, rfl⟩
   exact ⟨v.trans (d.strictMonoOn.monotoneOn T.left_mem r r.1),
       (d.strictMonoOn.monotoneOn r T.right_mem r.2).trans_lt d.bound⟩

 let climb : Topology.CompactGraph (C.narrow.complement×ˢT.full) (C.narrow.complement×ˢB) :=
     (Topology.CompactGraph.refl C.narrow.compact_complement).prod
       (Topology.CompactGraph.ofContinuousOn isCompact_Icc d.r d.cont rfl d.strictMonoOn.injOn)
 let s := k.combinedGraph t u P e
 let down : Topology.CompactGraph (collarDomain a B) (k.collar '' collarDomain a B) :=
    Topology.CompactGraph.ofContinuousOn s.ran_compact k.collar (k.cont.mono (k.domain_subset t)) rfl (k.inj.mono (k.domain_subset t))

 refine ⟨⟨_, mapsTo_iff_image_subset.mp (k.mapsTo.mono_left (k.domain_subset t)),
       climb.trans (s.trans down), ?_, ?_, ?_, ?_⟩, rfl⟩
 · intro x y r b
   have i : d.r r ∈ B := mem_image_of_mem _ b
   have g : s.rel ((circleVec x, y), d.r r) (torusPoint p x y 1, d.r r) :=
       Or.inl ⟨w x y, Topology.CompactGraph.refl_rel.mpr ⟨i, rfl⟩⟩
   exact ⟨(_, d.r r), ⟨Topology.CompactGraph.refl_rel.mpr ⟨(s.mem_dom g).1, rfl⟩,
         Topology.CompactGraph.ofContinuousOn_rel.mpr ⟨b, rfl⟩⟩, _,
         g, Topology.CompactGraph.ofContinuousOn_rel.mpr ⟨s.mem_ran g, k.collar_outer _ _ _ (heights_subset t i)⟩⟩
 · intro j x y r b
   have i : d.r r ∈ B := mem_image_of_mem _ b
   have g : s.rel ((C.narrow.embedding j).e (circleVec x, y), d.r r)
                 (torusPoint (a.exit j) x y (d.r r), 1) :=
      Or.inr ⟨j, mem_univ j, ((x, y, 1), d.r r),
        ⟨⟨mem_univ _, mem_univ _, ⟨zero_le_one, le_rfl⟩⟩, i⟩,
        Prod.ext ((congrArg _ (annulusPoint_one x y)).trans (C.narrow_apply _ _ (boundaryTorus_subset (RecessedStage.mem_boundaryTorus _ _))).symm) rfl,
        exitCollarPoint_one _ _ _ _⟩
   exact ⟨(_, d.r r), ⟨Topology.CompactGraph.refl_rel.mpr ⟨(s.mem_dom g).1, rfl⟩,
         Topology.CompactGraph.ofContinuousOn_rel.mpr ⟨b, rfl⟩⟩, _,
         g, Topology.CompactGraph.ofContinuousOn_rel.mpr ⟨s.mem_ran g, k.at_one _ ((k.domain_subset t (s.mem_ran g)).1)⟩⟩

 · intro y h
   obtain ⟨_, ⟨r, m, rfl⟩, z, b, e'⟩ := k.mem_attaching_band t h.1 h.2
   exact ⟨_, _, _, m, e'⟩
 intro i y h
 obtain ⟨_, ⟨r, m, rfl⟩, z, b, e'⟩ := k.mem_exit_band t i h.1 h.2
 exact ⟨_, _, _, m, e'⟩

end Score

private lemma eventually_mapsTo {X : Type}[TopologicalSpace X]
  {W : Set X}{g : X×ℝ→Ambient}{V : Set Ambient}
  (u : IsCompact W)(h : ContinuousOn g (W×ˢouterHalf))(o : IsOpen V)
  (d : ∀x ∈ W, g (x, 1) ∈ V) :
  ∀ᶠ t in 𝓝[<] 1, MapsTo g (W×ˢIco t 1) V := by
 obtain ⟨n, m, l⟩ := _root_.continuousOn_iff'.mp h _ o
 have b : W×ˢ({1} : Set ℝ) ⊆ n := by
   rintro ⟨x, _⟩ ⟨p, q⟩; obtain rfl := mem_singleton_iff.mp q
   exact (l.le (show (x, 1) ∈ _ from ⟨d x p, p, one_mem_outerHalf⟩)).1
 obtain ⟨_, y, -, i, w, F, H⟩ := generalized_tube_lemma u isCompact_singleton m b
 obtain ⟨L, z, j⟩ :=
   mem_nhdsLT_iff_exists_Ico_subset.mp (mem_nhdsWithin_of_mem_nhds
       (i.mem_nhds (F (mem_singleton _))))
 filter_upwards [Ico_mem_nhdsLT z, Ico_mem_nhdsLT (by norm_num : (1 : ℝ)/2 < 1)] with e E G
 exact fun a c => (l.ge ⟨H ⟨w c.1, j ⟨E.1.trans c.2.1, c.2.2⟩⟩,
    c.1, G.1.trans c.2.1, c.2.2.le⟩).1

include k in
theorem admits_narrow_model (q : RealizesMarking (boundaryMarking a) C) :
    a.AdmitsModel C.narrow := by
 intro V o d
 have J := eventually_mapsTo a.compact_side (k.cont.mono (prod_mono_left k.side_subset))
    o (by intro x m;rw[k.at_one x (k.side_subset m)]; exact d m)
 have G (i : ι) :
     ∀ᶠ t in 𝓝[<] 1, MapsTo (k.collar ∘ exitCollarMap a i) (annulusDomain×ˢIco t 1) V := by
    refine eventually_mapsTo compact_annulusDomain (k.cont.comp (continuousOn_exitCollarMap i)
        (k.mapsTo_exitCollarMap i)) o ?_
    rintro ⟨x, y, b⟩ u
    have w := d (q.exists_graph.choose.mem_ran (q.exists_graph.choose_spec.2 i x y))
    rw[comp_apply]
    simpa only [exitCollarMap, exitCollarPoint, collarTime, exitRadius, sub_self, mul_zero,
        sub_zero, k.at_one _ (k.exit_subset i (torusPoint_mem _ x y one_mem_outerHalf))] using w

 filter_upwards [J, eventually_all.mpr G, Ico_mem_nhdsLT (by norm_num : (1 : ℝ)/2 < 1)]
     with ε r w t
 intro T h l
 obtain ⟨x, e⟩ := k.exists_torusModel h q (t.1.trans l.le)
 refine ⟨x, e ▸ ?_⟩

 have Z : h.r '' T.full ⊆ Ico ε 1 := by
   rintro _ ⟨s, f, rfl⟩
   exact ⟨l.le.trans (h.strictMonoOn.monotoneOn T.left_mem f f.1),
       (h.strictMonoOn.monotoneOn f T.right_mem f.2).trans_lt h.bound⟩
 rintro _ ⟨_, b, rfl⟩
 rcases b with j|j
 · exact r ⟨j.1, Z j.2⟩
 obtain ⟨i, _, u, rfl⟩ := mem_iUnion.mp j
 exact w i ⟨u.1, Z u.2⟩

include k in
theorem models_of_marking {u} (j : HasTorusModels (boundaryMarking a) u) :
    (∃ C, a.AdmitsModel C ∧ (u → HasPlugs C)) ∧ (u → AdmitsFolds a) := by
 constructor
 · obtain ⟨C, q, r⟩ := j.model
   exact ⟨_, k.admits_narrow_model _ q, r⟩
 intro b t l m n ε d
 obtain ⟨C, q, r⟩ := j.tilt b t l m n ε d
 exact ⟨_, k.admits_narrow_model _ q, r⟩

end RecessedStage

omit [Finite ι] in
theorem HasTorusModels.transfer {X : Type} [TopologicalSpace X] [T2Space X]
    {L : MarkedBoundary ι X}{A : MarkedBoundary ι Ambient}(b :
        Topology.CompactGraph L.carrier A.carrier)
    (f : ∀x y, b.rel (L.outer x y) (A.outer x y))
    (g : ∀i x y, b.rel (L.inner i x y) (A.inner i x y))
    {u : Prop}(j : HasTorusModels L u) : HasTorusModels A u := by
 have t {C : TorusFamily ι}(q : RealizesMarking L C) : RealizesMarking A C := by
   obtain ⟨p, w, e⟩ := q.exists_graph
   exact ⟨p.trans b, fun x y => ⟨_, w x y, f x y⟩, fun i x y => ⟨_, e i x y, g i x y⟩⟩
 refine ⟨j.model.imp fun _ ⟨p, e⟩ => ⟨t p, e⟩, fun w a c l r ε n =>
    (j.tilt w a c l r ε n).imp fun _ ⟨p, e⟩ => ⟨t p, e⟩⟩

end

end OAI.Geometry.DiskEmbedding
