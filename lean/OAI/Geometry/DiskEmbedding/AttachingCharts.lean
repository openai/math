import OAI.Geometry.DifferentialTopology.Surgery.FramedSurfaces
import OAI.Geometry.DiskEmbedding.FramingTwist
import OAI.Geometry.DiskEmbedding.TorusCharts

/-!
Assemble the local handle charts and exit twists along the punctured base. Their compatible
markings give a torus model of the whole attaching region.
-/

namespace OAI.Geometry.DiskEmbedding.AttachingCharts

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open Replication
open SquareParam
open HandleStages (squareCircleHomeo complexToSquare)
open DifferentialTopology
open DifferentialTopology.Surgery (TorusAxis complexMk TwoTorus torusPatch PuncturedTorus)
open scoped CircleHomeo

def ValidRadii (δ ρ : ℝ) := 0 < δ ∧ 0 < ρ ∧ ρ < δ ∧ 8*ρ < 1

lemma eventually_validRadii {δ} (t : 0 < δ) : ∀ᶠρ in 𝓝[>] 0, ValidRadii δ ρ := by
 filter_upwards [self_mem_nhdsWithin, (nhdsWithin_le_nhds (s := Ioi 0)
   (gt_mem_nhds t)), (nhdsWithin_le_nhds (s := Ioi 0)
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/8)))] with ρ (b:0<ρ) (c:ρ<δ) (d:ρ<1/8)
 exact ⟨t, b, c, by linarith⟩

private def scaleEquiv (v : ℝ) (n : v ≠ 0) : ℝ≃L[ℝ]ℝ := .smulLeft (Units.mk0 v n)

private def outerChart : LinearChart where
   L := Complex.equivRealProdCLM.trans (ContinuousLinearEquiv.prodCongr
     (scaleEquiv (1/8) (by norm_num)) (scaleEquiv (1/8) (by norm_num)))
   small {x} h := by
     change ‖((1/8 : ℝ)*x.re, (1/8 : ℝ)*x.im)‖ < 1
     have a := Complex.abs_re_le_norm x
     have b := Complex.abs_im_le_norm x
     simp [Prod.norm_def]
     constructor<;>linarith

variable {δ ρ : ℝ}

private def innerChart (s : ValidRadii δ ρ) (r : TorusAxis) : LinearChart where
   L := (Complex.equivRealProdCLM.trans (ContinuousLinearEquiv.prodComm _ _ _)).trans
        (ContinuousLinearEquiv.prodCongr
          (scaleEquiv (r.signed (ρ/δ)) (by
             rw [← r.signed_zero, r.signed_inj.ne_iff]
             have := s.1; have := s.2.1;positivity))
          (scaleEquiv (-8*ρ) (by have:=s.2.1;exact mul_ne_zero (by norm_num) (ne_of_gt s.2.1))))
   small {x} d := by
     change ‖((r.signed (ρ/δ)*x.im, -8*ρ*x.re) : Topology.Cell.Plane)‖ < 1
     have a := Complex.abs_re_le_norm x
     have b := Complex.abs_im_le_norm x
     rw[Prod.norm_def, max_lt_iff]
     simp only [Real.norm_eq_abs, show |r.signed (ρ/δ)|=ρ/δ from by
        cases r <;> simp [TorusAxis.signed, abs_of_pos (div_pos s.2.1 s.1)],
        abs_mul, abs_neg, abs_of_pos s.2.1,abs_of_pos (by norm_num :0<(8:ℝ))]
     exact ⟨lt_of_le_of_lt (mul_le_of_le_one_right (div_pos s.2.1 s.1).le (b.trans d))
              ((div_lt_one s.1).mpr s.2.2.1),
           lt_of_le_of_lt (mul_le_of_le_one_right (by have:=s.2.1;positivity) (a.trans d)) s.2.2.2⟩

def scaledCharts (s : ValidRadii δ ρ) : ThreeCharts where
   chart
    | .none => outerChart
    | .some r => innerChart s r

lemma scaled_outer_apply (s : ValidRadii δ ρ) (z : ℂ) (y : Topology.Cell.SquareCircle) :
    (scaledCharts s).coord none z y = (torusPatch z, y) := by
   change (outerDiskChart ((1/8 : ℝ)*z.re, (1/8 : ℝ)*z.im), y) = _
   unfold outerDiskChart torusPatch DifferentialTopology.Surgery.torusParam DifferentialTopology.Surgery.DiskPatch.chart
   simp [Surgery.centerPatch, Surgery.squareCenter]
   constructor<;>(congr 1;ring)

lemma outer_hole_eq (s : ValidRadii δ ρ) :
    (scaledCharts s).openImage none = (PuncturedTorus×ˢuniv)ᶜ := by
  ext a
  constructor
  · rintro ⟨z, h, t, rfl⟩ m
    rw[scaled_outer_apply] at m
    exact m.1 ⟨_, mem_ball_zero_iff.mpr h, rfl⟩
  intro d
  obtain ⟨z, h, c⟩ : a.1 ∈ torusPatch '' ball 0 1 := notMem_compl_iff.mp (fun t => d ⟨t, trivial⟩)
  exact ⟨_, mem_ball_zero_iff.mp h, _, (scaled_outer_apply ..).trans (Prod.ext c rfl)⟩

lemma inner_chart_bound {s : ValidRadii δ ρ} {r : TorusAxis} {x z} (t : ‖z‖ ≤ 1) :
    let g := (scaledCharts s).coord (some r) z x
    g.1 ∈ PuncturedTorus ∧ ∀v : ℂ, ‖v‖ ≤ 1→ g.1 ≠ torusPatch v := by
 intro g

 have c(v)(h : ‖v‖ ≤ 1)(e : g.1 = torusPatch v) : False := by
   have u := scaled_outer_apply s v g.2
   exact nomatch ((scaledCharts s).unique t h (show g = _ from (show g =
           (torusPatch v, g.2) from Prod.ext e rfl).trans u.symm)).1
 exact ⟨fun w => by obtain ⟨z, j, m⟩ := w;exact c z (mem_ball_zero_iff.mp j).le m.symm, c⟩

def quarterTurn (y : Topology.Cell.SquareCircle) : ℂ := complexMk (-(circleVec y).2) (circleVec y).1

lemma scaled_inner_apply (s : ValidRadii δ ρ) (r : TorusAxis) (x : Topology.Cell.SquareCircle)
    {z : ℂ} (k : ‖z‖ ≤ 1) :
    let g := (scaledCharts s).coord (some r) z x
    g.1 = r.permute (squareCircleHomeo x, DifferentialTopology.circleParam (ρ*z.re)) ∧
     δ • quarterTurn g.2 = complexMk (r.signed δ) (ρ*z.im) := by
 intro g
 refine ⟨congrArg r.permute (Prod.ext rfl (show DifferentialTopology.circleParam (- (-8*ρ*z.re)/8) =
         DifferentialTopology.circleParam (ρ*z.re) by ring_nf)), ?_⟩
 have v:|ρ/δ*z.im|≤1:=(lt_of_le_of_lt
      (abs_mul ..|>.le.trans_eq (by rw[abs_of_pos (div_pos s.2.1 s.1)]))
      (lt_of_le_of_lt (mul_le_of_le_one_right (div_pos s.2.1 s.1).le
       ((Complex.abs_im_le_norm z).trans k)) ((div_lt_one s.1).mpr s.2.2.1))).le

 have t : circleVec g.2 = (ρ/δ*z.im, -r.signed 1) := by
   change squarePoint (DifferentialTopology.circleParam (exitAngle r+(r.signed (ρ/δ)*z.im)/8)) = _
   rcases r
   · exact squarePoint_bottom (abs_le.mp v)
   simp only [exitAngle, TorusAxis.signed, neg_neg]
   rw[show 3/4+(- (ρ/δ)*z.im)/8 = 3/4-(ρ/δ*z.im)/8 by ring]
   exact squarePoint_top (abs_le.mp v)
 apply Complex.ext
 · simp [quarterTurn, t];cases r<;>simp[TorusAxis.signed]
 simp[quarterTurn, t]
 have := s.1
 field_simp

variable (s : ValidRadii δ ρ)

def twistedChart (q : TorusAxis→DifferentialTopology.UnitCircle→DifferentialTopology.UnitCircle)
    (r : TorusAxis) (x : Topology.Cell.SquareCircle) (z : ℂ) :
    ThreeTorus :=
   (scaledCharts s).coord (some r) (DifferentialTopology.rotation (q r (squareCircleHomeo x)) z) x

def twistedBoundary
    (q : TorusAxis→DifferentialTopology.UnitCircle→DifferentialTopology.UnitCircle) :
    MarkedBoundary TorusAxis ThreeTorus where
   carrier := (scaledCharts s).boundary.carrier
   outer := (scaledCharts s).boundary.outer
   inner r x y := twistedChart s q r x (squareCircleHomeo y).val

lemma twistedChart_bound (q r x) {z} (u : ‖z‖ ≤ 1) :
  (twistedChart s q r x z).1 ∈ PuncturedTorus ∧ ∀v : ℂ, ‖v‖ ≤ 1→(twistedChart s q r x z).1 ≠
    torusPatch v :=
   inner_chart_bound ((DifferentialTopology.norm_rotation ..).trans_le u)

lemma twistedChart_unique {q r x z r' y w} (u : ‖z‖ ≤ 1) (v : ‖w‖ ≤ 1)
    (k : twistedChart s q r x z = twistedChart s q r' y w) : r = r' ∧ x = y ∧ z = w := by
 obtain ⟨e, t, rfl⟩ := (scaledCharts s).unique ((DifferentialTopology.norm_rotation ..).trans_le u)
    ((DifferentialTopology.norm_rotation ..).trans_le v) k
 obtain rfl := Option.some.inj e
 exact ⟨rfl, rfl, mul_left_cancel₀ (UnitSphere.coe_ne_zero _) t⟩

def twistedHole (q:TorusAxis→DifferentialTopology.UnitCircle→DifferentialTopology.UnitCircle)(r:TorusAxis):Set ThreeTorus:={g|∃x:Topology.Cell.SquareCircle,∃z:ℂ,‖z‖<1∧twistedChart s q r x z=g}

lemma twistedHole_eq(q r) : twistedHole s q r = (scaledCharts s).openImage (some r) := by
 ext g;constructor
 · rintro ⟨x, z, u, rfl⟩;exact ⟨_, (DifferentialTopology.norm_rotation ..).trans_lt u, x, rfl⟩
 rintro ⟨z, u, x, e⟩
 obtain ⟨w, m⟩ : ∃w : ℂ, DifferentialTopology.rotation (q r (squareCircleHomeo x)) w = z := by
   exact ⟨_, mul_div_cancel₀ z (UnitSphere.coe_ne_zero _)⟩
 refine ⟨x, w, (DifferentialTopology.norm_rotation ..).symm.trans_lt (m.symm ▸ u), ?_⟩
 rwa [twistedChart, m]

lemma twistedBoundary_eq (q) :
   (twistedBoundary s q).carrier = (PuncturedTorus ×ˢ univ) \ ⋃r, twistedHole s q r := by
 change (⋃i, (scaledCharts s).openImage i)ᶜ = _
 simp_rw [twistedHole_eq]
 have t : (⋃i, (scaledCharts s).openImage i) =
      (PuncturedTorus ×ˢ univ)ᶜ ∪ ⋃r, (scaledCharts s).openImage (some r) := by
    rw [← outer_hole_eq s];exact iUnion_option _
 rw [t, compl_union, compl_compl]
 exact (sdiff_eq _ _).symm

abbrev circleHomeo : Topology.Cell.SquareCircle ≃ₜ UnitCircle := squareCircleHomeo

private def rotate(w : DifferentialTopology.UnitCircle) : CircleHomeo :=
  (circleHomeo.trans (Homeomorph.mulLeft w)).trans circleHomeo.symm

@[fun_prop] private lemma continuous_rotate : Continuous rotate :=
  CircleHomeo.continuous_of_uncurry (by
   show Continuous fun p :
     DifferentialTopology.UnitCircle×Topology.Cell.SquareCircle => circleHomeo.symm
     (p.1*circleHomeo p.2)
   fun_prop)

lemma twisted_marking_apply (q r x y) :
    (twistedBoundary s q).inner r x y = (scaledCharts s).boundary.inner r x
      (rotate (q r (circleHomeo x)) y) := by
 rw[twistedBoundary];dsimp only
 change _ = (scaledCharts s).coord (some r) (circleHomeo (circleHomeo.symm
       (q r (circleHomeo x)*circleHomeo y))).val x
 rw[circleHomeo.apply_symm_apply]
 rfl

lemma twisted_marking_eq {q r} (u : q r = 1) :
   (twistedBoundary s q).inner r = (scaledCharts s).boundary.inner r := by
 funext x y
 rw [twisted_marking_apply, u]
 congr
 change circleHomeo.symm (1*circleHomeo y) = y
 simp

theorem realizes_twistedBoundary (q) (u:q TorusAxis.second=1)(w:Continuous (q TorusAxis.first)):
   ∃ (C : TorusFamily TorusAxis) (m : TorusCoordinates TorusAxis), RealizesCoordinates
     (twistedBoundary s q) C m ∧
    m.outerLongitude=Homeomorph.refl _ ∧ (q TorusAxis.first=1→C.ProjectsToSides ∧ ∀i,Nonempty (FramedMeridian (C.e i))):=by
 obtain ⟨C, d, t, o⟩ := (scaledCharts s).realizes_marking
 by_cases a:q TorusAxis.first=1
 · refine ⟨C, (scaledCharts s).marking, ?_, rfl, fun _ => ⟨t, o⟩⟩
   obtain ⟨b, z, r⟩ := d.exists_graph
   exact ⟨b, z, by intro i; rw[twisted_marking_eq _ (by cases i;exact a;exact u)];exact r _⟩
 obtain ⟨E,m,j,_,b⟩:=d.twist .first (o _).some _ (continuous_rotate.comp (w.comp circleHomeo.continuous))
     (L' := twistedBoundary s q) (show (twistedBoundary s q).carrier = (scaledCharts s).boundary.carrier from rfl)
     rfl (fun i n => twisted_marking_eq _ (by cases i; exact (n rfl).elim; exact u)) (twisted_marking_apply _ _ _)
 exact ⟨E, m, j, b, fun l => (a l).elim⟩

end

end OAI.Geometry.DiskEmbedding.AttachingCharts

namespace OAI.Geometry.DiskEmbedding.AttachingCharts

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open Replication
open HandleStages (squareCircleHomeo complexToSquare)
open DifferentialTopology
open DifferentialTopology.Surgery (PuncturedDisk DiskPatch TorusAxis PuncturedTorus puncturedTorus_sub torusPatch)
open scoped CircleHomeo

variable (C : PuncturedDisk)

abbrev SurfaceBundle := C.Surface × Topology.Cell.SquareCircle

abbrev ExitTwists :=
  ↥C.patches→TorusAxis→DifferentialTopology.UnitCircle→DifferentialTopology.UnitCircle

variable {C} {δ ρ : ℝ}

def baseChart (C : PuncturedDisk) : ℂ × Topology.Cell.SquareCircle → SurfaceBundle C :=
  Prod.map C.planarChart id

def base (C : PuncturedDisk) : Set (SurfaceBundle C) := (C.planarChart '' C.planarRegion)×ˢuniv

def handleChart (p : C.patches) : ThreeTorus →SurfaceBundle C := Prod.map (C.torusChart p.val) id

abbrev handleDomain : Set ThreeTorus := PuncturedTorus×ˢuniv

lemma handleChart_unique {p t : C.patches} {x y : ThreeTorus} (u : x ∈ handleDomain)
    (v : y ∈ handleDomain) (e : handleChart p x = handleChart t y) :
   p = t ∧ x = y :=
  have b :=
    C.torusChart_eq p.prop t.prop (puncturedTorus_sub u.1) (puncturedTorus_sub v.1)
      (congr_arg Prod.fst e)
  ⟨Subtype.ext b.1, Prod.ext b.2 (congr_arg (Prod.snd (α := C.Surface)) e)⟩

lemma continuousOn_handleChart (p : C.patches) : ContinuousOn (handleChart p) handleDomain :=
 ((C.regular_torusChart p.prop).cont.comp continuous_fst.continuousOn
     (fun _ i => puncturedTorus_sub i.1)).prodMk
     continuous_snd.continuousOn

lemma continuousOn_baseChart (C : PuncturedDisk) :
    ContinuousOn (baseChart C) (C.planarRegion×ˢuniv) :=
  (C.regular_planarChart.cont.comp continuous_fst.continuousOn
      (fun _ i => C.planarRegion_subset i.1)).prodMk
     continuous_snd.continuousOn

lemma injOn_baseChart (C : PuncturedDisk) : InjOn (baseChart C) (C.planarRegion×ˢuniv) :=
 fun _ a _ b e => Prod.ext (C.regular_planarChart.inj (C.planarRegion_subset a.1)
     (C.planarRegion_subset b.1) (congr_arg Prod.fst e)) (congr_arg (Prod.snd (α := C.Surface)) e)

variable (s : ValidRadii δ ρ) (f : ExitTwists C)

def exitCoord (i : C.AxisIndex) (x : Topology.Cell.SquareCircle) (z : ℂ) : SurfaceBundle C :=
  handleChart i.1 (twistedChart s (f i.1) i.2 x z)

def exitHole (i:C.AxisIndex):Set (SurfaceBundle C):={a|∃x:Topology.Cell.SquareCircle,∃z, ‖z‖<1 ∧ exitCoord s f i x z=a}

def assembledBoundary (rotation : CircleHomeo) : MarkedBoundary C.AxisIndex (SurfaceBundle C) where
   carrier := C.surfaceRegion ×ˢ univ \ ⋃i, exitHole s f i
   outer x y := (C.planarChart (squareCircleHomeo x).val, rotation y)
   inner i x y := exitCoord s f i x (squareCircleHomeo y).val

lemma exitCoord_unique {i j : C.AxisIndex} {x y z w} (u : ‖z‖ ≤ 1) (v : ‖w‖ ≤ 1)
    (a : exitCoord s f i x z = exitCoord s f j y w) :
   i = j ∧ x = y ∧ z = w := by
   obtain ⟨e, q⟩ := handleChart_unique (x := twistedChart s (f i.1) i.2 x z)
      ⟨(twistedChart_bound s _ _ _ u).1, trivial⟩ ⟨(twistedChart_bound s _ _ _ v).1, trivial⟩ a
   rw[e] at q
   obtain ⟨t, l⟩ := twistedChart_unique s u v q
   exact ⟨Prod.ext e t, l⟩

lemma mem_surface {z} (u : ‖z‖ ≤ 1) (i : C.AxisIndex) (x) :
   (exitCoord s f i x z).1 ∈ C.torusRegion := mem_iUnion₂.mpr
   ⟨_, i.1.prop, _, (twistedChart_bound s _ _ _ u).1, rfl⟩

lemma outside_base {i x z} (u : ‖z‖ ≤ 1) : exitCoord s f i x z ∉ base C := by
 rintro ⟨⟨y, d, t⟩, -⟩
 obtain ⟨v, h, e, k⟩ := C.overlap_circle i.1.prop d.2 (twistedChart_bound s _ _ _ u).1 t
 exact (twistedChart_bound s _ _ _ u).2 v (DifferentialTopology.Surgery.mem_unitCircleSet.mp h).le k

lemma base_subset (R) : base C ⊆ (assembledBoundary s f R).carrier := by
 intro x d;refine ⟨⟨Or.inl d.1, trivial⟩, fun u => ?_⟩
 obtain ⟨i, g, z, h, rfl⟩ := mem_iUnion.mp u
 exact outside_base s f h.le d

def handleSide(p : C.patches) := (twistedBoundary s (f p)).carrier

lemma side_subset (p) : handleSide s f p ⊆ handleDomain := by
 rw[handleSide, twistedBoundary_eq];exact sdiff_subset

lemma mapsTo_side (R p) :
    MapsTo (handleChart p) (handleSide s f p) (assembledBoundary s f R).carrier := by
 intro g q
 let m := side_subset s f p q
 refine ⟨⟨C.collar_mem p.prop _ m.1, trivial⟩, fun u => ?_⟩
 obtain ⟨⟨t, r⟩, a, z, h, e⟩ := mem_iUnion.mp u
 obtain ⟨rfl, k⟩ := handleChart_unique ⟨(twistedChart_bound s _ _ _ h.le).1, trivial⟩ m e
 rw[handleSide, twistedBoundary_eq] at q
 exact q.2 (mem_iUnion.mpr ⟨_, a, _, h, k⟩)

lemma boundary_eq_union (R) :
 (assembledBoundary s f R).carrier = base C ∪ ⋃p, handleChart p '' handleSide s f p := by
 apply Subset.antisymm
 · intro x e
   rcases C.mem_region.mp e.1.1 with b| ⟨p,q,t,k,w⟩
   · exact Or.inl ⟨b, trivial⟩

   refine Or.inr (mem_iUnion.mpr ⟨⟨_, q⟩, (t, x.2), ?_, Prod.ext w rfl⟩)
   rw[handleSide, twistedBoundary_eq]
   refine ⟨⟨k, trivial⟩, fun y => ?_⟩
   obtain ⟨r, a, z, u, b⟩ := mem_iUnion.mp y
   exact e.2 (mem_iUnion.mpr
    ⟨(⟨_, q⟩, r), a, z, u, (congr_arg (handleChart ⟨_, q⟩) b).trans (Prod.ext w rfl)⟩)
 exact union_subset (base_subset s f R) (iUnion_subset fun p => (mapsTo_side s f R p).image_subset)

end

end OAI.Geometry.DiskEmbedding.AttachingCharts

namespace OAI.Geometry.DiskEmbedding.AttachingCharts

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open Replication
open HandleStages (squareCircleHomeo complexToSquare)
open DifferentialTopology
open DifferentialTopology.Surgery (PuncturedDisk DiskPatch TorusAxis PuncturedTorus puncturedTorus_sub torusPatch)
open scoped CircleHomeo

variable {C : PuncturedDisk} (o : C.patches→CircleHomeo)

def diskInsertion (p : C.patches) (x : Topology.Cell.Plane) : OAI.Topology.Cell.Plane :=
   complexToSquare (p.val.chart (complexToSquare.symm (radialExtension (o p).symm x)))

def torusInsertion (p : C.patches) : TorusChart→TorusChart := Prod.map (diskInsertion o p) id

@[simp] lemma mem_interior_solid(x) : x ∈ interior solidTorus ↔ ‖x.1‖ < 1 := by
 unfold solidTorus;rw[interior_prod_eq, interior_closedBall _ (by norm_num)]
 simp

private def complexCoords : TorusChart ≃ₜ ℂ×Topology.Cell.SquareCircle :=
  complexToSquare.symm.prodCongr (Homeomorph.refl _)

private lemma insertion_mem_disk(p : C.patches) {x : TorusChart} (u : x ∈ solidTorus) :
    (complexCoords (torusInsertion o p x)).1 ∈ p.val.doubleDisk := by
 change complexToSquare.symm (complexToSquare _) ∈ _
 rw [complexToSquare.symm_apply_apply]
 exact DiskPatch.mem_image_disk _ (by simp;exact ((mem_solidTorus x).mp u).trans one_le_two)

def baseTori : TorusFamily C.patches where
    e := torusInsertion o
    mapsTo p x u:=(mem_interior_solid _).mpr <| by
      convert! C.norm_lt_one p.prop (insertion_mem_disk o p u) using 1
      exact (HandleStages.norm_complexToSquare_symm _).symm
    inj p := ( (complexToSquare.injective.comp
       (p.val.inj.comp (complexToSquare.symm.injective.comp (radialExtension (o p).symm).injective))).prodMap
       injective_id).injOn
    cont p := Continuous.continuousOn (by unfold torusInsertion diskInsertion; fun_prop)
    disjoint := by
      intro p t n; rw[onFun, disjoint_left]
      rintro _ ⟨x, u, rfl⟩ ⟨y, v, g⟩
      exact n (Subtype.ext (C.eq_of_mem_doubleDisk p.prop t.prop
         (insertion_mem_disk o p u) (g ▸ insertion_mem_disk o t v)))

private lemma image_solid :
    complexCoords '' solidTorus = DifferentialTopology.Surgery.closedUnitDisk ×ˢ(univ : Set Topology.Cell.SquareCircle) := by
 apply complexCoords.surjective.preimage_injective
 rw[preimage_image_eq _ complexCoords.injective]
 ext x; rw[mem_solidTorus, mem_preimage, mem_prod, and_iff_left (mem_univ _), DifferentialTopology.Surgery.mem_closedUnitDisk]
 exact (iff_of_eq
     (by rw [show ‖(complexCoords x).1‖ = ‖x.1‖ from HandleStages.norm_complexToSquare_symm ..]))

private lemma image_interior (p : C.patches) :
   complexCoords '' openSolidImage (torusInsertion o p) = (p.val.chart '' ball 0 1) ×ˢ univ := by
 apply Subset.antisymm
 · rintro _ ⟨_, ⟨x, u, rfl⟩, rfl⟩
   refine ⟨?_, trivial⟩
   change complexToSquare.symm (complexToSquare _) ∈ _
   rw [complexToSquare.symm_apply_apply]
   exact ⟨_, mem_ball_zero_iff.mpr (by simp;exact (mem_interior_solid x).mp u), rfl⟩
 rintro ⟨_, z⟩ ⟨⟨x, v, rfl⟩, _⟩
 refine ⟨_, ⟨(radialExtension (o p) (complexToSquare x), z),
   (mem_interior_solid _).mpr (by dsimp only;rw[norm_radialExtension,HandleStages.norm_complexToSquare];exact mem_ball_zero_iff.mp v),rfl⟩,Prod.ext ?_ rfl⟩
 change complexToSquare.symm (diskInsertion _ _ _) = _
 unfold diskInsertion
 rw[complexToSquare.symm_apply_apply, ← radialExtension_symm,
     (radialExtension (o p)).symm_apply_apply,
     complexToSquare.symm_apply_apply]

private lemma image_complement :
    complexCoords '' (baseTori o).complement = C.planarRegion ×ˢ univ := by
 unfold TorusFamily.complement baseTori
 rw[image_sdiff complexCoords.injective, image_iUnion, image_solid]
 simp_rw [image_interior]
 unfold PuncturedDisk.planarRegion PuncturedDisk.closedPlane PuncturedDisk.omitPatches
 ext x
 simp

def baseGraph : Topology.CompactGraph (baseTori o).complement (base C) :=
  have b : MapsTo complexCoords (baseTori o).complement (C.planarRegion×ˢuniv) :=
    mapsTo_iff_image_subset.mpr
     (image_complement o).le
  Topology.CompactGraph.ofContinuousOn (baseTori o).compact_complement (baseChart C ∘ complexCoords)
    ((continuousOn_baseChart C).comp complexCoords.continuous.continuousOn b)
    (by rw [image_comp, image_complement, baseChart, prodMap_image_prod, image_id];rfl)
    ((injOn_baseChart C).comp complexCoords.injective.injOn b)

def modelBoundaryPoint (p : C.patches) (x y : Topology.Cell.SquareCircle) : TorusChart :=
  (baseTori o).e p (circleVec (o p x), y)

def baseBoundaryPoint {C : PuncturedDisk} (p : C.patches) (x y : Topology.Cell.SquareCircle) :
    SurfaceBundle C :=
  (C.planarChart (p.val.chart (squareCircleHomeo x).val), y)

lemma inner_marking(p : C.patches) (x y) :
    (baseGraph o).rel (modelBoundaryPoint o p x y) (baseBoundaryPoint p x y) := by
 refine ⟨_, (baseTori o).maps_boundary p ((mem_boundaryTorus _).mpr (norm_circleVec _)), rfl,
     Prod.ext ?_ rfl⟩
 change C.planarChart (complexToSquare.symm (diskInsertion _ _ _)) = _
 unfold diskInsertion
 rw[complexToSquare.symm_apply_apply, radialExtension_circle, (o p).symm_apply_apply]
 rfl

lemma outer_marking(x y) :
    (baseGraph o).rel (circleVec x, y) (C.planarChart (squareCircleHomeo x).val, y) :=
 ⟨_, (baseTori o).boundary_subset_complement ((mem_boundaryTorus _).mpr (norm_circleVec _)), rfl,
     rfl⟩

lemma exists_modelBoundaryPoint {p : C.patches} {x : TorusChart}
    (u : x ∈ (baseTori o).complement)(v : x ∈ solidImage ((baseTori o).e p)) :
    ∃a b, x = modelBoundaryPoint o p a b := by
 obtain ⟨y, m, rfl⟩ := v
 let a : Topology.Cell.SquareCircle := squareSphereHomeo.symm ⟨y.1, mem_sphere_zero_iff_norm.mpr
      ((mem_boundaryTorus _).mp (((baseTori o).mem_complement_iff p m).mp u))⟩
 refine ⟨(o p).symm a, y.2, ?_⟩
 rw [modelBoundaryPoint, (o p).apply_symm_apply];rfl

lemma exists_baseBoundaryPoint {p : C.patches} {x : SurfaceBundle C}
    (u : x ∈ base C)(v : x ∈ handleChart p '' handleDomain) : ∃a b, x =
      baseBoundaryPoint p a b := by
 obtain ⟨g, h, rfl⟩ := v
 obtain ⟨⟨y, k, l⟩, _⟩ := u
 obtain ⟨z, b, rfl, _⟩ := C.overlap_circle p.prop k.2 h.1 l
 obtain ⟨a, m⟩ := squareCircleHomeo.surjective ⟨z, b⟩
 exact ⟨a, g.2, Prod.ext (l.symm.trans (by rw[baseBoundaryPoint, m])) rfl⟩

end

end OAI.Geometry.DiskEmbedding.AttachingCharts

namespace OAI.Geometry.DiskEmbedding.AttachingCharts

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open Replication
open HandleStages (squareCircleHomeo complexToSquare)
open DifferentialTopology
open DifferentialTopology.Surgery (PuncturedDisk DiskPatch TorusAxis PuncturedTorus puncturedTorus_sub torusPatch)
open scoped CircleHomeo

variable {C : PuncturedDisk} {δ ρ : ℝ} {s : ValidRadii δ ρ} {f : ExitTwists C}

structure HandleModels (s : ValidRadii δ ρ) (f : ExitTwists C) where
   family : C.patches → TorusFamily TorusAxis
   marking : C.patches → TorusCoordinates TorusAxis
   fixes_longitude (p) : (marking p).outerLongitude = Homeomorph.refl _
   graph (p : C.patches) : Topology.CompactGraph (family p).complement (handleSide s f p)
   outer (p : C.patches) x y :
     (graph p).rel (circleVec ((marking p).outerMeridian x), (marking p).outerLongitude y) (torusPatch (squareCircleHomeo x).val, y)
   inner (p : C.patches) (r : TorusAxis) x y :
     (graph p).rel ((family p).e r (circleVec ((marking p).innerMeridian r x), (marking p).innerLongitude r y))
       (twistedChart s (f p) r x (squareCircleHomeo y).val)

namespace HandleModels
variable (A : HandleModels s f)

def meridian := fun p => (A.marking p).outerMeridian

def modelSide (p : C.patches) := (baseTori A.meridian).e p '' (A.family p).complement

def targetSide (s : ValidRadii δ ρ) (f : ExitTwists C) (p : C.patches) :=
  handleChart p '' handleSide s f p

def localGraph (p : C.patches) : Topology.CompactGraph (A.modelSide p) (targetSide s f p) :=
  (Topology.CompactGraph.ofContinuousOn (A.graph p).dom_compact ((baseTori A.meridian).e p)
   (((baseTori A.meridian).cont p).mono sdiff_subset) rfl
   (((baseTori A.meridian).inj p).mono sdiff_subset)).symm.trans
    ((A.graph p).trans (Topology.CompactGraph.ofContinuousOn (A.graph p).ran_compact (handleChart p)
      ((continuousOn_handleChart _).mono (side_subset s f p)) rfl
      (fun _ d _ m v => (handleChart_unique (side_subset s f p d) (side_subset s f p m) v).2)))

lemma localGraph_rel {p : C.patches} {x : TorusChart} {y : ThreeTorus} (k : (A.graph p).rel x y) :
    (A.localGraph p).rel ((baseTori A.meridian).e p x) (handleChart p y) :=
   ⟨x, ⟨_, (A.graph p).mem_dom k, rfl, rfl⟩, y, k, _, (A.graph p).mem_ran k, rfl, rfl⟩

lemma marked_seam (p : C.patches) (x y) :
   (A.localGraph p).rel (modelBoundaryPoint A.meridian p x y) (baseBoundaryPoint p x y) := by
  have m := A.outer p x y
  rw[A.fixes_longitude] at m
  have q := A.localGraph_rel m
  rwa [baseBoundaryPoint, C.agrees_on_circle p.prop (squareCircleHomeo x).prop]

lemma agrees_base (p) :
  (baseGraph A.meridian).Agrees (A.localGraph p) := by
 intro x g y l a d
 constructor <;> rintro rfl

 · have t := (A.localGraph p).mem_dom d
   obtain ⟨v, w, rfl⟩ :=
     exists_modelBoundaryPoint (p := p) A.meridian ((baseGraph A.meridian).mem_dom a)
     (image_mono sdiff_subset t)
   exact ((baseGraph _).right_unique a (inner_marking ..)).trans ((A.localGraph p).right_unique
       (A.marked_seam p v w) d)
 have t : g ∈ handleChart p '' handleSide s f p := (A.localGraph p).mem_ran d
 obtain ⟨v, w, rfl⟩ :=
   exists_baseBoundaryPoint ((baseGraph A.meridian).mem_ran a) (image_mono (side_subset s f p) t)
 exact ((baseGraph _).left_unique a (inner_marking _ p v w)).trans ((A.localGraph p).left_unique
     (A.marked_seam p v w) d)

lemma agrees_pairwise (p q : C.patches) : (A.localGraph p).Agrees (A.localGraph q) := by
 rcases eq_or_ne p q with rfl|n
 · intro _ _ _ _ u v;exact (A.localGraph p).eq_iff u v
 intro x y g z a b
 constructor <;> rintro rfl
 · exact (disjoint_left.mp ((baseTori A.meridian).disjoint n)
      (image_mono sdiff_subset ((A.localGraph p).mem_dom a))
      (image_mono sdiff_subset ((A.localGraph q).mem_dom b))).elim
 obtain ⟨u, d, h⟩ := (A.localGraph p).mem_ran a
 obtain ⟨v, k, w⟩ := (A.localGraph q).mem_ran b
 exact (n (handleChart_unique (side_subset s f p d) (side_subset s f q k) (h.trans w.symm)).1).elim

def assembledFamily := (baseTori A.meridian).compose A.family

def assembledMarking (R : CircleHomeo) : TorusCoordinates C.AxisIndex where
    outerMeridian := Homeomorph.refl _
    outerLongitude := R
    innerMeridian i := (A.marking i.1).innerMeridian i.2
    innerLongitude i := (A.marking i.1).innerLongitude i.2

lemma realizes_assembledMarking (R : CircleHomeo) :
    RealizesCoordinates (assembledBoundary s f R) A.assembledFamily (A.assembledMarking R) := by
 let d :=
   Topology.CompactGraph.finiteUnion finite_univ A.localGraph (fun _ _ _ _ => A.agrees_pairwise ..)
 let z := (baseGraph A.meridian).paste d (by intro _ _ _ _ a b; obtain ⟨p, _, v⟩ := b;exact A.agrees_base p a v)
 refine ⟨z.cast ?_ ?_, ?_, ?_⟩
 · rw [biUnion_univ];exact ((baseTori A.meridian).complement_compose A.family).symm
 · rw [biUnion_univ];exact (boundary_eq_union s f R).symm
 · intro x y
   exact Or.inl (outer_marking A.meridian x (R y))
 intro i x y
 exact Or.inr ⟨i.1, trivial, A.localGraph_rel (A.inner i.1 i.2 x y)⟩

end HandleModels

theorem hasTorusModels (s : ValidRadii δ ρ) (f : ExitTwists C)
   (v:∀p,f p TorusAxis.second=1)(t:∀p, Continuous (f p TorusAxis.first))
   (u:Prop) (a:u→∀p,f p TorusAxis.first=1)(R:CircleHomeo):
    HasTorusModels (assembledBoundary s f R) u := by
 choose W m d y h using fun p => realizes_twistedBoundary s _ (v p) (t p)
 choose b g k using fun p => (d p).exists_graph
 let A : HandleModels s f := ⟨W, m, y, b,
    fun p x z => by
       have q := g p x z
       change (b p).rel _ ((scaledCharts s).coord none (squareCircleHomeo x).val z) at q
       rw[scaled_outer_apply] at q;exact q, k⟩
 exact (A.realizes_assembledMarking R).hasTorusModels (fun l =>
  (baseTori A.meridian).compose_markings _ (fun _ _ => rfl) (fun p => h p (a l p)))

end

end OAI.Geometry.DiskEmbedding.AttachingCharts
