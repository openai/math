import OAI.Geometry.DifferentialTopology.Surgery.AbelianTransport

/-!
Thicken an arc connecting two sheets and choose endpoint charts adapted to the prescribed
commutation of path transports.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]

structure FingerData (U V R B P : Set X) (T : Set (Time→X)) : Prop where
  dim : HasDimension X 4
  isOpen_domain : IsOpen U
  isOpen_ambient : IsOpen V
  subset : U ⊆ V
  isClosed_protected : IsClosed P
  left_subset : R ⊆ V \ P
  right_subset : B ⊆ V \ P
  dim_compl : SmoothDimLE 2 (V \ U)
  dim_protected : SmoothDimLE 2 P
  commutes : WallsCommute U R B T
  finite : T.Finite
  supported : ∀p ∈ T, ContinuousInto p (U∩P)

structure ChordRequest (U R B : Set X) where
  startPatch : Set X
  endPatch : Set X
  path : Time→X
  left : NormalWallPatch U R startPatch
  right : NormalWallPatch U B endPatch
  path_continuousInto : ContinuousInto path U
  start_mem : path 0 ∈ startPatch
  end_mem : path 1 ∈ endPatch

variable {U V R B P : Set X} {T : Set (Time→X)}

def ChordRequest.test (z : ChordRequest U R B) : CommutatorTest X :=
  ⟨z.path, U∩z.startPatch, U∩z.endPatch⟩

variable {G : Type}[Group G] {H : (Time→X)→G}

/-- A chord realizes a prescribed path class. -/
def ChordRequest.Realizes (z : ChordRequest U R B) (f : Time→X) :=
   ∀{G : Type}[Group G](H : (Time→X)→G), PathCharacter U H→ChordCommutes U H f→z.test.tests H

lemma ChordRequest.conjugateCommutes {z : ChordRequest U R B} :
 z.test.tests H ↔ ConjugateCommutes (U∩z.startPatch) (U∩z.endPatch) H (z.path 0) (z.path 1)
   (H z.path) := .rfl

lemma chordRequest_all (k : WallsCommute U R B T) :
  ChordsSuffice U (ChordRequest.test (U := U) (R := R) (B := B)) T univ :=
    fun H h a => k H h (fun {_ _} b c {_} d e f =>
       a ⟨_, _, _, b, c, d, e, f⟩ (mem_univ _))

lemma FingerData.finite_tests (m : FingerData U V R B P T) :
 ∃D : Finset (ChordRequest U R B), ChordsSuffice U (ChordRequest.test (U := U) (R := R) (B := B))
   T ↑D :=
   finite_chordsSuffice m.finite (chordRequest_all m.commutes)

lemma ChordRequest.Realizes.near {z : ChordRequest U R B} {f : Time→X}
   (i : z.Realizes f)(c : RegularChord U f)(u : IsOpen U) :
    ∀ᶠg in compactOpenNhds univ f, AdmissibleChord U g→z.Realizes g :=
   (chordCommutes_near c.toAdmissibleChord u c.initial_patch c.terminal_patch).mono
   fun _ a e _ _ H h b => i H h ((a e H h).mp b)

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]

/-- Normal coordinates along an arc. -/
abbrev NormalSlice := RealPlane×ℝ

abbrev FingerModel := ℝ×NormalSlice

def fingerAxis : Set FingerModel := timeInterval ×ˢ {0}

def fixedPlane : Set FingerModel:={p|p.1=0 ∧ p.2.1.2=0}

def movingPlane : Set FingerModel:={p|p.1=1 ∧ p.2.2=0}
/-- Displace the moving sheet to the prescribed height. -/
def shiftedPlane (c:NormalSlice→ℝ) : Set FingerModel:={p|p.1=c p.2 ∧ p.2.2=0}

def axisImage (g : FingerModel→X) : Set X := g '' fingerAxis

def axisPath (g : FingerModel→X) : Time→X := fun t => g (t.val, 0)

variable {U V R B P E : Set X} {g : FingerModel→X}

structure AdmissibleFingerPoint (U V R B P : Set X) (g : FingerModel→X) (p : FingerModel) :
    Prop where
 mem : g p ∈ V \ P
 outside_iff : g p ∉ U ↔ p ∈ fixedPlane∪movingPlane
 fixed_mem : p ∈ fixedPlane→g p ∈ R
 moving_mem : p ∈ movingPlane→g p ∈ B

structure FingerChart (X : Type) where
 chart : FingerModel→X
 interval : Set ℝ
 radius : ℝ

def FingerChart.domain (o : FingerChart X) : Set FingerModel := o.interval ×ˢ ball 0 o.radius

def FingerChart.image (o : FingerChart X) : Set X := o.chart '' o.domain

def FingerChart.axis (o : FingerChart X) : Time→X := axisPath o.chart

structure IsFingerChart (o : FingerChart X) : Prop where
 isOpen : IsOpen o.interval
 preconnected : IsPreconnected o.interval
 contains_axis : timeInterval ⊆ o.interval
 pos : 0 < o.radius
 regular : InjectiveRegularOn o.chart o.domain

structure FingerChart.Adapted (U V R B P : Set X) (o : FingerChart X) :
    Prop extends IsFingerChart o where
 admissible : ∀p ∈ o.domain, AdmissibleFingerPoint U V R B P o.chart p

structure FingerArc (U V R B P : Set X) (g : FingerModel→X) : Prop where
 regular : InjectiveRegularOn g fingerAxis
 eventually_admissible : ∀x ∈ fingerAxis, ∀ᶠp in 𝓝 x, AdmissibleFingerPoint U V R B P g p
 chord : RegularChord U (axisPath g)

variable {o : FingerChart X}

lemma IsFingerChart.isOpen_domain (a : IsFingerChart o) : IsOpen o.domain :=
  a.isOpen.prod isOpen_ball

lemma IsFingerChart.axis_subset (a : IsFingerChart o) : fingerAxis ⊆ o.domain :=
 prod_mono a.contains_axis (singleton_subset_iff.mpr (mem_ball_self a.pos))

lemma IsFingerChart.isOpen_image (a : IsFingerChart o) : IsOpen o.image :=
  a.regular.image a.isOpen_domain

lemma FingerChart.Adapted.image_subset (i : o.Adapted U V R B P) : o.image ⊆ V \ P :=
 image_subset_iff.mpr (fun _ e => (i.admissible _ e).mem)

lemma FingerArc.exists_chart (v : FingerArc U V R B P g) (o : E∈𝓝ˢ (axisImage g)) :
 ∃q : FingerChart X, q.chart = g ∧ q.Adapted U V R B P ∧ q.image ⊆ E := by
  have y:{p|g p∈E ∧ AdmissibleFingerPoint U V R B P g p}∈𝓝ˢ fingerAxis:=
    mem_nhdsSet_iff_forall.mpr fun x j =>
      (((v.regular.regularAt _ j).smoothAt.cont.eventually
        (mem_nhdsSet_iff_forall.mp o _ (mem_image_of_mem _ j))).and (v.eventually_admissible x j))
  obtain ⟨A, W, a, b, c, d, e, f, i⟩ := exists_tubular_box v.regular y
  obtain ⟨r, z, p⟩ := Metric.mem_nhds_iff.mp (c.mem_nhds e)
  have m := prod_mono (Set.Subset.rfl (s := A)) p
  exact ⟨⟨g, A, r⟩, rfl, ⟨⟨a, b, d, z, f.mono m⟩, fun _ j => (i (m j)).2⟩,
    image_subset_iff.mpr fun _ j => (i (m j)).1⟩

omit [SmoothRetract X] [TopologicalSpace X] in lemma axisImage_eq_range : axisImage g=range (axisPath g):=by
 ext y
 constructor
 · rintro ⟨⟨p, q⟩, m, rfl⟩
   exact ⟨⟨p, m.1⟩, congr_arg g (Prod.ext rfl (show q = 0 from m.2).symm)⟩
 · rintro ⟨t, rfl⟩
   exact ⟨(t.val, 0), ⟨t.prop, rfl⟩, rfl⟩

lemma upperSplit_compact : IsCompact fingerAxis := isCompact_Icc.prod isCompact_singleton

lemma FingerArc.compact (v : FingerArc U V R B P g) : IsCompact (axisImage g) :=
 upperSplit_compact.image_of_continuousOn v.regular.cont

lemma FingerArc.finite_boundary (v : FingerArc U V R B P g) :
   (axisImage g \ U).Finite := by
 refine ((finite_singleton (g (1, 0))).insert (g (0, 0))).subset ?_
 rintro _ ⟨⟨p, i, rfl⟩, n⟩
 rcases ((v.eventually_admissible _ i).self_of_nhds.outside_iff.mp n) with j|j
 · left; exact congr_arg g (Prod.ext j.1 i.2)
 · right; exact congr_arg g (Prod.ext j.1 i.2)

lemma upperSplit_smoothDimLE : SmoothDimLE 1 fingerAxis := by
 refine (smoothDimLE_source (n := 1) (R := timeInterval) (fun t => (t, (0 : NormalSlice)))
     (by fun_prop)
    (by simp [localDim_low])).subset ?_
 rintro p ⟨x, y⟩
 exact ⟨_, x, Prod.ext rfl (show p.2 = 0 from y).symm⟩

lemma axisImage_smoothDimLE (a : InjectiveRegularOn g fingerAxis) : SmoothDimLE 1 (axisImage g) :=
 upperSplit_smoothDimLE.image g fun p j => (a.regularAt p j).smoothAt

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]

section

def initialCoords (p : FingerModel) : RealPlane×RealPlane := ((p.2.1.1, p.2.2), (p.1, p.2.1.2))

def displacedCoords (c : NormalSlice→ℝ) (p : FingerModel) : RealPlane×RealPlane :=
  ((p.2.1.1, p.2.1.2), (p.1-c p.2, p.2.2))

lemma initialCoords_iff {p : FingerModel} : (initialCoords p).2 = 0 ↔ p ∈ fixedPlane :=
  ⟨fun e => ⟨congr_arg Prod.fst e, congr_arg Prod.snd e⟩, fun e => Prod.ext e.1 e.2⟩

lemma displacedCoords_iff {c : NormalSlice→ℝ} {p : FingerModel} :
    (displacedCoords c p).2 = 0 ↔ p ∈ shiftedPlane c :=
  ⟨fun e => ⟨sub_eq_zero.mp (congr_arg Prod.fst e), congr_arg Prod.snd e⟩,
    fun e => Prod.ext (sub_eq_zero.mpr e.1) e.2⟩

variable (p : FingerModel)

lemma initialCoords_regularAt : RegularAt initialCoords p :=
  let q := fun z : RealPlane×RealPlane => (z.2.1, ((z.1.1, z.2.2), z.1.2))
  SmoothInverseAt.regularAt (g := q)
   ⟨⟨by unfold initialCoords; fun_prop,by unfold q; fun_prop,
     .of_forall fun _ => rfl⟩, .of_forall fun _ => rfl⟩

lemma displacedCoords_regularAt {c : NormalSlice→ℝ} (a : SmoothAt c p.2) :
    RegularAt (displacedCoords c) p := by
  let q := fun z : RealPlane×RealPlane => (z.2.1+c (z.1, z.2.2), (z.1, z.2.2))
  have : SmoothAt c ((displacedCoords c p).1, (displacedCoords c p).2.2) := a
  exact SmoothInverseAt.regularAt (g := q)
   ⟨⟨by unfold displacedCoords; fun_prop,by unfold q; fun_prop,
     .of_forall fun _=>by simp[comp_apply,displacedCoords,q]⟩,
     .of_forall fun _=>by simp[comp_apply,displacedCoords,q]⟩

structure EndCoordinates (d : FingerModel→RealPlane×RealPlane) (Z : Set FingerModel) (e : ℝ) :
    Prop where
 regularAt : RegularAt d (e, 0)
 zero_iff : ∀p, (d p).2 = 0 ↔ p ∈ Z
 axis_iff : ∀t : ℝ, (t, 0) ∈ Z ↔ t = e

lemma initialCoords_endCoordinates : EndCoordinates initialCoords fixedPlane 0 :=
 ⟨initialCoords_regularAt _, fun _ => initialCoords_iff, by simp[fixedPlane]⟩

lemma displacedCoords_endCoordinates :
    EndCoordinates (displacedCoords (fun _ => 1)) movingPlane 1 :=
 ⟨displacedCoords_regularAt _ (by fun_prop), fun _ => displacedCoords_iff,
   by simp [movingPlane]⟩

end

structure EndChart (U A : Set X) (g : FingerModel→X) (e : ℝ) (Z : Set FingerModel) : Prop where
 regularAt : RegularAt g (e, 0)
 mem : g (e, 0) ∈ A
 model_eq : ∀ᶠp in 𝓝 (e, 0), g p ∉ U ↔ p ∈ Z
 axis_iff : ∀t : ℝ, (t, 0) ∈ Z ↔ t = e

variable {d : FingerModel→RealPlane×RealPlane} {Z : Set FingerModel} {e : ℝ} {U A : Set X} {x : X}

lemma IsNormalPatch.endChart (m : IsNormalPatch U A)
   (i : x ∈ A)(j : x ∉ U)(p : EndCoordinates d Z e) :
   ∃g, EndChart U A g e Z ∧ g (e, 0) = x := by
 obtain ⟨B, C, f, n, rfl⟩ := m
 obtain ⟨⟨z, w⟩, t, rfl⟩ := i
 have u := p.axis_iff e
 obtain rfl : w = 0 := (n.outside_iff _ t).mp j
 let x₀ : FingerModel := (e, 0)
 let s := fun y : RealPlane×RealPlane => ((z-(d x₀).1)+y.1, y.2)
 let M := s ∘ d
 let g := f ∘ M
 have y : M x₀ = (z, 0) := Prod.ext (sub_add_cancel ..) ((p.zero_iff _).2 (u.2 rfl))

 have a : RegularAt M x₀ := p.regularAt.compWith
    (SmoothInverseAt.regularAt (g := fun y : RealPlane×RealPlane => (-(z-(d x₀).1)+y.1, y.2))
     ⟨⟨by unfold s;fun_prop,by fun_prop,
       .of_forall fun _=>by simp only[comp_apply,s,neg_add_cancel_left,id_eq]⟩,
       .of_forall fun _=>by simp only[comp_apply,s,add_neg_cancel_left,id_eq]⟩)
 have b : M x₀ ∈ B×ˢ C := y.symm ▸ t
 refine ⟨g, ⟨a.compWith (n.regular.regularAt _ b), mem_image_of_mem f b, ?_, p.axis_iff⟩,
    congr_arg f y⟩
 exact (a.smoothAt.cont.eventually ((n.isOpen_left.prod n.isOpen_right).eventually_mem b)).mono
     fun _ j => (n.outside_iff _ j).trans (p.zero_iff _)

variable {g h : FingerModel→X}

def axisCurve (g : FingerModel→X) : ℝ→X := fun t => g (t, 0)

lemma EndChart.thickeningAt (a : EndChart U A g e Z) : ThickeningAt g (axisCurve g) e :=
  ⟨a.regularAt, .refl ..⟩

lemma EndChart.meets_at_endpoint (a : EndChart U A g e Z) :
 ∀ᶠt in 𝓝 e, axisCurve g t ∉ U ↔ t = e :=
 ((show ContinuousAt (fun t : ℝ => (t, (0 : NormalSlice))) e from by fun_prop).eventually
     a.model_eq).mono
   fun _ i => i.trans (a.axis_iff _)

lemma EndChart.congr (a : EndChart U A g e Z) (y : h=ᶠ[𝓝 (e, 0)]g) :
    EndChart U A h e Z :=
 ⟨a.regularAt.congr y, y.self_of_nhds.symm ▸ a.mem, (a.model_eq.and y).mono
   fun _ ⟨i, c⟩ => c.symm ▸ i, a.axis_iff⟩

def negIdentity : NormalSlice→L[ℝ] NormalSlice := (-1 : ℝ)•1

lemma negIdentity_neg : negIdentity.det < 0 := by
 change (LinearMap.det ((-1 : ℝ) • 1 : NormalSlice →ₗ[ℝ] NormalSlice)) < 0
 norm_num [LinearMap.det_smul, NormalSlice, RealPlane]

lemma EndChart.tip {M : NormalSlice→L[ℝ] NormalSlice} (a : EndChart U A g 1 movingPlane)
 (i : M ∈ ({1, negIdentity} : Set _)) :
 EndChart U A (reframe g (fun _ => M)) 1 movingPlane := by
  rcases i with rfl|i
  · simpa [reframe]
  obtain rfl : M = negIdentity := i
  have t :=
    a.thickeningAt.reframe (M := fun _ => negIdentity) (by fun_prop)
      (invertible_det.mpr negIdentity_neg.ne)
  refine ⟨t.regularAt, by rw[t.apply_zero];exact a.mem, ?_, a.axis_iff⟩
  have n : Tendsto (fun v : FingerModel => (v.1, negIdentity v.2)) (𝓝 (1, 0)) (𝓝 (1, 0)) :=
     by simpa using (show Continuous (fun v:FingerModel=>(v.1,negIdentity v.2)) from by fun_prop).tendsto (1,0)
  exact (n.eventually a.model_eq).mono fun _ r =>
     r.trans (by simp[movingPlane, negIdentity])

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Routing through the assigned path. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]

variable {U R B A : Set X} {d : ChordRequest U R B} {f : Time→X} {x y : X}

def ForcesCommutation (d : ChordRequest U R B) (g : Time→X) :=
  ∀{G : Type}[Group G](H : (Time→X)→G), PathCharacter U H→
    ConjugateCommutes (U∩d.startPatch) (U∩d.endPatch) H (g 0) (g 1) (H g)→d.test.tests H

omit [SmoothRetract X] in lemma exists_continuousInto_path {x y:X}(i:JoinedIn A x y):
    ∃p : Time→X, ContinuousInto p A ∧ p 0 = x ∧ p 1 = y :=
  let ⟨r, c⟩ := i;⟨⇑r, ⟨by fun_prop, c⟩, by simp, by simp⟩

lemma ChordRequest.exists_forcing_path (d : ChordRequest U R B) (a : x ∈ U∩d.startPatch)
    (b : y ∈ U∩d.endPatch) :
 ∃f, ContinuousInto f U ∧ f 0 = x ∧ f 1 = y ∧ ForcesCommutation d f := by
 obtain ⟨p, l, c, e⟩ :=
   exists_continuousInto_path (d.left.chart.joinedIn a ⟨d.path_continuousInto.mem _, d.start_mem⟩)

 obtain ⟨q, r, g, s⟩ :=
   exists_continuousInto_path (d.right.chart.joinedIn ⟨d.path_continuousInto.mem _, d.end_mem⟩ b)
 let u := (l.mono inter_subset_left).concat d.path_continuousInto e
 have n : (p |>+ d.path) 1 = q 0 :=by simp[g]
 refine ⟨_, u.concat (r.mono inter_subset_left) n, by simp[c], by simp[s], ?_⟩
 intro G _ H t m
 have v := l.mem_transportSet (H := H)
 have z := (t.mono inter_subset_left).inv_mem (r.mem_transportSet)
 rw[e] at v
 rw[g] at z
 simp only[loopJoin_zero, loopJoin_one] at m
 rw[ChordRequest.conjugateCommutes]
 exact m.transfer t inter_subset_left inter_subset_left v z
   (by rw[t.map_concat u (r.mono inter_subset_left) n,mul_inv_cancel_right,
       t.map_concat (l.mono inter_subset_left) d.path_continuousInto e])

def restrictTime {Y : Type} (j : ℝ→Y) : Time→Y := fun t => j t.val
omit [SmoothRetract X] in lemma extend_subpath {a b:Time}(l:a<b)
   (k : ContinuousInto f U) :
 ∃j : ℝ→X, Continuous j ∧ (∀t, j t ∈ U) ∧ restrictTime j ∘ subinterval a b = f := by
   let p : Path (f 0) (f 1) := ⟨⟨f, k.continuous⟩, rfl, rfl⟩
   have v : b.val-a.val ≠ 0 := mt sub_eq_zero.mp (show a.val < b.val from l).ne.symm
   refine ⟨fun t => p.extend ((t-a.val)/(b.val-a.val)), by fun_prop, ?_, ?_⟩
   · intro t
     exact range_subset_iff.mp (show range p.extend ⊆ U from (p.extend_range.symm ▸
        show (range ⇑p) ⊆ U from range_subset_iff.mpr k.mem)) _
   ext t
   have j : ((subinterval a b t).val-a.val)/(b.val-a.val) = t.val := by
     rw[div_eq_iff v]
     unfold subinterval;ring
   simp only[comp_apply, restrictTime, j, p.extend_apply t.prop]
   rfl

variable {l r : ℝ} {a b : Time} {g h j p q : ℝ→X}

structure ArcGerm (U A : Set X) (g : ℝ→X) (e : ℝ) (K : Set ℝ) : Prop where
 continuousOn : ContinuousOn g K
 mapsTo : MapsTo g K A
 outside_iff : ∀t ∈ K, g t ∉ U ↔ t = e

variable {y : FingerModel→X} {e : ℝ} {Z : Set FingerModel}

lemma EndChart.arcGerm {N : ℝ→Prop}
  (x : EndChart U A y e Z)(o : IsOpen A)(n : ∀ᶠt in 𝓝 e, N t) :
  ∃l m : ℝ, l < e ∧ e < m ∧ N l ∧ N m ∧ ArcGerm U A (axisCurve y) e (Icc l m) := by
 obtain ⟨l, m, t, u, h⟩ := interval_nhds
    ((((x.thickeningAt.immersionAt.smoothAt.eventually).and (x.thickeningAt.immersionAt.smoothAt.cont.eventually
       (o.eventually_mem x.mem))).and x.meets_at_endpoint).and n)
 have r : l ≤ m := (t.trans u).le
 exact ⟨l, m, t, u, (h _ (left_mem_Icc.mpr r)).2, (h _ (right_mem_Icc.mpr r)).2,
    ⟨fun z i => (h _ i).1.1.1.cont.continuousWithinAt,
     fun _ i => (h _ i).1.1.2, fun _ i => (h _ i).1.2⟩⟩

structure RoutedArc (d : ChordRequest U R B) (p : ℝ→X) : Prop where
  continuousOn : ContinuousOn p timeInterval
  regularChord : RegularChord U (restrictTime p)
  realizes : d.Realizes (restrictTime p)

lemma exists_routedArc (u : l < 0) (m : a ∈ innerTimes) (n : b ∈ innerTimes) (k : 1 < r) (s : a < b)
 (i : ArcGerm U d.startPatch g 0 (Icc l a.val))
 (j : ArcGerm U d.endPatch h 1 (Icc b.val r)) :
 ∃p : ℝ→X, RoutedArc d p ∧ p=ᶠ[𝓝 0]g ∧ p=ᶠ[𝓝 1]h := by
 have v : 0 < a.val := m.1
 have w : b.val < 1 := n.2
 have y : a.val ∈ Icc l a.val := ⟨(u.trans v).le, le_rfl⟩
 have z : b.val ∈ Icc b.val r := ⟨le_rfl, (w.trans k).le⟩
 obtain ⟨f, A, c, e, t⟩ := d.exists_forcing_path
    ⟨by_contra fun o => v.ne' ((i.outside_iff _ y).1 o), i.mapsTo y⟩
    ⟨by_contra fun o => w.ne ((j.outside_iff _ z).1 o), j.mapsTo z⟩
 obtain ⟨p, P, Q, F⟩ := extend_subpath s A
 have S:g a.val=p a.val:=by simpa[restrictTime,c] using congr_fun F.symm 0
 have T:p b.val=h b.val:=by simpa[restrictTime,e] using congr_fun F 1
 obtain ⟨q, D, L, M, G⟩ := join_intervals y.1 (show a.val < b.val from s) z.2
     i.continuousOn j.continuousOn P.continuousOn S T

 have C : ContinuousOn q timeInterval := D.mono (Icc_subset_Icc u.le k.le)
 have X : EndpointSegment d.startPatch (restrictTime q) 0 a :=
    ⟨m, fun x h => by
      have t : x.val ∈ Icc l a.val := ⟨u.le.trans x.prop.1,
          ((uIcc_of_le m.1.le) ▸ h : x ∈ Icc _ _).2⟩
      unfold restrictTime
      exact (L t).symm ▸ i.mapsTo t⟩
 have Y : EndpointSegment d.endPatch (restrictTime q) 1 b :=
    ⟨n, fun x h => by
      have t : x.val ∈ Icc b.val r := ⟨((uIcc_of_ge n.2.le) ▸ h : x ∈ Icc _ _).1,
             x.prop.2.trans k.le⟩
      unfold restrictTime
      exact (M t).symm ▸ j.mapsTo t⟩
 have E0 : q 0 ∉ U := by
    rw[L ⟨u.le, v.le⟩]
    exact (i.outside_iff _ ⟨u.le, v.le⟩).2 rfl
 have E1 : q 1 ∉ U := by
    rw[M ⟨w.le, k.le⟩]
    exact (j.outside_iff _ ⟨w.le, k.le⟩).2 rfl

 have W : AdmissibleChord U (restrictTime q) := by
    refine ⟨C.domRestrict, E0, E1, ?_⟩
    intro x r'
    change q x.val ∈ U
    by_cases V : x ≤ a
    · rw[L ⟨u.le.trans x.prop.1, V⟩]
      exact by_contra fun o =>
           (show 0 < x.val from r'.1).ne' ((i.outside_iff _ ⟨u.le.trans x.prop.1, V⟩).1 o)
    by_cases Z : b ≤ x
    · rw[M ⟨Z, x.prop.2.trans k.le⟩]
      exact by_contra fun o =>
          (show x.val < 1 from r'.2).ne ((j.outside_iff _ ⟨Z, x.prop.2.trans k.le⟩).1 o)
    rw[G ⟨le_of_not_ge V, le_of_not_ge Z⟩]
    exact Q _
 have E : restrictTime q ∘ subinterval a b = f := by
   exact Eq.trans (funext fun t => G
        (show (subinterval a b t).val ∈ Icc a.val b.val from
           ((uIcc_of_le s.le) ▸ (subinterval_in a b t) : subinterval a b t ∈ Icc a b))) F

 refine ⟨q, ⟨C, ⟨W, ⟨_, X.start, d.left.chart⟩, ⟨_, Y.start, d.right.chart⟩⟩, ?_⟩,
    mem_of_superset (Icc_mem_nhds u v) (fun {_} i => L i),
    mem_of_superset (Icc_mem_nhds w k) (fun {_} i => M i)⟩
 intro G _ H h r
 apply t H h
 rw[←E, comp_apply, comp_apply, subinterval_l, subinterval_r]
 exact (r.segmentCommutes d.left.chart d.right.chart X Y h W).toConjugateCommutes

lemma ChordRequest.exists_thickened_arc (d : ChordRequest U R B)
 {y z : FingerModel→X}
 (i : EndChart U d.startPatch y 0 fixedPlane) (j : EndChart U d.endPatch z 1 movingPlane) :
 ∃p : ℝ→X, RoutedArc d p ∧ ThickeningAt y p 0 ∧ ThickeningAt z p 1 := by
 obtain ⟨l, a, u, w, _, h, q⟩ := i.arcGerm d.left.chart.isOpen
    (Iio_mem_nhds (show (0 : ℝ) < 1/2 by norm_num) :
       ∀ᶠt : ℝ in 𝓝 (0 : ℝ), t < 1/2)
 obtain ⟨b, r, t, m, v, _, e⟩ := j.arcGerm d.right.chart.isOpen
    (Ioi_mem_nhds (show (1 : ℝ)/2 < 1 by norm_num) :
       ∀ᶠt : ℝ in 𝓝 (1 : ℝ), 1/2 < t)
 have k : a < b := h.trans v
 obtain ⟨p, g, s, n⟩ := exists_routedArc u
     (a := ⟨a, w.le, (k.trans t).le⟩) ⟨w, k.trans t⟩
     (b := ⟨b, (w.trans k).le, t.le⟩) ⟨w.trans k, t⟩ m k q e
 exact ⟨p, g, ⟨i.regularAt, s.symm⟩, ⟨j.regularAt, n.symm⟩⟩

end

end OAI.Geometry.DifferentialTopology.Surgery
