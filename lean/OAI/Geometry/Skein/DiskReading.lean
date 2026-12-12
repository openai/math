import OAI.Geometry.Skein.Sector.AngularCharts

/-!
Ordered input balls determine an evaluation of a filling in the four-disk. Substitution, isotopy and
dot sliding govern this evaluation.
-/

namespace OAI.Geometry.Skein

open scoped ContDiff _root_.Manifold _root_.Topology Function Real
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

namespace DiskReading
abbrev ℬ := Manifold.ChartOrientation.standard AmbientSpace
open RadialCoordinates

def radialDilation (t : ℝ) : AmbientSpace ≃L[ℝ] AmbientSpace := ContinuousLinearEquiv.smulLeft (R₁:=ℝ) (Units.mk0 (Real.exp t) (Real.exp_ne_zero _))
@[simp] lemma radialDilation_apply (t : ℝ) (x : AmbientSpace) : radialDilation t x= Real.exp t • x := rfl
lemma norm_dilation (t : ℝ) (x : AmbientSpace) : ‖radialDilation t x‖= Real.exp t * ‖x‖ := by
  simp [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
lemma dilation_positive (t : ℝ) : ℬ.PreservesOrientation ℬ (ofLinearEquiv (radialDilation t)) := by
  rw [ℬ.chart_preservesOrientation_iff]; intro x e
  change 0 < (tangent _ x).det
  rw [tangent_ofLinearEquiv]
  change 0 < LinearMap.det _
  rw [show (radialDilation t).toContinuousLinearMap.toLinearMap = Real.exp t • (LinearMap.id : AmbientSpace →ₗ[ℝ] AmbientSpace) from LinearMap.ext fun x => rfl,
      LinearMap.det_smul,LinearMap.det_id, mul_one]; positivity

def roundPort (t : ℝ) : EmbeddedBall ℬ := ⟨ofLinearEquiv (radialDilation t),fun _ _ => trivial, dilation_positive t⟩
@[simp] lemma roundPort_apply (t : ℝ) (x : AmbientSpace) : (roundPort t).chart x=radialDilation t x := rfl
@[simp] lemma roundPort_center (t) : (roundPort t).center ℬ =0 := by rw [EmbeddedBall.center]; simp
lemma body_roundPort (t : ℝ) : (roundPort t).body = Metric.closedBall (0:AmbientSpace) (Real.exp t) := by
  ext x; obtain ⟨x,rfl⟩ := (radialDilation t).surjective x
  change (radialDilation t x ∈ radialDilation t '' closedDisk 4) ↔ _
  rw [ (show Injective (radialDilation t) from (radialDilation t).injective).mem_set_image]
  simp only [closedDisk,Metric.mem_closedBall,dist_zero_right,norm_dilation, mul_le_iff_le_one_right (Real.exp_pos _)]
lemma inside_roundPort (t : ℝ) : (roundPort t).inside= Metric.ball (0:AmbientSpace) (Real.exp t) := by
  ext x; obtain ⟨x,rfl⟩ := (radialDilation t).surjective x
  change (radialDilation t x ∈ radialDilation t '' disk 4) ↔ _
  rw [(show Injective (radialDilation t) from (radialDilation t).injective).mem_set_image]
  simp only [disk,Metric.mem_ball,dist_zero_right,norm_dilation,mul_lt_iff_lt_one_right (Real.exp_pos _)]

@[simp] lemma norm_radial (p : SphereCylinder) : ‖radial p‖ = Real.exp p.1 := by
  obtain ⟨x,y⟩ := p; simp [norm_smul,abs_of_pos (Real.exp_pos x)]
lemma radial_ne_zero (p : SphereCylinder) : radial p≠0 := norm_pos_iff.mp (by rw [norm_radial]; exact Real.exp_pos _)
lemma radial_mem_inside {t : ℝ} {p : SphereCylinder} : radial p∈ (roundPort t).inside ↔ p.1<t := by rw [inside_roundPort]; simp
lemma radial_mem_body {t : ℝ} {p : SphereCylinder} : radial p∈ (roundPort t).body ↔ p.1≤t := by rw [body_roundPort]; simp
lemma radial_mem_closedDisk {p : SphereCylinder} : radial p∈ closedDisk 4 ↔ p.1 ≤ 0 := by
  simp only [closedDisk,Metric.mem_closedBall,dist_zero_right,norm_radial,Real.exp_le_one_iff]
lemma radial_mem_disk {p : SphereCylinder} : radial p∈ disk 4 ↔ p.1 < 0 := by
  simp only [disk,Metric.mem_ball,dist_zero_right,norm_radial,Real.exp_lt_one_iff]

lemma radialDilation_radial (t : ℝ) (p : SphereCylinder) : radialDilation t (radial p) = radial (p.1+t,p.2) := by
  obtain ⟨x,y⟩ := p; simp [Real.exp_add,mul_comm,smul_smul]
@[simp] lemma radialDilation_compose (t s : ℝ) (x : AmbientSpace) : radialDilation t (radialDilation s x) = radialDilation (s+t) x := by
  simp [Real.exp_add,mul_comm,smul_smul]
lemma place_roundPort (t s : ℝ) :
    (roundPort t).place (ofLinearEquiv (radialDilation s)) (dilation_positive s) (by simp) = roundPort (t+s) := by
  have e {p q : EmbeddedBall ℬ} (t : p.chart.toPartialEquiv = q.chart.toPartialEquiv) : p=q := by
    cases p with | mk P => cases q with | mk Q => cases P; cases Q; cases t; rfl
  apply e
  refine PartialEquiv.ext (fun x => radialDilation_compose ..) ?_ ?_
  · intro x
    change (radialDilation t).symm ((radialDilation s).symm x) = (radialDilation _).symm x
    obtain ⟨v,rfl⟩ := (radialDilation (t+s)).surjective x; rw [(radialDilation _).symm_apply_apply,← radialDilation_compose, ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]
  exact show (_ ∩ _ : Set AmbientSpace)=univ from inter_univ (univ : Set AmbientSpace)
open ProductCharts (prod translate)
lemma dilation_comp_radial (t : ℝ) : (ofLinearEquiv (radialDilation t) ∘ radial) = radial ∘ prod ((translate ℝ t).toPartialDiffeomorph) (refl (Euclidean 3) ThreeSphere) :=
  funext fun p => radialDilation_radial t p

lemma cyl_pull (L : FramedLink) (t : ℝ) (z : AmbientSpace) :
    (L.cone.frame (radialDilation t z)).comp ((radialDilation t).toContinuousLinearMap) = L.cone.frame z := by
  by_cases p : z=0; subst z; simp [L.cone.frame_zero_off_support _ L.zero_not_mem_cone]
  rw [← radial.apply_symm_apply (show z∈ radial.target from p)]; generalize radial.symm z=x
  let f := prod ((translate ℝ t).toPartialDiffeomorph) (refl (Euclidean 3) ThreeSphere)
  have q := tangent_congr (x:=x) (radial.trans (ofLinearEquiv (radialDilation t))) (f.trans radial)
    (Eventually.of_forall (congrFun (dilation_comp_radial t)))
  rw [tangent_trans radial (ofLinearEquiv (radialDilation t)) (show x∈ _ from ⟨trivial,trivial⟩), tangent_trans f radial (show x∈ _ from ⟨⟨trivial,trivial⟩,trivial⟩),tangent_ofLinearEquiv] at q
  apply DFunLike.ext
  intro v; obtain ⟨w,k⟩ := (radial.tangentIso (x:=x) (by trivial)).surjective v
  rw [← k]
  have u : (f.tangent x w).2=w.2 := by
    unfold f; rw [ProductCharts.tangent_prod _ _ (show x∈f.source from ⟨trivial,trivial⟩),tangent_refl]; rfl
  change L.cone.frame (radialDilation t _) ((radialDilation t).toContinuousLinearMap.comp _ _) = _
  rw [q,show radialDilation t (radial x)=radial (f x) from radialDilation_radial t x]; exact (L.cone_frame (f x).1 _ _).trans
    ((congrArg (L.sheet.frame x.2) u).trans (L.cone_frame x.1 _ _).symm)
end DiskReading

end

end OAI.Geometry.Skein

/-! ## Disk readings -/

namespace OAI.Geometry.Skein

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

namespace DiskReading
open SeparatingCut

/-- Even a vacuum filling in an input ball has its `EmbeddedBall` parameters. -/
structure Slot (H : BallOperations) where
  port : EmbeddedBall ℬ
  link : FramedLink
  deg : Bidegree
  label : H.Label link deg

variable {H : BallOperations} {L : FramedLink}

namespace Slot
variable (p : DiskReading.Slot H)

def h : ℤ := p.deg.1

def Apart (p q : DiskReading.Slot H) : Prop := Disjoint p.port.body q.port.body
lemma Apart.symm {p q : DiskReading.Slot H} : p.Apart q → q.Apart p := fun p => Disjoint.symm p

structure Matches (t : DiskReading.Slot H) (c : FramedSubmanifold AmbientSpace AmbientSpace 2) : Prop where
  omitted : t.port.center ℬ ∉ c.support
  collar : ∀ z∈closedDisk 4, z ≠ 0 → ∀ᶠ w in 𝓝 z,
    (c.frame (t.port.chart w)).comp (t.port.chart.tangent w)= t.link.cone.frame w
lemma Matches.congr {c q : FramedSubmanifold AmbientSpace AmbientSpace 2} (m : p.Matches c) (e : ∀ x∈p.port.body, c.frame =ᶠ[𝓝 x] q.frame) :
    p.Matches q := by
  refine ⟨?_,?_⟩
  · rw [← q.frame_ne,← (e _ (p.port.center_body ℬ)).self_of_nhds,c.frame_ne]; exact m.omitted
  · intro z hz hn
    filter_upwards [m.collar z hz hn,(p.port.chart.continuousAt (p.port.disk_subset_source hz)).eventually (e _ ⟨_,hz,rfl⟩)] with w m u
    rw [← show c.frame (p.port.chart w)=q.frame (p.port.chart w) from u]; exact m

def rechart (p : DiskReading.Slot H) (q : EmbeddedBall ℬ) : DiskReading.Slot H := { p with port := q }

@[simp] lemma rechart_port (q : EmbeddedBall ℬ) : (p.rechart q).port=q := rfl

def Same (p q : DiskReading.Slot H) : Prop := q=p.rechart q.port ∧ p.port.SameGerm q.port

lemma Same.refl : p.Same p := ⟨rfl,.refl _⟩
instance : Std.Refl (@Same H) := ⟨Same.refl⟩
lemma Same.symm {p q : DiskReading.Slot H} (u : p.Same q) : q.Same p := by
  refine ⟨?_,u.2.symm⟩; rw [u.1]; rfl

/-- Reparameterize preserving the actual ball body and link. Permutations of the list are
handled separately. -/
structure ReparamData (p q : DiskReading.Slot H) where
  f : LinkEquiv p.link q.link
  reparam : p.port.Reparametrization q.port f.map
  label : q= ⟨q.port,q.link,p.deg,H.reparam f p.deg p.label⟩
abbrev Reparam (p q : DiskReading.Slot H) := Nonempty (p.ReparamData q)
lemma reparam_of_same {p q : DiskReading.Slot H} (R : ∀ L j, H.reparam (LinkEquiv.refl L) j= LinearMap.id)
    (i : p.Same q) : p.Reparam q := by
  rw [i.1]; refine ⟨⟨LinkEquiv.refl _,EmbeddedBall.Reparametrization.of_same i.2,?_⟩⟩; change p.rechart q.port=Slot.mk _ p.link _ ((H.reparam (LinkEquiv.refl p.link) p.deg) p.label); rw [R p.link]; rfl
end Slot

/-- What the radial sheet continues **into**. -/
def slotInteriors (l : List (DiskReading.Slot H)) : Set AmbientSpace := ⋃ p∈l,p.port.inside
lemma slotInteriors_open (l : List (DiskReading.Slot H)) : IsOpen (slotInteriors l) := isOpen_biUnion fun t _ => t.port.inside_open
lemma slotInteriors_mem {l : List (DiskReading.Slot H)} {x} : x∈slotInteriors l ↔ ∃ p∈l, x∈p.port.inside := by simp [slotInteriors]
@[simp] lemma slotInteriors_append (l r : List (DiskReading.Slot H)) : slotInteriors (l ++ r) = slotInteriors l ∪ slotInteriors r := by
  ext; simp [slotInteriors_mem, or_and_right,exists_or]
@[simp] lemma slotInteriors_one (p : DiskReading.Slot H) : slotInteriors [p]=p.port.inside := by ext; simp [slotInteriors_mem]
lemma slotInteriors_ofFn {n} (v : Fin n → DiskReading.Slot H) : slotInteriors (List.ofFn v)= ⋃ i,(v i).port.inside := by
  ext x; simp only [slotInteriors_mem,List.mem_ofFn,Set.mem_iUnion]
  exact ⟨fun ⟨_,⟨i,rfl⟩,u⟩ => ⟨i,u⟩,fun ⟨i,u⟩ => ⟨_,⟨_,rfl⟩,u⟩⟩

structure IsFilling (L : FramedLink) (l : List (DiskReading.Slot H)) (p : FramedSubmanifold AmbientSpace AmbientSpace 2) : Prop where
  apart : l.Pairwise DiskReading.Slot.Apart
  fits : ∀ t∈l, t.port.body ⊆ disk 4
  matching : ∀ t∈l, t.Matches p
  outerCollar : ∀ z∉ disk 4,p.frame =ᶠ[𝓝 z] L.cone.frame
  compact : IsCompact ((p.support ∩ (slotInteriors l)ᶜ) ∩ closedDisk 4)
lemma IsFilling.perm {p : FramedSubmanifold AmbientSpace AmbientSpace 2} {l r : List (DiskReading.Slot H)} (e : IsFilling L l p) (u : l.Perm r) : IsFilling L r p :=
  ⟨(u.pairwise_iff DiskReading.Slot.Apart.symm).mp e.apart, fun t i=> e.fits t (u.mem_iff.mpr i),
    fun t i=> e.matching t (u.mem_iff.mpr i), e.outerCollar, by simpa only [slotInteriors, ← u.mem_iff] using e.compact⟩

@[ext] structure Filling (H : BallOperations) (L : FramedLink) where
  holes : List (DiskReading.Slot H)
  sheet : FramedSubmanifold AmbientSpace AmbientSpace 2
  valid : IsFilling L holes sheet

@[ext] structure IndexedFilling (H : BallOperations) (L : FramedLink) where
  n : ℕ
  link : Fin n → FramedLink
  deg : Fin n → Bidegree
  ball : BallDiagram link L
  labels : H.Labels link deg

namespace IndexedFilling
variable (u : DiskReading.IndexedFilling H L)
abbrev slot (i : Fin u.n) : DiskReading.Slot H := ⟨u.ball.ball i,u.link i,u.deg i,u.labels i⟩
def list : DiskReading.Filling H L where
  holes := List.ofFn u.slot
  sheet := u.ball.surface
  valid := {
    apart := List.pairwise_ofFn.mpr fun _ _ h => u.ball.disjoint_balls h.ne
    fits t a := by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp a; exact u.ball.interior i
    matching t a := by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp a; exact ⟨u.ball.center_not_mem i, u.ball.collar i⟩
    outerCollar := u.ball.outer_collar
    compact := by rw [slotInteriors_ofFn]; exact u.ball.compact_exterior }
lemma weight_list : weight DiskReading.Slot.h u.list.holes=(outputDegree u.deg (H.qShift u.ball)).1 := by
  simp [weight,list,DiskReading.Slot.h,List.map_ofFn,List.sum_ofFn,outputDegree,Prod.fst_sum]

variable {n} (v : Fin n → DiskReading.Slot H) (p : FramedSubmanifold AmbientSpace AmbientSpace 2)
  (e : IsFilling L (List.ofFn v) p)

def ofList : DiskReading.IndexedFilling H L where
  n := n
  link i := (v i).link
  deg i := (v i).deg
  ball := {
    ball i := (v i).port
    disjoint_balls {i j} q := ((lt_or_gt_of_ne q).elim (fun a => List.pairwise_ofFn.mp e.apart a)
      (fun a => (List.pairwise_ofFn.mp e.apart a).symm))
    surface := p
    center_not_mem i := (e.matching _ (List.mem_ofFn.mpr ⟨i,rfl⟩)).omitted
    collar i z hz hn := (e.matching _ (List.mem_ofFn.mpr ⟨i,rfl⟩)).collar z hz hn
    interior i := e.fits _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    outer_collar := e.outerCollar
    compact_exterior := by
      have u := e.compact; rw [slotInteriors_ofFn] at u; exact u }
  labels i := (v i).label

private lemma unique {n} {v w : Fin n → DiskReading.Slot H} {p q e g} (t : List.ofFn v=List.ofFn w) (u : p=q) :
    ofList (L:=L) v p e= ofList w q g := by cases List.ofFn_inj.mp t; cases u; rfl

lemma list_inj : Injective (@list H L) := by
  rintro ⟨m,l,j,s,x⟩ ⟨n,W,k,t,y⟩ e
  have h := congrArg Filling.holes e
  cases show m=n by simpa only [list,List.length_ofFn] using congrArg List.length h
  exact unique (e:=(list (IndexedFilling.mk m l j s x)).valid) (g:=(list (IndexedFilling.mk m W k t y)).valid) h (congrArg Filling.sheet e)
end IndexedFilling

namespace Filling
variable (s : DiskReading.Filling H L)

def perm (l : List (DiskReading.Slot H)) (u : s.holes.Perm l) : DiskReading.Filling H L := ⟨l,s.sheet,s.valid.perm u⟩
def toIndexed : DiskReading.IndexedFilling H L := IndexedFilling.ofList s.holes.get s.sheet (by rw [List.ofFn_get]; exact s.valid)
@[simp] lemma toIndexed_list : s.toIndexed.list=s := Filling.ext (List.ofFn_get _) rfl
@[simp] lemma list_toIndexed (u : DiskReading.IndexedFilling H L) : u.list.toIndexed=u := IndexedFilling.list_inj (toIndexed_list _)

end Filling

/-- Ordinary label fiber. -/
abbrev Fiber (H : BallOperations) (L : FramedLink) := ⨁ j : Bidegree,H.Label L j

def includeLabel (H : BallOperations) (L : FramedLink) (j : Bidegree) : H.Label L j →ₗ[ℂ] Fiber H L := DirectSum.lof ℂ _ _ j
protected def IndexedFilling.degree (u : DiskReading.IndexedFilling H L) : Bidegree := outputDegree u.deg (H.qShift u.ball)
namespace Filling
variable (s : DiskReading.Filling H L)
def degree := s.toIndexed.degree
def label := H.enclose s.toIndexed.ball s.toIndexed.deg s.toIndexed.labels

def evaluation : Fiber H L := includeLabel H L s.degree s.label
@[simp] lemma evaluation_list (u : DiskReading.IndexedFilling H L) : u.list.evaluation= includeLabel H L u.degree (H.enclose u.ball u.deg u.labels) := by
  exact congrArg (fun x : DiskReading.IndexedFilling H L => includeLabel H L x.degree (H.enclose x.ball x.deg x.labels)) (list_toIndexed u)

lemma h_degree : weight DiskReading.Slot.h s.holes=s.degree.1 := by unfold degree IndexedFilling.degree; rw [← s.toIndexed.weight_list,s.toIndexed_list]
end Filling
end DiskReading

end

end OAI.Geometry.Skein

namespace OAI.Geometry.Skein.DiskReading

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open SeparatingCut
variable {H : BallOperations} {L : FramedLink}

namespace IndexedFilling
variable (u : DiskReading.IndexedFilling H L) (t : EmbeddedBall ℬ)

def parent : DiskReading.Slot H := ⟨t,L,u.degree,H.enclose u.ball u.deg u.labels⟩
def child (i : Fin u.n) : DiskReading.Slot H := (u.slot i).rechart
  ((u.ball.ball i).place t.chart t.preserves_orientation (((u.ball.interior i).trans Metric.ball_subset_closedBall).trans t.disk_subset_source))
def children : List (DiskReading.Slot H) := List.ofFn (u.child t)
end IndexedFilling

namespace Filling
variable (f g : DiskReading.Filling H L)

abbrev Reparam : Prop := List.Forall₂ DiskReading.Slot.Reparam f.holes g.holes ∧ EqOn f.sheet.frame g.sheet.frame (slotInteriors f.holes)ᶜ
structure Substitution where
  L : FramedLink
  u : DiskReading.IndexedFilling H L
  t : EmbeddedBall ℬ
  l : List (DiskReading.Slot H)
  r : List (DiskReading.Slot H)
  first : f.holes = l ++ u.parent t :: r

  second : List.Forall₂ Slot.Same (l ++ (u.children t ++ r)) g.holes
  unchange : EqOn f.sheet.frame g.sheet.frame t.insideᶜ
  within : EqOn (u.ball.surface.pushforward t.chart).frame g.sheet.frame t.inside

abbrev DiskDiffeomorph := AmbientSpace ≃ₘ⟮𝓡 4,𝓡 4⟯ AmbientSpace
def shift (p : DiskReading.Slot H) (e : DiskDiffeomorph) (w : ℬ.PreservesOrientation ℬ e.toPartialDiffeomorph) : DiskReading.Slot H :=
  p.rechart (p.port.place e.toPartialDiffeomorph w (fun _ _=> trivial))
structure Isotopy where
  e : DiskDiffeomorph
  positive : ℬ.PreservesOrientation ℬ e.toPartialDiffeomorph
  move : Skein.Isotopy e
  fixed_off_disk : ∀ x∉disk 4, ∀ᶠ y in 𝓝 x, ∀ t, move.step t y=y
  slots : List.Forall₂ Slot.Same (f.holes.map fun h => shift h e positive) g.holes
  transportsSheet : f.sheet.pushforward e.toPartialDiffeomorph=g.sheet

end Filling

open _root_.OAI.Geometry.Skein.DiskReading.Filling

/-- Disk compatibility needed for ordinary annular sectors. -/
structure EvaluationLaws (H : BallOperations) : Prop where
  exchange {c K} {f g : DiskReading.Filling H K} : SignedPerm DiskReading.Slot.h f.holes g.holes c → f.sheet=g.sheet → f.evaluation=c • g.evaluation
  reparam {K : FramedLink} {f g : DiskReading.Filling H K} : f.Reparam g → f.evaluation=g.evaluation
  substitute {K : FramedLink} {f g : DiskReading.Filling H K} : f.Substitution g → f.evaluation=g.evaluation
  isotopy {K : FramedLink} {f g : DiskReading.Filling H K} : f.Isotopy g → f.evaluation=g.evaluation
  id {K : FramedLink} (t : ℝ) (f : DiskReading.Filling H K) (j : Bidegree) (x : H.Label K j) : t<0 →
    f.holes=[⟨roundPort t,K,j,x⟩] → f.sheet=K.cone → f.evaluation=includeLabel H K j x

namespace Filling

/-- Linearity of label in arbitrary position (carrying the grading index along). -/
structure LinearAt (c d : ℂ) (F G K : DiskReading.Filling H L) where
  l : List (DiskReading.Slot H)
  r : List (DiskReading.Slot H)
  port : EmbeddedBall ℬ
  L : FramedLink
  j : Bidegree
  x : H.Label L j
  y : H.Label L j
  first : F.holes=l++ Slot.mk port L j (c • x + d • y) :: r
  second : G.holes=l++ Slot.mk port L j x :: r
  third : K.holes=l++ Slot.mk port L j y :: r
  fg : F.sheet=G.sheet
  fk : F.sheet=K.sheet
end Filling

namespace IndexedFilling
open Function

def updateLabel (p : DiskReading.IndexedFilling H L) (i : Fin p.n) (x : H.Label (p.link i) (p.deg i)) : DiskReading.IndexedFilling H L :=
  { p with labels := update p.labels i x }
lemma linear (p : DiskReading.IndexedFilling H L) (i : Fin p.n) (x y : H.Label (p.link i) (p.deg i)) (c d : ℂ) :
    (p.updateLabel i (c • x + d • y)).list.evaluation=c • (p.updateLabel i x).list.evaluation+d • (p.updateLabel i y).list.evaluation := by
  rw [evaluation_list,evaluation_list,evaluation_list]
  change includeLabel H L p.degree (H.enclose p.ball p.deg (update p.labels i (c • x + d • y))) =
    c • includeLabel H L p.degree (H.enclose p.ball p.deg (update p.labels i x)) +
      d • includeLabel H L p.degree (H.enclose p.ball p.deg (update p.labels i y))
  rw [MultilinearMap.map_update_add,MultilinearMap.map_update_smul,MultilinearMap.map_update_smul]; unfold IndexedFilling.degree; rw [map_add,map_smul,map_smul]

end IndexedFilling
namespace EvaluationLaws
variable (s : EvaluationLaws H)
include s

lemma linear {c d} {f g t : DiskReading.Filling H L} (e : LinearAt c d f g t) : f.evaluation=c • g.evaluation+d • t.evaluation := by
  obtain ⟨l,r,p,K,j,x,y,F,G,T,G',T'⟩ := e
  let v : H.Label K j → DiskReading.Slot H := fun z => ⟨p,K,j,z⟩
  let u : Fin ((l ++ r).length + 1) → DiskReading.Slot H := Fin.cons (v (c • x + d • y)) (l++r).get
  let w := IndexedFilling.ofList u f.sheet (L:=L) (e:= by
    simp only [u,List.ofFn_succ,Fin.cons_succ,Fin.cons_zero,List.ofFn_get]; exact f.valid.perm (F.symm ▸ List.perm_middle))
  let a (z : H.Label K j) := IndexedFilling.updateLabel w (0 : Fin ((l ++ r).length + 1)) z
  have e := w.linear (0 : Fin ((l ++ r).length + 1)) x y c d
  change (a _).list.evaluation=c • (a x).list.evaluation+d • (a y).list.evaluation at e
  have eq : (a (c • x + d • y)).list.evaluation=c • (a x).list.evaluation+d • (a y).list.evaluation := e
  have rot (z : H.Label K j) (r' : DiskReading.Filling H L) (P : r'.holes=l++ v z::r) (S : r'.sheet=f.sheet) :
      r'.evaluation= koszulSign (weight DiskReading.Slot.h l) j.1 • (a z).list.evaluation := by
    have f' : (a z).list.holes= [v z] ++ (l++r) := by
      change List.ofFn (a z).slot=v z :: (l++r)
      erw [List.ofFn_succ]; congr 1; exact List.ofFn_get (l++r)
    refine s.exchange ?_ S
    rw [P,f']; simpa [v,DiskReading.Slot.h] using (SignedPerm.block DiskReading.Slot.h l [v z]).suffixWith r
  rw [rot _ f F rfl, rot _ g G G'.symm, rot _ t T T'.symm, eq, smul_add, smul_comm _ c, smul_comm _ d]
end EvaluationLaws

end

end OAI.Geometry.Skein.DiskReading

namespace OAI.Geometry.Skein.DiskReading

open scoped DirectSum _root_.Topology
open Function Set Filter
noncomputable section

variable {H : BallOperations} {K : FramedLink}

-- Sheet points through the outer cut. Outgoing directions evaluated on the same rims.
def Filling.body (p : DiskReading.Filling H K) := (p.sheet.support ∩ (slotInteriors p.holes)ᶜ) ∩ closedDisk 4
lemma Filling.body_compact (p : DiskReading.Filling H K) : IsCompact p.body := p.valid.compact

namespace Filling

structure ReplaceLabel (p q : DiskReading.Filling H K) (B : EmbeddedBall ℬ) {L : FramedLink} {i j : Bidegree} (x : H.Label L i) (y : H.Label L j) where
  l : List (Slot H)
  r : List (Slot H)
  small : p.holes = l ++ Slot.mk B L i x :: r
  large : q.holes = l ++ Slot.mk B L j y :: r
  sheet : p.sheet=q.sheet
end Filling

-- Grade of putting on a dot.
abbrev dotDegree (j : Bidegree) : Bidegree := (j.1,j.2+2)

/-- Specify degree-`(0,2)` dot cylinder at an arbitrary point of a smooth rim link. Only uses
values at points **on the link**. Frame implicit from `K`. -/
structure DotAction (H : BallOperations) where
  dot (K : FramedLink) (x : ThreeSphere) (j : Bidegree) : H.Label K j →ₗ[ℂ] H.Label K (dotDegree j)

variable (d : DotAction H)
namespace DotAction

/-- The witness dot actions on labels. -/
def onTotal (K : FramedLink) (x : ThreeSphere) : Fiber H K →ₗ[ℂ] Fiber H K :=
  DirectSum.toModule ℂ _ _ (fun j => (includeLabel H K _).comp (d.dot K x j))
@[simp] lemma onTotal_includeLabel (K : FramedLink) (x : ThreeSphere) (j : Bidegree) (v : H.Label K j) :
    d.onTotal K x (includeLabel H K j v)=includeLabel H K (dotDegree j) (d.dot K x j v) := by rw [onTotal,includeLabel,DirectSum.toModule_lof]; rfl

structure SlideLaws (d : DotAction H) : Prop where
  equal_on_connected (L : FramedLink) (A : Set ThreeSphere) (p : A⊆ L.sheet.support) (h : IsPreconnected A) :
    ∀ x∈ A,∀ y∈ A,d.onTotal L x=d.onTotal L y
  extends_over_filling {L} (p : DiskReading.Filling H L) : ∃ w : AmbientSpace→ Fiber H L,
    (∀ A⊆p.body, IsPreconnected A→ ∀ x∈A, ∀ y∈ A, w x=w y) ∧
    (∀ x∈ L.sheet.support, w (x : AmbientSpace) = d.onTotal L x p.evaluation) ∧
    ∀ {K' : FramedLink} (q : DiskReading.Filling H L) (B : EmbeddedBall ℬ) (x : ThreeSphere), x∈ K'.sheet.support →
      ∀ {j} (a : H.Label K' j), p.ReplaceLabel q B a (d.dot K' x j a) → w (B.chart (x : AmbientSpace))=q.evaluation
end DotAction

end

end OAI.Geometry.Skein.DiskReading

namespace OAI.Geometry.Skein.BallSplitting

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open SeparatingCut DiskReading
section Chart
universe u
variable {E M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] {k : ℕ}
namespace SheetGluing
variable {C D : Set M} (o : IsOpen C) (d : IsClosed D) (w : C⊆ D) {p q : FramedSubmanifold E M k}
    (v : ∀ x∈ D\C, p.frame=ᶠ[𝓝 x] q.frame)

open Classical in
def gluedFrame (D : Set M) (p q : FramedSubmanifold E M k) := D.piecewise p.frame q.frame
include o v in
lemma gluedFrame_inside {x} (i : x∈ D) : gluedFrame C p q =ᶠ[𝓝 x] p.frame := by
  by_cases h : x∈ C
  · filter_upwards [o.mem_nhds h] with u hu; exact ite_eq_left hu
  filter_upwards [v x ⟨i,h⟩] with u hu
  unfold gluedFrame piecewise; split <;> simp_all
include d w v in
lemma gluedFrame_outside {x} (i : x∉ C) : gluedFrame C p q=ᶠ[𝓝 x] q.frame := by
  by_cases h : x∈ D
  · filter_upwards [v x ⟨h,i⟩] with u hu
    unfold gluedFrame piecewise; split <;> simp_all
  filter_upwards [d.isOpen_compl.mem_nhds h] with u hu; exact ite_eq_right (mt (fun x=> w x) hu)

include o d w v in
def sheet : FramedSubmanifold E M k := FramedSubmanifold.ofLocalFrames (gluedFrame C p q) (fun x _=> by
  by_cases h : x∈ D
  · exact ⟨_,gluedFrame_inside o v h⟩
  exact ⟨_,gluedFrame_outside d w v (mt (fun x=> w x) h)⟩)

lemma inside {x} (i : x∈ D) : (sheet o d w v).frame=ᶠ[𝓝 x] p.frame := gluedFrame_inside o v i
lemma outside {x} (i : x∉ C) : (sheet o d w v).frame=ᶠ[𝓝 x] q.frame := gluedFrame_outside d w v i
end SheetGluing
end Chart

namespace Substitution
open Sector Sector.Region Sector.Region.Filling
variable {S : Ambient} {A : Region S} {p t : FramedSubmanifold AmbientSpace S.X 2} {f : EmbeddedBall S.orientation} {L : FramedLink}

-- Model broad residue exterior around port f.
structure BallExterior (A : Region S) (p : FramedSubmanifold AmbientSpace S.X 2) (l : List (SeparatingCut.Slot S)) (f : EmbeddedBall S.orientation) (L : FramedLink) : Prop where
  ball_subset : f.body ⊆ A.freeRegion
  slots_subset : SeparatingCut.bodies l ⊆ A.freeRegion
  disjoint_slots : Disjoint f.body (SeparatingCut.bodies l)
  pairwise_disjoint : l.Pairwise SeparatingCut.Slot.Apart
  slots_match : ∀ s∈l, s.Matches p
  collar : ∀ x∈ A.edge, p.frame =ᶠ[𝓝 x] A.boundaryFrame x
  matches_link : ∀ x∈ f.boundary, p.frame =ᶠ[𝓝 x] (L.cone.pushforward f.chart).frame
  compact_exterior : IsCompact (p.support ∩ (A.carrier\ (f.inside ∪ holes l)))

namespace BallExterior
variable {l : List (SeparatingCut.Slot S)} (v : BallExterior A p l f L)
variable (u : ∀ x∈ f.boundary, t.frame=ᶠ[𝓝 x] p.frame)
variable (r : List (SeparatingCut.Slot S))

def join (_v : BallExterior A p l f L) (u : ∀ x∈ f.boundary, t.frame=ᶠ[𝓝 x] p.frame) :=
  SheetGluing.sheet f.inside_open f.body_closed f.inside_sub (fun x h => u x ((f.body_eq ▸ h.1 : x∈ f.inside∪ f.boundary).resolve_left h.2))
protected lemma inside {x} (h : x∈ f.body) : (v.join u).frame=ᶠ[𝓝 x] t.frame := SheetGluing.inside _ _ _ _ h
protected lemma outside {x} (h : x∉ f.inside) : (v.join u).frame=ᶠ[𝓝 x] p.frame := SheetGluing.outside _ _ _ _ h
private lemma inside_support {x} (h : x∈ f.body) : x∈ (v.join u).support ↔ x∈ t.support := by
  rw [← FramedSubmanifold.frame_ne,← FramedSubmanifold.frame_ne, (v.inside u h).self_of_nhds]
private lemma outside_support {x} (h : x∉ f.inside) : x∈(v.join u).support ↔ x∈ p.support := by
  rw [←FramedSubmanifold.frame_ne,←FramedSubmanifold.frame_ne,(v.outside u h).self_of_nhds]

lemma exterior_join (w : holes r ⊆ f.inside) :
    (v.join u).support ∩ (A.carrier \ holes (r ++ l)) = (t.support ∩ (f.body \ holes r)) ∪
      p.support ∩ (A.carrier \ (f.inside∪holes l)) := by
  rw [holes_append]
  have h := v.disjoint_slots.mono_right (holes_subset l)
  ext x; constructor
  · rintro ⟨i,j,k⟩
    by_cases a : x∈ f.inside
    · exact Or.inl ⟨(v.inside_support u (f.inside_sub a)).mp i, f.inside_sub a, mt Or.inl k⟩
    exact Or.inr ⟨(v.outside_support u a).mp i, j,fun q => q.elim a (mt Or.inr k)⟩
  rintro (⟨b,x,p⟩|⟨b,c,i⟩)
  · exact ⟨(v.inside_support u x).mpr b, A.freeRegion_subset (v.ball_subset x),fun k=> k.elim p (Set.disjoint_left.mp h x)⟩
  exact ⟨(v.outside_support u (mt Or.inl i)).mpr b, c, mt (fun k=> k.elim (fun x=> Or.inl (w x)) Or.inr) i⟩

def replaceInside (w : SeparatingCut.bodies r ⊆ f.body) (iw : holes r⊆ f.inside) (ap : r.Pairwise SeparatingCut.Slot.Apart)
    (fc : ∀ s∈r, s.Matches t) (q : IsCompact (t.support ∩ (f.body \ holes r))) : Region.Filling A where
  sheet := v.join u
  slots := r ++ l
  apart := List.pairwise_append.mpr ⟨ap,v.pairwise_disjoint,fun a i b j => Set.disjoint_left.mpr fun x t k=> Set.disjoint_left.mp v.disjoint_slots
    (w ((mem_bodies r).mpr ⟨a,i,t⟩)) ((mem_bodies l).mpr ⟨b,j,k⟩)⟩
  bodies := by rw [bodies_append]; exact union_subset (w.trans v.ball_subset) v.slots_subset
  matchSlots s i := (List.mem_append.mp i).elim (fun i => (fc s i).congr (fun x a=> (v.inside u (w ((mem_bodies r).mpr ⟨s,i,a⟩))).symm)) (fun i => (v.slots_match s i).congr
    (fun x a=> (v.outside u (fun z=> Set.disjoint_left.mp v.disjoint_slots (f.inside_sub z) ((mem_bodies l).mpr ⟨s,i,a⟩))).symm))
  collar x i := (v.outside u (fun s=> i.2 (v.ball_subset (f.inside_sub s)))).trans (v.collar x i)
  bound := v.exterior_join u r iw |>.symm ▸ q.union v.compact_exterior

variable {u}
-- First hole cap.
lemma compact_boundary : IsCompact ((L.cone.pushforward f.chart).support ∩ (f.body \ f.inside)) := by
  let g := fun y : ThreeSphere => f.chart (y : AmbientSpace)
  have d : f.body \ f.inside=f.boundary := by rw [f.body_eq,union_sdiff_left, sdiff_eq_left.mpr f.inside_disj_boundary.symm]
  rw [d,show (L.cone.pushforward f.chart).support∩f.boundary=g '' L.sheet.support from ?_]
  · exact L.closed.isCompact.image_of_continuousOn (f.chart.continuousOn.comp continuous_subtype_val.continuousOn
      (fun z _=> f.disk_subset_source (Metric.sphere_subset_closedBall z.prop)))
  ext x; constructor
  · rintro ⟨p,⟨z,hz,rfl⟩⟩
    have a := (L.cone.mem_pushforward_apply _ (f.disk_subset_source (Metric.sphere_subset_closedBall hz))).mp p
    use ⟨z,hz⟩,(L.cone_radial 0 ⟨z,hz⟩).mp (by simpa using a)
  rintro ⟨z,p,rfl⟩; exact ⟨(L.cone.mem_pushforward_apply _ (f.disk_subset_source (Metric.sphere_subset_closedBall z.prop))).mpr (by simpa using ((L.cone_radial 0 z).mpr p)), z, z.prop, rfl⟩

variable (j : Bidegree) (x : S.ballData.Label L j)
local notation "🥥" => Slot.mk f L

def attachLabel : Region.Filling A := v.replaceInside (fun x i=> (v.matches_link x i).symm) [🥥 j x] (by rw [bodies_cons,bodies_nil,union_empty])
  (by rw [holes_cons,holes_nil,union_empty]) (by simp) (fun s i=> by
    cases List.mem_singleton.mp i
    constructor
    · exact mt ((L.cone.mem_pushforward_apply _ (f.disk_subset_source (by simp [closedDisk] : (0:AmbientSpace)∈ closedDisk 4))).1) (L.zero_not_mem_cone)
    intro z hz m
    filter_upwards [f.chart.open_source.mem_nhds (f.disk_subset_source hz)] with w hw
    exact ContinuousLinearMap.ext fun i => L.cone.pushforward_frame_apply _ hw i)
  (by rw [holes_cons,holes_nil,union_empty]; exact compact_boundary)
lemma attachLabel_outside {y} (i : y∉ f.inside) : (v.attachLabel j x).frame=ᶠ[𝓝 y] p.frame := v.outside (fun x i=> (v.matches_link x i).symm) i
private lemma attachLabel_linear (a b : ℂ) (x y : S.ballData.Label L j) :
    (v.attachLabel j (a • x+b • y)).cls=a • (v.attachLabel j x).cls + b • (v.attachLabel j y).cls :=
  respects.linearCombination (F:=v.attachLabel ..) (G:=v.attachLabel ..) (K:=v.attachLabel ..)
    ⟨[],l,f,L,j,x,y,rfl,rfl,rfl,fun _ _=> rfl,fun _ _=> rfl⟩

def mapLabel : S.ballData.Label L j →ₗ[ℂ] SkeinModule A where
  toFun x := (v.attachLabel j x).cls
  map_add' x y := by simpa using v.attachLabel_linear j 1 1 x y
  map_smul' a x := by simpa using v.attachLabel_linear j a 0 x 0

def mapFiber : Fiber S.ballData L →ₗ[ℂ] SkeinModule A := DirectSum.toModule ℂ _ _ (v.mapLabel ·)
lemma mapFiber_apply : v.mapFiber (includeLabel _ _ _ x)=(v.attachLabel j x).cls := DirectSum.toModule_lof ..

def fillingPlug (D : DiskReading.IndexedFilling S.ballData L) (f : EmbeddedBall S.orientation) : SeparatingCut.Substitution S := ⟨f,L,D.n,D.link,D.ball,D.deg,D.labels⟩
variable (D : DiskReading.IndexedFilling S.ballData L)

include v in
lemma insert_agree : ∀ x∈ f.boundary, (fillingPlug D f).insert.frame =ᶠ[𝓝 x] p.frame := by
  rintro _ ⟨z,k,rfl⟩; refine EventuallyEq.trans ?_ (v.matches_link _ ⟨z,k,rfl⟩).symm
  have h := f.disk_subset_source (Metric.sphere_subset_closedBall k)
  apply ((f.chart).eventually_iff_comp h).mpr
  filter_upwards [f.chart.open_source.mem_nhds h, D.ball.outer_collar z (fun x=> lt_irrefl _ ((show _<_ from x).trans_le (le_of_eq k.symm)))] with w hw e
  apply ContinuousLinearMap.ext
  intro i; obtain ⟨i,rfl⟩ := (f.chart.tangentIso hw).surjective i
  exact (D.ball.surface.pushforward_frame_apply f.chart hw i).trans ((DFunLike.congr_fun e i).trans (L.cone.pushforward_frame_apply f.chart hw i).symm)

private lemma children_subset_interior : bodies (fillingPlug D f).children ⊆ f.inside := by
  intro x p; obtain ⟨s,i,x'⟩ := (mem_bodies _).mp p; obtain ⟨k,rfl⟩ := List.mem_ofFn.mp i; exact (fillingPlug D f).nests k x'
private lemma disjoint_children (P : SeparatingCut.Substitution S) : P.children.Pairwise SeparatingCut.Slot.Apart := by
  apply List.pairwise_ofFn.mpr; intro i j p; change Disjoint (P.childPort i).body (P.childPort j).body
  rw [Substitution.childPort,Substitution.childPort,EmbeddedBall.place_body,EmbeddedBall.place_body]
  rw [Set.disjoint_left]; rintro _ ⟨x,l,rfl⟩ ⟨y,k,h⟩
  exact Set.disjoint_left.mp (P.ball.disjoint_balls p.ne) l
    (P.port.chart.injOn_source (P.port.disk_subset_source (Metric.ball_subset_closedBall (P.ball.interior _ k))) (P.port.disk_subset_source (Metric.ball_subset_closedBall (P.ball.interior _ l))) h ▸ k)
private lemma child_matches_insert (P : SeparatingCut.Substitution S) (i : Fin P.count) : (P.child i).Matches P.insert := by
  constructor
  · exact mt ((P.ball.surface.mem_pushforward_apply P.port.chart (P.port.disk_subset_source (Metric.ball_subset_closedBall (P.ball.interior _ (EmbeddedBall.center_body _ _))))).1) (P.ball.center_not_mem i)
  intro z hz hn
  filter_upwards [(P.child i).port.chart.open_source.mem_nhds ((P.child i).port.disk_subset_source hz), P.ball.collar i z hz hn] with w hw c
  exact (PuncturedSurface.ball_comp P.port.chart (P.ball.ball i).chart P.ball.surface hw).trans c

lemma compact_insert (P : SeparatingCut.Substitution S) : IsCompact (P.insert.support∩ (P.port.body \ holes P.children)) := by
  rw [P.holes_eq,show P.insert.support ∩ _ = P.patch from ?_]
  · exact P.ball.compact_exterior.image_of_continuousOn (P.port.chart.continuousOn.mono (inter_subset_right.trans P.port.disk_subset_source))
  ext x; constructor
  · rintro ⟨i,⟨y,k,rfl⟩,m⟩
    exact ⟨y,⟨⟨(P.ball.surface.mem_pushforward_apply P.port.chart (P.port.disk_subset_source k)).mp i,mt (fun h=> Set.mem_image_of_mem _ h) m⟩,k⟩,rfl⟩
  rintro ⟨y,⟨⟨i,k⟩,m⟩,rfl⟩
  exact ⟨(P.ball.surface.mem_pushforward_apply P.port.chart (P.port.disk_subset_source m)).mpr i, Set.mem_image_of_mem _ m, mt
    (P.port.chart.injOn_source.mem_image_iff (P.voids_disk.trans (Metric.ball_subset_closedBall.trans P.port.disk_subset_source)) (P.port.disk_subset_source m)).mp k⟩

def insertFilling : Region.Filling A := v.replaceInside (v.insert_agree D) (fillingPlug D f).children ((children_subset_interior D).trans f.inside_sub)
  ((holes_subset _).trans (children_subset_interior D)) (disjoint_children (fillingPlug D f)) (fun _ i=> by obtain ⟨k,rfl⟩ := List.mem_ofFn.mp i; exact child_matches_insert (fillingPlug D f) k)
  (compact_insert (fillingPlug D f))
lemma class_insertFilling : (v.insertFilling D).cls=v.mapFiber D.list.evaluation := by
  erw [Filling.evaluation_list, v.mapFiber_apply]; exact (respects.plug (F:=v.attachLabel ..) (G:=v.insertFilling D) ⟨(fillingPlug D f),[],l,rfl,rfl,
    fun _ i=> (v.attachLabel_outside _ _ i.2).self_of_nhds.trans (v.outside (v.insert_agree D) i.2).self_of_nhds.symm,
    fun _ i=> (v.inside (v.insert_agree D) (f.inside_sub i)).self_of_nhds.symm⟩).symm
lemma insertFilling_outside {x} (i : x∉f.inside) : (v.insertFilling D).frame=ᶠ[𝓝 x] p.frame := v.outside (v.insert_agree D) i
lemma insertFilling_inside {x} (i : x∈ f.body) : (v.insertFilling D).frame=ᶠ[𝓝 x] (fillingPlug D f).insert.frame := v.inside (v.insert_agree D) i
end BallExterior
end Substitution

end

end OAI.Geometry.Skein.BallSplitting
