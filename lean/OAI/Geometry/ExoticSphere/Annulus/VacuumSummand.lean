import OAI.Geometry.ExoticSphere.VertexCharge.CablePlacement
import OAI.Geometry.Skein.SolidTorus.PolarCoordinates

/-!
The vacuum is a retract of two parallel cores with opposite signs. Transport the retract into a
tube.
-/

/-! A pair of oppositely signed parallels splits off the vacuum. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Annulus.ParallelCores.VacuumSummand
open Set Function
open Decomposition Skein.EnhancedSewing AnnularWords

variable {h : PhaseMode}

abbrev pair : Word h :=
  ⟨⟨2, ![true, false]⟩, by intro; decide⟩

def tup : (BasisIndex × BasisIndex) ≃ (pair (h := h)).cols where
  toFun v := ![v.1, v.2]
  invFun w := (w 0, w 1)
  left_inv _ := rfl
  right_inv w := by
    funext j
    fin_cases j <;> rfl

private lemma pair_act (g : GL₂) (i j : (pair (h := h)).cols) :
    act pair g i j = g.val (i 0) (j 0) * g.inv (j 1) (i 1) := by
  simp only [act, Matrix.of_apply, pair, Fin.prod_univ_two]
  rfl

private lemma vac_act (g : GL₂) (i j : (Word.nil (h := h)).cols) :
    act Word.nil g i j = 1 := rfl

private local instance : Unique (Word.nil (h:=h)).cols :=
  inferInstanceAs (Unique (Fin 0 → Fin 2))

def cup : RepHom (Word.nil (h := h)) pair :=
  Matrix.of fun i _ => if i 0 = i 1 then 1 else 0

def cap : RepHom (pair (h := h)) Word.nil :=
  Matrix.of fun _ i => if i 0 = i 1 then (2 : ℂ)⁻¹ else 0

private lemma sum_pair (f : (pair (h := h)).cols → ℂ) :
    ∑ i, f i = ∑ a : BasisIndex, ∑ b : BasisIndex, f ![a, b] := by
  rw [← tup.sum_comp f, Fintype.sum_prod_type]
  rfl

lemma cup_ok : Intertwines (Word.nil (h := h)) pair cup := by
  intro g; ext i j
  simp only [Matrix.mul_apply, sum_pair, pair_act, vac_act, cup, Matrix.of_apply, mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Fintype.sum_unique]
  rw [← Matrix.mul_apply, g.val_inv, Matrix.one_apply]

lemma cap_ok : Intertwines (pair (h := h)) Word.nil cap := by
  intro g; ext i j
  simp only [Matrix.mul_apply, sum_pair, pair_act, vac_act, cap, Matrix.of_apply, one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Fintype.sum_unique]
  simp_rw [mul_comm (g.val _ _), ← Finset.mul_sum]
  rw [← Matrix.mul_apply, g.inv_val, Matrix.one_apply]
  by_cases v : j 0 = j 1
  · simp [v]
  · simp [v, Ne.symm v]

lemma loop : cap (h := h) * cup (h := h) = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, ite_eq_left (Subsingleton.elim _ _), sum_pair]
  simp only [cap, cup, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_ite, mul_zero, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  norm_num [BasisIndex]

theorem vac_pair {R : PhasedCategories} {b : CylinderOps} {m : Models}
    (k : AnnularModelAt R b m h) :
    Nonempty ((SurfaceCategory R h m.annulus).Retract emptyTangle (k.words.obj pair)) := by
  obtain ⟨i, gi, ic⟩ := (k.range ..).mp cup_ok
  obtain ⟨o, go, oc⟩ := (k.range ..).mp cap_ok
  change Nonempty ((SurfaceCategory R h m.annulus).Retract (k.words.obj Word.nil)
      (k.words.obj pair))
  refine ⟨i, o, gi, go, sub_eq_zero.mp (k.faithful _ ?_ ?_)⟩
  · exact CategoryTheory.BigradedDG.Morita.Homogeneous.sub (by simpa using go.mul gi)
      (CategoryTheory.BigradedDG.Morita.IndexedCategory.one_degree _ _)
  · rw [map_sub, k.matrices.one, k.matrices.mul, ic, oc, loop, sub_self]

open Skein.FramedCurve Skein.FramedFamily Skein.SolidTorus
open Manifold.Gluing Manifold.Cutting Manifold.Surface
open Filter _root_.Topology

def level : Fin 2 → Band := ![
    ⟨-1/2, by norm_num⟩, ⟨1/2, by norm_num⟩]

def quarterTurn : Circle := ⟨Complex.I, by change _ ∈ Metric.sphere (0 : ℂ) 1; simp⟩

def imaginaryPoint (t : Band) : VertexCharge.orientedOpenDisk.X :=
  ⟨Complex.I * t.val, by
    simpa using abs_lt.mpr t.property⟩

def component (i : Fin 2) : FramedLink :=
  axisAt (imaginaryPoint (VacuumSummand.level i)) Complex.I Complex.I_ne_zero

lemma component_s (i) : (component i).s = {x | x.2 = imaginaryPoint (VacuumSummand.level i)} := axisAt_s

lemma component_v (i) (x) (hx : x ∈ (component i).s) :
    (component i).v x = (0, Complex.I) := axisAt_v hx

lemma component_support_disjoint : Disjoint (component 0).s (component 1).s := by
  rw [component_s, component_s, Set.disjoint_left]
  intro x a b
  have c : imaginaryPoint (VacuumSummand.level 0) = imaginaryPoint (VacuumSummand.level 1) :=
    Eq.trans (Eq.symm a) b
  have := congrArg (fun z => z.val.im) c
  norm_num [imaginaryPoint, VacuumSummand.level, Complex.mul_im] at this

private local instance : T2Space VertexCharge.diskBundle.X := VertexCharge.diskBundle.hausdorff

def pairFrame : FramedLink := (component 0).union (component 1) component_support_disjoint

lemma pairFrame_support : pairFrame.s = {x | ∃ i, x.2 = imaginaryPoint (VacuumSummand.level i)} := by
  rw [pairFrame, Ribbon.union_s, component_s, component_s]
  ext; simp [Fin.exists_fin_two]

lemma pairFrame_vector (x) (hx : x ∈ pairFrame.s) : pairFrame.v x = (0, Complex.I) := by
  rcases hx with h|h
  · rw [pairFrame, Ribbon.union_left _ h, component_v _ _ h]
  rw [pairFrame, Ribbon.union_right _ h, component_v _ _ h]

structure TransversePosition extends Manifold.Collars.IncreasingDiffeo where
  lo : toIncreasingDiffeo (-1) = -1
  hi : toIncreasingDiffeo 1 = 1

namespace TransversePosition

variable (s : TransversePosition)

abbrev g := s.band s.lo s.hi

theorem hit (w : Fin 2 → Band) (hw : StrictMono w) :
    ∃ s : TransversePosition, ∀ i, s.g (w i) = VacuumSummand.level i := by
  have h : (w 0).val < (w 1).val := hw (by decide : (0 : Fin 2) < 1)
  obtain ⟨p, a, b⟩ := Manifold.Collars.IncreasingDiffeo.through h
    (by norm_num [VacuumSummand.level] : (level 0).val < (level 1).val)
  obtain ⟨q, hq, qeq⟩ :=
    Manifold.Collars.IncreasingDiffeo.splice' Manifold.Collars.IncreasingDiffeo.refl p
      (w 0).property.1
    (by rw [a]; exact (VacuumSummand.level 0).property.1)
  obtain ⟨s, hs, s1⟩ := q.splice' Manifold.Collars.IncreasingDiffeo.refl (w 1).property.2
    (by rw [qeq _ h.le, b]; exact (VacuumSummand.level 1).property.2)
  refine ⟨⟨s, (hs _ (w 1).property.1.le).trans (hq _ le_rfl), s1 _ le_rfl⟩, ?_⟩
  intro i
  apply Subtype.ext
  change s (w i).val = _
  fin_cases i
  · exact (hs _ h.le).trans ((qeq _ le_rfl).trans a)
  · exact (hs _ le_rfl).trans ((qeq _ h.le).trans b)

def step : Manifold.Collars.OrientedEmbedding annulusCylinder.inside annulusCylinder.inside where
  f := Prod.map id s.g
  inj := injective_id.prodMap s.g.injective
  preservesOrientation := by
    rw [show annulusCylinder.inside.orientation = Manifold.Orientation.rightFirst
        models.annulus.orientation
        Manifold.Orientation.bandOrientation from Manifold.Orientation.withBand_eq _]
    exact (Manifold.Orientation.PreservesOrientation.identity _).prod (s.positive_band _ _)

def quarter :
    Manifold.Collars.OrientedEmbedding VertexCharge.diskBundle VertexCharge.diskBundle where
  f := Prod.map id (VertexCharge.spinDisk quarterTurn)
  preservesOrientation := (Manifold.Orientation.PreservesOrientation.identity _).prod (VertexCharge.positive_spinDisk quarterTurn)
  inj := injective_id.prodMap (fun _ _ h => Subtype.ext (mul_left_cancel₀ Complex.I_ne_zero
    (congrArg Subtype.val h)))

def move : Manifold.Collars.OrientedEmbedding annulusCylinder.inside VertexCharge.diskBundle :=
  (s.step.comp inverseCylinderEquiv).comp quarter

lemma line (x : Circle) (t : Band) :
    s.move.f ((x, 0), t) = (x, imaginaryPoint (s.g t)) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change Complex.I * (squareToDisk.f (0, s.g t)).val = _
  rw [diskCoords_white]; rfl

open Skein.TorusSlopes in
private lemma deriv_tint (t : Band) (a : ℝ) :
    derivAt openBand smoothPlane (Subtype.val ∘ (imaginaryPoint ∘ s.g)) t a =
      Complex.I * ((deriv s.toIncreasingDiffeo t.val * a : ℝ) : ℂ) := by
  let r := (ContinuousLinearMap.mul ℝ ℂ Complex.I).comp Complex.ofRealCLM
  change derivAt openBand smoothPlane (r ∘ (s.toIncreasingDiffeo ∘ Subtype.val)) t a = _
  have j : SmoothAt R R s.toIncreasingDiffeo t.val :=
    LocalDiffeoAt.smoothAt (s.toIncreasingDiffeo.positive.pointwise _).regular
  have i : SmoothAt R smoothPlane r (s.toIncreasingDiffeo t.val) := by
    erw [smoothAt_self_iff R.atlas.dim smoothPlane.atlas.dim]
    exact Eventually.of_forall fun _ => r.contDiff.contDiffAt
  have k := (localDiffeoAt_band t).smoothAt
  erw [i.d_comp (j.comp k), j.d_comp k, d_band, d_self R.atlas.dim smoothPlane.atlas.dim, r.fderiv,
    d_self R.atlas.dim R.atlas.dim]
  change r (fderiv ℝ s.toIncreasingDiffeo t.val a) = _
  simp only [fderiv_eq_smul_deriv, smul_eq_mul]
  rw [mul_comm a]; rfl

lemma differential_pos (x : Circle) (t : Band) :
    ∃ a : ℝ, 0 < a ∧
      derivAt annulusCylinder.inside.toOpenManifold VertexCharge.diskBundle.toOpenManifold s.move.f
        ((x, 0), t) (0, a) = (0, Complex.I) := by
  let a := (deriv s.toIncreasingDiffeo t.val)⁻¹
  have j :
      SmoothAt (annulusModel.prod openBand) VertexCharge.diskBundle.toOpenManifold s.move.f
        ((x, 0), t) :=
    LocalDiffeoAt.smoothAt (s.move.preservesOrientation.pointwise _).regular
  have k :
      SmoothAt openBand VertexCharge.diskBundle.toOpenManifold
        (fun r => (x, imaginaryPoint (s.g r))) t := by
    have q := j.comp smoothAt_slice
    exact q.congr (Eventually.of_forall fun y => s.line x y)
  refine ⟨a, inv_pos.mpr (s.speed _), (j.d_slice a).symm.trans ?_⟩
  erw [show (fun y => s.move.f ((x, 0), y)) = _ from funext (s.line x)]
  refine (d_well k.snd a).trans (Prod.ext rfl ?_)
  refine (s.deriv_tint t a).trans ?_
  rw [show a = _ from rfl, mul_inv_cancel₀ (s.speed _).ne', Complex.ofReal_one, mul_one]

end TransversePosition

variable {M N : Manifold.Collars.CollaredPiece 2}

lemma place_retract (S : PhasedCategories) (f : Manifold.Collars.OrientedEmbedding M.inside
      N.inside)
    (w : PhasedTangle (nil h M))
    (r : (S.emptyBoundaryCategory h M).bundled.Retract emptyTangle w) :
    Nonempty ((S.emptyBoundaryCategory h N).bundled.Retract emptyTangle
        ((S.emptyBoundaryOps.one h M N f).obj w)) := by
  rw [← S.emptyBoundaryOps.unary_empty h M N f]
  let a := S.unaryPlacementAction h M N f
  refine ⟨a.mapCohomology r.inl, a.mapCohomology r.out, a.mapCohomology.map_degree r.deg_inl,
      a.mapCohomology.map_degree r.deg_out, ?_⟩
  rw [← a.mapCohomology_mul, r.id, a.mapCohomology_one]

lemma carry_place (S : PhasedCategories) (f : Manifold.Collars.OrientedEmbedding M.inside N.inside)
    (w : PhasedTangle (nil h M)) :
    PushesFrame f w.tangle.w ((S.emptyBoundaryOps.one h M N f).obj w).tangle.w := by
  obtain ⟨e, d⟩ := S.emptyBoundaryOps.unary_supported h M N f
  let p := S.emptyBoundaryOps.one h M N f
  have : PushesFrame p.embedding w.tangle.w (p.obj w).tangle.w :=
    ⟨p.underlying.inner w.tangle, fun _ h' => not_not.mp fun t => h' (d.1 w.tangle t)⟩
  exact (congrArg (fun f => PushesFrame f w.tangle.w (p.obj w).tangle.w) e).mp this

/-- Literal unit retract as opposite axial pair in the well. -/
theorem exists_pairFrame_vacuumRetract {S : PhasedCategories} {b : CylinderOps}
    (k : AnnularModelAt S b models h) :
    ∃ w : PhasedTangle (closedSite h VertexCharge.diskBundle),
      pairFrame.CompatibleFrame w.tangle.w ∧
      Nonempty ((S.closedCategory h VertexCharge.diskBundle).bundled.Retract emptyTangle w) := by
  obtain ⟨t, ht, htS, htN⟩ := k.straight pair
  obtain ⟨s, st⟩ := TransversePosition.hit t ht
  let w :=
    (S.emptyBoundaryOps.one h annulusCylinder VertexCharge.diskBundle.withoutBoundary s.move).obj
      (k.words.obj pair)
  have c : PushesFrame s.move (k.words.obj pair).tangle.w w.tangle.w :=
    carry_place (N := VertexCharge.diskBundle.withoutBoundary) S s.move (k.words.obj pair)
  refine ⟨w, ⟨?_, ?_⟩, place_retract (N := VertexCharge.diskBundle.withoutBoundary) S s.move _
      (vac_pair k).some⟩
  · rw [c.supp_eq, htS, pairFrame_support]
    ext y
    constructor
    · rintro ⟨_, ⟨i, x, rfl⟩, rfl⟩
      exact ⟨i, by rw [s.line, st]⟩
    · rintro ⟨i, hi⟩
      exact ⟨_, ⟨i, y.1, rfl⟩, by rw [s.line, st]; exact Prod.ext rfl hi.symm⟩
  · intro y hy
    rw [pairFrame_vector _ hy]
    rw [pairFrame_support] at hy
    obtain ⟨i, hi⟩ := hy
    obtain ⟨a, ha, e⟩ := s.differential_pos y.1 (t i)
    have ey : y = s.move.f ((y.1,0),t i) := by rw [s.line,st]; exact Prod.ext rfl hi
    rw [ey, ← e]
    change 0 < Skein.TangleCategory.pullFrame _ s.move.f w.tangle.w ((y.1, 0), t i) (0, a) 0
    rw [c.back', (htN i y.1 (0, a)).1]
    exact ha

end Annulus.ParallelCores.VacuumSummand

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Annulus.ParallelCores.VacuumSummand
open Set Function
open Decomposition Skein.EnhancedSewing AnnularWords

open Skein.TorusSlopes Charge.Collar Manifold.TorusGluing

def loops (t : TorusMatrix) (i : Fin 2) : FramedSlope :=
  (VertexCharge.axialRibbon (imaginaryPoint (level i))).twisted t

lemma loops_h {t : TorusMatrix} (h : t.det = 1) (i) : (loops t i).height = level i := by
  change signedHeight t (VertexCharge.imagHeight (imaginaryPoint (level i))) = _
  rw [signedHeight_id h, id_eq]
  refine Subtype.ext ?_
  simp [VertexCharge.imagHeight, imaginaryPoint]

def turnedEmbedding (t : TorusMatrix) :
    Manifold.Collars.OrientedEmbedding VertexCharge.diskBundle thickenedTorus :=
  VertexCharge.cablePlacement.comp (turn t)

lemma turnedEmbedding_component (t i) :
    (component i).place (turnedEmbedding t) = (loops t i).link := by
  rw [turnedEmbedding, Skein.FramedCurve.Ribbon.place_then]
  have eq :
      (component i).place VertexCharge.cablePlacement =
        (VertexCharge.axialRibbon (imaginaryPoint (level i))).link :=
    VertexCharge.cablePlacement_axial _
  rw [eq]
  exact FramedSlope.turn_link ..

end Annulus.ParallelCores.VacuumSummand

end

end OAI.Geometry.ExoticSphere
