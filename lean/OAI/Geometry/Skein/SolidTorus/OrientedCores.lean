import OAI.Geometry.ExoticSphere.Holonomy.TransportedStrands
import OAI.Geometry.ExoticSphere.Pages.ParallelCircles
import OAI.Geometry.ExoticSphere.VertexCharge.CablePlacement
import OAI.Geometry.ExoticSphere.VertexCharge.PointFamilies

/-!
Signed points in a meridian disk specify parallel, oriented and framed cores.
-/

/-! ## Oriented axial wires -/

namespace OAI.Geometry.Skein.SolidTorus

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Manifold.TangentOrientation TangleCategory Manifold.Surface
open Set Function Filter _root_.Topology FramedFamily ExoticSphere.Decomposition FramedCurve
open ExoticSphere.AnnularWords EnhancedSewing Skein ExoticSphere.Holonomy
open SeparatingCut.Phases

private abbrev poleSwap : (ℝ × ℝ) ≃L[ℝ] ℂ :=
  (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans Complex.equivRealProdCLM.symm

private abbrev toPlane : ℂ ≃L[ℝ] Skein.Euclidean 2 :=
  inPlane.symm.toContinuousLinearEquiv

def signedFrame : Bool → (ℝ × ℝ) ≃L[ℝ] Skein.Euclidean 2
  | true => poleSwap.trans toPlane
  | false => poleSwap.trans (Complex.conjCLE.trans toPlane)

lemma signedFrame_zero (b : Bool) (v : ℝ × ℝ) :
    signedFrame b v 0 = v.2 := by
  cases b <;> simp [signedFrame, poleSwap, toPlane, inPlane, Complex.equivRealProdCLM_symm_apply]

lemma signedFrame_one (b : Bool) (v : ℝ × ℝ) :
    signedFrame b v 1 = if b then v.1 else -v.1 := by
  cases b <;> simp [signedFrame, poleSwap, toPlane, inPlane, Complex.equivRealProdCLM_symm_apply]

private abbrev poleBasis :=
  Manifold.Orientation.RightFirst.frame Manifold.Orientation.realBasis
    Manifold.Orientation.realBasis

private lemma poleBasis_zero : poleBasis 0 = (0, 1) := by
  have h :=
    Manifold.Orientation.RightFirst.frame_right Manifold.Orientation.realBasis
      Manifold.Orientation.realBasis 0
  simp [Manifold.Orientation.realBasis] at h
  exact h

private lemma poleBasis_one : poleBasis 1 = (1, 0) := by
  have h :=
    Manifold.Orientation.RightFirst.frame_left Manifold.Orientation.realBasis
      Manifold.Orientation.realBasis 0
  simp [Manifold.Orientation.realBasis] at h
  exact h

private lemma pole_wind (x : Disk.X) : Disk.orientation.field x = poleBasis.orientation :=
  Manifold.Orientation.RightFirst.mul_frame Manifold.Orientation.realBasis
    Manifold.Orientation.realBasis openBand.atlas.dim openBand.atlas.dim

private abbrev complexOrientation := Complex.basisOneI.orientation

private lemma pole_shift : map poleSwap 2 poleBasis.orientation = complexOrientation := by
  rw [Manifold.Orientation.RightFirst.shift_basis]
  have k : poleBasis.map poleSwap.toLinearEquiv = Complex.basisOneI := by
    ext i
    fin_cases i <;>
      simp [poleSwap, poleBasis_zero, poleBasis_one, Complex.equivRealProdCLM_symm_apply]
  rw [k]

private lemma toPlane_shift : map toPlane 2 complexOrientation = standardOrientation 2 := by
  rw [Manifold.Orientation.RightFirst.shift_basis]
  have k : Complex.basisOneI.map toPlane.toLinearEquiv =
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toPlane, inPlane]
  rw [k]
  rfl

private lemma conj_shift : map Complex.conjCLE 2 complexOrientation = -complexOrientation := by
  have p := Manifold.Orientation.negative_complex_conj.pointwise 0
  have e : AtlasOrientation.derivativeEquiv p.regular = Complex.conjCLE := by
    apply DFunLike.ext
    intro x
    exact DFunLike.congr_fun (mfderiv_eq_fderiv.trans Complex.conjCLE.fderiv) x
  rw [← e]
  exact p.preserves

lemma signedFrame_shift (b : Bool) (x : Disk.X) :
    map (signedFrame b) 2 (Disk.orientation.field x) = if b then standardOrientation 2
      else -standardOrientation 2 := by
  cases b
  · rw [signedFrame, pole_wind, ← map_trans, pole_shift,
      ← map_trans, conj_shift, Manifold.TangentOrientation.map_neg, toPlane_shift]; rfl
  rw [signedFrame, pole_wind, ← map_trans, pole_shift, toPlane_shift]; rfl

open scoped Classical

variable {h : PhaseMode}

def wordPoints (x : Word h) (p : Fin x.n → Disk.X) : TangleCategory.Configuration Disk where
  sites := Finset.univ.image p
  atSite _ hz := signedFrame (x.sign (Finset.mem_image.mp hz).choose)

lemma wordPoints_hit (x : Word h) (p : Fin x.n → Disk.X) (z : Disk.X) :
    z ∈ (wordPoints x p).sites ↔ z ∈ range p := by simp [wordPoints]

lemma wordPoints_at (x : Word h) {p : Fin x.n → Disk.X} (inj : Injective p)
    (i) (h) :
    (wordPoints x p).atSite (p i) h = signedFrame (x.sign i) :=
  congrArg (signedFrame ∘ x.sign) (inj (Finset.mem_image.mp h).choose_spec.2)

lemma wordPoints_realizesWord (x : Word h) {p : Fin x.n → Disk.X} (inj : Injective p) :
    SignedConfiguration ExoticSphere.Holonomy.disk x p (wordPoints x p) := by
  refine ⟨inj, wordPoints_hit x p, ?_⟩
  intro i
  apply Bool.eq_iff_iff.mpr
  erw [StrandPlacement.plus _ _ ((wordPoints_hit _ _ _).mpr (mem_range_self i)),
    wordPoints_at _ inj, signedFrame_shift]
  cases x.sign i <;> simp
  exact (Module.Ray.ne_neg_self _).symm

end

end OAI.Geometry.Skein.SolidTorus

/-! ## Oriented axial wires -/

namespace OAI.Geometry.Skein.SolidTorus

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing Manifold.Surface
open Set Function Filter _root_.Topology FramedFamily ExoticSphere.Decomposition FramedCurve
open ExoticSphere.AnnularWords EnhancedSewing Skein
open OAI.Topology.HermitianLine
open OAI.Topology.HermitianLine.Hc ExoticSphere.Holonomy
open scoped ExoticSphere.VertexCharge.CohomologyCharts
open TangleCategory

private local instance : T2Space Disk.X := Disk.hausdorff
private local instance : T2Space (ExoticSphere.VertexCharge.body Disk).X := (ExoticSphere.VertexCharge.body Disk).hausdorff
private local instance : T2Space annulusCylinder.inside.X := annulusCylinder.inside.hausdorff

lemma charge_realizesWord {h : PhaseMode} {F : ProductChart} {x : Word h} {p c}
    (a : SignedConfiguration F x p c) :
    charge c = x.weight := by
  classical
  simp only [charge, Signs.weight]
  have hs : c.sites = Finset.univ.image p := by ext; simp [a.hit]
  rw [hs, Finset.sum_image a.inj.injOn]
  simp only [a.sign]
  rfl

def verticalFrame (c : TangleCategory.Configuration Disk) :
    Frame annulusCylinder.inside.toOpenManifold :=
  pullFrame _ ExoticSphere.Holonomy.disk.down c.w

lemma disk_down (p : annulusCylinder.inside.X) :
    ExoticSphere.Holonomy.disk.down p = (p.1.2, p.2) :=
  congrArg Prod.snd (ExoticSphere.Holonomy.disk.rev_frame (p.1.1, (p.1.2, p.2)))

lemma verticalFrame_eval (c : TangleCategory.Configuration Disk) (p : annulusCylinder.inside.X)
    (v) :
    verticalFrame c p v = c.w (p.1.2, p.2) (v.1.2, v.2) := by
  change c.w (ExoticSphere.Holonomy.disk.down p)
    (derivAt ((smoothCircle.prod openBand).prod openBand)
    (openBand.prod openBand) ExoticSphere.Holonomy.disk.down p v) = _
  erw [funext disk_down, (smoothAt_snd.comp smoothAt_fst).d_pair smoothAt_snd,
    smoothAt_snd.d_comp smoothAt_fst, d_fst, d_snd, d_snd]
  rfl

lemma verticalFrame_carry (c : TangleCategory.Configuration Disk) :
    PushesFrame diskFrame (ExoticSphere.VertexCharge.productFrame c) (verticalFrame c) := by
  have e : ExoticSphere.Holonomy.disk.down ∘ diskFrame.f = Prod.snd := funext fun x => disk_down _
  constructor
  · funext x
    unfold verticalFrame
    erw [(placeHere diskFrame x).smoothAt.pullFrame_comp
        (StrandPlacement.smooth_down ExoticSphere.Holonomy.disk _), e]
    rfl
  · exact fun y n => (n ⟨(y.1.1, (y.1.2, y.2)), rfl⟩).elim

lemma verticalFrame_regular (c : TangleCategory.Configuration Disk) :
    CompactFraming _ (verticalFrame c) :=
  (verticalFrame_carry c).compactFraming (ExoticSphere.VertexCharge.productFrame_tidy c)

lemma verticalFrame_supp (c : TangleCategory.Configuration Disk) :
    TangleCategory.support (verticalFrame c) = {p | (p.1.2,p.2) ∈ c.sites} := by
  rw [(verticalFrame_carry c).supp_eq, ExoticSphere.VertexCharge.productFrame_supp]
  ext p
  exact ⟨by rintro ⟨x, h, rfl⟩; exact h.2, fun h => ⟨(p.1.1, (p.1.2, p.2)), ⟨trivial, h⟩, rfl⟩⟩

lemma push_cylinderEquiv_back (u : Hc annulusCylinder.inside.X 2) :
    push cylinderEquiv.embedding 2 (push inverseCylinderEquiv.embedding 2 u) = u :=
  (ExoticSphere.VertexCharge.push_comp_eq inverseCylinderEquiv.embedding cylinderEquiv.embedding
      (funext rightInverse_cylinderEquiv).symm u).symm.trans
    (push_id u)

lemma push_back_cylinderEquiv (u : Hc ExoticSphere.VertexCharge.diskBundle.X 2) :
    push inverseCylinderEquiv.embedding 2 (push cylinderEquiv.embedding 2 u) = u :=
  (ExoticSphere.VertexCharge.push_comp_eq cylinderEquiv.embedding inverseCylinderEquiv.embedding
      (funext leftInverse_cylinderEquiv).symm u).symm.trans
    (push_id u)

def chargeIso : Hc annulusCylinder.inside.X 2 ≃+ ℤ :=
  AddEquiv.trans
    { toFun := push inverseCylinderEquiv.embedding 2
      invFun := push cylinderEquiv.embedding 2
      left_inv := push_cylinderEquiv_back
      right_inv := push_back_cylinderEquiv
      map_add' := map_add _ } ExoticSphere.VertexCharge.diskBundleChargeClass

lemma chargeIso_cylinderEquiv (u : Hc ExoticSphere.VertexCharge.diskBundle.X 2) :
    chargeIso (push cylinderEquiv.embedding 2 u) = ExoticSphere.VertexCharge.diskBundleChargeClass
      u :=
  congrArg ExoticSphere.VertexCharge.diskBundleChargeClass (push_back_cylinderEquiv u)

lemma chargeIso_symm (n : ℤ) :
    chargeIso.symm n = push cylinderEquiv.embedding 2
      (ExoticSphere.VertexCharge.diskBundleChargeClass.symm n) := rfl

lemma verticalFrame_charge (c : TangleCategory.Configuration Disk) :
    chargeIso (cohomologyClass _ (verticalFrame c)) = charge c := by
  change ExoticSphere.VertexCharge.diskBundleChargeClass (push inverseCylinderEquiv.embedding 2 _) =
    _
  have j (z : Hc (ExoticSphere.VertexCharge.body Disk).X 2) :
      push inverseCylinderEquiv.embedding 2 (push diskFrame.embedding 2 z) =
        push (ExoticSphere.VertexCharge.productPlacement squareToDisk).embedding 2 z :=
    (ExoticSphere.VertexCharge.push_comp_eq diskFrame.embedding inverseCylinderEquiv.embedding rfl z).symm
  erw [(verticalFrame_carry c).cohomologyClass_eq (ExoticSphere.VertexCharge.productFrame_tidy c),
      j, ExoticSphere.VertexCharge.productFrame_charge,
    ExoticSphere.VertexCharge.productPlacement_snd, ExoticSphere.VertexCharge.diskBundleChargeClass_snd, ← ExoticSphere.VertexCharge.diskChargeClass_to_plane ExoticSphere.VertexCharge.diskComplexPlane]
  exact (congrArg ExoticSphere.VertexCharge.planeDegree (show _ =
        push (squareToDisk.comp ExoticSphere.VertexCharge.diskComplexPlane).embedding 2 _
    from (ExoticSphere.VertexCharge.push_comp_eq squareToDisk.embedding ExoticSphere.VertexCharge.diskComplexPlane.embedding rfl _).symm)).trans
      (ExoticSphere.VertexCharge.spots_degree _ c)

open ExoticSphere.Pages.PlanarCurves

def wordFrame {h : PhaseMode} (x : Word h) (s : Fin x.n → Band) : Frame smoothAnnulus :=
  verticalFrame (wordPoints x fun i => (0, s i))

lemma wordFrame_regular {h : PhaseMode} (x : Word h) (s : Fin x.n → Band) :
    CompactFraming _ (wordFrame x s) := verticalFrame_regular _

private lemma wordFrame_inj {n} {s : Fin n → Band} (h : StrictMono s) :
    Injective (fun i => ((0, s i) : Disk.X)) :=
  fun _ _ e => h.injective (congrArg Prod.snd e)

lemma wordFrame_charge {h : PhaseMode} (x : Word h) {s : Fin x.n → Band}
    (k : StrictMono s) :
    chargeIso (cohomologyClass _ (wordFrame x s)) = x.weight :=
  (verticalFrame_charge _).trans (charge_realizesWord (wordPoints_realizesWord x (wordFrame_inj k)))

lemma wordFrame_rows {h : PhaseMode} (x : Word h) {s : Fin x.n → Band}
    (k : StrictMono s) :
    ParallelCircles x.toSigns s (wordFrame x s) := by
  refine ⟨k, ?_, ?_⟩
  · rw [wordFrame, verticalFrame_supp]
    ext p
    erw [mem_ofPred_eq, wordPoints_hit]
    exact
      ⟨fun ⟨i, e⟩ => ⟨i, p.1.1, Prod.ext (Prod.ext rfl (congrArg Prod.fst e.symm))
        (congrArg (fun z : Disk.X => z.2) e.symm)⟩,
       by rintro ⟨i,z,rfl⟩; exact ⟨i,rfl⟩⟩
  · intro i z v
    rw [wordFrame, verticalFrame_eval, FramedPoints.w, dite_eq_left _,
        wordPoints_at x (wordFrame_inj k)]
    · exact ⟨signedFrame_zero .., signedFrame_one ..⟩
    exact (wordPoints_hit ..).mpr ⟨i, rfl⟩

lemma rows_unique {x : Signs} {s} {f g}
    (a : ParallelCircles x s f) (b : ParallelCircles x s g) :
    f = g := by
  funext p
  by_cases hp : p ∈ TangleCategory.support f
  · rw [a.axis] at hp
    obtain ⟨i, z, rfl⟩ := hp
    apply DFunLike.ext _ _
    intro v
    ext j
    fin_cases j
    · exact (a.form i z v).1.trans (b.form i z v).1.symm
    · exact (a.form i z v).2.trans (b.form i z v).2.symm
  · have hq : p ∉ TangleCategory.support g := by rwa [b.axis, ← a.axis]
    exact (not_not.mp hp).trans (not_not.mp hq).symm

lemma rows_charge {x : Signs} {s} {f}
    (a : ParallelCircles x s f) :
    chargeIso (cohomologyClass _ f) = x.weight := by
  rw [rows_unique a (wordFrame_rows (Word.ofSigns x) a.mono)]
  exact wordFrame_charge _ a.mono

lemma rows_regular {x : Signs} {s} {f} (a : ParallelCircles x s f) :
    CompactFraming _ f := by
  rw [rows_unique a (wordFrame_rows (Word.ofSigns x) a.mono)]
  exact wordFrame_regular ..

lemma rows_pearls {h : PhaseMode} {x : Word h} {s} {f : EnhancedSewing.PhasedTangle
      (nil h annulusSlab)}
    (a : ParallelCircles x.toSigns s f.tangle.w) :
    RealizesWord ExoticSphere.Holonomy.disk x (fun i => (0, s i)) f :=
  ⟨_, wordPoints_realizesWord x (wordFrame_inj a.mono), rows_unique a (wordFrame_rows x a.mono)⟩

end

end OAI.Geometry.Skein.SolidTorus

/-! ## Bare parallels -/

namespace OAI.Geometry.Skein.SolidTorus

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing Manifold.Surface
open Set Function Filter _root_.Topology FramedFamily ExoticSphere.Decomposition FramedCurve
open TorusSlopes ExoticSphere.AnnularWords ExoticSphere.Holonomy TangleCategory
  ExoticSphere.Pages.PlanarCurves

variable {P Q : Manifold.Collars.OrientedManifold 2}
private local instance : T2Space (ExoticSphere.VertexCharge.body P).X := (ExoticSphere.VertexCharge.body P).hausdorff

/-- A prescribed number of parallel axials, in arbitrary position. -/
def Parallel (P : Manifold.Collars.OrientedManifold 2) (n : ℕ)
    (a : Ribbon (ExoticSphere.VertexCharge.body P).toOpenManifold) :=
  ∃ r : ExoticSphere.VertexCharge.DirectedPoints P, r.card = n ∧ a = r.ribbon

namespace Parallel

lemma empty : Parallel P 0 (Ribbon.empty _) :=
  ⟨ExoticSphere.VertexCharge.DirectedPoints.empty, rfl,
      ExoticSphere.VertexCharge.DirectedPoints.ribbon_empty.symm⟩

lemma regular (r : ExoticSphere.VertexCharge.DirectedPoint P) : Parallel P 1 r.ribbon :=
  ⟨ExoticSphere.VertexCharge.DirectedPoints.one r, rfl,
      (ExoticSphere.VertexCharge.DirectedPoints.ribbon_one r).symm⟩

lemma axial (p : P.X) (v) (ne) :
    Parallel P 1 (Ribbon.axial _ p v ne) :=
  Parallel.regular ⟨p, v, ne⟩

lemma union {m n a b} (x : Parallel P m a) (y : Parallel P n b) (d) :
    Parallel P (m+n) (a.union b d) := by
  obtain ⟨r, rfl, rfl⟩ := x
  obtain ⟨s, rfl, rfl⟩ := y
  exact ⟨r.join s (ExoticSphere.VertexCharge.DirectedPoints.disjoint.mp d),
      ExoticSphere.VertexCharge.DirectedPoints.card_join _,
      (ExoticSphere.VertexCharge.DirectedPoints.ribbon_join _).symm⟩

lemma move {n a b} (x : Parallel P n a) (y : Parallel P n b)
    (c : IsPreconnected (univ : Set P.X)) :
    Ribbon.Isotopic a b := by
  obtain ⟨r, rfl, rfl⟩ := x
  obtain ⟨s, h, rfl⟩ := y
  exact ExoticSphere.VertexCharge.DirectedPoints.move c h.symm

lemma place {n a} (x : Parallel P n a) (p : Manifold.Collars.OrientedEmbedding P Q) :
    Parallel Q n (a.place (ExoticSphere.VertexCharge.productPlacement p)) := by
  obtain ⟨r, rfl, rfl⟩ := x
  induction r using ExoticSphere.VertexCharge.DirectedPoints.induction with
  | base => rw [ExoticSphere.VertexCharge.DirectedPoints.ribbon_empty, Ribbon.place_empty]; exact empty
  | step r s d ih =>
    rw [ExoticSphere.VertexCharge.DirectedPoints.ribbon_join,
        ExoticSphere.VertexCharge.DirectedPoints.card_join,
        ExoticSphere.VertexCharge.DirectedPoints.card_one, Ribbon.place_union]
    refine union ?_ ih _
    rw [ExoticSphere.VertexCharge.DirectedPoints.ribbon_one,
        ExoticSphere.VertexCharge.DirectedPoint.ribbon,
        ExoticSphere.VertexCharge.productPlacement_axial p _ rfl]
    · exact axial ..
    · simpa only [map_zero] using (placeHere p r.center).immersionAt.inj.ne r.nonzero

lemma sheen_fit (c : TangleCategory.Configuration P) :
    ∃ a, Parallel P c.sites.card a ∧ a.CompatibleFrame (ExoticSphere.VertexCharge.productFrame
        c) := by
  classical
  have h (z : c.sites) : ∃ v, 0 < c.w z v 0 := by
    rw [FramedPoints.w, dite_eq_left z.property]
    let L := c.atSite z z.property
    exact ⟨L.symm (signedFrame true (0, 1)), by
      change 0 < L (L.symm _) 0
      rw [L.apply_symm_apply, signedFrame_zero]
      exact zero_lt_one⟩
  choose v hv using h
  have nz z : v z ≠ 0 := fun e => (hv z).ne (by rw [e, map_zero]; rfl)
  let f (z : c.sites) : ExoticSphere.VertexCharge.DirectedPoint P := ⟨z, v z, nz z⟩
  let r : ExoticSphere.VertexCharge.DirectedPoints P := ⟨Finset.univ.image f, by
    rw [Finset.coe_image]
    rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ e
    exact congrArg f (Subtype.ext e)⟩
  have fc : Injective f :=
    fun x y e => Subtype.ext (congrArg ExoticSphere.VertexCharge.DirectedPoint.center e)
  have m (z : c.sites) : f z ∈ r.list := Finset.mem_image_of_mem _ (Finset.mem_univ z)
  have pts : r.points = (c.sites : Set P.X) := by
    ext x
    constructor
    · rintro ⟨i, h, rfl⟩
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp h
      exact y.property
    · exact fun hx => ⟨_, m ⟨x, hx⟩, rfl⟩
  refine ⟨r.ribbon, ⟨r, ?_, rfl⟩, ?_, ?_⟩
  · simp only [ExoticSphere.VertexCharge.DirectedPoints.card, r,
        Finset.card_image_of_injective _ fc,
      Finset.card_univ, Fintype.card_coe]
  · rw [ExoticSphere.VertexCharge.productFrame_supp,
        ExoticSphere.VertexCharge.DirectedPoints.ribbon_s, pts]
    ext; simp
  intro x hx
  rw [ExoticSphere.VertexCharge.DirectedPoints.ribbon_s, pts] at hx
  let z : c.sites := ⟨x.2, hx⟩
  rw [r.ribbon_v (m z) rfl, ExoticSphere.VertexCharge.productFrame, pullFrame_snd]
  exact hv z

end Parallel

private local instance : T2Space thickenedTorus.X := thickenedTorus.hausdorff

lemma parallel_framedSlope {a : FramedSlope} (h : a.slope = firstSlope ∨ a.slope = -firstSlope) :
    Parallel ExoticSphere.VertexCharge.annulus 1 (a.link.place unroll) := by
  suffices k :
      ∀ b : FramedSlope, b.slope = firstSlope → Parallel ExoticSphere.VertexCharge.annulus 1
        (b.link.place unroll) by
    rcases h with h|h
    · exact k _ h
    rw [← a.link_rev]
    exact k _ ((congrArg Neg.neg h).trans (neg_neg _))
  intro b hb
  have e : ExoticSphere.VertexCharge.annularPlacement.comp unroll = .refl _ :=
    Manifold.Collars.OrientedEmbedding.ext_fun rfl
  rw [← ExoticSphere.VertexCharge.pen_annularPlacement hb, ← Ribbon.place_then, e,
      Ribbon.place_refl]
  exact .axial ..

/-- All slopes longitudinal up to sign. -/
def StraightStack (s : OrderedSlopes) :=
  ∀ p ∈ s.framedSlopes, p.slope = firstSlope ∨ p.slope = -firstSlope

lemma parallel_stack {s : OrderedSlopes} (h : StraightStack s) :
    Parallel ExoticSphere.VertexCharge.annulus s.framedSlopes.length (s.link.place unroll) := by
  induction s using OrderedSlopes.induction with
  | base => rw [OrderedSlopes.link_nil, Ribbon.place_empty]; exact .empty
  | step a t k ih =>
    have g : StraightStack t := fun p hp => h p (List.mem_cons_of_mem _ hp)
    have f :
        Parallel ExoticSphere.VertexCharge.annulus 1 ((OrderedSlopes.one a).link.place unroll) := by
      rw [OrderedSlopes.link_one]
      exact parallel_framedSlope (h _ List.mem_cons_self)
    rw [OrderedSlopes.link_join, Ribbon.place_union,
      show ((OrderedSlopes.one a).join t k).framedSlopes.length = _ from Nat.add_comm t.framedSlopes.length 1]
    exact f.union (ih g) _

private local instance : T2Space ExoticSphere.VertexCharge.diskBundle.X := ExoticSphere.VertexCharge.diskBundle.hausdorff

lemma parallel_layers {s : OrderedSlopes} (h : StraightStack s) :
    Parallel ExoticSphere.VertexCharge.orientedOpenDisk s.framedSlopes.length (layers s) := by
  have e : radial = unroll.comp (ExoticSphere.VertexCharge.productPlacement annPolar) :=
    Manifold.Collars.OrientedEmbedding.ext_fun rfl
  rw [layers, e, Ribbon.place_then]
  exact (parallel_stack h).place _

lemma parallel_axis : Parallel ExoticSphere.VertexCharge.orientedOpenDisk 1 axis :=
  .axial _ _ (show (1 : ℂ) ≠ 0 from one_ne_zero)

lemma preconnected_disc : IsPreconnected (univ : Set ExoticSphere.VertexCharge.orientedOpenDisk.X) := by
  have i : IsInducing (Subtype.val : ExoticSphere.VertexCharge.orientedOpenDisk.X → ℂ) := ⟨rfl⟩
  apply i.isPreconnected_image.mp
  have e : Subtype.val '' (univ : Set ExoticSphere.VertexCharge.orientedOpenDisk.X) = Metric.ball 0 1 := by
    ext; simp [Metric.mem_ball, dist_zero_right]
  rw [e]
  exact (convex_ball ..).isPreconnected

lemma preconnected_annulus : IsPreconnected (univ : Set ExoticSphere.VertexCharge.annulus.X) :=
  isPreconnected_univ (α := Circle × Band)

lemma parallel_rows {x : Signs} {s f} (h : ParallelCircles x s f) :
    ∃ a, Parallel ExoticSphere.VertexCharge.orientedOpenDisk x.n a ∧ (a.place cylinderEquiv).CompatibleFrame
      f := by
  let c := wordPoints (Word.ofSigns x) (fun i => (0, s i))
  have ci : Injective (fun i => ((0, s i) : Disk.X)) :=
    fun _ _ e => h.mono.injective (congrArg Prod.snd e)
  have card : c.sites.card = x.n := by
    classical
    simp only [c, wordPoints]
    refine (Finset.card_image_of_injective _ ?_).trans ?_
    · exact ci
    · exact (Finset.card_univ).trans (Fintype.card_fin _)
  obtain ⟨a, r, fit⟩ := Parallel.sheen_fit c
  have q := r.place squareToDisk
  rw [card] at q
  refine ⟨_, q, ?_⟩
  have e :
      (ExoticSphere.VertexCharge.productPlacement squareToDisk).comp cylinderEquiv = diskFrame :=
    Manifold.Collars.OrientedEmbedding.ext_fun (funext fun p =>
      congrArg (fun z : Disk.X => ((p.1, z.1), z.2)) (diskToSquare_squareToDisk p.2))
  have k : f = verticalFrame c := rows_unique h (wordFrame_rows (Word.ofSigns x) h.mono)
  rw [← Ribbon.place_then, e, k, (verticalFrame_carry c).eq]
  exact fit.place _

def diskAtLongitude :
    Manifold.Collars.OrientedEmbedding Disk ExoticSphere.VertexCharge.annulus where
  f := fun (y, w) => (Circle.exp y.val, w)
  preservesOrientation := by
    rw [models.annulus_dir]
    exact (Manifold.Orientation.positive_band_val.comp Manifold.Orientation.positive_circ).prod
      (.identity Manifold.Orientation.bandOrientation)
  inj := (show Injective (fun y : Band => Circle.exp y.val) from
    fun _ _ h => Subtype.ext
      (Manifold.Orientation.injectiveOn_circleExp (Subtype.property _) (Subtype.property _) h)).prodMap injective_id

def diskEmbedding : Manifold.Collars.OrientedEmbedding ExoticSphere.VertexCharge.orientedOpenDisk ExoticSphere.VertexCharge.annulus :=
  diskToSquare.comp diskAtLongitude

lemma diskEmbedding_eq (z : AnnulusInTorus models) :
    cylinderEquiv.comp z.strip = ExoticSphere.VertexCharge.diskPlacement diskEmbedding :=
  Manifold.Collars.OrientedEmbedding.ext_fun (funext fun p => z.fixed p.1 (diskToSquare.f p.2).1
      (diskToSquare.f p.2).2)

open OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc

private local instance : T2Space annulusInterior.X := annulusInterior.hausdorff

lemma stripe_charge (z : AnnulusInTorus models) (n : ℤ) :
    push z.strip.embedding 2 (chargeIso.symm n) =
      ExoticSphere.VertexCharge.torusBandChargeClass.symm (n, 0) := by
  apply ExoticSphere.VertexCharge.torusBandChargeClass.injective
  rw [AddEquiv.apply_symm_apply, chargeIso_symm]
  erw [← ExoticSphere.VertexCharge.push_comp_eq cylinderEquiv.embedding z.strip.embedding
      (hk := (ExoticSphere.VertexCharge.diskPlacement diskEmbedding).embedding)
    (congrArg Manifold.Collars.OrientedEmbedding.f (diskEmbedding_eq z).symm), ExoticSphere.VertexCharge.torusBandChargeClass_diskPlacement,
    ExoticSphere.VertexCharge.diskBundleChargeClass.apply_symm_apply]

lemma diskEmbedding_slide (z : AnnulusInTorus models) (s : OrderedSlopes)
    (h : StraightStack s) {a : SolidTorus.FramedLink}
    (p : Parallel ExoticSphere.VertexCharge.orientedOpenDisk s.framedSlopes.length a) :
    Ribbon.Isotopic ((a.place cylinderEquiv).place z.strip) s.link := by
  rw [← Ribbon.place_then, diskEmbedding_eq, ExoticSphere.VertexCharge.diskPlacement,
      Ribbon.place_then]
  have m :=
    ((p.place diskEmbedding).move (parallel_stack h) preconnected_annulus).place
      ExoticSphere.VertexCharge.annularPlacement
  have e : unroll.comp ExoticSphere.VertexCharge.annularPlacement = .refl _ :=
    Manifold.Collars.OrientedEmbedding.ext_fun rfl
  rwa [← Ribbon.place_then _ unroll, e, Ribbon.place_refl] at m

end

end OAI.Geometry.Skein.SolidTorus
