import OAI.Geometry.ExoticSphere.Holonomy.MeridianMonodromy
import OAI.Geometry.ExoticSphere.Holonomy.PeripheralLoops
import OAI.Geometry.ExoticSphere.Holonomy.SheetRule
import OAI.Geometry.ExoticSphere.JetCharts.TraceIdentities
import OAI.Geometry.ExoticSphere.Restoration.VertexClasses
import OAI.Geometry.ExoticSphere.VertexCharge.BundleCharts
import OAI.Geometry.Skein.SolidTorus.PolarCoordinates

/-!
Evaluating a collar insertion over the meridian disk gives trace two at the filled cable boundary in
either orientation.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
set_option maxHeartbeats 40000

namespace Restoration.Trace

open Set Function
open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing
open Holonomy Skein.EnhancedSewing AnnularWords Decomposition
open OAI.Algebra.BigradedComplex Skein OAI.CategoryTheory.BigradedDG

variable {R : PhasedCategories} {b : CylinderOps} {h : PhaseMode} {D : AnnularModelAt R b models h}
variable {F G : ProductChart}

def Reads (r : HolonomyReader D) (F : ProductChart) (x : VacuumEnd R h F.cylinder)
    (u : LocalSystem F.surface.X → ℂ) :
    Prop :=
  Morita.Homogeneous 0 x.val ∧ ∀ ρ, r.read ρ (.vac D F) (.vac D F) x.val = u ρ • 1

namespace Reads

lemma one (r : HolonomyReader D) (hf : F.Decomposable) :
    Reads r F 1 (fun _ => 1) :=
  ⟨gr_one _, fun ρ => (r.map_id hf ρ _).trans (one_smul ℂ _).symm⟩

variable {r : HolonomyReader D} {x y : VacuumEnd R h F.cylinder} {u v : LocalSystem F.surface.X → ℂ}

lemma add (hx : Reads r F x u) (hy : Reads r F y v) :
    Reads r F (x+y) (fun ρ => u ρ + v ρ) := by
  refine ⟨Morita.Homogeneous.add hx.1 hy.1, fun ρ => ?_⟩
  change r.read ρ (.vac D F) (.vac D F) (x.val + y.val) = _
  rw [map_add, hx.2, hy.2, add_smul]

lemma two (r : HolonomyReader D) (hf : F.Decomposable) :
    Reads r F 2 (fun _ => 2) := by
  rw [show (fun _ : LocalSystem F.surface.X => (2 : ℂ)) = (fun _ => 1 + 1) from
    funext fun _ => one_add_one_eq_two.symm, ← one_add_one_eq_two]
  exact (one r hf).add (one r hf)

lemma mul (hf : F.Decomposable) (hx : Reads r F x u) (hy : Reads r F y v) :
    Reads r F (x*y) (fun ρ => u ρ * v ρ) := by
  refine ⟨gr_times hx.1 hy.1, fun ρ => ?_⟩
  rw [cls_mul]
  refine (r.map_comp hf ρ (.vac D F) (.vac D F) (.vac D F) x.val y.val).trans ?_
  rw [hx.2, hy.2, smul_mul_assoc, one_mul, smul_smul]

lemma scalar_eq (hx : Reads r F x u) (e : ∀ ρ, u ρ = v ρ) : Reads r F x v :=
  (funext e : u = v) ▸ hx

lemma unique (hf : F.Decomposable) (hx : Reads r F x u) (hy : Reads r F y u) :
    x = y := by
  change x.val = y.val
  apply sub_eq_zero.mp
  refine r.faithful hf (.vac D F) (.vac D F) _ (Morita.Homogeneous.sub hx.1 hy.1) (fun ρ => ?_)
  rw [map_sub, hx.2, hy.2, sub_self]

private lemma shifted (hf : F.Decomposable) (hg : G.Decomposable) (p : DirectEmbedding F G)
    (hx : Reads r F x u) (ρ : LocalSystem G.surface.X)
    (c : Configuration D G) (e : (Configuration.vac D F).pushforward p = c) :
    r.read ρ c c (((R.one (p.unaryOperation R h)).toEnd emptyTangle c.boundaryLabel
      (congrArg (fun t : Configuration D G => t.boundaryLabel) e)).mapCohomology
        (i := ()) (i' := ()) x.val) =
      u (p.pull ρ) • 1 := by
  subst c
  exact (r.map_embedding hf hg p ρ (.vac D F) (.vac D F) x.val).trans (hx.2 _)

lemma post (hf : F.Decomposable) (hg : G.Decomposable) (hx : Reads r F x u)
    (p : DirectEmbedding F G) :
    Reads r G (pushforward R h F.cylinder G.cylinder p.toCylinderPlacement x) (fun ρ => u (p.pull ρ)) :=
  ⟨pushforward_gr _ hx.1, fun ρ => Reads.shifted hf hg p hx ρ _ (Configuration.vac_shift _)⟩

end Reads

def signedTrace (pos : Bool) (x : GL₂) : ℂ :=
  (if pos then x.inv else x.val).trace

lemma signedTrace_one (pos) : signedTrace pos 1 = 2 := by
  cases pos <;> change (1 : Matrix BasisIndex BasisIndex ℂ).trace = _ <;> simp [BasisIndex]

variable {K : Skein.BallOperations} {Q : FilmEvaluation K R}
variable {B : AnnularModelAt R b models .bare} {r : HolonomyReader B}

lemma reads_sheet (rule : SheetRule Q r) (pos) :
    Reads r torus (sheet Q pos) (fun ρ => signedTrace pos (ρ.transport ⟦meridian⟧)) :=
  ⟨sheet_gr Q pos, fun ρ => rule ρ _ pos (singleSheet_bareSheet ..)⟩

/-! ## The tube disk -/

def diskChamber : ProductChart where
  surface := Disk
  cylinder := VertexCharge.diskBundle.withoutBoundary
  chart :=
    { f := Prod.map id SolidTorus.squareToDisk.f
      preservesOrientation := (Manifold.Orientation.PreservesOrientation.identity _).prod SolidTorus.squareToDisk.preservesOrientation
      inj := injective_id.prodMap SolidTorus.squareToDisk.inj }
  surjective := surjective_id.prodMap SolidTorus.squareToDisk_surj

def meridianInclusion : DirectEmbedding torus diskChamber :=
  .straight _ _ (({
    f := VertexCharge.polarInclusion
    preservesOrientation := VertexCharge.polarInclusion_pos
    inj := VertexCharge.polarInclusion_open.injective } : Manifold.Collars.OrientedEmbedding Annulus VertexCharge.orientedOpenDisk).comp SolidTorus.diskToSquare)

lemma meridianInclusion_apply (x) : meridianInclusion.toCylinderPlacement.f x = VertexCharge.diskCollar x := by
  obtain ⟨⟨a, y⟩, rfl⟩ := torus.surjective x
  rw [DirectEmbedding.toCylinderPlacement, into_frame]
  exact Prod.ext rfl (SolidTorus.squareToDisk_diskToSquare (VertexCharge.polarInclusion y))

lemma vertexTrace_meridianInclusion (rule : SheetRule Q r) (chart_decomposable : torus.Decomposable) (pos) :
    pushforward R .bare torusModelCylinder diskChamber.cylinder meridianInclusion.toCylinderPlacement (sheet Q pos) =
      2 := by
  have s : diskChamber.Decomposable := ⟨diskHeightDecomposition⟩
  refine Reads.unique s ?_ (Reads.two r s)
  apply ((reads_sheet rule pos).post chart_decomposable s meridianInclusion).scalar_eq
  intro ρ
  let f : C(torus.surface.X, diskChamber.surface.X) :=
    ⟨meridianInclusion.base, meridianInclusion.cont⟩
  change signedTrace pos (ρ.transport (Path.Homotopic.Quotient.map ⟦meridian⟧ f)) = _
  let : SimplyConnectedSpace diskChamber.surface.X := simplyConnected_disk
  rw [Subsingleton.elim (Path.Homotopic.Quotient.map ⟦meridian⟧ f)
    (.refl _), ρ.transport_id, signedTrace_one]

def cableTurn : TorusMatrix := ⟨2, -1, -1, 0, rfl⟩

def mirror (w : Band) : Band :=
  ⟨-w.val, by constructor <;> linarith [w.prop.1, w.prop.2]⟩

lemma mirror_square (w) : mirror (mirror w) = w :=
  Subtype.ext (neg_neg _)

def turnEmbedding : Manifold.Collars.OrientedEmbedding torusModelCylinder.inside torusModelCylinder.inside where
  f := Prod.map cableTurn.act mirror
  preservesOrientation := by
    apply CollarSlots.SlotAtlas.cylinderInclusion_positive.of_comp_left
      (injective_id.prodMap Subtype.val_injective)
    have run : CollarSlots.CompatibleHeight cableTurn (fun x => -x) :=
      ⟨by fun_prop,fun x => by
        rw [show cableTurn.det = -1 from rfl]; simp⟩
    exact CollarSlots.SlotAtlas.cylinderInclusion_positive.comp run.prod_positive
  inj := cableTurn.diffeomorph.injective.prodMap
    (show Function.Involutive mirror from mirror_square).injective

lemma turnEmbedding_surj : Surjective turnEmbedding.f :=
  cableTurn.diffeomorph.surjective.prodMap
    (show Function.Involutive mirror from mirror_square).surjective

lemma cableTurn_send (x y : Circle) :
    cableTurn.act (x, y) = (x^2 * y⁻¹, x⁻¹) := by
  simp [cableTurn, TorusMatrix.act]

open CollarSlots hiding chamber
open Incidence
variable {a : HeightSplitting} {p : SeamDecomposition a} {i : Seam}

def coneEmbedding (T : VertexCharge.SeamModel p i) (hc : VertexCharge.cable i = true) :
    Manifold.Collars.OrientedEmbedding torusModelCylinder.inside (vertex p i).inside :=
  (turnEmbedding.comp meridianInclusion.toCylinderPlacement).comp (T.tube hc)

lemma vertexTrace_coneEmbedding (rule : SheetRule Q r) (chart_decomposable : torus.Decomposable)
    (C : VacuumPlacement.AlgebraAction R .bare)
    (T : VertexCharge.SeamModel p i) (hc : VertexCharge.cable i = true) (pos) :
    pushforward R .bare torusModelCylinder (vertex p i) (coneEmbedding T hc) (sheet Q pos) = 2 := by
  have sign (x) : TorusSheets.height (turnEmbedding.f x) = - TorusSheets.height x := rfl
  rw [coneEmbedding, pushforward_seq C torusModelCylinder diskChamber.cylinder,
      pushforward_seq C torusModelCylinder torusModelCylinder diskChamber.cylinder,
    pushforward_flip _ _ turnEmbedding_surj sign, vertexTrace_meridianInclusion rule chart_decomposable, map_ofNat]

def coneHeight (w : Band) : OpenUnit :=
  ⟨VertexCharge.radius (mirror w) / 4, by
    obtain ⟨l, u⟩ := VertexCharge.radius_mem (mirror w)
    constructor <;> linarith⟩

lemma coneEmbedding_coord (T : VertexCharge.SeamModel p i) (hc : VertexCharge.cable i = true)
    (x y : Circle) (w : Band) :
    (coneEmbedding T hc).f ((x, y), w) =
      T.base.f (x, Pages.PlanarCurves.cuff none (y⁻¹, (coneHeight w).val)) := by
  change (T.tube hc).f (meridianInclusion.toCylinderPlacement.f (cableTurn.act (x, y), mirror w)) = _
  rw [meridianInclusion_apply, cableTurn_send]
  have h := T.overlap hc (x^2 * y⁻¹) (VertexCharge.polarInclusion (x⁻¹, mirror w)) x⁻¹
    (VertexCharge.radius (mirror w)) (VertexCharge.radius_mem _).1 rfl
  rw [inv_inv, inv_pow, mul_right_comm (x^2) y⁻¹, mul_inv_cancel, one_mul] at h
  exact h

structure CuffChart (T : VertexCharge.SeamModel p i) (j : VertexCharge.Label) where
  embedding : Manifold.Collars.OrientedEmbedding torusModelCylinder.inside (vertex p i).inside
  shear : ℤ
  height : Band → OpenUnit
  coord (x y : Circle) (w : Band) :
    embedding.f ((x, y), w) =
      T.base.f (x*y^shear, Pages.PlanarCurves.cuff j (y⁻¹, (height w).val))

variable {O : WestComplement p} (W : SlotAtlas O) (T : VertexCharge.SeamModel p i)

def freeCuffChart (d : IncidentSlots i) : CuffChart T (T.freeBoundaries d).val where
  embedding := W.halfCollarEmbedding d
  shear := T.height d
  height := Leg.quarterGap
  coord x y w := by rw [W.halfCollarEmbedding_cuff]; exact T.cuff d x y _

def coneCuffChart (hc : VertexCharge.cable i = true) : CuffChart T none where
  embedding := coneEmbedding T hc
  shear := 0
  height := coneHeight
  coord x y w := by rw [zpow_zero,mul_one,coneEmbedding_coord]

variable {T} {j : VertexCharge.Label}

def annulusToPants (s : CuffChart T j) : (total Annulus).X → VertexCharge.pantsBundle.X
  | (x,y,w) => (x*y^s.shear,Pages.PlanarCurves.cuff j (y⁻¹,(s.height w).val))

def annularPlacement (s : CuffChart T j) :
    Manifold.Collars.OrientedEmbedding (total Annulus) VertexCharge.pantsBundle := by
  have h : T.base.f ∘ annulusToPants s = s.embedding.f ∘ torus.chart.f :=
    funext (fun _ => (s.coord ..).symm)
  exact
    { f := annulusToPants s
      preservesOrientation := T.base.preservesOrientation.of_comp_left T.base.inj
        (by rw [h]; exact torus.chart.preservesOrientation.comp s.embedding.preservesOrientation)
      inj := Injective.of_comp (h.symm ▸ s.embedding.inj.comp torus.chart.inj) }

structure PantsChart (T : VertexCharge.SeamModel p i) where
  intermediatePiece : Manifold.Collars.CollaredPiece 2
  frame : Manifold.Collars.OrientedEmbedding VertexCharge.pantsBundle intermediatePiece.inside
  surjective_frame : Surjective frame.f
  inclusion : Manifold.Collars.OrientedEmbedding intermediatePiece.inside (vertex p i).inside
  inclusion_frame (x) : inclusion.f (frame.f x) = T.base.f x

namespace PantsChart

def raw (T : VertexCharge.SeamModel p i) : PantsChart T where
  intermediatePiece := VertexCharge.pantsBundle.withoutBoundary
  frame := .refl _
  surjective_frame := fun x => ⟨x, rfl⟩
  inclusion := T.base
  inclusion_frame _ := rfl

def product (T : VertexCharge.SeamModel p i) (h : VertexCharge.cable i = false) : PantsChart T where
  intermediatePiece := vertex p i
  frame := T.base
  surjective_frame := T.prod_surj h
  inclusion := .refl _
  inclusion_frame _ := rfl

variable (t : PantsChart T)

def floor : ProductChart :=
  ⟨Pages.PlanarCurves.page 2, t.intermediatePiece, t.frame, t.surjective_frame⟩

def legInclusion (s : CuffChart T j) : DirectEmbedding torus t.floor where
  flip := false
  place := annularPlacement s
  direct := rfl
  base := fun (y, w) => Pages.PlanarCurves.cuff j (y⁻¹, (s.height w).val)
  base_eq _ _ := rfl
  equivariant x z p := mul_assoc x z (p.1 ^ s.shear)

lemma inclusion_eq (s : CuffChart T j) :
    (t.legInclusion s).toCylinderPlacement.comp t.inclusion = s.embedding := by
  apply Manifold.Collars.OrientedEmbedding.ext_fun
  funext x
  obtain ⟨y, rfl⟩ := torus.surjective x
  change t.inclusion.f ((t.legInclusion s).toCylinderPlacement.f (torus.chart.f y)) = _
  rw [DirectEmbedding.toCylinderPlacement, into_frame]
  exact (t.inclusion_frame ((annularPlacement s).f y)).trans (s.coord ..).symm

def cuffTrace (Q : FilmEvaluation K R) (s : CuffChart T j) (pos : Bool) :
    VacuumEnd R .bare t.floor.cylinder :=
  pushforward R .bare torusModelCylinder _ (t.legInclusion s).toCylinderPlacement (sheet Q pos)

abbrev toVertex (R : PhasedCategories) :
    VacuumEnd R .bare t.floor.cylinder →ₐ[ℂ] VacuumEnd R .bare (vertex p i) :=
  pushforward R .bare _ _ t.inclusion

lemma cuffTrace_post (C : VacuumPlacement.AlgebraAction R .bare)
    (Q : FilmEvaluation K R) (s : CuffChart T j) (pos) :
    t.toVertex R (t.cuffTrace Q s pos) =
      pushforward R .bare torusModelCylinder (vertex p i) s.embedding (sheet Q pos) := by
  rw [← t.inclusion_eq, pushforward_seq C torusModelCylinder t.floor.cylinder]
  rfl

def tripleTrace (Q : FilmEvaluation K R) (s₀ : CuffChart T (some 0)) (s₁ : CuffChart T (some 1))
    (s : CuffChart T none) (pos : Bool) : VacuumEnd R .bare t.floor.cylinder :=
  t.cuffTrace Q s₀ pos * t.cuffTrace Q s₁ pos * t.cuffTrace Q s pos

end PantsChart

lemma find_slot (T : VertexCharge.SeamModel p i) (h : j = none → VertexCharge.cable i = false) :
    ∃ (s : CuffChart T j) (d : IncidentSlots i), s.embedding = W.halfCollarEmbedding d ∧
      (T.freeBoundaries d).val = j := by
  obtain ⟨d, e⟩ := T.freeBoundaries.surjective ⟨j, h⟩
  obtain rfl : (T.freeBoundaries d).val = j := congrArg Subtype.val e
  exact ⟨freeCuffChart W T d, d, rfl, rfl⟩

variable {W} (C : VacuumPlacement.AlgebraAction R .bare) (st : StretchInvariant W R)
include C st

lemma tripleTrace_product (Q : FilmEvaluation K R) (t : PantsChart T)
    (h : VertexCharge.cable i = false) :
    ∃ s₀ s₁ s, ∀ pos, t.toVertex R (t.tripleTrace Q s₀ s₁ s pos) = sheetProduct W Q i pos := by
  obtain ⟨s₀, d₀, e₀, z₀⟩ := find_slot (j := some 0) W T (fun _ => h)
  obtain ⟨s₁, d₁, e₁, z₁⟩ := find_slot (j := some 1) W T (fun _ => h)
  obtain ⟨s, d, e, z⟩ := find_slot (j := none) W T (fun _ => h)
  let l := [d₀, d₁, d]
  have nd : l.Nodup := by
    apply List.Nodup.of_map (fun x => (T.freeBoundaries x).val)
    simp [l, z₀, z₁, z]

  have eq (x y) : x = y ↔ (T.freeBoundaries x).val = (T.freeBoundaries y).val :=
    T.freeBoundaries.injective.eq_iff.symm.trans Subtype.ext_iff
  have all (x) : x ∈ l := by
    simp only [l, List.mem_cons, List.not_mem_nil, or_false, eq, z₀, z₁, z]
    rcases (T.freeBoundaries x).val with _|j
    · simp
    fin_cases j <;> simp
  refine ⟨s₀, s₁, s, fun pos => ?_⟩
  rw [PantsChart.tripleTrace, map_mul, map_mul, t.cuffTrace_post C, t.cuffTrace_post C,
      t.cuffTrace_post C, e₀, e₁, e,
    sheetProduct_word C st Q l all nd]
  simp only [l, OrderedProduct.word_cons, OrderedProduct.word_nil, mul_one, mul_assoc]
  rfl

lemma tripleTrace_cable (rule : SheetRule Q r) (chart_decomposable : torus.Decomposable)
    (t : PantsChart T) (h : VertexCharge.cable i = true) :
    ∃ s₀ s₁ s, ∀ pos, t.toVertex R (t.tripleTrace Q s₀ s₁ s pos) = sheetProduct W Q i pos * 2 := by
  obtain ⟨s₀, d₀, e₀, z₀⟩ := find_slot (j := some 0) W T (by simp)
  obtain ⟨s₁, d₁, e₁, z₁⟩ := find_slot (j := some 1) W T (by simp)
  let l := [d₀, d₁]
  have nd : l.Nodup := by
    apply List.Nodup.of_map (fun x => (T.freeBoundaries x).val)
    simp [l, z₀, z₁]

  have eq (x y) : x = y ↔ (T.freeBoundaries x).val = (T.freeBoundaries y).val :=
    T.freeBoundaries.injective.eq_iff.symm.trans Subtype.ext_iff
  have all (x) : x ∈ l := by
    simp only [l, List.mem_cons, List.not_mem_nil, or_false, eq, z₀, z₁]
    cases e : (T.freeBoundaries x).val
    · exact (Bool.false_ne_true (((T.freeBoundaries x).prop e).symm.trans h)).elim
    rename_i j
    fin_cases j <;> simp
  refine ⟨s₀, s₁, coneCuffChart T h, fun pos => ?_⟩
  rw [PantsChart.tripleTrace, map_mul, map_mul, t.cuffTrace_post C, t.cuffTrace_post C,
      t.cuffTrace_post C, e₀, e₁,
    show (coneCuffChart T h).embedding = coneEmbedding T h from rfl,
    vertexTrace_coneEmbedding rule chart_decomposable C T h, sheetProduct_word C st Q l all nd]
  simp only [l, OrderedProduct.word_cons, OrderedProduct.word_nil, mul_one]
  rfl

lemma product_tripleTrace (Q : FilmEvaluation K R) (T : VertexCharge.SeamModel p i)
    (h : VertexCharge.cable i = false) :
    ∃ s₀ s₁ s, ∀ pos, (PantsChart.product T h).tripleTrace Q s₀ s₁ s pos =
      sheetProduct W Q i pos := by
  obtain ⟨_, _, _, e⟩ := tripleTrace_product C st Q (PantsChart.product T h) h
  exact ⟨_, _, _, fun pos => (pushforward_refl C _).symm.trans (e pos)⟩

lemma sheetProduct_eq_of_tripleTrace (rule : SheetRule Q r) (chart_decomposable : torus.Decomposable)
    (t : PantsChart T)
    (hw : ∀ s₀ s₁ s, t.tripleTrace Q s₀ s₁ s false = t.tripleTrace Q s₀ s₁ s true) :
    sheetProduct W Q i false = sheetProduct W Q i true := by
  cases h : VertexCharge.cable i
  · obtain ⟨_, _, _, e⟩ := tripleTrace_product C st Q t h
    rw [← e false, ← e true, hw]
  · obtain ⟨_, _, _, e⟩ := tripleTrace_cable C st rule chart_decomposable t h
    have g : sheetProduct W Q i false * 2 = sheetProduct W Q i true * 2 := by
      rw [← e false, ← e true, hw]
    have h₂ : IsUnit (2 : VacuumEnd R .bare (vertex p i)) := by
      rw [← map_ofNat (algebraMap ℂ _)]
      exact IsUnit.map _ (isUnit_iff_ne_zero.mpr (by norm_num))
    exact h₂.mul_right_cancel g

omit C st

open JetCharts JetCharts.TraceIdentities

lemma trace_eq_of_conj {x y : GL₂} (g : GL₂) (h : x*g = g*y) (pos) :
    signedTrace pos x = signedTrace pos y := by
  obtain rfl : x = g*y*g⁻¹ := by rw [← h,mul_inv_cancel_right]
  cases pos
  · exact conjugate ..
  change tr (g*y*g⁻¹)⁻¹ = tr y⁻¹
  rw [mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc, conjugate]

lemma triple_signedTrace (x y : GL₂) (pos) :
    signedTrace pos x * signedTrace pos y * signedTrace pos (y*x)⁻¹ = mixedTrace x y := by
  cases pos
  · rfl
  change tr x⁻¹ * tr y⁻¹ * tr ((y*x)⁻¹)⁻¹ = mixedTrace x y
  rw [inv_inv, tr_inv, tr_inv, mixedTrace, tr_inv, mul_inv_rev, dt_mul]
  ring

private lemma see_congr {X : Type} [TopologicalSpace X] (ρ : LocalSystem X)
    {x y : X} (a : Path x x) (b : Path y y) (h : ∀ s, a s = b s) :
    ρ.transport ⟦a⟧ = ρ.transport ⟦b⟧ := by
  obtain rfl : x = y := by simpa using h 0
  obtain rfl : a = b := by ext; apply h
  rfl

lemma leg_signedTrace (ρ : LocalSystem (Pages.PlanarCurves.page 2).X) (pos) (d : ℝ)
    (hd : d ∈ Ioc (0 : ℝ) 8) :
    signedTrace pos (ρ.transport ⟦PeripheralLoops.cuffLoop j d hd⟧) =
      signedTrace pos (ρ.transport (PeripheralLoops.boundaryLoop j)) := by

  apply trace_eq_of_conj (ρ.transport (PeripheralLoops.approach j d hd))
  rw [← ρ.transport_comp, ← ρ.transport_comp]
  exact congrArg ρ.transport (PeripheralLoops.conjugacy j d hd)

def pantsTrace (ρ : LocalSystem (Pages.PlanarCurves.page 2).X) : ℂ :=
  mixedTrace (ρ.transport PeripheralLoops.p) (ρ.transport PeripheralLoops.q)

namespace PantsChart
variable (t : PantsChart T)

lemma chart_decomposable : t.floor.Decomposable := ⟨pageTwoHeightDecomposition⟩

lemma leg_holonomy (s : CuffChart T j) (pos) (ρ : LocalSystem t.floor.surface.X) :
    signedTrace pos (((t.legInclusion s).pull ρ).transport ⟦meridian⟧) =
      signedTrace pos (ρ.transport (PeripheralLoops.boundaryLoop j)) := by
  let d := s.height 0
  have hd : d.val ∈ Ioc (0 : ℝ) 8 := ⟨d.prop.1, d.prop.2.le.trans (by norm_num)⟩
  refine (congrArg (signedTrace pos) ?_).trans (leg_signedTrace ρ pos d.val hd)
  refine see_congr ρ (meridian.map (t.legInclusion s).cont) (PeripheralLoops.cuffLoop j d.val hd) ?_
  intro u
  change Pages.PlanarCurves.cuff j ((Circle.exp (-(2*Real.pi)*u.val))⁻¹, d.val) =
    Pages.PlanarCurves.cuff j (Circle.exp (2*Real.pi*u.val), d.val)
  rw [neg_mul, Circle.exp_neg, inv_inv]

lemma reads_cuffTrace (rule : SheetRule Q r) (soundTor : torus.Decomposable)
    (s : CuffChart T j) (pos) :
    Reads r t.floor (t.cuffTrace Q s pos) (fun ρ => signedTrace pos
        (ρ.transport (PeripheralLoops.boundaryLoop j))) :=
  ((reads_sheet rule pos).post soundTor t.chart_decomposable (t.legInclusion s)).scalar_eq
    (t.leg_holonomy s pos)

lemma reads_tripleTrace (rule : SheetRule Q r) (soundTor : torus.Decomposable) (s₀ s₁ s pos) :
    Reads r t.floor (t.tripleTrace Q s₀ s₁ s pos) pantsTrace := by
  have e := Reads.mul t.chart_decomposable
    (Reads.mul t.chart_decomposable (t.reads_cuffTrace rule soundTor s₀ pos) (t.reads_cuffTrace rule soundTor s₁ pos))
    (t.reads_cuffTrace rule soundTor s pos)
  apply e.scalar_eq
  intro ρ
  change signedTrace pos (ρ.transport PeripheralLoops.p) * signedTrace pos
    (ρ.transport PeripheralLoops.q) *
    signedTrace pos (ρ.transport ((Path.Homotopic.Quotient.trans PeripheralLoops.p PeripheralLoops.q).symm)) =
      pantsTrace _
  rw [LocalSystem.see_symm ρ (Path.Homotopic.Quotient.trans PeripheralLoops.p PeripheralLoops.q),
      ρ.transport_comp PeripheralLoops.p PeripheralLoops.q]
  exact triple_signedTrace ..

end PantsChart

include C st

theorem sheetProduct_eq (rule : SheetRule Q r) (soundTor : torus.Decomposable)
    (T : VertexCharge.SeamModel p i) : sheetProduct W Q i false = sheetProduct W Q i true := by
  let t := PantsChart.raw T
  refine sheetProduct_eq_of_tripleTrace C st rule soundTor t fun _ _ _ => ?_
  exact Reads.unique t.chart_decomposable (t.reads_tripleTrace rule soundTor ..)
    (t.reads_tripleTrace rule soundTor ..)

theorem reads_sheetProduct (rule : SheetRule Q r) (soundTor : torus.Decomposable)
    (T : VertexCharge.SeamModel p i) (h : VertexCharge.cable i = false) (pos) :
    Reads r (PantsChart.product T h).floor (sheetProduct W Q i pos) pantsTrace := by
  obtain ⟨s₀, s₁, s, e⟩ := product_tripleTrace C st Q T h
  rw [← e]
  exact (PantsChart.product T h).reads_tripleTrace rule soundTor ..

end Restoration.Trace

end

end OAI.Geometry.ExoticSphere
