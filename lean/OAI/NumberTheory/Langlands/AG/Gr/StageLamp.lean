module

public import OAI.NumberTheory.Langlands.AG.StageTower
public import OAI.NumberTheory.Langlands.AG.Gr.Scalar
public import OAI.NumberTheory.Langlands.AG.QC.Line.FramePow

import OAI.NumberTheory.Langlands.AG.FpqcTools
import OAI.NumberTheory.Langlands.AG.Separated
import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.AG.FiniteType
import OAI.NumberTheory.Langlands.AG.QC.Line.IsFrame
import OAI.NumberTheory.Langlands.AG.Invert
import OAI.NumberTheory.Langlands.AG.AffSpace.Geometry
import OAI.NumberTheory.Langlands.AG.DimensionExtension
import OAI.NumberTheory.Langlands.AG.Fibers
import OAI.NumberTheory.Langlands.AG.Smooth

/-! # Frame torsor of a line -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Gr
open Space QC

variable {k : Type} [Field k] {X : Space k}
    {A B : CommAlgCat.{0} k} (L : Line X)

variable {L} in
private lemma map_sigma (φ : A ⟶ B) {x : X A} {y : X B} (h : X.map φ x = y)
    (v : L.Frame x) :
    (⟨_,v.map φ rfl⟩ : Σ z : X B, L.Frame z) = ⟨_,v.map φ h⟩ := by subst y; rfl

@[expose] def lamp : Space k where
  obj R := Σ x : X R, L.Frame x
  map φ u := ⟨_,u.2.map φ rfl⟩
  map_id u := by rw [map_sigma _ (X.map_id _), Line.Frame.map_id]
  map_comp φ ψ u := by rw [map_sigma _ (X.map_comp φ ψ _), Line.Frame.map_map]

namespace lamp

@[expose] def base : lamp L ⟶ X := ⟨fun u => u.1,fun _ _ => rfl⟩

variable {L}

lemma map_mk (φ : A ⟶ B) {x y} (h) (v : L.Frame x) :
    (lamp L).map φ ⟨x,v⟩ = ⟨y,v.map φ h⟩ := map_sigma φ h v

lemma mk_inj {x : X A} {u v : L.Frame x}
    (e : (⟨x,u⟩ : lamp L A) = ⟨x,v⟩) : u = v :=
  eq_of_heq (Sigma.mk.inj e).2

variable (L)

instance [Zariski X] : Zariski (lamp L) := by
  let M := L.pull L.sheaf.totalProj
  have mem {R} (z : L.sheaf.total R) :
      L.sheaf.taut.away.mem z ↔ ∃ u : L.Frame z.1, u.vec = z.2 := by
    refine (Sec.away_mem_line (L := M) L.sheaf.taut z).trans ?_
    exact ⟨fun ⟨u,h⟩ => ⟨⟨u.coeffL⟩,h⟩,fun ⟨u,h⟩ => ⟨⟨u.coeffL⟩,h⟩⟩
  let f : lamp L ⟶ L.sheaf.taut.away.space :=
    { app z := ⟨⟨z.1,z.2.vec⟩,(mem _).mpr ⟨z.2,rfl⟩⟩
      naturality φ z := Subtype.ext (congrArg (Sigma.mk _) (z.2.vec_map φ rfl)) }
  have : IsIso f := by
    rw [isIso_iff_bijective f]
    intro A
    constructor
    · rintro ⟨x,u⟩ ⟨y,v⟩ e
      have eq := congrArg Subtype.val e
      obtain ⟨e',h⟩ := Sigma.mk.inj eq
      change x = y at e'
      subst y
      exact congrArg (Sigma.mk _) (u.ext _ (eq_of_heq h))
    · rintro ⟨⟨x,m⟩,hm⟩
      obtain ⟨u,h⟩ := (mem _).mp hm
      exact ⟨⟨_,u⟩,Subtype.ext (congrArg (Sigma.mk _) h)⟩
  exact Zariski.of_openImm ((OpenImm.of_isIso f).comp (openImm_onSet
    (L.sheaf.taut.isOpen_nonvanishing M.isLine.isBundle)))


set_option backward.isDefEq.respectTransparency.types false in
@[expose] def turn : Ac (knob k) (lamp L) where
  act a z := ⟨_,z.2.scale a⟩
  natural φ a z := congrArg (Sigma.mk _) (Line.Frame.ext _ _ (by
    change ((z.2.scale a).map φ rfl).vec = ((z.2.map φ rfl).scale _).vec
    simp only [Line.Frame.vec_map,Line.Frame.vec_scale]
    exact L.sheaf.map_smul' _ _ _ _))
  one_act z := congrArg (Sigma.mk _) z.2.scale_one
  mul_act a b z := congrArg (Sigma.mk _) (Line.Frame.ext _ _ (by
    simp only [Line.Frame.vec_scale]
    exact mul_smul _ _ _))

lemma torsor : (turn L).IsTorsor (base L) where
  inv _ _ _ := rfl
  unique := by
    rintro _ ⟨x,u⟩ ⟨_,v⟩ (rfl : x = _)
    exact ⟨u.ratio v,congrArg (Sigma.mk _) (u.scale_ratio _),
      fun a e => (u.ratio_scale a).symm.trans (congrArg _ (mk_inj e))⟩
  surj := by
    intro R x q
    obtain ⟨m,d,h⟩ := L.exists_pair_notMem x _ q.isPrime.ne_top
    refine ⟨_,h,fun _ φ e => ?_⟩
    obtain ⟨u,_⟩ := L.isFrame_map_of_pair m d φ rfl e
    exact ⟨⟨_,u⟩,rfl⟩

end lamp

variable (k) in
lemma knob_geometry : IsAffine (knob k) ∧ Smooth (toPt (knob k)) ∧
    ∃ d, FibersPureDim (toPt (knob k)) d := by
  let f : knob k ⟶ AffSpace (pt k) Unit := {
    app u := ((), fun _ => u.val)
    naturality _ _ := rfl }
  have : Mono f := Space.mono_iff_injective f |>.mpr (fun A u v e =>
    Units.ext (congrArg (fun x => x.2 ()) e))
  have test (A) (x : AffSpace (pt k) Unit A) :
      x ∈ Set.range f.app ↔ ∀ i, IsUnit (x.2 i) :=
    ⟨by rintro ⟨u,rfl⟩ i; exact Units.isUnit u,
     fun h => ⟨(h ()).unit, Prod.ext rfl (funext (fun _ => rfl))⟩⟩
  have a := (AffSpace.affine_π (pt k) Unit).isAffine .pt
  have o := OpenImm.of_range_units_affine f (fun x => x.2) (fun _ _ _ => rfl) (test _) a
  have sm := AffSpace.smooth_π (pt k) Unit
  exact ⟨IsAffine.of_range_units f (fun x => x.2) (fun _ _ _ => rfl) (test _) a,
    (o.locally _).comp sm, _,
    (AffSpace.fibersPureDim_π _ _).etale
      sm.locallyFinitePresentation.locallyFiniteType.locallyFiniteExpansion (o.locally _)⟩


instance : IsScheme (knob k) := (knob_geometry k).1.scheme

lemma lamp.stadium [AmpleAPI] (h : Stadium X) : Stadium (lamp L) := by
  obtain ⟨a,sm,n,d⟩ := knob_geometry k
  have := h.qp
  have sq := Space.prod.isPullback (knob k) (lamp L)
  have t := lamp.torsor L
  exact along_stadium t.kernelSquare t.surj h (sm.base sq) ⟨n,d.base sq⟩
    (.one _) (((a.ample (Line.one _)).relAmple (CompStable.id _)).base sq)

end OAI.NumberTheory.Langlands.AG.Gr
