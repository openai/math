module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Readout
import OAI.NumberTheory.Transcendence.Geo.Topos.Pairing
import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Cover
import OAI.NumberTheory.Transcendence.Geo.Topos.ExactTool
import OAI.NumberTheory.Transcendence.Geo.Topos.GodAug
import OAI.NumberTheory.Transcendence.Deep.Et.Slice

/-!
# Cycle = locally a curvature
-/

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.GerbBridge

open _root_.AlgebraicGeometry Scheme OAI.NumberTheory.Transcendence CategoryTheory Mu Function

open CxSh

variable {X Y : Scheme.{0}}

/- Locally a boundary. First part adapted from
`OAI.NumberTheory.Transcendence.Deep.CD.Field`, local_bdry. -/
private lemma local_bdry (x : (U X).E 2) (hx : (U X).Cycle x) (t : X) :
    ∃ (V : Scheme.{0}) (i : V ⟶ X), Etale i ∧ t ∈ Set.range i ∧
      (U V).Bdry ((uPull i).f 2 x) := by
  let A := units X
  obtain ⟨p,rfl⟩ := OverPoint.center_surjective t
  have : Subsingleton (((A.single 0).stalk p).E 2) := Cx.single.subsingleton (by decide)
  have h : Subsingleton (((A.single 0).god.stalk p).H 2) :=
    ((A.single 0).augment_qiso (AbSh.single.boundedBelow A 0) p 2).2.subsingleton
  obtain ⟨W,⟨u⟩⟩ := (EtSite X).inhabited p
  obtain ⟨V,v,j,_,hv⟩ := ((A.single 0).god.chartGerm p).bdry u
    (Cx.exact_iff.mp h _
      ((hx.map ((A.single 0).god.res (Sh.toUnit _))).map _))
  refine ⟨V.left,V.hom,inferInstance,(OverPoint.nonempty_lift_iff p V.hom).mp ⟨v⟩,?_⟩
  exact hv.map (((unitsMap V.hom).single 0).onCochains (EtSite.tautPiece V.hom))

public lemma units_app_bijective (f : X ⟶ Y) [Etale f] (p : X.GeomPt) :
    Bijective ((unitsMap f).app p) :=
  (Units.mapEquiv (RingEquiv.ofBijective _ (p.bijective_mapO f)).toMulEquiv).bijective

public lemma unit_ext {i : ℤ} {x y : (U X).E i}
    (h : ∀ t : X, ∃ (V : Scheme.{0}) (f : V ⟶ X), Etale f ∧
      t ∈ Set.range f ∧ (uPull f).f i x = (uPull f).f i y) :
    x = y := by
  apply section_ext
  intro p _
  obtain ⟨V,f,_,r,e⟩ := h p.center
  obtain ⟨q,rfl⟩ := geomPt_push_exists f p r
  have hf : ((unitsMap f).single 0).IsPull := fun t j =>
    ⟨Cx.single.map_f_injective 0 j _ (units_app_bijective f t).1,
     Cx.single.map_f_surjective 0 j _ (units_app_bijective f t).2⟩
  apply (hf.god_etale f rfl q i).1
  exact congrArg ((((units V).single 0).god.sectionEval (Sh.const _ Unit) q ()).f i) e

public lemma bdry_iff (x : (U X).E 2) :
    (U X).Bdry x ↔ ∃ T, X.curb T = trace2 x := by
  rw [Cx.bdry_iff (i := 1) (by decide)]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨trace1 (-y), by rw [curb_trace,map_neg,neg_neg]⟩
  · rintro ⟨T,h⟩
    obtain ⟨y,rfl⟩ := trace1_bijective.2 T
    rw [curb_trace] at h
    exact ⟨-y, by rw [map_neg]; exact trace2_bijective.1 h⟩

public lemma cycle_iff (x : (U X).E 2) :
    (U X).Cycle x ↔ IsGerb (trace2 x) := by
  constructor
  · intro hx Y f y
    obtain ⟨V,i,h,r,b⟩ := local_bdry _ (hx.map (uPull f)) y
    refine ⟨V,i,h,r,?_⟩
    rw [bdry_iff,trace2_pull,trace2_pull] at b
    rw [Hom.r2_comp]
    exact b
  · intro h
    apply unit_ext
    intro t
    obtain ⟨V,i,hi,r,T,e⟩ := h (𝟙 X) t
    rw [Category.comp_id,← trace2_pull] at e
    refine ⟨V,i,hi,r,?_⟩
    rw [map_zero, ← (uPull i).comm]
    exact ((bdry_iff _).mpr ⟨T,e⟩).cycle

end OAI.AlgebraicGeometry.FunctionFieldBSD.GerbBridge
