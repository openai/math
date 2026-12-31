module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Concrete
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.SheafSh
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Geom
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Points on concrete sites

The location of a probe is its underlying topological point. On spatial sites,
liftability to a chart depends only on the location; thus local predicates
correspond precisely to topological open sets.
-/

public section
noncomputable section

open scoped Topology
open CategoryTheory
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site
open NumberTheory.Langlands.AG Space

class Geo (S : Site) : Prop where
  field (p : S.Probe) : ∃ F : GeoFld, S.space p = spec F

/-- Our hypotheses for basic topology, covering Zariski and étale sites. -/
class Spatial (S : Site) : Prop extends Geo S where
  all (F : GeoFld) : ∃ p : S.Probe, S.space p = spec F
  et {X Y} {f : X ⟶ Y} : S.Chart f → Etale f
  chart {X Y} {f : X ⟶ Y} : OpenImm f → S.Chart f

instance : Geo etale := ⟨fun p => ⟨p, rfl⟩⟩
instance : Geo zariski := ⟨fun p => ⟨p, rfl⟩⟩
instance : Geo properSite := ⟨fun p => ⟨p.1, rfl⟩⟩

instance [Concrete] : Spatial etale where
  all F := ⟨F, rfl⟩
  et := Concrete.et
  chart h := etChart h.etale

instance [Concrete] : Spatial zariski where
  all F := ⟨F, rfl⟩
  et h := (Concrete.zar h).etale
  chart := zarChart

variable {S : Site} {X Y : Spc} {f : X ⟶ Y}

section
variable [S.Geo]

lemma probe_point (p : S.Probe) :
    Nonempty (S.space p).Pt ∧ Subsingleton (S.space p).Pt := by
  obtain ⟨F, e⟩ := Geo.field p
  rw [e]
  let E := ptSpec (.of ℤ F)
  exact ⟨⟨E.symm ⊥⟩, E.injective.subsingleton⟩

/-- Location of a probe. -/
def Pt.loc (p : S.Pt X) : X.Pt :=
  ptMap p.x (Classical.choice (probe_point p.probe).1)

lemma Pt.loc_eq (p : S.Pt X) (t) : p.loc = ptMap p.x t :=
  congrArg _ ((probe_point p.probe).2.elim _ _)

@[simp] lemma Pt.loc_map (p : S.Pt X) (f : X ⟶ Y) :
    (p.map f).loc = ptMap f p.loc := ptMap_comp _ _ _

variable (S) in
lemma lift_geom
    (H : ∀ (F : GeoFld) (x : spec F ⟶ Y) (t), ptMap x t ∈ Set.range (ptMap f) →
       ∃ y, y ≫ f = x)
    (p : S.Pt Y) (hp : p.loc ∈ Set.range (ptMap f)) :
    ∃ q : S.Pt X, q.map f = p := by
  rcases p with ⟨p, x⟩
  obtain ⟨t⟩ := (probe_point p).1
  rw [Pt.loc_eq _ t] at hp
  have h : ∀ (x : S.space p ⟶ Y) (t), ptMap x t ∈ Set.range (ptMap f) →
      ∃ y, y ≫ f = x := by
    obtain ⟨F, e⟩ := Geo.field p
    rw [e]
    exact H F
  obtain ⟨y, rfl⟩ := h x t hp
  exact ⟨⟨p, y⟩, rfl⟩

variable (S)
lemma lift_lft (h : LocallyFiniteType f) (p : S.Pt Y) (hp : p.loc ∈ Set.range (ptMap f)) :
    ∃ q : S.Pt X, q.map f = p :=
  S.lift_geom (fun _ => h.exists_lift_geom) p hp

lemma lift_integral (h : IntegralMap f) (p : S.Pt Y) (hp : p.loc ∈ Set.range (ptMap f)) :
    ∃ q : S.Pt X, q.map f = p :=
  S.lift_geom (fun _ => h.exists_lift_geom) p hp

end

variable [S.Spatial]

variable (S X) in
lemma loc_surjective : Function.Surjective (Pt.loc : S.Pt X → X.Pt) := by
  intro z
  have : ∃ (F : GeoFld) (x : spec F ⟶ X), ∃ t, ptMap x t = z := by
    induction z using Space.Pt.inductionField with
    | point K x =>
      let F := AlgebraicClosure K
      let : Algebra ℤ F := Ring.toIntAlgebra F
      let φ : (CommAlgCat.of ℤ K) ⟶ CommAlgCat.of ℤ (GeoFld.of F) :=
        CommAlgCat.ofHom
          { (algebraMap K F) with
            commutes' := fun n => DFunLike.congr_fun
              (Subsingleton.elim ((algebraMap K F).comp (algebraMap ℤ K))
                (algebraMap ℤ (GeoFld.of F))) n }
      exact ⟨GeoFld.of F, ofPoint (X.map φ x), (ptSpec _).symm ⊥,
        by rw [ptMap_ofPoint, point_map, Subsingleton.elim (primeMap φ _) ⊥]⟩
  obtain ⟨F, h⟩ := this
  obtain ⟨p, e⟩ := Spatial.all (S := S) F
  rw [← e] at h
  obtain ⟨x, t, rfl⟩ := h
  exact ⟨⟨p, x⟩, Pt.loc_eq (S := S) ⟨p, x⟩ t⟩

variable (S) in
lemma map_lift (h : S.Chart f) (p : S.Pt Y) (hp : p.loc ∈ Set.range (ptMap f)) :
    ∃ q : S.Pt X, q.map f = p :=
  S.lift_lft (Spatial.et h).smooth.locallyFinitePresentation.locallyFiniteType p hp

variable (S) in
lemma isOpenMap_ptMap (h : S.Chart f) : IsOpenMap (ptMap f) :=
  let h := (Spatial.et h).smooth
  h.flat.isOpenMap h.locallyFinitePresentation

lemma Pt.near_iff_loc (p : S.Pt X) (s : Set (S.Pt X)) :
    p.Near (fun g => ∀ q, Pt.map q g ∈ s) ↔
      ∃ t ∈ 𝓝 p.loc, Pt.loc ⁻¹' t ⊆ s := by
  constructor
  · rintro ⟨V, g, hg, h, q, rfl⟩
    refine ⟨Set.range (ptMap g), (S.isOpenMap_ptMap hg).isOpen_range.mem_nhds
      ⟨_, (q.loc_map g).symm⟩, ?_⟩
    rintro p hp
    obtain ⟨q, rfl⟩ := S.map_lift hg p hp
    exact h q
  · rintro ⟨t, ht, h⟩
    obtain ⟨u, hu, ho, hp⟩ := mem_nhds_iff.mp ht
    have c := Spatial.chart (S := S) (openImm_onSet ho)
    refine ⟨_, _, c, fun q => h (hu ?_), S.map_lift c p (by rwa [range_ptMap_onSet])⟩
    rw [Pt.loc_map]
    exact Set.ext_iff.mp (range_ptMap_onSet u) _ |>.mp ⟨_, rfl⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site
