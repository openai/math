module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Coordinate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Hensel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Sketch.Scheme
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Properties

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LieBaseImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Dim

/-!
# Étale chart at identity
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard
open CategoryTheory AlgebraicGeometry

open BSD.Common

namespace Sketch.Pins

variable {O R S : Type} [CommRing O] [CommRing R] [CommRing S]
variable {n g : ℕ} {M : Sketch O n} (P : M.Pins g)
variable {i : O →+* R} {i' : O →+* S}
variable [IsLocalRing R] [IsLocalRing S]


include P in
lemma smooth_dim : SmoothOfRelativeDimension g M.G.space.scheme.hom :=
  Sch.smooth_dim_of_finrank_tangent fun x => by
    rw [(M.G.tangentLie x).finrank_eq, GS.finrank_lie, P.dim]


section

omit [IsLocalRing R] [IsLocalRing S]

def aim (t : Fin g → R) : Option (Fin g) → R
  | none => 1
  | some j => t j

def target (t : Fin g → R) : PS.Point (Option (Fin g)) R :=
  .mkPts (aim t) <| (Ideal.eq_top_iff_one _).mpr <| Ideal.subset_span ⟨none,rfl⟩

lemma coords_target (t : Fin g → R) : (target t).Coords (aim t) :=
  PS.Point.coords_mkPts ..

lemma map_target (t : Fin g → R) (p : R →+* S) :
    (target t).map p = target (p ∘ t) := by
  have := (coords_target t).map p
  rw [show (fun j => p (aim t j)) = aim (p ∘ t) by funext j; cases j; exact map_one _; rfl] at this
  exact this.unique (coords_target _)

lemma target_inj : Function.Injective (@target R _ g) := by
  intro t t' eq
  have h := coords_target t
  rw [eq] at h
  ext j
  simpa [aim] using h.cross (coords_target t') (some j) none

end


variable {x y : M.G.pt i}

lemma hit (hx : P.Here x) :
    P.project.app i (x + P.atPt i P.first) = target (P.coord x) := by
  obtain ⟨a,ha⟩ := M.exists_coords (x + P.atPt i P.first)
  have h := P.coords_project ha
  have u := ha.frame_iff.mp hx
  have c := (h.inChart_iff none).mpr u
  symm
  apply (coords_target _).unique
  refine (c.coords_iff _ rfl).mpr ?_
  funext k
  match k with
  | none => exact c.self
  | some j =>
    apply u.mul_right_cancel
    rw [aim,coord,ratio_mul hx ha]
    simpa only [c.self, one_mul] using c.coords.cross h (some j) none

lemma hit_iff (t : Fin g → R) :
    P.project.app i (x + P.atPt i P.first) = target t ↔
    P.Here x ∧ P.coord x = t := by
  refine ⟨fun e => ?_, by rintro ⟨hx,rfl⟩; exact P.hit hx⟩
  obtain ⟨a,ha⟩ := M.exists_coords (x + P.atPt i P.first)
  have h := P.coords_project ha
  rw [e] at h
  have hx := ha.frame_iff.mpr <| (h.inChart_iff none).mp <|
    ((coords_target t).inChart_iff none).mpr isUnit_one
  exact ⟨hx,target_inj ((P.hit hx).symm.trans e)⟩


lemma hit_zero_iff :
    P.project.app i x = target 0 ↔ ∃ j, x = P.atPt i j := by
  rw [← sub_add_cancel x (P.atPt i P.first), hit_iff, here_coord_zero_iff]

open SplitSq

lemma tangent_inj (j : Fin P.r) :
    Function.Injective (P.project.tangent (P.atPt i j)) := by
  rw [injective_iff_map_eq_zero]
  intro v h
  have : IsLocalHom (proj R R) := ⟨fun _ => TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr⟩
  have := (proj R R).domain_isLocalRing
  have z : (0 : M.G.space.Tangent (P.atPt i j)).val = P.atPt _ j :=
    P.map_atPt _ rfl _
  rw [← map_zero (P.project.tangent _)] at h
  have e := congrArg Sch.Split.val h
  rw [P.project.tangent_val,P.project.tangent_val,z,P.hit_zero_iff.mpr ⟨_,rfl⟩] at e
  obtain ⟨k,hk⟩ := P.hit_zero_iff.mp e
  have : k = j := by
    apply P.sep i
    change P.atPt i k = _
    rw [← P.map_atPt (i' := i) (i := (incl R R).comp i) (proj R R) rfl, ← hk]
    exact v.reduce
  subst k
  exact Sch.Split.ext (hk.trans z.symm)


lemma tangentLocus_at (i : O →+* R) (j : Fin P.r) :
    P.project.tangentLocus.contains (P.atPt i j) := by
  have := P.smooth_dim
  have : SmoothOfRelativeDimension g (PS O (Option (Fin g))).scheme.hom := by
    simpa [Nat.card_eq_fintype_card] using PS.smoothOfRelativeDimension O (Option (Fin g))
  rw [← Sch.OpenSub.contains_map_local_iff _ _ (IsLocalRing.residue R) rfl]
  change P.project.tangentLocus.contains (M.G.map _ _ _)
  rw [map_atPt,P.project.tangentLocus_contains, ← P.project.injective_tangent_iff_bijective g]
  exact P.tangent_inj j


/-- Good center for lifting. -/
structure Good (x : M.G.pt i) : Prop where
  here : P.Here x
  et : P.project.tangentLocus.contains (x + P.atPt i P.first)

lemma good_zero (i : O →+* R) : P.Good (0 : M.G.pt i) :=
  ⟨P.here_zero i, by rw [zero_add]; exact P.tangentLocus_at i _⟩

variable {P}

omit [IsLocalRing R] [IsLocalRing S] in
lemma Good.map (hx : P.Good x) (p : R →+* S) (h : p.comp i = i') :
    P.Good (M.G.map p h x) := by
  refine ⟨hx.here.map p h,?_⟩
  rw [← P.map_atPt p h,← map_add]
  exact P.project.tangentLocus.contains_map hx.et p h


variable (p : R →+* S) [IsLocalHom p] (h : p.comp i = i')

omit [IsLocalRing S] in
lemma here_map_iff :
    P.Here (M.G.map p h x) ↔ P.Here x := by
  subst i'
  rw [Here,Here, ← P.map_atPt p rfl, ← map_add]
  exact frame_map_iff p rfl

lemma good_map_iff :
    P.Good (M.G.map p h x) ↔ P.Good x := by
  refine ⟨fun hx => ⟨(here_map_iff p h).mp hx.here,?_⟩, fun hx => hx.map p h⟩
  rw [← Sch.OpenSub.contains_map_local_iff _ _ p h]
  change P.project.tangentLocus.contains (M.G.map p h _)
  rw [map_add,map_atPt]
  exact hx.et


lemma Good.unique (good : P.Good (M.G.map p h x)) (e : M.G.map p h x = M.G.map p h y)
    (t : P.coord x = P.coord y) : x = y := by
  have hx := (good_map_iff p h).mp good
  have hy := (good_map_iff p h).mp (e ▸ good)
  apply add_right_cancel (b := P.atPt i P.first)
  refine uniqueLift_locus h P.project _ _ hx.et ?_ ?_
  · change M.G.map p h _ = M.G.map p h _
    rw [map_add,map_add,e]
  · rw [P.hit hx.here,P.hit hy.here,t]


lemma inj_zero_impl
    (hx : M.G.map p h x = 0) (hy : M.G.map p h y = 0)
    (t : P.coord x = P.coord y) : x = y :=
  Good.unique p h (by rw [hx]; exact P.good_zero i') (hx.trans hy.symm) t

lemma Good.lift (H : HenselMap p) {z : M.G.pt i'} (hz : P.Good z)
    (t : Fin g → R) (ht : ∀ j, p (t j) = P.coord z j) :
    ∃ x, M.G.map p h x = z ∧ P.Here x ∧ P.coord x = t := by
  have patch : P.project.app i' (z + P.atPt i' P.first) = (target t).map p := by
    rw [P.hit hz.here,map_target,show p ∘ t = _ from funext ht]
  obtain ⟨y,e,hity⟩ := H.lift_locus h P.project _ (target t) hz.et patch
  change M.G.pt i at y
  change M.G.map p h y = _ at e
  refine ⟨y - P.atPt i P.first,?_,?_⟩
  · rw [map_sub,map_atPt,e,add_sub_cancel_right]
  · rw [← hit_iff,sub_add_cancel]
    exact hity


open MvPowerSeries


omit [IsLocalRing R] in
lemma henselCC {σ : Type} [Finite σ] :
    HenselMap (constantCoeff : MvPowerSeries σ R →+* R) := by
  have : HenselianRing (MvPowerSeries σ R) (RingHom.ker constantCoeff) := by
    rw [← aug_eq_ker]
    infer_instance
  exact HenselMap.of_henselian _ fun r => ⟨C r,by simp⟩

lemma exists_delta_impl (P : M.Pins g) (i : O →+* R) :
    ∃ y, P.IsDelta i y := by
  obtain ⟨x,e,hx,t⟩ := Good.lift (i := C.comp i) constantCoeff (by ext; simp)
    henselCC (P.good_zero i) (X (R := R)) (by simp [coord_zero])
  exact ⟨x,hx,t,e⟩

end Sketch.Pins
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard
