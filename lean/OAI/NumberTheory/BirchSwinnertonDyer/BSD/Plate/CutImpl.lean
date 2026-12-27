module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Silent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Mixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.RawPeriod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ToScene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Integral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.LefschetzSmooth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.LefschetzHodge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.FamilyBoundary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Hodge.Tate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GlobF
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Print
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GlobTracks

/-!
# High smooth representatives of functionals
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate.QP.Hom

open Common CategoryTheory AlgebraicGeometry Set
open scoped Common.Analytic

theorem silent_range_iff {R : Type} [CommRing R] {X Y : QP R}
    (j : Y ⟶ X) [IsImmersion j.hom.scheme.left] (r : R →+* ℂ)
    (a : (X.scene r).Form) :
    (X.scene r).Silent (range (j.pt r)) a ↔ (Y.scene r).pull (X.scene r) (j.pt r) a = 0 :=
  ⟨fun h => h.pull_zero (j.hol_pt r).smooth (fun _ => mem_range_self _),
    Stage.Silent.of_pull (j.hol_pt r).smooth (fun _ => j.hom.smoothAt_iff.mpr)⟩

end BSD.Plate.QP.Hom

namespace BSD.Plate.Boundary

open Common CategoryTheory Function Set Filter _root_.Topology Topology
open scoped Common.Analytic

variable {R : Type} [CommRing R] {X : QP R} (D : Boundary X) (r : R →+* ℂ)

abbrev wall (i : D.I) : Set (X.pt r) := {x | (D.cut i).Zero x}

theorem mirrors (s : Finset D.I) :
    (X.scene r).Mirrors (range ((D.cellι s).pt r)) (range (D.wall r)) := by
  intro x hx
  obtain ⟨K,_,k,e,h,-⟩ := D.exists_box x univ_mem
  let active : (i : D.I) → (i ∈ s) → Cut.active D.cut x :=
    fun i hi => ⟨i,(D.range_cellι s x).mp hx i hi⟩
  classical
  let S := range (fun i : s => k (active i i.property))
  let p : (K → ℂ) →ₗ[ℂ] (K → ℂ) := LinearMap.pi (fun j => if j ∈ S then 0 else LinearMap.proj j)
  have po (v j) : p v j = if j ∈ S then 0 else v j := by
    simp only [p, LinearMap.pi_apply]; split <;> rfl
  have hx' : p (e x) ∈ e.target := by
    rw [show p (e x) = e x by rw [h.center, map_zero]]
    exact e.map_source h.mem
  have g := (h.map.hol h.mem).trans (Scene.hol_linear p _)
  refine ⟨_, g.trans (h.map.hol_inv hx'), ?_⟩
  filter_upwards [e.open_source.mem_nhds h.mem, g.continuousAt.eventually
    (e.open_target.mem_nhds hx')] with y hy hy'
  refine ⟨(D.range_cellι s _).mpr (fun i hi => ?_), fun hz => ?_, ?_⟩
  · refine (h.zero_active (e.map_target hy') (active i hi)).mpr ?_
    rw [e.right_inv hy', po, _root_.ite_eq_left]
    exact ⟨⟨i,hi⟩,rfl⟩
  · suffices p (e y) = e y from (congrArg _ this).trans (e.left_inv hy)
    funext j
    rw [po]; split
    · rename_i hj
      obtain ⟨⟨i,hi⟩,rfl⟩ := hj
      exact ((h.zero_active hy _).mp ((D.range_cellι s y).mp hz i hi)).symm
    · rfl
  · rintro _ ⟨i,rfl⟩ hz
    obtain ⟨hi,z⟩ := (h.zero hy i).mp hz
    refine (h.zero (e.map_target hy') i).mpr ⟨hi, ?_⟩
    rw [e.right_inv hy', po, z, ite_self]

theorem wall_eq (i : D.I) : D.wall r i = range ((D.cellι {i}).pt r) :=
  Set.ext (fun x => (D.range_cellι_singleton i x).symm)

theorem isClosed_wall (i : D.I) : IsClosed (D.wall r i) := by
  rw [wall_eq]
  exact ((D.cellι {i}).hom.isClosedEmbedding_app r).isClosed_range

variable [DecidableEq D.I]

abbrev step (i : D.I) (s) : D.cell (insert i s) ⟶ D.cell s :=
  D.ccube.face (Finset.subset_insert ..)

instance (i s) : AlgebraicGeometry.IsClosedImmersion (D.step i s).hom.scheme.left := by
  unfold step; infer_instance

theorem cellι_step (i s y) :
    (D.cellι s).pt r ((D.step i s).pt r y) = (D.cellι (insert i s)).pt r y :=
  congrArg (fun f : D.ccube.X (insert i s) ⟶ X => f.pt r y) (D.face_cellι (Finset.subset_insert i s))

theorem preimage_wall (s i) :
    (D.cellι s).pt r ⁻¹' D.wall r i = range ((D.step i s).pt r) := by
  ext y
  constructor
  · intro h
    obtain ⟨z,e⟩ := (D.range_cellι (insert i s) ((D.cellι s).pt r y)).mpr (by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl|hk
      · exact h
      · exact D.cell_zero hk _)
    exact ⟨z, ((D.cellι s).hom.isClosedEmbedding_app r).injective ((D.cellι_step r i s z).trans e)⟩
  · rintro ⟨z,rfl⟩
    rw [mem_preimage, cellι_step]
    exact D.cell_zero (Finset.mem_insert_self ..) _

abbrev room (s) := (D.cell s).scene r

def cutForm (i : D.I) (s) (a : (D.room r s).Form) :=
  (D.room r (insert i s)).pull (D.room r s) ((D.step i s).pt r) a

omit [DecidableEq D.I] in
def traceForm (s) (a : (X.scene r).Form) :=
  (D.room r s).pull (X.scene r) ((D.cellι s).pt r) a

theorem cut_trace (i s a) :
    D.cutForm r i s (D.traceForm r s a) = D.traceForm r (insert i s) a := by
  refine ((D.step i s).hol_pt r).smooth.pull_pull ((D.cellι s).hol_pt r).smooth a |>.trans ?_
  have e := congrArg (fun f => (D.room r (insert i s)).pull (X.scene r) f a) (funext (D.cellι_step r i s))
  exact e

theorem extend {p : ℤ} (i : D.I) (s : Finset D.I) {a}
    (ga : ∀ y, (D.room r (insert i s)).Good a y)
    (hi : (D.room r (insert i s)).High p a) :
    ∃ b, (∀ x, (D.room r s).Good b x) ∧ (D.room r s).High p b ∧
      D.cutForm r i s b = a ∧
      ∀ k, D.cutForm r k (insert i s) a = 0 → D.cutForm r k s b = 0 := by
  let t := insert i s
  obtain ⟨b,gb,hb,e,m⟩ := (D.mirrors r t).extend ((D.cellι t).hom.isClosedEmbedding_app r)
    ((D.cellι t).hol_pt r) (fun h => (D.cellι t).hom.holAt_iff.mpr h) ga hi
  have hol := (D.cellι s).hol_pt r
  refine ⟨D.traceForm r s b, fun _ => (gb _).pull (hol.smooth _), hb.pull hol,
    (D.cut_trace r i s b).trans e, fun k v => ?_⟩
  rw [cut_trace]
  have hv : (X.scene r).Silent (D.wall r k) b := by
    refine m _ (mem_range_self _) ?_
    rw [preimage_wall]
    exact ((D.step k t).silent_range_iff r a).mpr v
  exact hv.pull_zero ((D.cellι (insert k s)).hol_pt r).smooth
    (fun _ => D.cell_zero (Finset.mem_insert_self ..) _)

end BSD.Plate.Boundary

namespace BSD.Plate.DCube

open CategoryTheory

universe u v

/-- A tracked subcomplex on an extendible cube supplies homogeneous
first-component representatives in that subcomplex. -/
theorem represent_seed
    {C : Type u} [Category.{v} C] {I : Type} [LinearOrder I] [Finite I]
    (P : DCube C I) {T : Theory C} (S : T.Sub)
    (h : P.Extendible S.theory)
    {B : DG} {V : B.Sub} {f : (P.dia.eval T).H.Hom B}
    (g : (S.eval P.dia).Tracks V f)
    {b : B} (hb : b ∈ V) {n} (db : B.Deg n b) :
    ∃ (a : T.obj (P.X ∅)) (va : P.FacesZero T a)
        (ca : (T.obj (P.X ∅)).Cycle a),
      a ∈ S.obj (P.X ∅) ∧ (T.obj (P.X ∅)).Deg n a ∧
      f ((P.dia.eval T).cl _ (P.cycle_seed T va ca)) = b := by
  obtain ⟨x,cx,hx,e⟩ := g.lift hb
  obtain ⟨y,rfl⟩ := (S.mem_eval_iff_range P.dia).mp hx
  obtain ⟨a₀,z,va₀,ca₀,rfl⟩ :=
    h.represent_cycle P _ y ((S.ι.eval P.dia).cycle_of (S.eval_ι_injective _) cx)
  let a := S.ι.app _ a₀
  have va : P.FacesZero T a := fun i =>
    congrArg (fun u : S.theory.obj (P.X (insert i ∅)) => u.val) (va₀ i)
  have ca := (S.ι.app _).cycle ca₀

  have e' : f ((P.dia.eval T).cl _ (P.cycle_seed T va ca)) = b := by
    rw [← e]
    refine congrArg f ((DG.cl_eq _ _).mpr ⟨- S.ι.eval P.dia z, ?_⟩)
    rw [map_neg, (S.ι.eval P.dia).d_apply₀, map_add, eval_seed]
    change - _ = P.seed T a - (P.seed T a + _)
    abel
  have v : P.FacesZero T ((T.obj (P.X ∅)).part n a) :=
    fun i => by rw [DG.Hom.map_part, va i, map_zero]
  refine ⟨_,v,ca.part n,(S.obj _).part_mem a₀.2 n,DG.deg_part ..,?_⟩
  rw [← db.eq, ← e', f.part_apply, sub_zero, DG.part_cl]
  exact congrArg f (DG.cl_congr (P.part_seed T _ _).symm)

end BSD.Plate.DCube

namespace BSD.Plate.SNC

open CategoryTheory Set Common
open scoped Common.Analytic

variable {R : Type} [CommRing R] (K : SNC R) (s : R →+* ℂ)

theorem silent_of_vanishes {a} (ha : (K.X.scene s).Holds a) (va : K.Vanishes s a) :
    (K.X.scene s).Silent (range (K.j.pt s))ᶜ a := by
  have e : (range (K.j.pt s))ᶜ = ⋃ i, K.D.wall s i := by
    ext x
    rw [mem_compl_iff, mem_iUnion, range_pt, K.D.good_iff_cell]
    simp only [K.D.wall_eq, not_forall, not_not]; rfl
  rw [e]
  refine Stage.Silent.iUnion ha.good (K.D.isClosed_wall s) fun i => ?_
  rw [K.D.wall_eq, QP.Hom.silent_range_iff]
  exact va i

variable [LinearOrder K.D.I]

theorem extendible (p : ℤ) :
    (K.ccScene s).Extendible (Glob.F p).theory := by
  intro i u _ a
  obtain ⟨b,gb,hb,e,z⟩ := K.D.extend s (p := p) i u a.1.2 a.2
  exact ⟨⟨⟨b,gb⟩,hb⟩, Subtype.ext (Subtype.ext e), fun k h =>
    Subtype.ext (Subtype.ext (z k (congrArg (fun x => x.val.val) h)))⟩

omit [LinearOrder K.D.I] in
-- Isolate a moderately expensive defeq through strict base change
-- (toSceneBase versus toScene) for comparison with D.globF_tracks_bc.
theorem trackScene (D : Dia (QP R)) (h : ∀ i, (D.X i).Proj) (p : ℤ) :
    ((Glob.F p).eval (D.map (QP.toScene s))).Tracks
      ((D.MH s).F p) (D.map (QP.toScene s ⋙ SceneCat.forget)).globPer :=
  D.globF_tracks_bc s (fun i => (h i).bc s) p

theorem cacheTracks (p : ℤ) :
    ((Glob.F p).eval (K.ccScene s).dia).Tracks ((K.cache.MH s).F p) (K.ccStage s).dia.globPer := by
  exact trackScene s K.cache K.cache_proj p

theorem cacheRepresent {p : ℤ} {x} (hx : x ∈ (K.cache.MH s).F p)
    {n} (dx : ((K.cache.pt s).B ℂ).Deg n x) :
    ∃ (a : (K.X.scene s).Form) (ha : (K.X.scene s).Holds a) (va : K.Vanishes s a),
      (K.X.scene s).High p a ∧ (K.X.scene s).Deg n a ∧
      K.seedPeriod s ha va = x := by
  obtain ⟨a,va,ca,hi,d,e⟩ := (K.ccScene s).represent_seed
    (Glob.F p) (K.extendible s p) (K.cacheTracks s p) hx dx
  exact ⟨_, (K.X.scene s).holds_val ca, (K.ccStage s).vanishes_iff.mpr va,
    hi, (K.X.scene s).dR_deg.mp d, e⟩

end BSD.Plate.SNC

namespace BSD.Plate.SNC

open Common CategoryTheory Set
open scoped Common.Analytic

variable {R : Type} [CommRing R] (K : SNC R) {d : ℕ} (s : R →+* ℂ)

local notation "A" => K.X.scene s
local notation "B" => K.U.scene s
local notation "j" => K.j.pt s
local notation "β" => Sing.Betti (K.U.pt s) ℂ

public theorem cutImpl (h : K.X.Dim d) (n p : ℤ) (L : β →ₗ[ℂ] ℂ)
    (deg : ∀ x, L ((β).part n x) = L x)
    (van : ∀ x ∈ (K.U.MH s).F p, L x = 0) :
    ∃ a : (A).Form, (A).Holds a ∧ (A).Deg (2*d - n : ℤ) a ∧ (A).High (d+1-p : ℤ) a ∧
      (A).Silent (range j)ᶜ a ∧
      ∀ {f : ℝ × K.X.pt s → K.X.pt s},
        (A).tube.Smooth A f → (∀ x, f (0,x) = x) →
        (∀ t, MapsTo (fun x => f (t,x)) (range j)ᶜ (range j)ᶜ) →
        let b := (A).pull A (fun x => f (1,x)) a
        (A).supp b ⊆ range j → ∀ c, (B).Holds c →
        L ((B).period c) = (B).integral ((B).pull A j b * c) := by
  classical
  let : LinearOrder K.D.I := linearOrderOfSTO WellOrderingRel
  have perf := K.pd_perfect s h ℂ
  have bij := LinearMap.IsPerfPair.bijective_left (K.pd s ℂ)
  obtain ⟨x,rfl⟩ := bij.surjective L
  have dx := ((K.pairAt_pd s h ℂ).deg_iff bij.injective (sub_add_cancel _ n) x).mpr deg
  have refl := (K.product_pd h s).reflects_tate (K.cache.MH_good s) (K.U.MH_good s) bij.injective
  have hx : x ∈ (K.cache.MH s).F (d+1-p : ℤ) := by
    apply (refl.f (d+1-p : ℤ) x).mp
    dsimp [Hodge.dual, Hodge.twist]
    rw [show (1 - (d+1-p + -d) : ℤ) = p by ring]
    exact (Submodule.mem_dualAnnihilator _).mpr van
  obtain ⟨a,ha,va,hi,da,rfl⟩ := K.cacheRepresent s hx dx
  have sa := K.silent_of_vanishes s ha va
  refine ⟨a,ha,da,hi,sa,?_⟩
  intro f hf z m b sb c hc
  have hb : (A).Holds b := ha.pull (fun x => ((A).smoothAt_slice 1 x).trans (hf _))
  have vb := K.vanishes_of_supp s sb
  rw [← K.seedPeriod_homotopy s ha sa hb vb hf z m rfl]
  exact K.pd_seedPeriod s h hb sb hc

end BSD.Plate.SNC

end OAI.NumberTheory.BirchSwinnertonDyer
