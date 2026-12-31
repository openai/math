module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge.Relay
public import OAI.NumberTheory.Langlands.AG.QC.Sec.Functions
import OAI.NumberTheory.Langlands.AG.Space.Gamma
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge.Find
import OAI.NumberTheory.Langlands.AG.ClosedReduced
import OAI.NumberTheory.Langlands.AG.MorphismsRed
import OAI.NumberTheory.Langlands.AG.IntegralChart
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Reduced
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Returning to a proper model by graph closure
-/

public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge

open Riemann CategoryTheory NumberTheory.Langlands.AG Space

variable {R Ω : Type} [CommRing R] [Field Ω] {x : R →+* Ω} {U V : Spc}

open QC

@[expose]
def read (t : spec Ω ⟶ U) : (unit U).Sec →+* Ω :=
  (Sec.evalAlgHom (t.app (𝟙 _))).toRingHom

@[expose]
def zone (t : spec Ω ⟶ U) := (read t).range

@[expose]
def Visits (Y : Model x) (s : Finset Ω) :=
  ∀ (F : GeoFld) (t : spec F ⟶ Y.U),
    ∃ N : zariski.Nhd Y.t, (∃ v, v ≫ N.u = t) ∧ Faces (zone N.t) ⟨s⟩

/-- Input supplied by the projective line. -/
@[expose]
def Graphs (x : R →+* Ω) := ∀ a : Ω, ∃ Y : Model x, Visits Y {a}

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge

end

end

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge

open Riemann CategoryTheory NumberTheory.Langlands.AG Space QC

variable {R Ω : Type} [CommRing R] [Field Ω] {x : R →+* Ω} {U V : Spc}

structure Tight (t : spec Ω ⟶ U) : Prop where
  red : Reduced U
  dense : DenseRange (ptMap t)

variable {t : spec Ω ⟶ U} {t' : spec Ω ⟶ V}

lemma lift_dense {i : U ⟶ V} (h : Topology.IsInducing (ptMap i))
    (e : t ≫ i = t')
    (hs : Set.range (ptMap i) ⊆ closure (Set.range (ptMap t'))) :
    DenseRange (ptMap t) := by
  intro p
  rw [h.closure_eq_preimage_closure_image,← Set.range_comp]
  have eq : ptMap i ∘ ptMap t = ptMap t' := by rw [← e]; ext; rw [ptMap_comp]; rfl
  rw [eq]
  exact hs (Set.mem_range_self p)

lemma Tight.ofOpen (h : Tight t') {i : U ⟶ V} (a : OpenImm i) (e : t ≫ i = t') :
    Tight t :=
  ⟨OpenImm.reduced a h.red,
   lift_dense a.pt.isInducing e (fun p _ ↦ h.dense p)⟩

lemma tighten [Concrete] (Y : Model x) :
    ∃ Z : Model x, Nonempty (Y ⟶ Z) ∧ Tight Z.t := by
  have := model_scheme Y
  let S := closure (Set.range (ptMap Y.t))
  let W := Y.U.red S
  have h : ClosedImm W.ι := closedImm_red isClosed_closure
  have f : FiniteMap W.ι := ⟨h.affine, fun _ _ _ _ _ sq ↦
    RingHom.Finite.of_surjective _ (h.ring sq)⟩
  obtain ⟨g,e⟩ := (reduced_spec _).exists_red_lift Y.t subset_closure
  let n : properSite.Nhd Y.t := ⟨_,_,properChart f.proper,g,e⟩
  exact ⟨Y.refine n,⟨Y.refineHom n⟩,reduced_red S,
    lift_dense h.pt.isInducing e (range_red _).le⟩

lemma zone_mem (g : U ⟶ spec R) (e : t ≫ g = sp x) : x.range ≤ zone t := by
  rintro _ ⟨r,rfl⟩
  exact ⟨readFunctions g r,
    congrArg (fun f ↦ (CommAlgCat.Hom.hom (f.app (𝟙 _))) r) e⟩

lemma zone_le (f : U ⟶ V) (e : t ≫ f = t') : zone t' ≤ zone t := by
  subst t'
  rintro _ ⟨s,rfl⟩
  exact ⟨Sec.pullAlgHom f s,rfl⟩

lemma Tight.ext (h : Tight t) {g i : U ⟶ spec R}
    (e : t ≫ g = t ≫ i) : g = i :=
  (QcSepScheme.sep _).ext_dense h.red rfl t h.dense e

def write (f : R →+* (unit U).Sec) : U ⟶ spec R :=
  writeFunctions ⟨f, DFunLike.congr_fun
    (show f.comp _ = _ from Subsingleton.elim _ _)⟩

lemma point_write (f : R →+* (unit U).Sec) :
    t ≫ write f = sp ((read t).comp f) :=
  ext_spec rfl

open Polynomial in
lemma Tight.inj (h : Tight t) : Function.Injective (read t) := by
  intro a b e
  let φ (z : (unit U).Sec) : Polynomial ℤ →+* (unit U).Sec :=
    (aeval z).toRingHom
  have k (z) : φ z X = z := aeval_X z
  have eq : write (φ a) = write (φ b) := by
    apply h.ext
    rw [point_write,point_write]
    refine congrArg sp (Polynomial.ringHom_ext
      (DFunLike.congr_fun (show ((read t).comp (φ a)).comp C =
        ((read t).comp (φ b)).comp C from Subsingleton.elim _ _)) ?_)
    simpa only [RingHom.comp_apply,k]
  rw [← k a,← k b]
  exact congrArg (fun g ↦ readFunctions g X) eq

lemma Tight.write (h : Tight t) {r : Subring Ω} (D : Patch r) (l : D.val ≤ zone t) :
    ∃ f, t ≫ f = pt D := by
  let e := RingEquiv.ofBijective (read t).rangeRestrict
    ⟨fun _ _ ha ↦ h.inj (congrArg Subtype.val ha), RingHom.rangeRestrict_surjective _⟩
  let g := e.symm.toRingHom.comp (Subring.inclusion l)
  have e' : (read t).comp g = D.val.subtype :=
    RingHom.ext fun z ↦ congrArg Subtype.val
      (e.apply_symm_apply (Subring.inclusion l z))
  exact ⟨Bridge.write g, by rw [point_write,e']⟩

variable {Y Z : Model x} {s : Finset Ω}

lemma faces_mono {A B : Subring Ω} (l : A ≤ B) {s} (h : Faces A s) :
    Faces B s :=
  fun a m ↦ (h a m).imp (fun e ↦ l e) (fun e ↦ l e)

lemma Visits.refine (h : Visits Y s) (f : Y ⟶ Z) :
    Visits Z s := by
  intro F g
  obtain ⟨M,⟨w,e⟩,m⟩ := h F (g ≫ f.map)
  refine ⟨M.pull f.map _ f.under, ⟨pb.lift g w e.symm,rfl⟩, ?_⟩
  exact faces_mono (zone_le (pb.snd f.map M.u) rfl) m

lemma Visits.insert (h : Visits Y s) {a : Ω} (ha : Visits Y {a})
    [DecidableEq Ω] : Visits Y (insert a s) := by
  intro F g
  obtain ⟨M,⟨w,e⟩,m⟩ := h F g
  obtain ⟨N,⟨u,k⟩,n⟩ := ha F g
  let P := M.refine (N.pull M.u _ M.w)
  refine ⟨P, ⟨pb.lift w u (e.trans k.symm), e⟩, ?_⟩
  intro b hb
  rcases Finset.mem_insert.mp hb with rfl|hb
  · exact faces_mono (zone_le (t := P.t) (t' := N.t) (pb.snd M.u N.u) rfl) n _ (Finset.mem_singleton.mpr rfl)
  · exact faces_mono (zone_le (t := P.t) (t' := M.t) (pb.fst M.u N.u) rfl) m _ hb

lemma visits (h : Graphs x) (Y : Model x) (s : Finset Ω) :
    ∃ Z, Nonempty (Y ⟶ Z) ∧ Visits Z s := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨Y,⟨𝟙 _⟩,fun _ g ↦
      ⟨.self _ _,⟨g,rfl⟩,fun a m ↦ False.elim (Finset.notMem_empty a m)⟩⟩
  | @insert a _ _ ih =>
    obtain ⟨A,⟨i⟩,p⟩ := ih
    obtain ⟨B,q⟩ := h a
    obtain ⟨Z,f,g,_⟩ := IsFilteredOrEmpty.cocone_objs A B
    exact ⟨Z,⟨i ≫ f⟩,(p.refine f).insert (q.refine g)⟩

variable [Concrete]

lemma sends_back (e : Y ⟶ Z) (h : Tight Z.t)
    {s : Cut Ω} (v : Visits Z s.down)
    (L : Listens x Y s) : Nonempty (Return L) := by
  classical
  let P : Family Z.U :=
    ⟨{ N : zariski.Nhd Z.t // Faces (zone N.t) s }, fun i ↦ i.val.U, fun i ↦ i.val.u⟩
  have c : P.Cover zariski := by
    refine ⟨fun i ↦ i.val.chart,fun F t ↦ ?_⟩
    obtain ⟨N,j,m⟩ := v F t
    exact ⟨⟨N,m⟩,j⟩
  let l (i : P.I) : Sign s :=
    fun a ↦ decide (a.val ∈ zone i.val.t)
  have gen (i : P.I) (a) : tilted s (l i) a ∈ zone i.val.t := by
    simp only [tilted,l,decide_eq_true_eq]
    split
    · assumption
    · exact (i.property a.val a.property).resolve_left (by assumption)
  let p {n} (w : P.Word n) :=
    P.lift w Z.t (fun j ↦ (w j).val.t) (fun j ↦ (w j).val.w)
  have tight {n} (w : P.Word n) : Tight (p w) :=
    h.ofOpen (Concrete.zar (c.base w)) rfl
  let D {n} (w : P.Word n) := tile x.range (label l w)
  have subZ {n} (w : P.Word n) : (D w).val ≤ zone (p w) := by
    have b : x.range ≤ zone (p w) := zone_mem (P.base w ≫ Z.u) Z.w
    refine Deck.join_le b (fun j ↦ adj_le b ?_)
    rintro _ ⟨a,rfl⟩
    exact zone_le (t := p w) (t' := (w j).val.t) (P.π w j) rfl (gen _ _)
  choose f hf using fun {n} (w : P.Word n) ↦ (tight w).write _ (subZ w)
  have over {n} (w : P.Word n) : f w ≫ place x _ = P.base w ≫ Z.u :=
    (tight w).ext (by rw [← Category.assoc,hf]; exact Z.w.symm)
  refine ⟨Z,e,P,c,l,f,over,?_,?_⟩
  · intro m n w α
    apply (tight w).ext
    exact (hf (fun j ↦ w (α j))).trans (congrArg (· ≫ sub
      (tile_take x.range (label l w) α)) (hf w).symm)
  · intro w
    refine (Concrete.proper Y.chart).separated.ext_dense (tight w).red
      ?_ _ (tight w).dense ?_
    · rw [Category.assoc,Category.assoc,(L _).over,e.over]
      exact over w
    · rw [← Category.assoc,hf]
      exact (L (label l w)).under.trans e.under.symm

public lemma reaches (g : Graphs x) : Reach x where
  unique := unique
  finds := finds
  refine Y {s} L := by
    obtain ⟨Z,⟨e⟩,v⟩ := visits g Y s.down
    obtain ⟨T,⟨i⟩,h⟩ := tighten Z
    exact sends_back (e ≫ i) h (v.refine i) L

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge
