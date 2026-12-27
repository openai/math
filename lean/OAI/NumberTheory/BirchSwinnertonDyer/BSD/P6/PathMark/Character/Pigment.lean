module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character.Lariat.Lariat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Incidence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BundleIso
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Disjoint

/-!
Extending the character by components and affine-space bundles.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

open BSD.Plate

namespace BSD.P6.PathMark.Character

open Dia AlgebraicGeometry BSD.Common Sch Function _root_.Topology Topology Set

variable {S T U : QP ℚ} {d e : ℤ}

namespace Parts

abbrev Labels (S : QP ℚ) := ConnectedComponents S.space.scheme.left

abbrev slice (i : Labels S) : Set S.space.scheme.left :=
  ConnectedComponents.mk ⁻¹' {i}

theorem slice_mk (x : S.space.scheme.left) :
    slice (S:=S) (ConnectedComponents.mk x) = connectedComponent x := by
  ext y
  rw [slice,mem_preimage,mem_singleton_iff,ConnectedComponents.coe_eq_coe]
  exact ⟨fun h => h ▸ mem_connectedComponent,
    fun h => (connectedComponent_eq h).symm⟩

variable (i : Labels S)

theorem clopen : IsClopen (slice i) := by
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe i
  rw [slice_mk]
  exact SmoothIntegral.clopen_component x

theorem connected : _root_.IsConnected (slice i) := by
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe i
  rw [slice_mk]
  exact isConnected_connectedComponent

local instance labelsFinite : Fintype (Labels S) := by
  have : DiscreteTopology (Labels S) :=
    discreteTopology_iff_isOpen_singleton.mpr (fun j =>
      ConnectedComponents.isQuotientMap_coe.isOpen_preimage.mp (clopen j).isOpen)
  have : Finite (Labels S) := finite_of_compact_of_discrete
  exact Fintype.ofFinite _


def window : S.space.OpenSub :=
  OpenSub.ofOpens ⟨_,(clopen i).isOpen⟩

theorem opens_window : ((window i).opens : Set S.space.scheme.left) = slice i := by
  rw [window,OpenSub.opens_ofOpens]; rfl

theorem range_window : range (window i).ι.scheme.left = slice i := by
  rw [OpenSub.range_ι,opens_window]

local instance : IsClosedImmersion (window i).ι.scheme.left :=
  ⟨⟨(window i).ι.scheme.left.isOpenEmbedding.isEmbedding,
    (range_window i).symm ▸ (clopen i).isClosed⟩⟩

abbrev room := S.onOpen (window i) (by infer_instance)

abbrev enter : room i ⟶ S := ⟨(window i).ι⟩

local instance room_connected : ConnectedSpace (room i).space.scheme.left :=
  (window i).ι.scheme.left.isOpenEmbedding.isEmbedding.toHomeomorph.connectedSpace_iff.mpr
    (isConnected_iff_connectedSpace.mp (by rw [range_window]; exact connected i))

local instance room_affine [IsAffine S.space.scheme.left] :
    IsAffine (room i).space.scheme.left :=
  isAffine_of_isAffineHom (window i).ι.scheme.left

theorem through [ConnectedSpace T.space.scheme.left] (u : T ⟶ S) :
    ∃ (j : Labels S) (g : T ⟶ room j), g ≫ enter j = u := by
  let f := u.hom.scheme.left
  let x := f Classical.ofNonempty
  let j : Labels S := ConnectedComponents.mk x
  have h : range f ⊆ slice j := by
    rw [show j = ConnectedComponents.mk x from rfl, slice_mk]
    exact (isPreconnected_range f.continuous).subset_connectedComponent ⟨_,rfl⟩
  refine ⟨j,⟨(window j).lift u.hom ?_⟩,rfl⟩
  intro A _ a y
  rw [OpenSub.contains_iff,probe_app,opens_window]
  rintro _ ⟨p,rfl⟩
  exact h ⟨_,rfl⟩

theorem point (x : S.pt archQ) :
    x ∈ range ((enter i).pt archQ) ↔
      ConnectedComponents.mk (S.space.support x) = i := by
  refine ((window i).range_ι_app _).trans ?_
  rw [OpenSub.contains_local, ← SetLike.mem_coe, opens_window]; rfl

theorem rooms_partition (S : QP ℚ) :
    Sing.PathPartition (fun i : Labels S => ⇑((enter i).pt archQ)) := by
  refine .of_open (fun i => (window i).ι.isOpenEmbedding_app archQ) ?_ ?_
  · intro i j h
    exact Set.disjoint_left.mpr (fun _ a b =>
      h (((point i _).mp a).symm.trans ((point j _).mp b)))
  exact eq_univ_of_forall (fun x => mem_iUnion.mpr ⟨_,(point _ x).mpr rfl⟩)

theorem rooms_pb (S : QP ℚ) :
    ∃ p, M.PB p (fun i : Labels S => M.of (enter i)) ∧
      ∀ i, (p i).Pure 0 0 := by
  refine M.pb_dual _ (fun _ => 0) (fun _ => 0) (fun _ => M.pure_of _) ?_
  simp_rw [M.pull_of]
  exact (rooms_partition S).b_bijective_finite (M:=ℚ)

end Parts

attribute [local instance] Parts.room_connected Parts.room_affine Parts.labelsFinite

/-- Character property tested on all connected affines. -/
def Cast (x : VB.K S d) (y : M (of S) M.point) : Prop :=
  ∀ (T : QP ℚ) [IsAffine T.space.scheme.left] [ConnectedSpace T.space.scheme.left]
    (v : T ⟶ S), M.of v ≫ᵐ y = hue (VB.K.pull v x)

namespace Cast

variable {x : VB.K S d} {y y' : M (of S) M.point}

theorem pull (h : Cast x y) (u : T ⟶ S) :
    Cast (VB.K.pull u x) (M.of u ≫ᵐ y) := by
  intro U _ _ v
  rw [VB.K.pull_pull,← h,M.of_comp,M.assoc]

theorem cast_hue [IsAffine S.space.scheme.left] [ConnectedSpace S.space.scheme.left]
    (x : VB.K S d) : Cast x (hue x) :=
  fun _ _ _ v => (hue_pull v x).symm


open Parts

section
variable [IsAffine S.space.scheme.left]

theorem uniq_affine (h : Cast x y) (k : Cast x y') : y = y' := by
  obtain ⟨_,p,_⟩ := rooms_pb S
  exact p.ext (fun i => (h _ (enter i)).trans (k _ _).symm)

theorem exists_affine (x : VB.K S d) : ∃ y, Cast x y ∧ y.KDeg d := by
  obtain ⟨p,pb,hp⟩ := rooms_pb S
  refine ⟨∑ i, p i ≫ᵐ hue (VB.K.pull (enter i) x), ?_,?_⟩
  · intro T _ _ u
    obtain ⟨i,g,rfl⟩ := through u
    rw [M.of_comp,M.assoc,pb.desc,← hue_pull,VB.K.pull_pull]
  · exact M.Deg.sum (fun i _ => ((hp i).kDeg.comp (hue_deg _)).rez (zero_add _))

end

theorem aff_iso {n : ℕ} {u : T ⟶ S}
    (h : QP.LocallyProd u (QP.affine ℚ (Fin n))) : (M.of u).IsIso :=
  (M.iso_of_iff u).mpr (h.bijective_affine archQ ℚ)

theorem uniq (h : Cast x y) (k : Cast x y') : y = y' := by
  obtain ⟨_,_,u,_,b⟩ := S.jouanolou
  exact (aff_iso b).epi ((h.pull u).uniq_affine (k.pull u))

theorem reflect {n : ℕ} {u : T ⟶ S}
    (b : QP.LocallyProd u (QP.affine ℚ (Fin n)))
    (h : Cast (VB.K.pull u x) (M.of u ≫ᵐ y)) :
    Cast x y := by
  intro U _ _ v
  obtain ⟨W,p,q,c⟩ : ∃ (W : QP ℚ) (p : W ⟶ T) (q : W ⟶ U), QP.PB p q u v :=
    ⟨_,_,_,QP.fiberSquare (QP.fiberSmooth u v b.smooth)⟩
  apply (aff_iso (b.pb c)).epi
  refine uniq ?_ ((cast_hue _).pull q)
  rw [VB.K.pull_pull,← M.assoc,← M.of_comp, ← c.comm,
    M.of_comp,M.assoc,← VB.K.pull_pull]
  exact h.pull p

theorem exists_deg (x : VB.K S d) : ∃ y, Cast x y ∧ y.KDeg d := by
  obtain ⟨_,_,u,_,b⟩ := S.jouanolou
  obtain ⟨z,h,k⟩ := exists_affine (VB.K.pull u x)
  refine ⟨(M.of u).inv ≫ᵐ z, reflect b ?_,
    ((M.pure_of u).inv.kDeg.comp k).rez (zero_add _)⟩
  rwa [(aff_iso b).cancel_hom_inv]

end Cast

theorem tinted_all :
    ∃ f : VB.K S d →ₗ[ℚ] M (of S) M.point, ∀ x, Cast x (f x) ∧ (f x).KDeg d := by
  choose f h k using fun x : VB.K S d => Cast.exists_deg x
  exact ⟨⟨⟨f,fun x y => (h _).uniq fun _ _ _ u => by
            rw [M.comp_add,h x _ u,h y _ u,map_add,map_add]⟩,
          fun r x => (h _).uniq fun _ _ _ u => by
            rw [M.comp_smul,h x _ u,map_smul,map_smul]; rfl⟩,
    fun x => ⟨h x,k x⟩⟩

/-- Character on K of a general variety. -/
def pigment : VB.K S d →ₗ[ℚ] M (of S) M.point :=
  tinted_all.choose

theorem pigment_cast (x : VB.K S d) : Cast x (pigment x) :=
  (tinted_all.choose_spec x).1

theorem pigment_kDeg (x : VB.K S d) : (pigment x).KDeg d :=
  (tinted_all.choose_spec x).2

theorem pigment_pull (u : T ⟶ S) (x : VB.K S d) :
    pigment (VB.K.pull u x) = M.of u ≫ᵐ pigment x :=
  (pigment_cast _).uniq ((pigment_cast x).pull u)

theorem pigment_unit (S : QP ℚ) : pigment (VB.K.obj (VB.one S)) = M.top S := by
  apply (pigment_cast _).uniq
  intro T _ _ v
  rw [VB.K.pull_obj,M.of_top]
  exact hue_unit.symm

theorem pigment_mul {f} (h : d+e=f) (x : VB.K S d) (y : VB.K S e) :
    pigment (VB.K.mul h x y) = (pigment x).cup (pigment y) := by
  apply (pigment_cast _).uniq
  intro T _ _ v
  rw [VB.K.pull_mul,hue_mul,M.of_cup,pigment_cast x _ v,pigment_cast y _ v]

theorem pigment_hue [IsAffine S.space.scheme.left] [ConnectedSpace S.space.scheme.left]
    (x : VB.K S d) : pigment x = hue x :=
  (pigment_cast x).uniq (Cast.cast_hue x)

open scoped BSD.Common.Analytic in
theorem pigment_gm :
    ((pigment (VB.K.loop VB.gm)).wt 1).eval = -(QP.gmMark archQ).winding ℚ := by
  have := Lariat.connected
  rw [pigment_hue,Lariat.loop_wt]
  exact Lariat.detect


open Paint

/-- Constant-rank bundle. -/
theorem pigment_obj {V : VB S} {r} (g : V.Rank r) :
    pigment (VB.K.obj V) = (chiStaff r).single g ≫ᵐ M.top S := by
  apply (pigment_cast _).uniq
  intro T _ _ v
  let L := V.pull v
  rw [((chiStaff r).single_of (g.pull v) g v (.refl _)).after,M.of_top,VB.K.pull_obj,
    VB.K.obj,Aces.vertex,hue_red]
  change _ = tint (spot L - spot _)
  rw [map_sub,tint_nil,sub_zero]
  have h : (banquet L).Rank r := fun _ => g.pull v
  have e := tint_unzip h (spot .seat)
  rw [run_spot,VRep.Rank.dress_spot] at e
  exact e.symm

theorem pigment_line {L : VB S} (l : L.Rank 1) :
    (pigment (VB.K.obj L)).wt 1 = l.first := by
  rw [pigment_obj l,(M.pure_top S).weight.wt_pre₀]
  exact congrArg (· ≫ᵐ M.top S) (Split.chi_wt_one (l.fixed (Discrete Unit)) click)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character
