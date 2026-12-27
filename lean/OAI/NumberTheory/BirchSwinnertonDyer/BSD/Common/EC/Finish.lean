module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Descent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ripple.Pour
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Trips.Slice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RippleTrack
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Dazzle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Hodge.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Cup
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteFiber

/-! # Reelability -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open CategoryTheory AlgebraicGeometry Plate QP Function
open TopologicalSpace

private lemma blockers {K : Type} [Field K] [IsAlgClosed K] (X : QP K)
    [AlgebraicGeometry.IsIntegral X.space.scheme.left] (dim : X.Dim 1)
    (U : Set X.space.scheme.left) (op : IsOpen U) (ne : U.Nonempty) :
    ∃ S : Set (X.space.pt (.id K)), S.Finite ∧ Uᶜ ⊆ X.space.support '' S := by
  obtain ⟨D,hD,cl,irr,cvr⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible
    op.isClosed_compl
  have kr : topologicalKrullDim X.space.scheme.left ≤ 1 := by
    rw [X.space.topologicalKrullDim_eq 1]
    norm_num
  let : OrderTop (IrreducibleCloseds X.space.scheme.left) :=
    { top := ⟨Set.univ,IrreducibleSpace.isIrreducible_univ _,isClosed_univ⟩
      le_top := fun _ => Set.subset_univ _ }
  have := LocallyOfFiniteType.jacobsonSpace X.space.scheme.hom
  have tiny (d : D) : ∃ x : X.space.pt (.id K), d.val ⊆ {X.space.support x} := by
    let I : IrreducibleCloseds X.space.scheme.left :=
      ⟨d.val,irr _ d.property,cl _ d.property⟩
    have mn : IsMin I := by
      apply Order.krullDim_le_one_iff_forall_isMin.mp kr
      intro h
      obtain ⟨y,hy⟩ := ne
      have : y ∈ I := h.symm ▸ Set.mem_univ y
      exact (show y ∈ Uᶜ from cvr.symm ▸ Set.mem_sUnion.mpr ⟨_,d.property,this⟩) hy
    obtain ⟨p,hp,hc⟩ := nonempty_inter_closedPoints I.isIrreducible.nonempty
      I.isClosed.isLocallyClosed
    let T : IrreducibleCloseds X.space.scheme.left :=
      ⟨_,isIrreducible_singleton,hc⟩
    obtain ⟨x,hx⟩ := (Sch.range_support (X:=X.space)).symm.subset hc
    exact ⟨x,hx.symm ▸ (show I ≤ T from mn (Set.singleton_subset_iff.mpr hp))⟩
  choose f hf using tiny
  have := hD.to_subtype
  refine ⟨Set.range f,Set.finite_range _, fun y hy => ?_⟩
  rw [cvr] at hy
  obtain ⟨d,hd,h⟩ := hy
  exact ⟨_,Set.mem_range_self _,(Set.mem_singleton_iff.mp (hf ⟨d,hd⟩ h)).symm⟩

private lemma lift {R : Type} [CommRing R] {X Y Z : QP R} (i : Z ⟶ Y) (f : X ⟶ Y)
    (op : IsOpenImmersion i.hom.scheme.left)
    (h : Set.range f.hom.scheme.left ⊆ Set.range i.hom.scheme.left) :
    ∃ g, g ≫ i = f := by
  obtain ⟨g,k⟩ := Trips.Probe.open_lift _ _ op h
  exact ⟨⟨g⟩, QP.hom_ext k⟩

variable (E : EC ℚ)

local notation "a" => algebraMap ℚ Qbar
local notation "Y" => E.still a

private lemma select (Z : QP Qbar) (j : Z ⟶ Y)
    (op : IsOpenImmersion j.hom.scheme.left)
    (ne : Nonempty Z.space.scheme.left) :
    ∃ (I : Type) (_ : Finite I) (_ : Nonempty I)
      (N : Notches Y I) (g : N.gap Set.univ ⟶ Z), g ≫ j = N.into Set.univ := by
  have := E.still_integral a
  obtain ⟨S,fin,cvr⟩ := blockers Y (E.still_dim _) _
    j.hom.scheme.left.isOpenEmbedding.isOpen_range (Set.range_nonempty _)
  let W : Set E.Dot := insert 0 S
  have wn : W.Nonempty := Set.insert_nonempty _ _
  have ww : W.Finite := fin.insert _
  obtain ⟨x,hx⟩ := ww.exists_notMem
  let p : Option W → E.Dot := fun s => s.elim x Subtype.val
  have hp : Injective p := by
    rintro (_|i) (_|k) e
    · rfl
    · exact (hx ((show k.val = x from e.symm) ▸ k.property)).elim
    · exact (hx ((show i.val = x from e) ▸ i.property)).elim
    · exact congrArg some (Subtype.ext e)
  let N := E.place p hp
  have := ww.to_subtype
  refine ⟨_,this,wn.to_subtype,N,lift j _ op ?_⟩
  rintro _ ⟨z,rfl⟩
  obtain ⟨L,_,b,y,rfl⟩ := Sch.exists_support_field z
  rw [← Sch.support_app]
  by_contra h
  obtain ⟨t,ht,eq⟩ := cvr h
  exact N.apart y ⟨t,Set.mem_insert_of_mem _ ht⟩ (Set.mem_univ _)
    (Sch.eq_of_support_rational b eq).symm

private lemma pool_nonempty {X : QP ℚ} (c : X.Pool) :
    Nonempty (c.obj.bc a).space.scheme.left := by
  let Z := c.obj.space
  have : AlgebraicGeometry.Surjective (spMap a) :=
    (surjective_iff _).mpr fun _ => ⟨Classical.ofNonempty,Subsingleton.elim _ _⟩
  have : AlgebraicGeometry.Surjective (Z.bcProj a) :=
    MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Surjective)
      (Z.isPullback_bc a).flip this
  let w : Z.pt c.a := ⟨.id _,rfl⟩
  exact ⟨((Z.bcProj a).surjective (Z.probe w Classical.ofNonempty)).choose⟩

open Ripple Cord

private lemma odd_dual {v} {X : Cord meshAlg} {H} (m : X.MH v H) (p : H.IsPure 1)
    (z) : X.dual.fly (v := v) (.loop .parity) z = -z := by
  let e : meshAlg.E v v := .loop .parity
  have fly (x) : X.fly e x = -x := by
    have eq : H.op Hodge.parity = H.op (fun _ _ => -1) := m.good.op_congr (by
      intro n i nz
      have : n = 1 := not_ne_iff.mp fun h => nz (p.off m.good h i)
      simp [this, Hodge.parity])
    refine (DFunLike.congr_fun (m.loop .parity) x).trans ?_
    change H.op Hodge.parity x = _
    rw [eq, m.good.op_const]
    simp
  apply (ExtQ.covectors ℂ (X v)).injective
  rw [map_neg]
  refine LinearMap.ext fun x => ?_
  have h := X.dual_fly_apply e z (-x)
  rwa [fly, neg_neg, map_neg] at h


private lemma dark : Dark E.pond := fun v =>
  odd_dual ((Dia.of E.pond).cordN_mh _ _ v)
    (E.pond.realizeN_isPure _ 1 (E.still_proj _))

private def clarity : Clarity E.pond.rudder where
  select := Radiant Glints
  base := radiant_handle E.calm a
  tensor x y := x.tensor y (fun _ _ => Glints.tensor)
  pi k := Radiant.pi k
  quotient x hf s := ⟨x.image hf s,
    (x.splits (fun _ => Glints.splits)).section_of_surj hf s⟩

public theorem reelable : E.qp.Reelable := by
  rw [← E.calm_eq]
  intro c
  obtain ⟨I,_,_,N,g,eq⟩ := E.select _ (c.ι.bc a) (c.ι.prop_bc (@IsOpenImmersion) inferInstance a)
    (pool_nonempty c)
  refine ⟨N.gap Set.univ,E.gap_curve _ N,N.center Set.univ,g,fun d hd => ?_⟩
  rw [eq]
  let two : 2 ≤ 2*d := by omega
  refine ⟨Strait.reaches (E.cove two N) hd E.dark, ?_⟩
  let B := board (2*d) E.pond
  have k : E.Travels B two := E.travels_of_track B two (fun T => T.visit two)
  let := Fintype.ofFinite I
  exact Coast.reel E.dark E.clarity (E.fleet B two k)
    (E.coast two N) ⟨inferInstance,N,rfl⟩ hd

open BSD.P6.PathMark

public theorem motion_impl (m : ℤ) {U : Cord meshQ} {i p}
    (h : (E.qp.cordOne.twist m).SeqQ U (Cord.unit meshQ) i p)
    (hu : U.Honest) (s : Rig.Ready E.qp m U i p) :
    ∃ d, Nonempty (Ticket U p d) :=
  QP.ticket_of_ready m h (Trips.Probe.sliceable E) E.reelable hu s

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
