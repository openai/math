module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Et.Sheet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BettiTheory
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Full
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral

/-!
# Étale-local quasi-isomorphism

Over an algebraically closed field, assuming erasure of positive-degree
cohomology by étale neighborhoods, the map from constant coefficients to
the étale stalks of singular cochains is a quasi-isomorphism.
Even if neighborhoods and cochains refer to different embeddings.

We will apply this with finite coefficients.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common CategoryTheory Filter Topology
open scoped BSD.Common.Analytic

namespace BSD.Plate.Et

variable {R : Type} [CommRing R] {X Y Z : QP R}

open NB

section
variable (σ : R →+* ℂ)

/-- Analytic realization functor. -/
@[instance_reducible] def spaces : QP R ⥤ TopCat.{0} where
  obj X := .of (X.space.pt σ)
  map f := TopCat.ofHom (an σ f).toContinuousMap
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Singular cochain theory on QP. -/
abbrev S (A : Type) [AddCommGroup A] : Theory (QP R) :=
  (Sing A).pre (spaces σ)

variable (A : Type) [AddCommGroup A]

lemma nnS : NN (S σ A) := fun _ => Sing.Co_GE _ _

@[instance_reducible] def stampS : Stamp A (S σ A) where
  app _ := DG.ofSingle _ 0 (Sing.cnst _ A) (Sing.deg_cnst _) (Sing.cycle_cnst _)
  natural f a := Sing.pull_cnst (an σ f).continuous a

lemma stampS_apply (X : QP R) (a : A) :
    (stampS σ A).app X a = Sing.cnst ((spaces σ).obj X) A a := rfl

abbrev cupS (C : Type) [CommRing C] := (Sing.tCup C).pre (spaces σ)
abbrev coeffS {A B : Type} [AddCommGroup A] [AddCommGroup B] (u : A →+ B) :=
  (Sing.tCoeff u).pre (spaces σ)

lemma stampS_cup (C : Type) [CommRing C] (X : QP R) (a b : C) :
    (cupS σ C).app X ((stampS σ C).app X a) ((stampS σ C).app X b) =
      (stampS σ C).app X (a*b) :=
  Sing.cupWith_cnst (L := C) ((spaces σ).obj X) .mul a b

lemma stampS_coeff {A B : Type} [AddCommGroup A] [AddCommGroup B] (u : A →+ B)
    (X : QP R) (a : A) :
    (coeffS σ u).app X ((stampS σ A).app X a) = (stampS σ B).app X (u a) :=
  Sing.coeff_cnst _ _ _

end

variable {k : Type} [Field k] {P : QP k} (σ : k →+* ℂ) {τ : k →+* ℂ}

open AlgebraicGeometry in
/-- Connected neighborhoods work for different embeddings. -/
lemma exists_connected [IsAlgClosed k] (x : P.space.pt τ) :
    ∃ i : NB x, PathConnectedSpace (i.dom.space.pt σ) := by
  have := LocallyOfFiniteType.isLocallyNoetherian P.space.scheme.hom
  have : AlgebraicGeometry.IsNoetherian P.space.scheme.left := {}
  let z := P.space.support x
  let U : P.space.OpenSub := .ofOpens ⟨_,(SmoothIntegral.clopen_component z).isOpen⟩
  have e : (U.opens : Set P.space.scheme.left) = connectedComponent z := by
    rw [Sch.OpenSub.opens_ofOpens]; rfl
  have hx : U.contains x := (U.contains_local x).mpr (e.ge mem_connectedComponent)
  have h := (QP.open_qc_iff U).mpr (by
    rw [e]; exact (SmoothIntegral.clopen_component z).isClosed.isCompact)
  let Q := P.onOpen U h
  have : ConnectedSpace Q.space.scheme.left := by
    change ConnectedSpace U.obj.scheme.left
    rw [U.ι.scheme.left.isOpenEmbedding.isEmbedding.toHomeomorph.connectedSpace_iff,
      ← isConnected_iff_connectedSpace, U.range_ι, e]
    exact isConnected_connectedComponent
  have := Q.space.connected_pt_algClosed σ
  exact ⟨⟨Q,P.incl U h,⟨x,hx⟩,rfl,inferInstance⟩, Q.space.pathConnected_pt σ⟩


section
variable {τ : R →+* ℂ} {A : Type} [AddCommGroup A]
variable {T : Theory (QP R)} (s : Stamp A T)

lemma Stamp.H_pull (f : X ⟶ Y) (a) :
    (T.pull f).H ((s.app Y).H a) = (s.app X).H a := by
  obtain ⟨a,ha,rfl⟩ := DG.exists_cl _ a
  rw [DG.Hom.H_cl, DG.Hom.H_cl, DG.Hom.H_cl]
  exact DG.cl_congr (s.natural f a)

lemma qi_graft (ht : NN T)
    (inj : ∀ Y : QP R, ∀ _ : Y.space.pt τ, Function.Injective (s.app Y).H)
    (hit : ∀ (Y : QP R) (y : Y.space.pt τ),
      ∀ (n : ℤ), 0 ≤ n → ∀ b, (T.obj Y).H.Deg n b →
        ∃ (j : NB y) (a : (DG.single A).H), (T.pull j.π).H b = (s.app j.dom).H a)
    (x : X.space.pt τ) :
    ((graft τ ht s).app X x).QI := by
  let C := sink T x
  let g : (DG.single A).Hom C.obj := (C.ι (NB.top x)).comp (s.app X)
  change g.QI
  have lift (i : NB x) (a) : g.H a = (C.ι i).H ((s.app i.dom).H a) := by
    let f : i ⟶ NB.top x := ⟨i.π,rfl,i.maps⟩
    rw [show g.H = _ from DG.Hom.H_comp _ _, DG.Hom.comp_apply,
      ← s.H_pull i.π]
    exact (C.H_pull f _).symm
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a h
    rw [lift (NB.top x)] at h
    obtain ⟨i,f,hf⟩ := C.H_detect _ h
    apply inj i.dom i.pt
    rw [map_zero, ← s.H_pull f.arrow]
    exact hf
  · intro a
    obtain ⟨i,b,rfl⟩ := C.H_surj a
    induction b using DG.induction with
    | deg n b hb =>
      rcases lt_or_ge n 0 with hn|hn
      · have e : b = 0 := (ht i.dom).H hn hb
        exact ⟨0, by rw [e,map_zero,map_zero]⟩
      obtain ⟨j,a,h⟩ := hit i.dom i.pt n hn b hb
      refine ⟨a,?_⟩
      rw [lift (i.join j), ← C.H_pull (i.drop j) b]
      exact congrArg _ h.symm
    | add b d h k =>
      obtain ⟨a,ha⟩ := h
      obtain ⟨c,hc⟩ := k
      exact ⟨a+c, by rw [map_add,map_add,ha,hc]⟩

end

variable (τ) (A : Type) [AddCommGroup A]

/-- Kill positive-degree classes on étale neighborhoods. -/
def Erases : Prop :=
  ∀ (Y : QP k) (y : Y.space.pt τ),
    ∀ (n : ℤ), 0 < n → ∀ b, ((S σ A).obj Y).H.Deg n b →
      ∃ j : NB y, ((S σ A).pull j.π).H b = 0

lemma stampS_H (Y : QP k) (a : A) :
    ((stampS σ A).app Y).H ((DG.single A).cl a rfl) =
    Sing.bCnst (Y.space.pt σ) A a := by
  rw [DG.Hom.H_cl]
  exact Sing.cl_cnst _ _

theorem graftS_qi [IsAlgClosed k] (e : Erases σ τ A)
    (P : QP k) (x : P.space.pt τ) :
    ((graft τ (nnS σ A) (stampS σ A)).app P x).QI := by
  apply qi_graft
  · intro Y y a b h
    obtain ⟨i,hi⟩ := exists_connected σ y
    obtain ⟨z⟩ : Nonempty (i.dom.space.pt σ) := inferInstance
    have : Nonempty (Y.space.pt σ) := ⟨an σ i.π z⟩
    obtain ⟨a,_,rfl⟩ := DG.exists_cl _ a
    obtain ⟨b,_,rfl⟩ := DG.exists_cl _ b
    rw [stampS_H, stampS_H] at h
    exact DG.cl_congr (Sing.bCnst_injective _ _ h)
  · intro Y y n hn b hb
    rcases lt_or_eq_of_le hn with hn|rfl
    · obtain ⟨j,hj⟩ := e Y y n hn b hb
      exact ⟨j,0, by rw [map_zero,hj]⟩
    obtain ⟨i,hi⟩ := exists_connected σ y
    obtain ⟨z⟩ : Nonempty (i.dom.space.pt σ) := inferInstance
    let c : Sing.Betti (i.dom.space.pt σ) A := ((S σ A).pull i.π).H b
    refine ⟨i, (DG.single A).cl (Sing.bAtPt z c) rfl, ?_⟩
    rw [stampS_H]
    exact (((S σ A).pull i.π).H.deg₀ hb).eq.symm.trans (Sing.bAtPt_const z c)

end BSD.Plate.Et

end OAI.NumberTheory.BirchSwinnertonDyer
