module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Realizes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.TangentChart

/-!
# Locally constant dimension and pure pieces
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common AlgebraicGeometry CategoryTheory Limits

namespace BSD.Plate

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

variable {X Y Z W : QP R} {a : R →+* S} {b : R →+* T} {k : Type} [Field k] {e : R →+* k}


open Sch

namespace QP

abbrev rank (X : QP R) (x : X.space.pt a) := Module.finrank S (X.space.Tangent x)

lemma Dim.rank {n : ℕ} (h : X.Dim n) [IsLocalRing S] (x : X.space.pt a) :
    X.rank x = n := X.space.finrank_tangent n x

variable (X)

lemma exists_dimAt (p : X.space.scheme.left) :
    ∃ n : ℕ, ∀ {S} [CommRing S] [IsLocalRing S] {a : R →+* S} (x : X.space.pt a),
      X.space.support x = p → X.rank x = n := by
  obtain ⟨_,_,_,x,rfl⟩ := exists_support_field p
  obtain ⟨A,n,t,hx,het⟩ := X.space.exists_etale_chart x
  rw [A.contains_iff] at hx
  exact ⟨_,fun y hy => A.finrank_tangent ((A.contains_iff _).mpr (hy.symm ▸ hx)) t het⟩

def dimAt (p : X.space.scheme.left) : ℕ := (X.exists_dimAt p).choose

lemma dimAt_support [IsLocalRing S] (x : X.space.pt a) :
    X.dimAt (X.space.support x) = X.rank x := ((X.exists_dimAt _).choose_spec x rfl).symm


lemma dimAt_lc : IsLocallyConstant X.dimAt := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro p
  obtain ⟨_,_,_,x,rfl⟩ := exists_support_field p
  obtain ⟨A,n,t,hx,het⟩ := X.space.exists_etale_chart x
  refine ⟨_,A.opens.isOpen,(A.contains_iff _).mp hx,fun q hq => ?_⟩
  obtain ⟨_,_,_,y,rfl⟩ := exists_support_field q
  rw [dimAt_support, dimAt_support]
  exact (A.finrank_tangent ((A.contains_iff _).mpr hq) t het).trans
    (A.finrank_tangent hx t het).symm

lemma dims_finite : (Set.range X.dimAt).Finite :=
  (isCompact_range X.dimAt_lc.continuous).finite_of_discrete

lemma dimAt_specializes {p q : X.space.scheme.left} (h : p ⤳ q) :
    X.dimAt p = X.dimAt q := (h.map X.dimAt_lc.continuous).eq

lemma rank_map [IsLocalRing S] [IsLocalRing T] (x : X.space.pt a)
    (i : S →+* T) (h : i.comp a = b) : X.rank (X.space.map i h x) = X.rank x := by
  obtain ⟨A,n,t,hx,het⟩ := X.space.exists_etale_chart x
  exact (A.finrank_tangent (A.contains_map hx i h) t het).trans
    (A.finrank_tangent hx t het).symm


end QP

namespace GeoOps

/-- Range of probe detected at fields, useful for strict base change. -/
lemma probe_field {X : Sch R} (x : X.pt a) (V : Set X.scheme.left) :
    (∀ {k} [Field k] (i : S →+* k), X.support (X.map i rfl x) ∈ V) ↔
      Set.range (X.probe x) ⊆ V := by
  simp only [support, probe_map, Scheme.Hom.comp_apply]
  refine ⟨fun h => ?_,fun h => fun _ => h ⟨_,rfl⟩⟩
  rintro _ ⟨p,rfl⟩
  obtain ⟨i,hi⟩ := Spec.map_surjective ((Spec (.of S)).fromSpecResidueField p)
  have := h i.hom
  erw [show spMap i.hom = _ from hi, Scheme.fromSpecResidueField_apply] at this
  exact this

end GeoOps

namespace QP

@[instance_reducible]
def dimOpen (X : QP R) (s : Set ℕ) : X.space.OpenSub where
  contains {S} _ _ x := ∀ {k} [Field k] (i : S →+* k), X.rank (X.space.map i rfl x) ∈ s
  definesOpen := by
    refine ⟨⟨_,X.dimAt_lc s⟩, fun x => ?_⟩
    change (∀ {k} [Field k] (i : _ →+* k), _) ↔ _ ⊆ X.dimAt ⁻¹' s
    rw [← GeoOps.probe_field]
    simp only [Set.mem_preimage, dimAt_support]


variable (X)

lemma opens_dimOpen (s : Set ℕ) :
    ((X.dimOpen s).opens : Set X.space.scheme.left) = X.dimAt ⁻¹' s := by
  have e : (X.dimOpen s).opens = ⟨_,X.dimAt_lc s⟩ := by
    apply OpenSub.opens_eq
    intro S _ a x
    change (∀ {k} [Field k] (i : _ →+* k), _) ↔ _ ⊆ X.dimAt ⁻¹' s
    rw [← GeoOps.probe_field]
    simp only [Set.mem_preimage, dimAt_support]
  rw [e]; rfl

lemma contains_dimOpen [IsLocalRing S] (x : X.space.pt a) (s : Set ℕ) :
    (X.dimOpen s).contains x ↔ X.rank x ∈ s := by
  rw [OpenSub.contains_local, ← SetLike.mem_coe, opens_dimOpen, Set.mem_preimage, dimAt_support]

lemma dimOpen_bc (s : Set ℕ) (a : R →+* S) :
    (X.dimOpen s).bc a = (X.bc a).dimOpen s := rfl

lemma closed_dimOpen (s : Set ℕ) :
    IsClosed ((X.dimOpen s).opens : Set X.space.scheme.left) := by
  rw [opens_dimOpen, ← isOpen_compl_iff]
  exact X.dimAt_lc sᶜ

lemma dim_iff (n : ℕ) :
    X.Dim n ↔ ∀ {k} [Field k] {e : R →+* k} (x : X.space.pt e), X.rank x = n :=
  ⟨fun h => fun x => h.rank x, fun h => smooth_dim_of_finrank_tangent h⟩


variable {X}

lemma Hom.rank_etale (u : X ⟶ Y) [Etale u.hom.scheme.left] (x : X.space.pt a) :
    Y.rank (u.hom.app a x) = X.rank x :=
  (LinearEquiv.ofBijective _ (u.hom.bijective_tangent x)).finrank_eq.symm

lemma Hom.dimAt_etale (u : X ⟶ Y) [Etale u.hom.scheme.left] (p : X.space.scheme.left) :
    Y.dimAt (u.hom.scheme.left p) = X.dimAt p := by
  obtain ⟨_,_,_,x,rfl⟩ := exists_support_field p
  rw [← support_app, dimAt_support, dimAt_support, u.rank_etale]

lemma dimAt_bc (a : R →+* S) (p : (X.bc a).space.scheme.left) :
    X.dimAt (X.space.bcProj a p) = (X.bc a).dimAt p := by
  obtain ⟨_,_,b,x,rfl⟩ := exists_support_field p
  exact (congrArg X.dimAt (support_bc (X := X.space) a b x)).trans
    ((X.dimAt_support (a := b.comp a) x).trans ((X.bc a).dimAt_support x).symm)


variable (X)

instance (s : Set ℕ) : IsClosedImmersion (X.dimOpen s).ι.scheme.left :=
  ⟨⟨(X.dimOpen s).ι.scheme.left.isOpenEmbedding.isEmbedding,
    by rw [(X.dimOpen s).range_ι]; exact X.closed_dimOpen s⟩⟩

/-- Clopen piece of pure dimension n. -/
@[instance_reducible]
def piece (n : ℕ) := X.onOpen (X.dimOpen {n}) inferInstance

@[instance_reducible]
def pieceι (n : ℕ) : X.piece n ⟶ X := X.incl _ _

lemma piece_realizes (n : ℕ) : Realizes (X.dimOpen {n}) (X.pieceι n) :=
  realizes_incl _ _

instance (n : ℕ) : IsOpenImmersion (X.pieceι n).hom.scheme.left :=
  (X.piece_realizes n).isOpen
instance (n : ℕ) : IsClosedImmersion (X.pieceι n).hom.scheme.left :=
  inferInstanceAs (IsClosedImmersion (X.dimOpen {n}).ι.scheme.left)

lemma piece_dim (n : ℕ) : (X.piece n).Dim n :=
  ((X.piece n).dim_iff _).mpr fun x => ((X.pieceι n).rank_etale x).symm.trans
    ((X.contains_dimOpen _ {n}).mp x.property)

lemma piece_proj (h : X.Proj) (n : ℕ) : (X.piece n).Proj := h.of_proper (X.pieceι n)

lemma piece_range (n : ℕ) : Set.range (X.pieceι n).hom.scheme.left = X.dimAt ⁻¹' {n} :=
  (X.piece_realizes n).range_scheme.trans (X.opens_dimOpen _)

lemma piece_app [IsLocalRing S] (n : ℕ) (x : X.space.pt a) :
    x ∈ Set.range ((X.pieceι n).hom.app a) ↔ X.rank x = n :=
  ((X.piece_realizes n).range x).trans (X.contains_dimOpen _ _)


lemma piece_bc (n : ℕ) (a : R →+* S) :
    (X.pieceι n).bc a = (X.bc a).pieceι n := rfl

lemma piece_nonempty (n : ℕ) :
    Nonempty (X.piece n).space.scheme.left ↔ n ∈ Set.range X.dimAt := by
  have e : Nonempty (X.piece n).space.scheme.left ↔ (Set.range (X.pieceι n).hom.scheme.left).Nonempty :=
    ⟨fun ⟨p⟩ => ⟨_,p,rfl⟩,fun ⟨_,p,_⟩ => ⟨p⟩⟩
  rw [e, piece_range]; rfl

/-- Finite decomposition into pieces. -/
lemma pieces :
    ∃ s : Set ℕ, s.Finite ∧ ∀ p, ∃! n : s, p ∈ Set.range (X.pieceι n).hom.scheme.left := by
  refine ⟨_,X.dims_finite,fun p => ⟨⟨_,p,rfl⟩,?_,fun n hn => Subtype.ext ?_⟩⟩
  · change p ∈ Set.range _
    rw [piece_range]; rfl
  · change p ∈ Set.range _ at hn
    rw [piece_range, Set.mem_preimage, Set.mem_singleton_iff] at hn
    exact hn.symm

end QP
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
