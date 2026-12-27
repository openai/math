module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ResolveAPI
public import Mathlib.Order.Filter.AtTopBot.Finite

/-!
# Compactifications over a fixed interior

A "wrap" of $U$ is an SNC with interior $U$; via `K.snc`, `L.wrap`.
Over a field of characteristic zero:

* Wraps are nonempty, directed by refinement.
* Any arrow into a fixed wrapped target extends from every sufficiently
  fine source wrap (`eventually_fits`).

Order convention: $K ≤ K'$ if $K'$ refines $K$, i.e.,
there is an arrow $K' → K$ over the identity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open CategoryTheory Filter

variable {R S : Type} [CommRing R] [CommRing S]
variable {U V W : QP R}

/-- An SNC compactification of U. -/
structure QP.Wrap (U : QP R) where
  X : QP R
  proj : X.Proj
  D : Boundary X
  j : U ⟶ X
  good : D.Complement j

abbrev QP.Wrap.snc (K : U.Wrap) : SNC R := ⟨K.X, K.proj, K.D, U, K.j, K.good⟩

abbrev SNC.wrap (L : SNC R) : L.U.Wrap := ⟨L.X, L.proj, L.D, L.j, L.good⟩

namespace QP.Wrap

variable {K K' : U.Wrap} {L L' : V.Wrap} {M : W.Wrap}

/-- A map extends to the compactifications. -/
def Fits (K : U.Wrap) (L : V.Wrap) (f : U ⟶ V) : Prop :=
  ∃ g : K.X ⟶ L.X, K.j ≫ g = f ≫ L.j

/-- The induced arrow; defeq on interiors. -/
@[instance_reducible]
def Fits.hom {f : U ⟶ V} (h : K.Fits L f) : K.snc ⟶ L.snc :=
  ⟨h.choose, f, h.choose_spec⟩

lemma fits_inner (u : K.snc ⟶ L.snc) : K.Fits L u.inner :=
  ⟨u.outer, u.comm⟩

lemma Fits.id (K : U.Wrap) : K.Fits K (𝟙 U) :=
  fits_inner (𝟙 K.snc)

lemma Fits.comp {f : U ⟶ V} {g : V ⟶ W} (hf : K.Fits L f) (hg : L.Fits M g) :
    K.Fits M (f ≫ g) :=
  fits_inner (hf.hom ≫ hg.hom)

instance : Preorder U.Wrap where
  le K L := L.Fits K (𝟙 U)
  le_refl := Fits.id
  le_trans _ _ _ h e := e.comp h

lemma fits_id_iff : K.Fits K' (𝟙 U) ↔ K' ≤ K := Iff.rfl

lemma Fits.mono {f : U ⟶ V} (hf : K.Fits L f) (hk : K ≤ K') :
    K'.Fits L f :=
  (fits_id_iff.mpr hk).comp hf

lemma Fits.antimono {f : U ⟶ V} (hf : K.Fits L f) (hl : L' ≤ L) :
    K.Fits L' f :=
  hf.comp (fits_id_iff.mpr hl)

@[instance_reducible]
def bc (K : U.Wrap) (a : R →+* S) : (U.bc a).Wrap :=
  (K.snc.bc a).wrap

lemma Fits.bc {f : U ⟶ V} (hf : K.Fits L f) (a : R →+* S) :
    (K.bc a).Fits (L.bc a) (f.bc a) :=
  fits_inner (K := K.bc a) (L := L.bc a) (hf.hom.bc a)

/-! ### Compactifying by resolution -/

section

variable {k : Type} [Field k] [CharZero k]
variable {U V : QP k}

lemma exists_fits_many {I : Type} [Finite I] {X : I → QP k}
    (K : ∀ i, (X i).Wrap) (f : ∀ i, U ⟶ X i) :
    ∃ L, ∀ i, Fits L (K i) (f i) := by
  obtain ⟨Y,hY,D,j,hj,h⟩ := U.exists_snc (fun i => f i ≫ (K i).j) (fun i => (K i).proj)
  exact ⟨⟨Y,hY,D,j,hj⟩,h⟩

instance (U : QP k) : Nonempty U.Wrap := by
  obtain ⟨L,_⟩ := exists_fits_many (U := U) (I := Empty) (X := fun _ => U)
    (fun i => i.elim) (fun _ => 𝟙 U)
  exact ⟨L⟩

instance (U : QP k) : IsDirectedOrder U.Wrap := by
  constructor
  intro K L
  obtain ⟨M,h⟩ := exists_fits_many (fun b : Bool => cond b K L) (fun _ => 𝟙 U)
  exact ⟨M,h true,h false⟩

lemma eventually_fits (L : V.Wrap) (f : U ⟶ V) : ∀ᶠ K in atTop, Fits K L f := by
  obtain ⟨K,h⟩ := exists_fits_many (fun _ : Unit => L) (fun _ => f)
  exact (eventually_ge_atTop K).mono fun _ hx => (h ()).mono hx

end

end QP.Wrap
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
