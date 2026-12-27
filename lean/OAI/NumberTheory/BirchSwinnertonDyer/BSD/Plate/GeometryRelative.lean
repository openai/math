module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Spread.Spread
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ResolveAPI

/-!
# Relative compactification
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common AlgebraicGeometry CategoryTheory Limits

namespace BSD.Plate

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

open Filter

variable {X Y Z W : QP R} {a : R →+* S} {b : R →+* T} {k : Type} [Field k] {e : R →+* k}


namespace Spread

open QP RingNet

/-- The arrow f extends over X with boundary D. -/
def Fits (f : Z ⟶ Y) (D : Boundary X) : Prop :=
  ∃ (j : Z ⟶ X) (g : X ⟶ Y), D.Complement j ∧ j ≫ g = f

lemma Fits.iso {f : Z ⟶ Y} {D : Boundary X} {E : Boundary W}
    (h : Fits f D) (k : W ≅ X) (w : E.openSub = D.openSub.pull k.hom.hom) :
    Fits f E := by
  obtain ⟨j,g,hj,rfl⟩ := h
  refine ⟨j ≫ k.inv,k.hom ≫ g,⟨?_,?_⟩,by simp⟩
  · rw [comp_hom]; have := hj.mono; infer_instance
  · intro S _ a x
    rw [w]
    change _ ↔ D.openSub.contains _
    rw [← hj.range]
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y,congr($(k.inv_hom_id.symm).hom.app _ (j.hom.app _ y))⟩
    · rintro ⟨y,hy⟩
      exact ⟨y,(congrArg (k.inv.hom.app _) hy).trans congr($(k.hom_inv_id).hom.app _ x)⟩

lemma Fits.from_matches {f : Z ⟶ Y} {D : Boundary X} {C : D.I → Cut W.space}
    (h : Fits f D) (m : Matches X D.cut W C) (s : Cross C) :
    Fits f (X := W) ⟨_,C,s⟩ := by
  obtain ⟨k,hk⟩ := m
  exact h.iso k (Sch.OpenSub.ext fun x => forall_congr' fun j => (hk j).some.good_iff x)


@[instance_reducible]
def isoMap {A B : Sch R} (k : A.bc a ≅ B.bc a) (i : S →+* T) (h : i.comp a = b) :
    A.bc b ≅ B.bc b where
  hom := k.hom.bcMap i h
  inv := k.inv.bcMap i h
  hom_inv_id := by rw [← Sch.NatHom.comp_bcMap]; simp
  inv_hom_id := by rw [← Sch.NatHom.comp_bcMap]; simp

lemma fits_iff (f : Z ⟶ Y) (D : Boundary X) (a : R →+* S) :
    Fits (f.bc a) (D.bc a) ↔ ∃ (k : Z.space.bc a ≅ D.away.space.bc a)
      (g : X.space.bc a ⟶ Y.space.bc a),
        (k.hom ≫ D.ι.hom.bc a) ≫ g = f.hom.bc a := by
  constructor
  · rintro ⟨j,g,hj,w⟩
    let c := (D.bc a).complement
    refine ⟨(toSch S).mapIso (hj.iso c),g.hom,?_⟩
    exact congrArg Hom.hom ((by rw [hj.iso_comp c] :
      ((hj.iso c).hom ≫ (D.bc a).ι) ≫ g = j ≫ g).trans w)
  · rintro ⟨k,g,w⟩
    exact ⟨_,⟨g⟩,(D.bc a).complement.of_iso (isoMk k),hom_ext w⟩


variable {I : Type} [Preorder I] [IsDirectedOrder I] [Nonempty I]
  {N : RingNet I S} (d : N.Base a)

lemma fits (f : Z ⟶ Y) (D : Boundary X) (h : Fits (f.bc a) (D.bc a)) :
    ∀ᶠ i in atTop, Fits (f.bc (d.of i)) (D.bc (d.of i)) := by
  obtain ⟨k,g,w⟩ := (fits_iff ..).mp h
  obtain ⟨i,⟨k₀,hk⟩,g₀,hg⟩ := ((d.eventually_iso k).and (d.eventually_hom g)).exists
  refine (d.eventually_eq (u := (k₀.hom ≫ D.ι.hom.bc _) ≫ g₀) (v := f.hom.bc _)
    (by simpa only [Sch.NatHom.comp_bcMap, Sch.NatHom.bc_bcMap, hk, hg])).mono ?_
  rintro j ⟨hij,e⟩
  simp only [Sch.NatHom.comp_bcMap, Sch.NatHom.bc_bcMap] at e
  exact (fits_iff ..).mpr ⟨isoMap k₀ _ (d.map_of hij),_,e⟩


def CanFit (f : Z ⟶ Y) : Prop :=
  ∃ (X : QP R) (_ : X.Proj) (D : Boundary X), Fits f D

lemma canFit (f : Z ⟶ Y) (h : CanFit (f.bc a)) :
    ∀ᶠ i in atTop, CanFit (f.bc (d.of i)) := by
  obtain ⟨B,p,D,h⟩ := h
  obtain ⟨i,X,C,p',s,m⟩ := (pair N p D.cut D.cross).exists
  let E : Boundary X := ⟨_,C,s⟩
  apply Base.eventually_tail (i := i)
  refine (fits (N.tailBase i) (f.bc (d.of i)) E ?_).mono ?_
  · change Fits (f.bc ((N.ι i).comp (d.of i))) (E.bc (N.ι i))
    rw [d.ι_of]
    exact h.from_matches m _
  · intro j hj
    rw [← d.map_of j.le]
    exact ⟨_,p'.bc _,_,hj⟩

lemma canFit_field [CharZero k] {Z Y : QP k} (f : Z ⟶ Y) (p : Y.Proj) :
    CanFit f := by
  obtain ⟨X,p,D,j,hj,g⟩ := Z.exists_snc (Y := fun _ : Unit => Y) (fun _ => f) (fun _ => p)
  obtain ⟨g,e⟩ := g ()
  exact ⟨X,p,D,j,g,hj,e⟩

end Spread


namespace QP

open scoped nonZeroDivisors

variable [IsDomain R] [CharZero R]

theorem exists_snc_away_one (f : Z ⟶ Y) (p : Y.Proj) :
    ∃ r : R, r ≠ 0 ∧ ∃ (X : QP (Localization.Away r)) (_ : X.Proj) (D : Boundary X)
      (j : Z.bc (algebraMap R _) ⟶ X) (g : X ⟶ Y.bc (algebraMap R _)),
      D.Complement j ∧ j ≫ g = f.bc (algebraMap R _) := by
  obtain ⟨i,h⟩ := (Spread.canFit (RingNet.locBase (FractionRing R) R⁰) f
    (Spread.canFit_field _ (p.bc _))).exists
  exact ⟨i.val,nonZeroDivisors.ne_zero i.mem,h⟩

theorem exists_snc_away (Z : QP R) {I : Type} [Finite I] {Y : I → QP R}
    (f : ∀ i, Z ⟶ Y i) (p : ∀ i, (Y i).Proj) :
    ∃ r : R, r ≠ 0 ∧ ∃ (X : QP (Localization.Away r)) (_ : X.Proj) (D : Boundary X)
      (j : Z.bc (algebraMap R _) ⟶ X),
      D.Complement j ∧ ∀ i, ∃ g : X ⟶ (Y i).bc (algebraMap R _),
        j ≫ g = (f i).bc (algebraMap R _) := by
  obtain ⟨r,hr,X,h,D,j,g,hj,w⟩ := exists_snc_away_one (piLift f) (proj_pi p)
  exact ⟨r,hr,X,h,D,j,hj,fun i => ⟨g ≫ (piπ Y i).bc _, by rw [← Category.assoc, w]; rfl⟩⟩


theorem exists_snc_away_basic (Z : QP R) :
    ∃ r : R, r ≠ 0 ∧ ∃ (X : QP (Localization.Away r)) (_ : X.Proj) (D : Boundary X)
      (j : Z.bc (algebraMap R _) ⟶ X), D.Complement j := by
  obtain ⟨r,hr,X,h,D,j,_,hj,-⟩ := exists_snc_away_one Z.toTrivial (trivial_proj _)
  exact ⟨r,hr,X,h,D,j,hj⟩

end QP
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
