module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.UVE
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.RigidSpec
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Function
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.UniversalLift
import OAI.NumberTheory.Transcendence.Geo.Point.Sub

/-!
# Vanishing on local points
-/

@[expose] public section
noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

open AGp

namespace NoteUnique

variable {k : Type} [CommRing k] [IsLocallyNoetherian (Sp k)]
  {X : AGp (Sp k)}

structure LocalScalar (X : AGp (Sp k)) where
  val {R : Type} [CommRing R] [IsLocalRing R] {s : k →+* R} : X.atPt s → R
  zero {R : Type} [CommRing R] [IsLocalRing R] {s : k →+* R} :
    val (0 : X.atPt s) = 0
  move {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    {s : k →+* R} {t : k →+* S} (φ : R →+* S) (h : φ.comp s = t) (x : X.atPt s) :
    val (X.mapPt φ h x) = φ (val x)

variable {R : Type} [CommRing R] [IsLocalRing R] {s : k →+* R}

private lemma represented (f : LocalScalar X) :
    ∃ a, ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : k →+* R}
      (x : X.atPt s), f.val x = x.val.readO a := by
  let p {R : Type} [CommRing R] (x : X.alg.X.pt R) :=
    (X.alg.π.pt x).toRingHom
  let lift {R : Type} [CommRing R] (x : X.alg.X.pt R) : X.atPt (p x) :=
    ⟨x, (Sp.pt_toRingHom _).symm⟩
  obtain ⟨a,h⟩ := Scheme.exists_section_of_local (fun x => f.val (lift x)) (by
    intro R S _ _ _ _ x φ
    rw [← f.move φ (t := p (x.map φ)) (by simp [p])]
    rfl)
  refine ⟨a, fun {R} _ _ {s} x => ?_⟩
  have e : (RingHom.id R).comp s = p x.val := by simp [p]
  have ex : lift x.val = X.mapPt (.id R) e x := by
    exact AGp.pt.ext (Scheme.pt.map_id _).symm
  rw [← h, ex, f.move]; rfl

lemma zero [RigidTheory] (h : X.AbVar) (f : LocalScalar X) (x : X.atPt s) :
    f.val x = 0 := by
  obtain ⟨a,ha⟩ := represented f
  obtain ⟨b,rfl⟩ := (X.alg.π.spSections_bijective_iff.mpr (RigidTheory.appTop h)).2 a
  rw [← f.zero (s := s), ha, ha]
  simp [Scheme.pt.readO_sp]

/-- Scalars on an affine ring agree if they agree locally (as Scheme.Cocy.local_ext). -/
lemma local_ext {A : Type} [CommRing A] {r t : A}
    (h : ∀ {S : Type} [CommRing S] [IsLocalRing S] (φ : A →+* S), φ r = φ t) :
    r = t :=
  Sp.raw_injective (funext fun y => h ((Sp A).ptOs y).toRingHom)

lemma uv_zero (U : X.UVE) (f : LocalScalar U.E)
    (affine : ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : k →+* R}
      (z : U.E.atPt s) (r : R) (v : Fin U.n → R),
      f.val (z + U.i _ (r • v)) = f.val z + r * f.val (U.i (Sp.pt s) v))
    (z : U.E.atPt s) : f.val z = 0 := by
  obtain ⟨a,ha⟩ := represented f
  rw [ha]
  refine (U.universal (.id k)).zero (fun _ _ z => z.val.readO a) ?_ ?_ ?_ trivial s z
  · intro T _ _ i
    refine local_ext (fun φ => ?_)
    rw [← Scheme.pt.readO_map, ← val_mapPt _ φ rfl, ← ha, map_zero, f.zero, map_zero]
  · intro T _ _ i z r v
    refine local_ext (fun φ => ?_)
    simp only [map_add, map_mul, ← Scheme.pt.readO_map, ← val_mapPt _ φ rfl, ← ha, UVBase.mapPt_i]
    convert affine _ (φ r) (fun i => φ (v i)) using 4
    ext; simp
  · intros
    rw [val_mapPt, Scheme.pt.readO_map]

end NoteUnique

end OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights
