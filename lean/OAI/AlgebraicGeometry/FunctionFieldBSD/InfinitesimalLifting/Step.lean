module

public import OAI.NumberTheory.Transcendence.Geo.Point.Cart
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Artin small extension; deformation setting -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory IsLocalRing

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

structure Step (B A k : Type) [CommRing B] [CommRing A] [Field k] [IsLocalRing B] where
  q : B →+* A
  r : A →+* k
  surj : Function.Surjective q
  residue : Function.Surjective r
  ε : B
  ne : ε ≠ 0
  socle (x : B) (h : x ∈ maximalIdeal B) : x * ε = 0
  ker : RingHom.ker q = Ideal.span {ε}

variable {B A k : Type} [CommRing B] [CommRing A] [Field k]
  [IsLocalRing B]

namespace Step

variable (s : Step B A k)

def ρ : B →+* k := s.r.comp s.q

lemma ρ_surj : Function.Surjective s.ρ := s.residue.comp s.surj

lemma q_eps : s.q s.ε = 0 := RingHom.mem_ker.mp (s.ker.symm ▸ Ideal.subset_span rfl)

lemma ρ_ker : RingHom.ker s.ρ = maximalIdeal B :=
  eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ s.ρ_surj)

lemma mem : s.ε ∈ maximalIdeal B := by
  rw [← s.ρ_ker, RingHom.mem_ker, ρ, RingHom.comp_apply, q_eps, map_zero]

instance : IsClosedImmersion (Sp.map s.q) :=
  IsClosedImmersion.spec_of_surjective _ s.surj

instance : IsClosedImmersion (Sp.map s.r) :=
  IsClosedImmersion.spec_of_surjective _ s.residue

instance : IsClosedImmersion (Sp.map s.ρ) :=
  IsClosedImmersion.spec_of_surjective _ s.ρ_surj

end Step

lemma artinSub [IsArtinianRing B] : Subsingleton (Sp B) := by
  change Subsingleton (PrimeSpectrum B)
  infer_instance

lemma surj_artin [IsArtinianRing B] [Nontrivial A] (q : B →+* A) :
    Surjective (Sp.map q) :=
  ⟨fun _ => ⟨Classical.ofNonempty, artinSub.elim ..⟩⟩

variable (s : Step B A k)

instance [IsArtinianRing B] [Nontrivial A] : Surjective (Sp.map s.q) := surj_artin _
instance [IsArtinianRing B] : Surjective (Sp.map s.ρ) := surj_artin _
instance [IsArtinianRing A] [IsLocalRing A] : Surjective (Sp.map s.r) := surj_artin _

structure Emb where
  Y : SchFT B
  X : SchFT A
  Z : SchFT k
  i : X.X ⟶ Y.X
  sq : i ≫ Y.π = X.π ≫ Sp.map s.q
  red : SFT.Cart (Sp.map s.r) Z X
  [closed : IsClosedImmersion i]
  [smoothX : Smooth X.π]
  [smoothY : Smooth Y.π]

namespace Emb

attribute [instance] closed smoothX smoothY

variable {s} (d : Emb s)

def j : d.Z.X ⟶ d.Y.X := d.red.hom ≫ d.i

lemma jsq : d.j ≫ d.Y.π = d.Z.π ≫ Sp.map s.ρ := by
  rw [j, Category.assoc, d.sq, ← Category.assoc, d.red.over, Category.assoc, Step.ρ, Sp.map_comp]

instance : Smooth d.Z.π := MorphismProperty.of_isPullback (P := @Smooth) d.red.pb inferInstance

instance : IsClosedImmersion d.red.hom :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) d.red.pb.flip inferInstance

instance [IsArtinianRing A] [IsLocalRing A] : Surjective d.red.hom :=
  MorphismProperty.of_isPullback (P := @Surjective) d.red.pb.flip inferInstance

instance : IsClosedImmersion d.j := by unfold j; infer_instance

end Emb

/-- Flat closed subscheme lifting a given embedding. -/
def Liftable (q : B →+* A) {X : SchFT A} {Y : SchFT B} (i : X.X ⟶ Y.X) : Prop :=
  ∃ (X' : SchFT B) (i' : X' ⟶ Y) (c : SFT.Cart (Sp.map q) X X'),
    c.hom ≫ i'.hom = i ∧ IsClosedImmersion i'.hom ∧ Flat X'.π

end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
