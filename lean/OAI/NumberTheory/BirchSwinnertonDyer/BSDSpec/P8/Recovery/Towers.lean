module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.Coordinates
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Lie
import OAI.NumberTheory.BirchSwinnertonDyer.IndepLight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Dim

/-! # Restriction and transitivity -/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery
open BSD BSD.Common Abelian CategoryTheory Module
namespace Towers

variable {F K L : Type} [Field F] [Field K] [Field L]

/-- Adjunction data representing restriction of B along i. -/
structure Ad (i : K →+* L) (A : GS K) (B : GS L) where
  e (X : GS K) : (X ⟶ A) ≃ (X.bc i ⟶ B)
  natural {X Y : GS K} (f : X ⟶ Y) (g : Y ⟶ A) : e X (f ≫ g) = f.bc i ≫ e Y g

namespace Ad

variable {i : K →+* L} {A : GS K} {B : GS L}

def trans {j : F →+* K} {X : GS F} (p : Ad j X A) (q : Ad i A B) :
    Ad (i.comp j) X B where
  e X := (p.e X).trans (q.e _)
  natural f g := congrArg _ (p.natural f g) |>.trans (q.natural _ _)

variable {A' : GS K} (p : Ad i A B) (q : Ad i A' B)

def map : A ⟶ A' := (q.e A).symm (p.e A (𝟙 A))

lemma id : p.map q ≫ q.map p = 𝟙 A := (p.e A).injective (by
  rw [p.natural]
  unfold map; rw [ Equiv.apply_symm_apply, ← q.natural, Category.comp_id, Equiv.apply_symm_apply])

def iso : A ≅ A' := ⟨p.map q, q.map p, id _ _, id _ _⟩

variable (K)

def canonical [Algebra K L] (B : GS L) [B.HasRes K] :
    Ad (algebraMap K L) (B.res K) B where
  e X := (GS.resAdj X B).symm.toEquiv
  natural _ _ := rfl

def unit (B : GS K) : Ad (.id _) B B :=
  ⟨fun _ => Equiv.refl _, fun _ _ => rfl⟩

end Ad

variable [NumberField F] [NumberField K] [NumberField L]
  [Algebra F K] [Algebra K L] [Algebra F L] [IsScalarTower F K L]

variable (F K)

def double (B : AV L) : ((B.res K).res F).toGS ≅ (B.res F).toGS :=
  let p := (Ad.canonical F (B.res K).toGS).trans (Ad.canonical K B.toGS)
  Ad.iso (IsScalarTower.algebraMap_eq F K L ▸ p) (Ad.canonical F B.toGS)

def unit (A : AV K) : (A.res K).toGS ≅ A.toGS :=
  (Ad.canonical K A.toGS).iso (Ad.unit _ _)

def along (j : L →+* K) (h : j.comp (algebraMap K L) = .id _)
    (h' : (algebraMap K L).comp j = .id _) (B : AV L) :
    (B.res K).toGS ≅ (B.bc j).toGS :=
  let w : RingPushout (algebraMap K L) (.id K) j (algebraMap K K) :=
    let e : L ≃+* K := RingEquiv.ofRingHom j (algebraMap K L) h h'
    (RingPushout.id (algebraMap K L)).ofEquiv e rfl h
  B.toGS.resBC w ≪≫ unit K (B.bc j)

def mapIso {A B : AV L} (e : A.toGS ≅ B.toGS) :
    (A.res K).toGS ≅ (B.res K).toGS :=
  GS.resMapIso K e

lemma map_isog {A B : AV L} (h : A.Isogenous B) : (A.res K).Isogenous (B.res K) := by
  obtain ⟨u, n, hn, v, hu, hv⟩ := h
  refine ⟨GS.resMap K u, n, hn, GS.resMap K v, ?_, ?_⟩
  · change GS.resMap K u ≫ GS.resMap K v = _
    rw [← GS.resMap_comp, hu, map_nsmul, GS.resMap_id]
    rfl
  · change GS.resMap K v ≫ GS.resMap K u = _
    rw [← GS.resMap_comp, hv, map_nsmul, GS.resMap_id]
    rfl

-- Same argument as OAI/NumberTheory/BirchSwinnertonDyer/SurfaceTheorem.lean res_dim.
lemma dim (B : AV L) : (B.res K).dim = finrank K L * B.dim := by
  rw [← B.toGS.finrank_lie, Module.finrank_mul_finrank, ← (B.resLie K).finrank_eq]
  exact (B.res K).finrank_lie.symm

variable {K} (L)

lemma onto (B : AV L) (pos : 0 < B.dim) (le : (B.res K).dim ≤ B.dim) :
    Function.Surjective (algebraMap K L) := by
  rw [dim] at le
  have e : finrank K L = 1 := le_antisymm ((mul_le_mul_iff_left₀ pos).mp (by rwa [one_mul]))
    finrank_pos
  exact (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp e).2

variable (K) in
lemma tower_step {n} (h : finrank K L = n) :
    n ∣ finrank F L ∧
    (n = finrank F L → Function.Surjective (algebraMap F K)) := by
  subst n
  rw [← finrank_mul_finrank F K L]
  refine ⟨dvd_mul_left _ _, fun e => ?_⟩
  have h : finrank F K = 1 :=
    Nat.eq_of_mul_eq_mul_right (show 0 < finrank K L from finrank_pos)
      ((Eq.symm e).trans (one_mul _).symm)
  exact (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h).2

/-- Iterated vs single restriction. -/
def collapse (A : AV K) : (Out L A .full).toGS ≅ ((A.bc (algebraMap K L)).res ℚ).toGS :=
  double ℚ K _

variable {A B : AV K}

def outIso (e : A.toGS ≅ B.toGS) : (Out L A .full).toGS ≅ (Out L B .full).toGS :=
  collapse L A ≪≫ mapIso ℚ (A := A.bc _) (B := B.bc _) ((GS.baseChange _).mapIso e)
  ≪≫ (collapse L B).symm

lemma out_isog (h : A.Isogenous B) : (Out L A .full).Isogenous (Out L B .full) :=
  .trans (.of_iso (collapse L A)) (.trans (map_isog ℚ (A := A.bc _) (B := B.bc _) (h.bc _))
    (.of_iso (collapse L B).symm))

end Towers

namespace Towers

variable {K F M N : Type} [Field K] [Field F] [Field M] [Field N]
  [NumberField K] [NumberField F] [NumberField M] [NumberField N]
  [Algebra K F] [Algebra K M] [Algebra F N]
variable {L : Type} [Field L] [NumberField L] [Algebra L F] [Algebra L N] [IsScalarTower L F N]

variable (K F M N) in
def square [Algebra M N] (sq : RingPushout (algebraMap K F) (algebraMap K M)
    (algebraMap F N) (algebraMap M N))
    (B : AV L) :
    (Out M ((B.bc (algebraMap L F)).res K) .full).toGS ≅ (Out N B .full).toGS :=
  let C := B.bc (algebraMap L F)
  let D := C.bc (algebraMap F N)
  let e : ((C.res K).bc (algebraMap K M)).toGS ≅ (D.res M).toGS :=
    C.toGS.resBC sq
  collapse M _ ≪≫ mapIso ℚ e ≪≫ double ℚ M D ≪≫
  mapIso ℚ (B.toGS.bcEq (IsScalarTower.algebraMap_eq L F N).symm) ≪≫
  (collapse N B).symm

variable (K F)

open scoped TensorProduct

lemma pushout (b : M →+* N)
    (comm : (algebraMap F N).comp (algebraMap K F) = b.comp (algebraMap K M))
    (gen : ∀ P : IntermediateField F N, (∀ x, b x ∈ P) → ∀ x, x ∈ P)
    (deg : finrank F N = finrank K M) :
    RingPushout (algebraMap K F) (algebraMap K M) (algebraMap F N) b := by
  have p := RingPushout.tensorProduct K F M
  let h := p.desc _ _ comm
  let f : (F ⊗[K] M) →ₐ[F] N := .mk h (fun x => congr($(p.desc_left (w := comm)) x))
  let P := f.range.toIntermediateField (fun x hx =>
    f.range.inv_mem_of_algebraic (x := ⟨x,hx⟩) (Algebra.IsAlgebraic.isAlgebraic _))
  have cover (x) : b x ∈ P := ⟨_, congr($(p.desc_right (w := comm)) x)⟩
  have surj : Function.Surjective f.toLinearMap := gen P cover

  have inj : Function.Injective f.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [finrank_baseChange, deg])).mpr surj
  exact p.ofEquiv (RingEquiv.ofBijective h ⟨inj, surj⟩) (p.desc_left (w := comm)) (p.desc_right (w := comm))

end Towers


variable {K L : Base} {M N : Type} [Field M] [Field N] [NumberField N]
  [Algebra K M] [Algebra L N]
variable {m : Mark} {j : M →ₐ[K] Ω} {d : N →ₐ[ℚ] Ω}

local notation "T" => d.fieldRange
local notation "F" => m.unramified T

namespace Diagram

variable (m d) in
def upper : F →ₐ[ℚ] N :=
  d.equivFieldRange.symm.toAlgHom.comp (IntermediateField.inclusion inf_le_left)

instance : NumberField F :=
  haveI := FiniteDimensional.of_injective (upper m d).toLinearMap (upper m d).injective
  NumberField.of_module_finite ℚ _

local instance : Algebra F N := (upper m d).toRingHom.toAlgebra

lemma upper_eq (x : F) : d (algebraMap F N x) = x :=
  congrArg Subtype.val (d.equivFieldRange.apply_symm_apply _)

lemma unram : m.J ≤ (F).fixingSubgroup := fun _ hg x => x.property.2 ⟨_,hg⟩

variable (D : Diagram m L j d)

abbrev alg : Algebra L F := (into (baseLeg L d) D.right).toRingHom.toAlgebra

abbrev entry : Algebra K F := inclusionAlg D.left

include D

lemma tower : letI := D.alg; IsScalarTower L F N := by
  let := D.alg
  refine IsScalarTower.of_algebraMap_eq fun x => d.injective (upper_eq (algebraMap L F x)).symm

lemma rank : finrank F N = finrank K M := by
  let := inclusionAlg (show F ≤ T from inf_le_left)
  let e : N ≃ₐ[F] T := {
    __ := d.equivFieldRange.toRingEquiv
    commutes' x := Subtype.ext (upper_eq x) }
  exact e.toLinearEquiv.finrank_eq.trans D.size

lemma included : image j ≤ T := D.field.symm ▸ le_sup_right

def across : M →+* N :=
  d.equivFieldRange.symm.toRingHom.comp
    (j.toRingHom.codRestrict T (fun x => D.included ⟨x,rfl⟩))

lemma across_eq (x) : d (D.across x) = j x :=
  congrArg Subtype.val (d.equivFieldRange.apply_symm_apply _)

lemma gen (P : IntermediateField F N) (h : ∀ x, D.across x ∈ P) (x : N) : x ∈ P := by
  have le : T ≤ (P.restrictScalars ℚ).map d := calc
    _ = F ⊔ image j := D.field
    _ ≤ (P.restrictScalars ℚ).map d := sup_le (fun y hy => ⟨_, P.algebraMap_mem (⟨y,hy⟩ : F), upper_eq _⟩) (by
      rintro _ ⟨x,rfl⟩; exact ⟨_, h x, D.across_eq x⟩)
  obtain ⟨y, hy, he⟩ := le ⟨x,rfl⟩
  exact d.injective he ▸ hy

variable [NumberField K] [NumberField L] [NumberField M] (B : AV L)

def candidate : AV K :=
  letI := D.entry
  letI := D.alg
  (B.bc (algebraMap L F)).res K

def identify : (Out M (D.candidate B) .full).toGS ≅ (Out N B .full).toGS :=
  letI := D.entry
  letI := D.alg
  haveI : IsScalarTower L F N := D.tower
  letI := D.across.toAlgebra
  have comm : (algebraMap F N).comp (algebraMap K F) = D.across.comp (algebraMap K M) :=
    RingHom.ext fun x => d.injective ((upper_eq (algebraMap K F x)).trans
      ((D.across_eq (algebraMap K M x)).trans (j.commutes x)).symm)
  Towers.square K F M N (Towers.pushout K F _ comm D.gen D.rank) B

variable {B}

omit [NumberField M] in
lemma grades (A : AV K) (pos : 0 < B.dim) (dim : A.dim = (D.candidate B).dim) :
    Grades m j A.spec B.spec d := by
  let := D.entry
  let := D.alg
  have : IsScalarTower L F N := D.tower
  have step := Towers.tower_step L F N D.rank
  have base (e : finrank K M = finrank L N) : F = (baseLeg L d).fieldRange := by
    refine le_antisymm (fun x hx => ?_) D.right
    obtain ⟨y, hy⟩ := step.2 e (⟨x,hx⟩ : F)
    exact ⟨y, congrArg Subtype.val hy⟩
  refine ⟨step.1, base, fun e le => ?_⟩
  rw [A.spec_dim, B.spec_dim, dim] at le
  have surj := Towers.onto (K := K) F (B.bc (algebraMap L F)) (by rwa [AV.dim_bc])
    (le.trans (AV.dim_bc B _).symm.le)
  have left : F ≤ K := by
    intro x hx
    obtain ⟨y,hy⟩ := surj (⟨x,hx⟩ : F)
    rw [← show (y : Ω) = x from congrArg Subtype.val hy]
    exact y.property

  exact ⟨(le_antisymm D.left left).trans (base e),
    le_antisymm D.included (D.field.trans (sup_eq_right.mpr (left.trans image_le))).le⟩

end Diagram
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery
