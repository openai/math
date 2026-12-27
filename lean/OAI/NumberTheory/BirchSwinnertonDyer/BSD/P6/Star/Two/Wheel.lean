module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Two.Read
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.KummerLoc

/-!
# Two-descent via signs at embeddings

In the nonsplit situation described by `Wheel`, read H¹ classes in
square classes over the extension. Prove this identifies H¹ with
the kernel-of-norm subgroup. Include evaluation on points and local
compatibility.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Two
open Common CRep CategoryTheory Function

variable {K : Type} [Field K]

/-- Geometric two-torsion identified with even sign vectors on
the embeddings of an odd-degree extension. -/
structure Wheel (A : AV K) (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L] where
  sign {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] (i : L →ₐ[K] Ω) :
    ntors (A.pts Ω) 2 →+ ZMod 2
  natural {Ω Ω' : Type} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
      [Field Ω'] [IsAlgClosed Ω'] [Algebra K Ω'] (f : Ω →ₐ[K] Ω') (i : L →ₐ[K] Ω) (t) :
    sign (f.comp i) (ntors.map 2 (A.map _ f.comp_algebraMap) t) = sign i t
  injective : Injective (fun t (i : L →ₐ[K] AlgebraicClosure K) => sign i t)
  image (s : (L →ₐ[K] AlgebraicClosure K) → ZMod 2) :
    (∃ t, ∀ i, sign i t = s i) ↔ ∑ i, s i = 0
  odd : Odd (Module.finrank K L)

namespace Wheel
variable {A : AV K} {L F E : Type} [Field L] [Field F] [Field E]
  [Algebra K L] [Algebra K F] [Algebra K E] [FiniteDimensional K L] (w : Wheel A L)

section

variable {R S : Type} [Field R] [Field S] (a b : ZMod 2)

def ε (a : ZMod 2) : R := if a = 0 then 1 else -1

@[simp] lemma ε_zero : (ε 0 : R) = 1 := _root_.ite_eq_left rfl

@[simp] lemma ε_sq : (ε a : R)^2 = 1 := by unfold ε; split <;> norm_num

lemma ε_add : (ε (a+b) : R) = ε a * ε b := by
  have two (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide
  rcases two a with rfl|rfl <;> rcases two b with rfl|rfl <;>
    simp [ε, show (1:ZMod 2)+1 = 0 by decide]

lemma ε_sum {ι : Type} (s : Finset ι) (f : ι → ZMod 2) :
    (ε (∑ i ∈ s, f i) : R) = ∏ i ∈ s, ε (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s h ih => rw [Finset.sum_insert h, Finset.prod_insert h, ε_add, ih]

lemma ε_map {M : Type} [FunLike M R S] [RingHomClass M R S] (f : M) :
    f (ε a) = ε a := by unfold ε; split <;> simp

lemma ε_eq_one [CharZero R] : (ε a : R) = 1 ↔ a = 0 := by
  unfold ε
  split <;> simp [*, neg_eq_iff_add_eq_zero]

end

/-! ## Specialization at an embedding -/

section Field
variable (j : L →ₐ[K] F)

abbrev leaf : L →ₐ[K] AlgebraicClosure F :=
  (IsScalarTower.toAlgHom K F _).comp j

omit [FiniteDimensional K L] in
lemma leaf_fixed (τ : GalAbs F) :
    (τ.restrictScalars K).toAlgHom.comp (leaf j) = leaf j :=
  AlgHom.ext (fun x => τ.commutes (j x))

def character : (A.bc (algebraMap K F)).torsGal 2 ⟶ muRep F 2 :=
  Hom.ofAdd {
    toFun t := muRep.mk (ε (w.sign (leaf j) t)) (ε_sq _)
    map_zero' := muRep.ext (by change ε (w.sign _ 0) = 1; rw [map_zero, ε_zero])
    map_add' a b := muRep.ext (by
      change ε (w.sign _ (_+_)) = ε _ * ε _; rw [map_add, ε_add])
  } (fun τ t => muRep.ext (by
    have h := w.natural (τ.restrictScalars K).toAlgHom (leaf j) t
    rw [leaf_fixed] at h
    exact (congrArg ε h).trans (ε_map _ τ).symm))
    continuous_of_discreteTopology

variable [CharZero F]

/-- Square class given by the sign character at a leaf. -/
def vk : Classes (A.bc (algebraMap K F)) →+ Sq F :=
  (Sq.kummer F).symm.toAddMonoidHom.comp (w.character j).H1.toAddMonoidHom

/-- Evaluation on Kummer classes. -/
def eval : A.pts F →+ Sq F :=
  (w.vk j).comp ((A.bc (algebraMap K F)).kummerMod 2)

lemma vk_eq_sc (z : ((A.bc (algebraMap K F)).torsGal 2).Z1) {x : F} (hx : x ≠ 0) :
    w.vk j (H1.mk z) = sc x ↔
    ∃ y : AlgebraicClosure F, y^2 = algebraMap F _ x ∧
      ∀ τ : GalAbs F, τ y = ε (w.sign (leaf j) (z τ)) * y := by
  rw [← (Sq.kummer F).injective.eq_iff,
    show Sq.kummer F (w.vk j (H1.mk z)) = H1.mk ((w.character j).Z1 z) from
      (Sq.kummer F).apply_symm_apply _,
    sc_of_ne hx, Sq.kummer_mk, eq_comm, muRep.kummer_eq_mk_iff]
  refine exists_congr fun y => and_congr_right fun h => forall_congr' fun τ => ?_
  change y^2 = algebraMap F _ x at h
  rw [eq_div_iff, eq_comm]
  · rfl
  · rintro rfl
    rw [sq, mul_zero] at h
    exact ((map_ne_zero _).mpr hx) h.symm

/-- Convenience: calculate the evaluation by exhibiting square roots
with a sign law on halves. -/
lemma eval_eq (P : A.pts F) {x : F} (hx : x ≠ 0)
    (h : ∀ Q : A.pts (AlgebraicClosure F),
      2 • Q = A.map _ (IsScalarTower.toAlgHom K F _).comp_algebraMap P →
      ∃ y : AlgebraicClosure F, y^2 = algebraMap F _ x ∧
        ∀ (τ : GalAbs F) (t : ntors (A.pts (AlgebraicClosure F)) 2),
          t.val = A.map _ (τ.restrictScalars K).toAlgHom.comp_algebraMap Q - Q →
            (τ y = y ↔ w.sign (leaf j) t = 0)) :
    w.eval j P = sc x := by
  let B := A.bc (algebraMap K F)
  obtain ⟨z, hz⟩ := H1.mk_surjective (B.kummerMod 2 P)
  obtain ⟨Q,hQ,ht⟩ := (B.kummerMod_eq_mk_iff 2 P z).mp hz.symm
  obtain ⟨y,hy,hg⟩ := h Q hQ
  change w.vk j (B.kummerMod 2 P) = _
  rw [← hz, w.vk_eq_sc _ _ hx]
  refine ⟨y,hy,fun τ => ?_⟩
  unfold ε
  classical
  have e := hg τ (z τ) (ht τ)
  split <;> rename_i hbit
  · rw [one_mul]
    exact e.mpr hbit
  · rw [neg_one_mul]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp
      (by rw [← map_pow, hy, τ.commutes])).resolve_left (mt e.mp hbit)

end Field

/-! ## Coherent square roots on embeddings -/

section Geometric
local notation "T" => A.torsGal 2
local notation "Ω" => AlgebraicClosure K
local notation "I" => (L →ₐ[K] Ω)

/-- Action on embeddings. -/
def shift (g : GalAbs K) : Equiv.Perm I :=
  AlgEquiv.arrowCongr (AlgEquiv.refl ..) g

omit [FiniteDimensional K L] in
lemma shift_mul (g h : GalAbs K) (i : I) :
    shift (g*h) i = shift g (shift h i) := rfl

def bit (i : I) : T →+ ZMod 2 := w.sign i

lemma shift_sign (g : GalAbs K) (i : I) (t : T) :
    w.bit (shift g i) ((T).ρ g t) = w.bit i t :=
  w.natural g.toAlgHom i t

/-- Twisted conjugacy of the square roots. -/
def Witness (z : (T).Z1) (x : L) (b : I → Ω) : Prop :=
  (∀ i, b i ^ 2 = i x) ∧
  ∀ g : GalAbs K, ∀ i, g (b i) =
    ε (w.bit (shift g i) (z g)) * b (shift g i)

omit [FiniteDimensional K L] in
lemma transitive (i j : I) : ∃ g : GalAbs K, shift g i = j := by
  obtain ⟨g,h⟩ := exists_gal_postcomp i j
  exact ⟨g, AlgHom.ext h⟩

/-- Extend a compatible square root at one embedding to a whole twisted tuple. -/
lemma exists_tuple (z : (T).Z1) (x : L) (i : I) (y : Ω) (hy : y^2 = i x)
    (h : ∀ g : GalAbs K, shift g i = i → g y = ε (w.bit i (z g)) * y) :
    ∃ b, w.Witness z x b := by
  let f (g : GalAbs K) (j : I) (t : Ω) := ε (w.bit (shift g j) (z g)) * g t
  have law (g r : GalAbs K) (j t) :
      f (g*r) j t = f g (shift r j) (f r j t) := by
    dsimp only [f]
    rw [shift_mul, z.mul, AlgEquiv.mul_apply, map_mul, ε_map]
    rw [map_add, ε_add, shift_sign, mul_assoc]
  choose s hs using transitive i
  let b j := f (s j) i y
  have eq (j : I) (g : GalAbs K) (hg : shift g i = j) : b j = f g i y := by
    let r := (s j)⁻¹ * g
    have he : s j * r = g := mul_inv_cancel_left _ _
    have hr : shift r i = i := (shift (s j)).injective (by rw [← shift_mul, he, hg, hs])
    have fix : f r i y = y := by
      dsimp only [f]
      rw [h r hr, hr, ← mul_assoc, ← sq, ε_sq, one_mul]
    rw [← he, law, fix, hr]
  refine ⟨b, ?_, ?_⟩
  · intro j
    dsimp only [b, f]
    rw [mul_pow, ε_sq, one_mul, ← map_pow, hy]
    exact DFunLike.congr_fun (hs j) x
  · intro g j
    rw [eq (shift g j) (g*s j) (by rw [shift_mul, hs]), law, hs]
    change g (b j) = _ * (ε _ * g (b j))
    rw [← mul_assoc, ← sq, ε_sq, one_mul]

lemma vk_restrict_iff [CharZero F] (j : L →ₐ[K] F)
    (u : Ω →ₐ[K] AlgebraicClosure F) (i : I) (hi : u.comp i = leaf j)
    (z : (T).Z1) {x : F} (hx : x ≠ 0) :
    w.vk j (Classes.restrict A u (H1.mk z)) = sc x ↔
      ∃ y : AlgebraicClosure F, y^2 = algebraMap F _ x ∧
        ∀ τ : GalAbs F, τ y = ε (w.bit i (z (GalAbs.restrict u τ))) * y := by
  let r := mapZ1 (GalAbs.restrict u) ((A.galPtsRes u).ctors 2) z
  have h (τ : GalAbs F) :
      w.sign (leaf j) (r τ) = w.bit i (z (GalAbs.restrict u τ)) := by
    rw [← hi]
    exact w.natural u i _
  refine (w.vk_eq_sc j r hx).trans ?_
  refine exists_congr fun _ => and_congr_right fun _ => forall_congr' fun τ => ?_
  erw [h τ]

lemma vk_witness [CharZero K] [CharZero F] (z : (T).Z1) {x : L} (hx : x ≠ 0)
    {b} (h : w.Witness z x b) (j : L →ₐ[K] F) (u : Ω →ₐ[K] AlgebraicClosure F) :
    w.vk j (Classes.restrict A u (H1.mk z)) = sc (j x) := by
  have hb : Bijective (fun i : I => u.comp i) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ e => AlgHom.ext fun x => u.injective (DFunLike.congr_fun e x), by
        rw [AlgHom.card, AlgHom.card]⟩
  obtain ⟨i,hi⟩ := hb.surjective (leaf j)
  apply (w.vk_restrict_iff j u i hi z ((map_ne_zero _).mpr hx)).mpr
  refine ⟨u (b i), by rw [← map_pow, h.1]; exact DFunLike.congr_fun hi x, ?_⟩
  intro τ
  have fix : shift (GalAbs.restrict u τ) i = i := by
    ext a
    have e : u (i a) = algebraMap F _ (j a) := DFunLike.congr_fun hi a
    apply u.injective
    change u (GalAbs.restrict u τ (i a)) = u (i a)
    rw [GalAbs.restrict_apply, e, τ.commutes]
  rw [← GalAbs.restrict_apply, h.2, fix, map_mul, ε_map]

variable [CharZero L]

/-- Look at the distinguished sign after restriction to L. -/
def read : Classes A →+ Sq L :=
  (w.vk (AlgHom.id _ _)).comp (Classes.restrict A (GalAbs.lift K L))

variable [CharZero K]

lemma read_sc (z : (T).Z1) {x : L} (hx : x ≠ 0) :
    w.read (H1.mk z) = sc x ↔ ∃ b, w.Witness z x b := by
  let j := AlgHom.id K L
  let u := GalAbs.lift K L
  constructor
  · let i := GalAbs.embedding u
    intro h
    obtain ⟨y,hy,ht⟩ := (w.vk_restrict_iff j u i
      (AlgHom.ext (GalAbs.embedding_commutes u)) z hx).mp h
    obtain ⟨y,rfl⟩ := GalAbs.lift_surjective u y
    apply w.exists_tuple z x i y
    · exact u.injective ((map_pow u y 2).trans (hy.trans (GalAbs.embedding_commutes u x).symm))
    · intro g hg
      obtain ⟨τ,rfl⟩ : ∃ τ, GalAbs.restrict u τ = g :=
        (GalAbs.mem_range_restrict u g).mpr (fun a => DFunLike.congr_fun hg a)
      apply (show Injective u from u.injective)
      rw [GalAbs.restrict_apply, ht, map_mul, ε_map]
  · rintro ⟨_, hb⟩
    exact w.vk_witness z hx hb j u

lemma vk_restrict [CharZero F] (j : L →ₐ[K] F)
    (u : Ω →ₐ[K] AlgebraicClosure F) (c : Classes A) :
    w.vk j (Classes.restrict A u c) = Sq.map j.toRingHom (w.read c) := by
  obtain ⟨z,rfl⟩ := H1.mk_surjective c
  obtain ⟨x,hx,he⟩ := (w.read (H1.mk z)).exists_rep
  obtain ⟨b,hb⟩ := (w.read_sc z hx).mp he.symm
  rw [← he, Sq.map_sc]
  exact w.vk_witness z hx hb j u

end Geometric
end Wheel

/-! ## Kummer and local compatibility -/

namespace Classes
variable {A : AV K} {F E : Type} [Field F] [Field E] [Algebra K F] [Algebra K E]

lemma restrict_mk (u : AlgebraicClosure K →ₐ[K] AlgebraicClosure F)
    (z : (A.torsGal 2).Z1) [CharZero F] (P : A.pts F) :
    (A.bc (algebraMap K F)).kummerMod 2 P = restrict A u (H1.mk z) ↔
    ∃ Q : A.pts (AlgebraicClosure F), 2 • Q = A.extend F _ P ∧
      ∀ τ : GalAbs F, A.mapPts u (z (GalAbs.restrict u τ)).val =
        A.mapPts (τ.restrictScalars K).toAlgHom Q - Q := by
  let r := mapZ1 (GalAbs.restrict u) ((A.galPtsRes u).ctors 2) z
  exact (A.bc (algebraMap K F)).kummerMod_eq_mk_iff 2 P r

lemma further [CharZero F] [CharZero E] (c : Classes A)
    (u : AlgebraicClosure K →ₐ[K] AlgebraicClosure F)
    (P : A.pts F) (h : (A.bc (algebraMap K F)).kummerMod 2 P = restrict A u c)
    (i : F →ₐ[K] E) :
    ∃ f, (A.bc (algebraMap K E)).kummerMod 2 (A.mapPts i P) = restrict A f c := by
  let := i.toRingHom.toAlgebra
  have : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq' i.comp_algebraMap.symm
  let v := GalAbs.lift F E
  let j := v.restrictScalars K
  obtain ⟨z,rfl⟩ := H1.mk_surjective c
  obtain ⟨Q,hQ,ht⟩ := (restrict_mk ..).mp h
  refine ⟨j.comp u, (restrict_mk ..).mpr ⟨A.mapPts j Q, ?_, ?_⟩⟩
  · have e : j.comp (IsScalarTower.toAlgHom K F _) =
        (IsScalarTower.toAlgHom K E _).comp i :=
      AlgHom.ext fun x => (v.commutes x).trans (IsScalarTower.algebraMap_apply ..)
    rw [← map_nsmul, hQ]
    unfold GS.extend
    rw [GS.mapPts_mapPts, GS.mapPts_mapPts, e]
  · intro τ
    let σ := GalAbs.restrict v τ
    have e : j.comp (σ.restrictScalars K).toAlgHom =
        (τ.restrictScalars K).toAlgHom.comp j :=
      AlgHom.ext (GalAbs.restrict_apply v τ)
    have g : GalAbs.restrict (j.comp u) τ = GalAbs.restrict u σ := by
      ext x
      apply embedding_injective (j.comp u)
      rw [GalAbs.restrict_apply, AlgHom.comp_apply, AlgHom.comp_apply, GalAbs.restrict_apply]
      exact (GalAbs.restrict_apply v τ _).symm
    rw [g, ← GS.mapPts_mapPts, ht, map_sub, GS.mapPts_mapPts, GS.mapPts_mapPts, e]

lemma restrict_kummer [CharZero K] [CharZero F] (P : A.pts K)
    (u : AlgebraicClosure K →ₐ[K] AlgebraicClosure F) :
    restrict A u (A.kummerMod 2 P) =
      (A.bc (algebraMap K F)).kummerMod 2 (A.extend K F P) := by
  obtain ⟨z,hz⟩ := H1.mk_surjective (A.kummerMod 2 P)
  rw [← hz]
  exact ((restrict_mk ..).mpr (((A.kummerMod_eq_mk_iff ..).mp hz.symm).loc u)).symm

end Classes

namespace Wheel
variable {A : AV K} {L F E : Type} [Field L] [Field F] [Field E]
  [Algebra K L] [Algebra K F] [Algebra K E] [FiniteDimensional K L] (w : Wheel A L)
  [CharZero K] [CharZero L] [CharZero F] [CharZero E]

lemma read_kummer (P : A.pts K) :
    w.read (A.kummerMod 2 P) = w.eval (AlgHom.id K L) (A.extend K L P) := by
  rw [read, AddMonoidHom.comp_apply, Classes.restrict_kummer]; rfl

/-- If restriction of a class is Kummer of a point, the value in the
degree-odd extension can be read after any prolongation via evaluation
there on that same point. -/
lemma eval_local (c : Classes A)
    (u : AlgebraicClosure K →ₐ[K] AlgebraicClosure F)
    (P : A.pts F)
    (h : (A.bc (algebraMap K F)).kummerMod 2 P = Classes.restrict A u c)
    (i : F →ₐ[K] E) (j : L →ₐ[K] E) :
    w.eval j (A.mapPts i P) = Sq.map j.toRingHom (w.read c) := by
  obtain ⟨f,hf⟩ := Classes.further c u P h i
  exact (congrArg (w.vk j) hf).trans (w.vk_restrict j f c)

end Wheel

/-! ## Kernel of norm -/

namespace Sq
variable (K) {L : Type} [Field L] [Algebra K L]

/-- Norm on square classes. -/
def norm : Sq L →+ Sq K :=
  lift ((mk K).comp (MonoidHom.toAdditive (Units.map (Algebra.norm K))))
    (fun _ => two_nsmul _)

lemma norm_mk (x : Lˣ) :
    norm K (mk L (.ofMul x)) =
      mk K (.ofMul (Units.map (Algebra.norm K) x)) :=
  rfl

@[simp] lemma norm_sc [FiniteDimensional K L] (x : L) :
    norm K (sc x) = sc (Algebra.norm K x) := by
  rcases eq_or_ne x 0 with rfl|h
  · rw [Algebra.norm_zero, sc_zero, map_zero, sc_zero]
  rw [sc_of_ne h, norm_mk, ← sc_unit]; rfl

end Sq

namespace Wheel
variable {A : AV K} {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]
    (w : Wheel A L)
local notation "Ω" => AlgebraicClosure K
local notation "I" => (L →ₐ[K] Ω)
local notation "T" => A.torsGal 2

lemma ext_bit {t t' : T} (h : ∀ i, w.bit i t = w.bit i t') : t = t' :=
  w.injective (funext h)

lemma sum_bit (t : T) : ∑ i, w.bit i t = 0 :=
  (w.image _).mp ⟨t, fun _ => rfl⟩

variable [CharZero K]

include w in
lemma sum_const (a : ZMod 2) : (∑ _ : I, a) = a := by
  rw [Finset.sum_const, Finset.card_univ, AlgHom.card]
  obtain ⟨k,hk⟩ := w.odd
  rw [hk, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul,
    show ((2:ℕ):ZMod 2) = 0 by decide]
  simp

include w in
lemma tors_eq_zero (x : ntors (A.pts K) 2) : x = 0 := by
  let t : T := ntors.map 2 A.galPoint x
  have h (g : GalAbs K) : (T).ρ g t = t := Subtype.ext (A.ρ_galPoint g x.val)
  have ht : t = 0 := w.ext_bit fun i => by
    have he (j : I) : w.bit j t = w.bit i t := by
      obtain ⟨g,rfl⟩ := transitive i j
      simpa only [h] using w.shift_sign g i t
    calc
      w.bit i t = ∑ _ : I, w.bit i t := (w.sum_const _).symm
      _ = ∑ j, w.bit j t := Finset.sum_congr rfl fun j _ => (he j).symm
      _ = _ := by rw [sum_bit, map_zero]
  apply Subtype.ext
  change x.val = 0
  apply A.galPoint_injective
  rw [map_zero]
  exact congrArg Subtype.val ht

include w in
lemma card_ntors : Nat.card (ntors (A.pts K) 2) = 1 :=
  Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun x y => (w.tors_eq_zero x).trans (w.tors_eq_zero y).symm⟩, ⟨0⟩⟩

lemma norm_square {x : L} {b : I → Ω} (hb : ∀ i, b i ^ 2 = i x) :
    Sq.norm K (sc x) = 0 ↔ ∀ g : GalAbs K, g (∏ i, b i) = ∏ i, b i := by
  rw [Sq.norm_sc, sc_eq_zero, isSquare_iff_exists_sq]
  have h : algebraMap K Ω (Algebra.norm K x) = (∏ i, b i)^2 := by
    rw [Algebra.norm_eq_prod_embeddings, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => (hb i).symm
  constructor
  · rintro ⟨a,ha⟩ g
    rw [ha, map_pow] at h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h.symm with e|e <;>
      simp [e, g.commutes]
  · intro hfix
    obtain ⟨a,ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr hfix
    exact ⟨a, (algebraMap K Ω).injective (by rw [h, map_pow, ha])⟩

lemma norm_read [CharZero L] (c : Classes A) :
    Sq.norm K (w.read c) = 0 := by
  obtain ⟨z,rfl⟩ := H1.mk_surjective c
  obtain ⟨x,hx,he⟩ := (w.read (H1.mk z)).exists_rep
  obtain ⟨b,hb⟩ := (w.read_sc z hx).mp he.symm
  rw [← he, norm_square hb.1]
  intro g
  rw [map_prod]
  simp_rw [hb.2]
  rw [Finset.prod_mul_distrib, Equiv.prod_comp, ← ε_sum, Equiv.sum_comp (shift g)
    (fun i => w.bit i (z g)), sum_bit, ε_zero, one_mul]

section
variable {R : Type} [Field R]
lemma exists_ε {x y : R} (h : x^2 = y^2) : ∃ a, x = ε a * y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
  · exact ⟨0, by rw [h, ε_zero, one_mul]⟩
  · exact ⟨1, by rw [h]; simp [ε]⟩

lemma ε_injective [CharZero R] : Injective (ε (R := R)) := by
  intro a b e
  rw [← sub_eq_zero, sub_eq_add_neg, ZMod.neg_eq_self_mod_two, ← ε_eq_one (R := R),
    ε_add, e, ← sq, ε_sq]
end

lemma injective_read [CharZero L] : Injective w.read := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  obtain ⟨z,rfl⟩ := H1.mk_surjective c
  obtain ⟨b,hb⟩ := (w.read_sc z one_ne_zero).mp (hc.trans sc_one.symm)
  have hb' (i) : ∃ a, b i = ε a := by
    simpa only [mul_one] using (exists_ε (x := b i) (y := 1) (by rw [hb.1, map_one, one_pow]))
  choose s hs using hb'
  obtain ⟨t,ht⟩ : ∃ t : T, ∀ i, w.bit i t = s i - ∑ j, s j :=
    (w.image _).mpr (by rw [Finset.sum_sub_distrib, w.sum_const, sub_self])
  refine (H1.mk_eq_zero_iff z).mpr ⟨t,Z1.ext fun g => w.ext_bit ?_⟩
  intro j
  change w.bit j ((T).ρ g t - t) = _
  obtain ⟨i,rfl⟩ := (shift g).surjective j
  rw [map_sub, shift_sign, ht, ht, sub_sub_sub_cancel_right, sub_eq_iff_eq_add]
  apply ε_injective (R := Ω)
  rw [ε_add, ← hs (shift g i), ← hb.2, hs, ε_map]

open Filter Topology

/-- Conversely, construct twisted tuple cocycles by measuring the failure
of Galois symmetry of any square roots. -/
lemma tuple_of_norm (x : L) (hx : x ≠ 0) (hn : Sq.norm K (sc x) = 0)
    (b : I → Ω) (hb : ∀ i, b i ^ 2 = i x) :
    ∃ z, w.Witness z x b := by
  have ne (i) : b i ≠ 0 := by
    exact left_ne_zero_of_mul (by rw [← sq, hb]; exact (map_ne_zero _).mpr hx)
  have one (g : GalAbs K) : ∃ t, ∀ i,
      g (b i) = ε (w.bit (shift g i) t) * b (shift g i) := by
    choose s hs using fun i => exists_ε (x := g (b i)) (y := b (shift g i)) (by
      rw [← map_pow, hb, hb]; rfl)
    have he : ∑ i, s i = 0 := by
      rw [← ε_eq_one (R := Ω), ε_sum]
      apply mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr (fun i (_ : i ∈ Finset.univ) => ne i))
      calc
        _ = (∏ i, ε (s i)) * ∏ i, b (shift g i) := by rw [Equiv.prod_comp]
        _ = g (∏ i, b i) := by rw [← Finset.prod_mul_distrib, map_prod]; simp_rw [hs]
        _ = _ := by rw [(norm_square hb).mp hn, one_mul]
    obtain ⟨t,ht⟩ : ∃ t : T, ∀ i, w.bit i t = s ((shift g).symm i) :=
      (w.image _).mpr (by rw [Equiv.sum_comp, he])
    exact ⟨t,fun i => by rw [ht, Equiv.symm_apply_apply, hs]⟩
  choose z hz using one
  have cont : Continuous z := by
    rw [continuous_iff_continuousAt]
    intro g
    apply tendsto_const_nhds.congr'
    have e : ∀ᶠ h in 𝓝 g, ∀ i : I, shift h i = shift g i ∧ h (b i) = g (b i) := by
      rw [eventually_all]
      intro i
      let p := Field.powerBasisOfFiniteOfSeparable K L
      exact ((gal_eventually_eq g (i p.gen)).mono fun h he => p.algHom_ext he).and
        (gal_eventually_eq g (b i))
    filter_upwards [e] with h he
    refine w.ext_bit fun j => ?_
    obtain ⟨i,rfl⟩ := (shift h).surjective j
    apply ε_injective (R := Ω)
    apply mul_right_cancel₀ (ne (shift h i))
    rw [← hz, (he i).1, (he i).2, hz]
  refine ⟨.mk z cont ?_, hb,hz⟩
  intro g h
  refine w.ext_bit fun j => ?_
  obtain ⟨i,rfl⟩ := (shift (g*h)).surjective j
  apply ε_injective (R := Ω)
  apply mul_right_cancel₀ (ne (shift (g*h) i))
  rw [← hz, shift_mul, map_add, shift_sign, ε_add, AlgEquiv.mul_apply, hz, map_mul, ε_map, hz]
  rw [mul_assoc, mul_left_comm]

lemma range_read [CharZero L] :
    w.read.range = (Sq.norm K).ker := by
  ext u
  rw [AddMonoidHom.mem_ker]
  constructor
  · rintro ⟨c,rfl⟩; exact w.norm_read c
  · obtain ⟨x,hx,rfl⟩ := u.exists_rep
    intro hn
    choose b hb using fun i : I =>
      IsAlgClosed.exists_pow_nat_eq (i x) (by decide : 0 < 2)
    obtain ⟨z,h⟩ := w.tuple_of_norm x hx hn b hb
    exact ⟨H1.mk z,(w.read_sc z hx).mpr ⟨_,h⟩⟩

end Wheel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Two
