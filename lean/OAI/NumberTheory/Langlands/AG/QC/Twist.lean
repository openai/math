module

public import OAI.NumberTheory.Langlands.AG.QC.Line.PowSec

/-!
# Operations on twists

Canonical isomorphisms for adding twist exponents. Multiplication by a
section and by powers of a section. Formulas via frames.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace QC

variable {k : Type} [CommRing k] {X Y : Space k}

/-- Twisting twice. -/
def twistAddIso' (M : QC X) (L : Line X) (m n r : ℤ) (h : m + n = r) :
    (M.twist L m).twist L n ≅ M.twist L r :=
  tensorAssoc .. ≪≫ tensorIso (Iso.refl _) (L.powAddIso' m n r h)

/-- Twisting twice. -/
abbrev twistAddIso (M : QC X) (L : Line X) (m n : ℤ) :
    (M.twist L m).twist L n ≅ M.twist L (m + n) :=
  M.twistAddIso' L m n _ rfl

/-- Zero twist. -/
def twistZeroIso (M : QC X) (L : Line X) :
    M.twist L 0 ≅ M :=
  tensorRid M

open Line

variable {M N : QC X} {L : Line X} {A : CommAlgCat.{0} k} {x : X A}

namespace Line.Frame

lemma untwist_twistAddIso' (e : L.Frame x) (m n r : ℤ) (h : m + n = r) (z) :
    (e.pow r).untwist ((M.twistAddIso' L m n r h).hom.app x z) =
      (e.pow m).untwist ((e.pow n).untwist z) := by
  rw [twistAddIso', Iso.trans_hom, tensorIso_hom, Iso.refl_hom, comp_app]
  rw [(e.to_powAddIso' m n r h).untwist, id_app, untwist_mul]

lemma untwist_twistAddIso'_inv (e : L.Frame x) (m n r : ℤ) (h : m + n = r) (z) :
    (e.pow m).untwist ((e.pow n).untwist ((M.twistAddIso' L m n r h).inv.app x z)) =
      (e.pow r).untwist z := by
  rw [← e.untwist_twistAddIso' m n r h, hom_inv_app]

lemma untwist_twistZeroIso (e : L.Frame x) (z) :
    (M.twistZeroIso L).hom.app x z = (e.pow 0).untwist z :=
  (untwist_one z).symm

lemma untwist_twistZeroIso_inv (e : L.Frame x) (z) :
    (e.pow 0).untwist ((M.twistZeroIso L).inv.app x z) = z := by
  rw [← untwist_twistZeroIso, hom_inv_app]

end Line.Frame

lemma twistAddIso'_naturality (f : M ⟶ N) (L : Line X)
    (m n r : ℤ) (h : m + n = r) :
    tensorHom (tensorHom f (𝟙 _)) (𝟙 _) ≫ (N.twistAddIso' L m n r h).hom =
      (M.twistAddIso' L m n r h).hom ≫ tensorHom f (𝟙 _) := by
  refine L.hom_ext_frame fun e z => (e.pow r).untwist_injective ?_
  rw [comp_app, comp_app, e.untwist_twistAddIso', Frame.untwist_tensorHom_id,
    Frame.untwist_tensorHom_id, Frame.untwist_tensorHom_id, e.untwist_twistAddIso']

lemma pull_twistAddIso' (f : Y ⟶ X) (M : QC X) (L : Line X)
    (m n r : ℤ) (h : m + n = r) :
    (QC.pull f).mapIso (M.twistAddIso' L m n r h) =
      ((QC.pull f).obj M).twistAddIso' (L.pull f) m n r h := by
  unfold twistAddIso'
  rw [← pull_powAddIso']
  rfl

namespace Line

/-- Multiplication by a section of a specified power, between twists. -/
def mulSec (L : Line X) (n : ℤ) (s : (L.pow n).sheaf.Sec) (M : QC X)
    (m r : ℤ) (h : m + n = r) :
    M.twist L m ⟶ M.twist L r :=
  s.right _ ≫ (M.twistAddIso' L m n r h).hom

lemma Frame.untwist_mulSec (e : L.Frame x) (n : ℤ) (s : (L.pow n).sheaf.Sec)
    (m r : ℤ) (h : m + n = r) (z) :
    (e.pow r).untwist ((L.mulSec n s M m r h).app x z) =
      (e.pow n).coeff (s.eval x) • (e.pow m).untwist z := by
  rw [mulSec, comp_app, e.untwist_twistAddIso', Sec.right_app, untwist_tmul, untwist_smul]

section

variable (L : Line X) (n : ℤ) (s : (L.pow n).sheaf.Sec)

lemma mulSec_naturality (f : M ⟶ N) (m r : ℤ) (h : m + n = r) :
    tensorHom f (𝟙 _) ≫ L.mulSec n s N m r h =
      L.mulSec n s M m r h ≫ tensorHom f (𝟙 _) := by
  rw [mulSec, Sec.right_naturality_assoc, twistAddIso'_naturality, mulSec, Category.assoc]

set_option backward.isDefEq.respectTransparency.types false in
lemma pull_mulSec (f : Y ⟶ X) (M : QC X) (m r : ℤ) (h : m + n = r) :
    (QC.pull f).map (L.mulSec n s M m r h) =
      (L.pull f).mulSec n (s.pull f) ((QC.pull f).obj M) m r h := by
  rw [mulSec, mulSec, ← pull_twistAddIso']
  rfl

lemma mulSec_fromZero (M : QC X) :
    L.mulSec n s M 0 n (zero_add n) = (M.twistZeroIso L).hom ≫ s.right M := by
  refine L.hom_ext_frame fun e z => (e.pow n).untwist_injective ?_
  rw [e.untwist_mulSec, comp_app, e.untwist_twistZeroIso, Sec.right_app, Frame.untwist_tmul]

end

/-- Multiplication by a power of a line section. -/
def mulPowSec (L : Line X) (s : L.sheaf.Sec) (n : ℕ) (M : QC X)
    (m r : ℤ) (h : m + n = r) :
    M.twist L m ⟶ M.twist L r :=
  L.mulSec n (L.powSec s n) M m r h

lemma Frame.untwist_mulPowSec (e : L.Frame x) (s : L.sheaf.Sec) (n : ℕ)
    (m r : ℤ) (h : m + n = r) (z) :
    (e.pow r).untwist ((L.mulPowSec s n M m r h).app x z) =
      e.coeff (s.eval x) ^ n • (e.pow m).untwist z := by
  rw [mulPowSec, e.untwist_mulSec, e.coeff_powSec]

section

variable (L : Line X) (s : L.sheaf.Sec)

lemma mulPowSec_naturality (n : ℕ) (f : M ⟶ N) (m r : ℤ) (h : m + n = r) :
    tensorHom f (𝟙 _) ≫ L.mulPowSec s n N m r h =
      L.mulPowSec s n M m r h ≫ tensorHom f (𝟙 _) :=
  L.mulSec_naturality n (L.powSec s n) f m r h

lemma pull_mulPowSec (f : Y ⟶ X) (n : ℕ) (M : QC X) (m r : ℤ) (h : m + n = r) :
    (QC.pull f).map (L.mulPowSec s n M m r h) =
      (L.pull f).mulPowSec (s.pull f) n ((QC.pull f).obj M) m r h := by
  erw [mulPowSec, pull_mulSec, mulPowSec, ← pull_powSec]

lemma mulPowSec_fromZero (n : ℕ) (M : QC X) :
    L.mulPowSec s n M 0 n (zero_add _) = (M.twistZeroIso L).hom ≫ (L.powSec s n).right M :=
  L.mulSec_fromZero _ _ M

lemma mulPowSec_zero (M : QC X) (m : ℤ) :
    L.mulPowSec s 0 M m m (add_zero m) = 𝟙 _ := by
  refine L.hom_ext_frame fun e z => (e.pow m).untwist_injective ?_
  rw [e.untwist_mulPowSec, _root_.pow_zero, one_smul, id_app]

lemma mulPowSec_one (M : QC X) (m r : ℤ) (h : m + 1 = r) :
    L.mulPowSec s 1 M m r h = L.mulSec 1 s M m r h := by
  rw [mulPowSec, powSec_one]
  rfl

lemma mulPowSec_comp (n p : ℕ) (M : QC X) (m r t : ℤ)
    (h : m + n = r) (h' : r + p = t) :
    L.mulPowSec s n M m r h ≫ L.mulPowSec s p M r t h' =
      L.mulPowSec s (n + p) M m t (by omega) := by
  refine L.hom_ext_frame fun e z => (e.pow t).untwist_injective ?_
  rw [comp_app, e.untwist_mulPowSec, e.untwist_mulPowSec, e.untwist_mulPowSec,
    smul_smul, pow_add, mul_comm]

end

end Line
end QC
end OAI.NumberTheory.Langlands.AG
