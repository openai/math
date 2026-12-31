module

public import OAI.NumberTheory.Langlands.AG.QC.Line.Descent

/-!
# Canonical isomorphisms for powers of a line

Characterized by the effect on frames (`Frame.To`).
Primed versions of exponent laws allow specifying the target exponent
and supplying a proof.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace QC.Line

open scoped TensorProduct

variable {k : Type} [CommRing k] {X Y : Space k} {L M : Line X}
  {A : CommAlgCat.{0} k} {x : X A}

/-- Addition of exponents. -/
def powAddIso' (L : Line X) (m n r : ℤ) (h : m + n = r) :
    ((L.pow m).sheaf.tensor (L.pow n).sheaf) ≅ (L.pow r).sheaf :=
  ((L.framing.pow m).mul (L.framing.pow n)).iso (L.framing.pow r)
    L.locallyNonempty_frames (by intros; simp [← h, zpow_add])

/-- Addition of exponents. -/
abbrev powAddIso (L : Line X) (m n : ℤ) :
    ((L.pow m).sheaf.tensor (L.pow n).sheaf) ≅ (L.pow (m + n)).sheaf :=
  L.powAddIso' m n _ rfl

namespace Frame

lemma to_powAddIso' (e : L.Frame x) (m n r : ℤ) (h : m + n = r) :
    ((e.pow m).mul (e.pow n)).To (e.pow r) (L.powAddIso' m n r h).hom := by
  unfold powAddIso'
  apply Framing.to_iso_of
  exact ⟨e, rfl, rfl⟩

lemma to_powAddIso (e : L.Frame x) (m n : ℤ) :
    ((e.pow m).mul (e.pow n)).To (e.pow (m + n)) (L.powAddIso m n).hom :=
  e.to_powAddIso' m n _ rfl

lemma coeff_powAddIso'_hom (e : L.Frame x) (m n r : ℤ) (h : m + n = r) (z) :
    (e.pow r).coeff ((L.powAddIso' m n r h).hom.app x z) =
      ((e.pow m).mul (e.pow n)).coeff z :=
  (e.to_powAddIso' m n r h).coeff z

lemma coeff_powAddIso'_inv (e : L.Frame x) (m n r : ℤ) (h : m + n = r) (z) :
    ((e.pow m).mul (e.pow n)).coeff ((L.powAddIso' m n r h).inv.app x z) =
      (e.pow r).coeff z :=
  (e.to_powAddIso' m n r h).inv.coeff z

end Frame

/-- Multiplication of exponents. -/
def powMulIso' (L : Line X) (m n r : ℤ) (h : m * n = r) :
    ((L.pow m).pow n).sheaf ≅ (L.pow r).sheaf :=
  ((L.framing.pow m).pow n).iso (L.framing.pow r)
    L.locallyNonempty_frames (by intros; simp [← h, zpow_mul])

/-- Multiplication of exponents. -/
abbrev powMulIso (L : Line X) (m n : ℤ) :
    ((L.pow m).pow n).sheaf ≅ (L.pow (m * n)).sheaf :=
  L.powMulIso' m n _ rfl

namespace Frame

lemma to_powMulIso' (e : L.Frame x) (m n r : ℤ) (h : m * n = r) :
    ((e.pow m).pow n).To (e.pow r) (L.powMulIso' m n r h).hom := by
  unfold powMulIso'
  apply Framing.to_iso_of
  exact ⟨e, rfl, rfl⟩

lemma to_powMulIso (e : L.Frame x) (m n : ℤ) :
    ((e.pow m).pow n).To (e.pow (m * n)) (L.powMulIso m n).hom :=
  e.to_powMulIso' m n _ rfl

lemma coeff_powMulIso'_hom (e : L.Frame x) (m n r : ℤ) (h : m * n = r) (z) :
    (e.pow r).coeff ((L.powMulIso' m n r h).hom.app x z) =
      ((e.pow m).pow n).coeff z :=
  (e.to_powMulIso' m n r h).coeff z

lemma coeff_powMulIso'_inv (e : L.Frame x) (m n r : ℤ) (h : m * n = r) (z) :
    ((e.pow m).pow n).coeff ((L.powMulIso' m n r h).inv.app x z) =
      (e.pow r).coeff z :=
  (e.to_powMulIso' m n r h).inv.coeff z

end Frame

/-- Power of an isomorphism. -/
def powIso (L M : Line X) (f : L.sheaf ≅ M.sheaf) (n : ℤ) :
    (L.pow n).sheaf ≅ (M.pow n).sheaf :=
  (L.framing.pow n).iso ((L.framing.transport f).pow n)
    L.locallyNonempty_frames (by intros; simp)

lemma Frame.to_powIso (e : L.Frame x) (f : L.sheaf ≅ M.sheaf) (n : ℤ) :
    (e.pow n).To ((e.transport f).pow n) (L.powIso M f n).hom := by
  unfold powIso
  apply Framing.to_iso_of
  exact ⟨e, rfl, rfl⟩

lemma Frame.To.pow {e : L.Frame x} {d : M.Frame x} {f : L.sheaf ≅ M.sheaf}
    (h : e.To d f.hom) (n : ℤ) :
    (e.pow n).To (d.pow n) (L.powIso M f n).hom := by
  rw [← h.transport_eq]
  exact e.to_powIso f n

/-- Product of like powers to power of product. -/
def mulPowIso (L M : Line X) (n : ℤ) :
    ((L.pow n).sheaf.tensor (M.pow n).sheaf) ≅ ((L.mul M).pow n).sheaf :=
  let a := L.framing.fst M.frames
  let b := M.framing.snd L.frames
  ((a.pow n).mul (b.pow n)).iso ((a.mul b).pow n)
    (L.locallyNonempty_frames.pair M.locallyNonempty_frames) (by intros; simp [mul_zpow])

lemma Frame.to_mulPowIso (e : L.Frame x) (d : M.Frame x) (n : ℤ) :
    ((e.pow n).mul (d.pow n)).To ((e.mul d).pow n) (L.mulPowIso M n).hom := by
  unfold mulPowIso
  apply Framing.to_iso_of
  exact ⟨(e, d), rfl, rfl⟩

/-- Unit into any power of unit. -/
def onePowIso (X : Space k) (n : ℤ) :
    unit X ≅ ((one X).pow n).sheaf :=
  let a := Framing.one (one X).frames
  a.iso (a.pow n) (one X).locallyNonempty_frames (by intros; simp [a])

lemma Frame.to_onePowIso (x : X A) (n : ℤ) :
    (one x).To ((one x).pow n) (onePowIso X n).hom := by
  unfold onePowIso
  apply Framing.to_iso_of
  exact ⟨one x, rfl, rfl⟩

lemma powIso_refl (L : Line X) (n : ℤ) :
    L.powIso L (Iso.refl _) n = Iso.refl _ := by
  refine Iso.ext (L.hom_ext_frame fun e => ?_)
  have h : e.To e (Iso.refl _).hom := Frame.To.id e
  exact (h.pow n).app_eq (Frame.To.id _)

lemma powIso_trans (L M N : Line X) (f : L.sheaf ≅ M.sheaf)
    (g : M.sheaf ≅ N.sheaf) (n : ℤ) :
    L.powIso N (f ≪≫ g) n = L.powIso M f n ≪≫ M.powIso N g n := by
  refine Iso.ext (L.hom_ext_frame fun e => ?_)
  let d : M.Frame _ := e.transport f
  let c : N.Frame _ := d.transport g
  have hf : e.To d f.hom := Frame.To.transport ..
  have hg : d.To c g.hom := Frame.To.transport ..
  have h : e.To c (f ≪≫ g).hom := hf.comp hg
  exact (h.pow n).app_eq ((hf.pow n).comp (hg.pow n))

lemma pull_powAddIso' (f : Y ⟶ X) (L : Line X) (m n r : ℤ) (h : m + n = r) :
    (QC.pull f).mapIso (L.powAddIso' m n r h) = (L.pull f).powAddIso' m n r h := by
  refine Iso.ext ((L.pull f).hom_ext_frame fun {B} {y} e => ?_)
  let d : L.Frame (f.app y) := ⟨e.coeffL⟩
  exact ((d.to_powAddIso' m n r h).pull f).app_eq (e.to_powAddIso' m n r h)

lemma pull_powMulIso' (f : Y ⟶ X) (L : Line X) (m n r : ℤ) (h : m * n = r) :
    (QC.pull f).mapIso (L.powMulIso' m n r h) = (L.pull f).powMulIso' m n r h := by
  refine Iso.ext ((L.pull f).hom_ext_frame fun {B} {y} e => ?_)
  let d : L.Frame (f.app y) := ⟨e.coeffL⟩
  exact ((d.to_powMulIso' m n r h).pull f).app_eq (e.to_powMulIso' m n r h)

lemma pull_powIso (f : Y ⟶ X) (L M : Line X) (g : L.sheaf ≅ M.sheaf) (n : ℤ) :
    (QC.pull f).mapIso (L.powIso M g n) =
      (L.pull f).powIso (M.pull f) ((QC.pull f).mapIso g) n := by
  refine Iso.ext ((L.pull f).hom_ext_frame fun {B} {y} e => ?_)
  let d : L.Frame (f.app y) := ⟨e.coeffL⟩
  exact ((d.to_powIso g n).pull f).app_eq (e.to_powIso (M := M.pull f) _ n)

end QC.Line
end OAI.NumberTheory.Langlands.AG
