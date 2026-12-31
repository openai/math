module

public import OAI.NumberTheory.Langlands.TriAc
public import OAI.NumberTheory.Langlands.IsCharge
public import OAI.NumberTheory.Langlands.Price.MassDef
public import OAI.NumberTheory.Langlands.BiproDefs
public import OAI.NumberTheory.Langlands.Price.RankDef
public import OAI.NumberTheory.Langlands.AbelLength
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Length.LengthBipro
import OAI.NumberTheory.Langlands.Price.Hrank
import OAI.NumberTheory.Langlands.AbelBipro
import OAI.NumberTheory.Langlands.MassSplit

/-! # Charges and rank on finite biproducts -/

namespace OAI.NumberTheory.Langlands

open CategoryTheory Limits
open scoped ZeroObject

variable {C : TriCat.{0}} {G : Type*} [AddCommGroup G] {q : C → G}
  {ι : Type*} [Fintype ι] {X : ι → C.ac}

lemma sums (h : ∀ A B, q (A ⊞ B) = q A + q B)
    (iso : ∀ {A B}, (A ≅ B) → q A = q B) (zero : q 0 = 0)
    (P : BiproData X) :
    q (C.unpack P.obj) = ∑ i, q (C.unpack (X i)) := by
  refine Fintype.induction_empty_option
    (P := fun ι => ∀ {X : ι → C.ac} (P : BiproData X),
      q (C.unpack P.obj) = ∑ i, q (C.unpack (X i))) ?_ ?_ ?_ ι P
  · intro α β _ e ih X P
    let := Fintype.ofEquiv β e.symm
    rw [← e.sum_comp]
    exact ih (P.reindex e)
  · intro X P
    simpa using (iso ((P.iso.trans (BiproData.empty X).iso.symm).untri)).trans zero
  · intro _ _ ih X P
    let B := biproData (fun i => X (some i))
    rw [iso (P.iso.trans (BiproData.option X B).iso.symm).untri, Fintype.sum_option,
      ← ih B]
    exact h ..

public lemma IsCharge.biproData (h : IsCharge q) (B : BiproData X) :
    q (C.unpack B.obj) = ∑ i, q (C.unpack (X i)) :=
  sums (fun _ _ => h (C.biprod_tri _ _).ext) h.iso h.zero B

public lemma Price.r_biproData (P : Price C) (p : ℝ) (B : BiproData X) :
    P.r p (C.unpack B.obj) = ∑ i, P.r p (C.unpack (X i)) :=
  sums (P.r_biprod p) (P.r_iso p) (P.r_low (P.low_zero p (isZero_zero _))) B

public lemma Price.mass_biproData (P : Price C) (B : BiproData X) :
    P.mass (C.unpack B.obj) = ∑ i, P.mass (C.unpack (X i)) :=
  sums P.mass_biprod P.mass_iso P.mass_zero B

end OAI.NumberTheory.Langlands

public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {ι : Type*} [Fintype ι]

lemma Length.rk_biproData {C : Ac} [Abel C] {G : Type*} [AddCommMonoid G] [PartialOrder G]
    (ℓ : Length C G) {X Y : ι → C}
    (A : BiproData X) (B : BiproData Y)
    (f : ∀ i, Mor (X i) (Y i)) (g : Mor A.obj B.obj)
    (h : ∀ i, A.incl i ≫ₐ g = f i ≫ₐ B.incl i) :
    ℓ.rk g = ∑ i, ℓ.rk (f i) := by
  have e : g ≫ₐ B.iso.hom = A.iso.hom ≫ₐ bipro.map f := by
    refine A.ext_out (fun i => ?_)
    rw [← Mor.seq_assoc, h, Mor.seq_assoc, B.incl_iso_hom,
      ← Mor.seq_assoc (A.incl i), A.incl_iso_hom, bipro.incl_map]
  rw [← ℓ.rk_seq_monic g B.iso.hom_isIso.monic, e,
    ℓ.rk_epic_seq A.iso.hom_isIso.epic, ℓ.rk_bipro_map]

lemma Price.rk_biproData {C : TriCat.{0}} (P : Price C) (p : ℝ) {X Y : ι → C.ac}
    (A : BiproData X) (B : BiproData Y)
    (f : ∀ i, Mor (X i) (Y i)) (g : Mor A.obj B.obj)
    (h : ∀ i, A.incl i ≫ₐ g = f i ≫ₐ B.incl i) :
    P.rk p g.untri = ∑ i, P.rk p (f i).untri := by
  let F := P.coh p
  simp only [← P.sine_rk_Hmap]
  refine (P.sine p).rk_biproData (F.mapBipro A) (F.mapBipro B)
    (fun i => F.map (f i)) (F.map g) (fun i => ?_)
  change F.map _ ≫ₐ F.map g = F.map _ ≫ₐ F.map _
  rw [← AF.map_seq, h, AF.map_seq]

end OAI.NumberTheory.Langlands
