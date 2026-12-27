module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Beach.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Two.Both
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Two.Jet
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.CommSq.HCart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Preservation


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Two

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex

attribute [local instance] Abelian.hasFiniteBiproducts

section

variable {A : Type*} [Category* A] [Abelian A]

lemma exchange {M L J P Q : CochainComplex A ℤ}
    {m : M ⟶ L} {p : L ⟶ P} {j : J ⟶ L} {q : L ⟶ Q}
    (s : IsSES m p) (t : IsSES j q) (k : ℤ) :
    Nonempty ((mappingFiber (m ≫ q)).homology k ≅
      (mappingFiber (j ≫ p)).homology k) := by
  have a : CommSq (biprod.desc m j) biprod.fst q (m ≫ q) :=
    ⟨by apply biprod.hom_ext' <;> simp [t.zero]⟩
  have b : CommSq (biprod.desc m j) biprod.snd p (j ≫ p) :=
    ⟨by apply biprod.hom_ext' <;> simp [s.zero]⟩
  have ha : QuasiIso a.fiberMap :=
    ((a.flip.hCart_iff_kernel (𝟙 _) (.biprod_inr ..) t (by simp)).mpr inferInstance).flip
  have hb : QuasiIso b.fiberMap :=
    ((b.flip.hCart_iff_kernel (𝟙 _) (.biprod_inl ..) s (by simp)).mpr inferInstance).flip
  exact ⟨(asIso (homologyMap a.fiberMap k)).symm ≪≫ asIso (homologyMap b.fiberMap k)⟩

lemma cellExchange {ι : Type} [Preorder ι] [Finite ι] (c : Cell ι)
    {M L J P Q : ι ⥤ A} {m : M ⟶ L} {p : L ⟶ P} {j : J ⟶ L} {q : L ⟶ Q}
    (s : IsSES m p) (t : IsSES j q) (k : ℤ) {a : J ⟶ P} (h : j ≫ p = a) :
    Nonempty ((mappingFiber (c.cochainFunctor.map (m ≫ q))).homology k ≅
      (mappingFiber (c.cochainFunctor.map a)).homology k) := by
  rw [← h, Functor.map_comp, Functor.map_comp]
  exact exchange (s.map _) (t.map _) k

end

open Common P4 Raw Formal
open scoped Formal.Lengths
open Push Beach

variable {C : Context} {S : Finset Nat.Primes}
variable (D : Sheet C) (M : FRep (GalS ℚ S))
variable {A : Sample (hub C S).Valid}
variable (a : (coast D M).Cut A)

lemma actual_jet (v : Place ℚ) (t : Sky C S) (d : WithTop ℝ) (h : d < ⊤) :
    ActualProbe ((tide D M v).J t d : PIP C) := by
  induction d with
  | top => exact (lt_irrefl _ h).elim
  | coe d => exact ⟨_,⟨jetIso D M v t d⟩⟩

lemma actual_cut (h : a.Real) (k : ℤ) : ActualProbe (a.Q k) :=
  fiber_image (guests C) ((simplex A.block).offset (-1)) a.manifest.arrow
    (fun i => parts_image (guests C) (a.manifest.parts.map ((evaluation ..).obj i))
      (fun v => actual_jet D M v.val (A.stars.obj i) _ (h v i)))
    (fun i => actual_Y D M (A.stars.obj i)) k

lemma thin_slot (h : a.Real) (v) (i) :
    Thin ((cokernel (a.level v).mark.arrow).obj i) :=
  (flimsyOut C).essImage.prop_of_iso
    (PreservesCokernel.iso ((evaluation ..).obj i) (a.level v).mark.arrow).symm
    (thin_jet D M v.val (A.stars.obj i) _ (h v i).ne)

lemma thin_cut (h : a.Real) (k : ℤ) : Thin (a.Q k) := by
  let R := (Functor.whiskeringLeft _ _ (PIP C)).obj A.stars
  let Y := Parts.pi (fun v => R.obj ((coast D M).tide v).L)
  let z (v) := (a.level v).mark.arrow
  let Z := Parts.pi (fun v => cokernel (z v))
  have t : IsSES (a.manifest.parts.diag Y z) (Y.diag Z (fun v => cokernel.π (z v))) :=
    a.manifest.parts.isSES_of_π Y Z _ _ _ _ (fun _ => Parts.diag_π ..)
      (fun _ => Parts.diag_π ..) (fun v => .cokernel (z v))
  have s := (Impl.principal D M .b).map R Y
  have e : a.manifest.parts.diag Y z ≫ Y.desc (fun v => R.map ((coast D M).arrow v))
      = a.manifest.arrow :=
    a.manifest.parts.ι_ext fun v => by
      erw [Parts.ι_diag_assoc, Parts.ι_desc, a.manifest.ι_arrow]
      rfl
  obtain ⟨w⟩ := cellExchange ((simplex A.block).offset (-1)) s t k e
  refine (flimsyOut C).essImage.prop_of_iso w
    (fiber_image (flimsyOut C) _ _ (fun i => thin_mer D M (A.stars.obj i)) ?_ k)
  exact fun i => parts_image (flimsyOut C) (Z.map ((evaluation ..).obj i))
    (fun v => thin_slot D M a h v i)

public theorem finite (h : a.Real) (k : ℤ) : FinLen (a.Q k) :=
  finite_of_thin (actual_cut D M a h k) (thin_cut D M a h k)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Two
