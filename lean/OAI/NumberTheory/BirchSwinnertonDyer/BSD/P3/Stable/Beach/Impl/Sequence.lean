module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Beach.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Extension.Beam
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Acyclic

/-!
# The principal-part sequence on all stars

Exact sequences extend by the subdivision lemma. On depth kernels
the meromorphic term vanishes, giving a direct sum. This sum of
local kernels equals the kernel of the center-to-quotient map,
giving the clarity condition.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars
open Common P4 Raw Formal
open Push

namespace Beach.Impl

variable {C : Context} {S : Finset Nat.Primes}
variable (D : Sheet C) (M : FRep (GalS ℚ S))

def mer (c : Child) : Extension ((home M).systemC c D ⋙ Pro.const) stage.valid :=
  (((home M).subdivisionC c D).post _).extension stage.domain

def locs (c : Child) (v : SPlace ℚ S) : (mer D M c).wide ⟶ slots D M v.val c :=
  (mer D M c).map stage.domain (localExt D M c v.val)
    (Functor.whiskerRight (((rational S).locRoute M v.val).systemMapC c D) Pro.const)

abbrev quo (c : Child) (v : SPlace ℚ S) : slots D M v.val c ⟶ (extend D M c).wide :=
  (localExt D M c v.val).map stage.domain (extend D M c)
    (Functor.whiskerRight ((rational_partitions S).systemQuotC c D M v) Pro.const)

abbrev send := (Functor.whiskeringRight (Subtype (small C S)) (IP C) (PIP C)).obj Pro.const

lemma principal (c : Child) : RowSES (locs D M c) (quo D M c) :=
  (mer D M c).map_row stage.domain (I := SPlace ℚ S)
    (fun v => localExt D M c v.val) (extend D M c)
    (((home M).regularProC c D).epic_wide (mer D M c))
    (f := fun v => Functor.whiskerRight (((rational S).locRoute M v.val).systemMapC c D) Pro.const)
    (g := fun v => Functor.whiskerRight ((rational_partitions S).systemQuotC c D M v) Pro.const)
    (.of_app fun a => ((rational_partitions S).principalSystemSESC c D M).map
      ((evaluation ..).obj a ⋙ Pro.const))

theorem epi_inlet (a : Sky C S) : Epi (inlet D M a).arrow :=
  ((principal D M .b).map ((evaluation ..).obj a) (inlet D M a).parts).epi

def Ykb : (extend D M .k).wide ⟶ (coast D M).Y :=
  (extend D M .k).map stage.domain (extend D M .b) (send.map ((home M).systemYTag D).kb)

lemma center_ses : IsSES (Ykb D M) (coast D M).q :=
  (extend D M .k).map_ses stage.domain (extend D M .b) (extend D M .f)
    (((home M).regularProYC .k D).epic_wide _)
    (.of_app fun a => (((home M).systemYTag D).ses.app a).map Pro.const)

lemma zero_mer : IsZero (mer D M .k).wide :=
  (mer D M .k).isZero_wide stage.domain
    (send.map_isZero ((home M).isZero_systemTag_k D))

lemma quo_kb (v : SPlace ℚ S) :
    kb D M v.val ≫ quo D M .b v = quo D M .k v ≫ Ykb D M := by
  let f := ((rational S).localSystemTag D M v.val).kb
  let E (c) := localExt D M c v.val
  have e : (E .k).descend (E .b) (kb D M v.val) = send.map f :=
    (Category.id_comp _).trans (Category.comp_id _)
  have h : (E .k).map stage.domain (E .b) (send.map f) = kb D M v.val := by
    rw [← e]
    exact (E .k).map_descend' stage.domain (E .b) _
  rw [← h]
  unfold quo Ykb
  erw [← Extension.map_comp, ← Extension.map_comp]
  refine congrArg _ ((send.map_comp f _).symm.trans ?_)
  exact (congrArg send.map ((rational_partitions S).systemQuot_relates D M v).kb).trans
    (send.map_comp _ _)

theorem clear : (coast D M).Clear := by
  intro a
  let P := Parts.pi (fun v : SPlace ℚ S => (slots D M v.val .k).obj a)
  let g := P.desc (fun v => (quo D M .k v).app a)
  have : IsIso g :=
    ((principal D M .k).map ((evaluation ..).obj a) P).isIso_g_iff.mpr
      (((evaluation ..).obj a).map_isZero (zero_mer D M))
  let R := (coast D M).sky a
  let e := P.diagIso R.parts (fun v => roofIso D M v.val a)
  have h : e.hom ≫ R.arrow = g ≫ (Ykb D M).app a := by
    refine P.ι_ext fun v => ?_
    dsimp only [e,g]
    erw [Parts.diagIso_hom, Parts.ι_diag_assoc, R.ι_arrow, Parts.ι_desc_assoc]
    exact (roofIso_arrow_assoc D M v.val a _).trans (NatTrans.congr_app (quo_kb D M v) a)
  refine ((center_ses D M).app a).of_iso ((asIso g).symm ≪≫ e) (Iso.refl _)
    (Iso.refl _) ?_ ((Category.id_comp _).trans (Category.comp_id _).symm)
  change (inv g ≫ e.hom) ≫ R.arrow = _ ≫ 𝟙 _
  erw [Category.assoc, h, IsIso.inv_hom_id_assoc, Category.comp_id]

end Beach.Impl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
