module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Germs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Parallel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Precision.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Quotient
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ProductCost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Filtered

/-!
# Exactness proof for constant sequences

Although we use entire series consisting of tame coefficients, we
may freely apply a fixed, not necessarily tame, arrow to every slot
of a jet even at exponential precision: automatic continuity shows
that at any positive exponential rate this costs `o(1)` per slot,
hence `o(N)` overall. In particular we can make non-tame changes of
coordinates to reduce exactness questions to a strict case, with
uniform estimates on balls.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ
open _root_.CategoryTheory CategoryTheory Limits Vol Precision Filter Probe Probe.RAb
open scoped ENNReal Topology

variable {S : Probe} [S.Saturated] {X Y Z : Ban ℂ S}

variable (i : Index) (P : Idx)

/-- Precision-dependent jet list, as a functor on all arrows. -/
@[instance_reducible]
def diag : Ban ℂ S ⥤ (i.site S).RAb where
  obj X := asObj i (fun N => JetObj (P.n N) X)
  map f := asMap i (good_diag P f)
  map_id X := by
    rw [← asMap_id]
  map_comp f g := by
    rw [← asMap_comp]

lemma diag_map (f : X ⟶ Y) :
    (diag i P).map f = asMap i (good_diag P f) := rfl

lemma asJet_const {f : X ⟶ Y} (hf : Tame f) :
    (asJet i P).map (Entire.const hf) = (diag i P).map f := by
  rw [asJet_map, diag_map]
  exact asMap_congr (fun _ => jAt_const _ _ hf)

instance : (diag (S := S) i P).Additive where
  map_add := by
    intro _ _ f g
    rw [diag_map, diag_map, diag_map, ← asMap_add]

private lemma ses_diag_strict (K : X.Space) :
    IsSES ((diag i P).map K.ι) ((diag i P).map K.π) := by
  have h₁ : IsStrictMono (fun N => Ban.mapPi (fun _ : Fin (P.n N) => K.ι)) := by
    refine ⟨1, fun _ r hr => ?_⟩
    rw [one_mul, Ban.pi_ball_eq, Ban.pi_ball_eq, Ban.mapPi_hom, Part.preimage_piMap]
    exact le_rfl
  have h₂ : IsStrictEpi (fun N => Ban.mapPi (fun _ : Fin (P.n N) => K.π)) := by
    refine ⟨2, fun _ r hr => ?_⟩
    rw [Ban.pi_ball_eq, Ban.pi_ball_eq, Ban.mapPi_hom, Part.image_piMap]
    exact Part.pi_mono (fun _ => K.quot_le_image (by linarith))
  refine ⟨⟨by simp [← Functor.map_comp], ?_⟩,
    mono_asMap i (good_diag P _) h₁, epi_asMap i (good_diag P _) h₂⟩
  apply (ShortComplex.exact_iff_image_eq_kernel _).mpr
  refine exact_asMap i (good_diag P _) (good_diag P _) h₁ h₂ (fun N => ?_)
  apply Subobject.part_injective
  rw [Subobject.part_image, Subobject.part_kernel, Ban.mapPi_hom, Ban.mapPi_hom,
    ← Part.pi_top, ← Part.pi_bot, Part.image_piMap, Part.preimage_piMap]
  congr 1
  funext
  rw [← Subobject.part_image, ← Subobject.part_kernel,
    K.image_ι, ← Ban.sub_ker, K.ker_π]

lemma epi_diag (f : X ⟶ Y) [Epi f.hom] : Epi ((diag i P).map f) := by
  rw [← Ban.π_coimageArrow f, Functor.map_comp]
  have := (ses_diag_strict i P (Ban.ker f)).epi
  infer_instance

lemma ses_diag {f : X ⟶ Y} {g : Y ⟶ Z} (h : IsSES f.hom g.hom) :
    IsSES ((diag i P).map f) ((diag i P).map g) := by
  have := h.mono
  have := h.epi
  let K := Ban.ker g
  let a : X ⟶ K.obj := Ban.kerLift g f (Ban.hom_ext h.zero)
  have ea : a ≫ K.ι = f := Ban.kerLift_ι ..
  have : Epi a.hom := (Ban.exact_iff_epi_kerLift ..).mp h.exact
  have : Mono (a.hom ≫ K.ι.hom) := by rwa [← Ban.comp_hom, ea]
  have : Mono a.hom := mono_of_mono _ K.ι.hom
  have : IsIso a := (Ban.isIso_hom_iff a).mp (isIso_of_mono_of_epi _)
  refine (ses_diag_strict i P K).of_iso
    ((diag i P).mapIso (asIso a)).symm (Iso.refl _)
    ((diag i P).mapIso (asIso (Ban.coimageArrow g))) ?_ ?_
  · simp [← Functor.map_comp, ea]
  · simp [K, ← Functor.map_comp]

variable (B : Disk) {f : X ⟶ Y} {g : Y ⟶ Z}

theorem epi_asJet_const (hf : Tame f) [Epi f.hom] :
    Epi ((asJet i P).map (Entire.const hf)) := by
  rw [asJet_const]
  exact epi_diag ..

theorem ses_asJet_const (hf : Tame f) (hg : Tame g) (h : IsSES f.hom g.hom) :
    IsSES ((asJet i P).map (Entire.const hf)) ((asJet i P).map (Entire.const hg)) := by
  rw [asJet_const, asJet_const]
  exact ses_diag i P h

theorem epi_O_const (hf : Tame f) [Epi f.hom] :
    Epi ((O i B).map (Entire.const hf)) := by
  constructor
  intro Z a b hab
  apply hom_ext
  intro P hp
  have := epi_asJet_const i P hf
  rw [← cancel_epi ((asJet i P).map (Entire.const hf))]
  rw [NatTrans.naturality_assoc, hab, NatTrans.naturality_assoc]

theorem ses_O_const (hf : Tame f) (hg : Tame g) (h : IsSES f.hom g.hom) :
    IsSES ((O i B).map (Entire.const hf)) ((O i B).map (Entire.const hg)) := by
  rw [O_map, O_map]
  apply IsSES.map
  exact IsSES.of_app (fun P => ses_asJet_const i P hf hg h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ
