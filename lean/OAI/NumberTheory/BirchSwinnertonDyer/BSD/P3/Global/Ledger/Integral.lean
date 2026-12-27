module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Digits
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Bank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.QLength
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.LCFinite.Primary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.QBase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Small
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor

/-!
# Trace and saturation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

universe u
open Vol Probe Probe.RAb SharedCat QForm
open scoped ENNReal
namespace Ledger

variable {P : Probe.{u}} [P.Saturated]
variable {X Y Z W : QForm P}
attribute [local irreducible] Frac.functor

section Compare

variable {C : Type*} [Category* C] [Abelian C]
variable {A A' B D D' : C}

theorem compare_epi {i : A ⟶ B} {p : B ⟶ D} {q : B ⟶ D'} [Epi p] [Epi q]
    (h : ExactPair i p) (h' : ExactPair i q) :
    ∃ u, IsIso u ∧ p ≫ u = q :=
  ⟨h.desc q h'.zero, ⟨h'.desc p h.zero, by rw [← cancel_epi p,
    h.g_desc_assoc, h'.g_desc, Category.comp_id], by rw [← cancel_epi q,
    h'.g_desc_assoc, h.g_desc, Category.comp_id]⟩, h.g_desc ..⟩

theorem compare_mono {i : A ⟶ B} {j : A' ⟶ B} [Mono i] [Mono j] {p : B ⟶ D}
    (h : ExactPair i p) (h' : ExactPair j p) :
    ∃ u, IsIso u ∧ u ≫ j = i :=
  ⟨h'.lift i h.zero, ⟨h.lift j h'.zero, by rw [← cancel_mono i, Category.assoc,
    h.lift_f, h'.lift_f, Category.id_comp], by rw [← cancel_mono j, Category.assoc,
    h'.lift_f, h.lift_f, Category.id_comp]⟩, h'.lift_f ..⟩

theorem image_epi (p : A ⟶ B) [Epi p] (f : B ⟶ D) :
    imageSubobject (p ≫ f) = imageSubobject f := by
  rw [Subobject.image_comp, Subobject.image_eq_top_iff.mpr (inferInstance : Epi p),
    Subobject.push_top]

end Compare

variable {F G : Form P}

abbrev seed (F : Form P) : F.src ⟶ F.toQ.generic :=
  Frac.ι none F.src

@[reassoc]
theorem src_seed (p : F ⟶ G) :
    Form.srcMap p ≫ seed G = seed F ≫ genericMap (Form.homQ p) := by
  rw [genericMap_homQ, Frac.ι_map]

/-- Integral structure arising from a model, embedded in the generic part. -/
def Integral (X : QForm P) (L : Subobject X.generic) : Prop :=
  ∃ (F : Form P) (e : F.toQ ⟶ X), IsIso e ∧ Mono (seed F) ∧
    (imageSubobject (seed F)).push (genericMap e) = L

omit [P.Saturated] in
theorem seed_mono (h : Mono F.hom) : Mono (seed F) := by
  have : Mono (seed F ≫ F.toQ.toArch) := F.toQ.ι_toArch.symm ▸ h
  exact mono_of_mono _ F.toQ.toArch

theorem integral (h : Mono X.model.hom) :
    Integral X (imageSubobject (seed X.model)) :=
  ⟨X.model, 𝟙 X, inferInstance, seed_mono h, by rw [genericMap_id, Subobject.push_id]⟩

open scoped ZeroObject

/-- Remove the kernel of the rationalization of the discrete group. -/
theorem trim (F : Form P) :
    ∃ (G : Form P) (p : F ⟶ G), Epi p ∧ IsIso (Form.homQ p) ∧ Mono (seed G) := by
  have z : kernel.ι (seed F) ≫ F.hom = 0 := by
    calc
      _ = kernel.ι (seed F) ≫ seed F ≫ F.toQ.toArch := by rw [F.toQ.ι_toArch]
      _ = 0 := by rw [← Category.assoc, kernel.condition, zero_comp]
  have small : LCFinite (kernel (seed F)) :=
    F.kernel_finite.of_mono (kernel.lift _ _ z)
  let K : Form P := Form.of (0 : kernel (seed F) ⟶ 0) small.isForm
  let i : K ⟶ F := Form.homMk (kernel.ι (seed F)) 0 (by rw [comp_zero]; exact z.symm)
  have si : Form.srcMap i = kernel.ι (seed F) := Form.srcMap_homMk ..
  let p := cokernel.π i
  have e : ExactPair (Form.homQ i) (Form.homQ p) :=
    (ExactPair.cokernel i).map (Form.rat P)
  have es : ExactPair (kernel.ι (seed F)) (Form.srcMap p) := by
    rw [← si]
    exact (ExactPair.cokernel i).map (Form.srcFunctor P)
  have h : Form.homQ i = 0 := by
    apply genericMap_injective
    apply Frac.hom_ext F.toQ.local_generic
    rw [genericMap_zero, comp_zero, ← src_seed, si]
    exact kernel.condition _
  have : Mono (Form.homQ p) := by
    rw [← Subobject.kernel_eq_bot_iff, ← pair_iff.mp e, Subobject.image_eq_bot_iff]
    exact h
  refine ⟨_, p, inferInstance, isIso_of_mono_of_epi _, ?_⟩
  rw [← Subobject.kernel_eq_bot_iff]
  apply Subobject.pull_injective (Form.srcMap p)
  rw [← Subobject.kernel_comp, src_seed, kernelSubobject_comp_mono,
    Subobject.pull_bot, ← pair_iff.mp es]
  exact (pair_iff.mp (ExactPair.kernel (seed F))).symm

theorem present (p : F.toQ ⟶ Y) [Epi p] :
    ∃ (G : Form P) (q : F ⟶ G) (e : G.toQ ⟶ Y),
      Epi q ∧ IsIso e ∧ Mono (seed G) ∧ Form.homQ q ≫ e = p := by
  obtain ⟨K, s, g, hs, h⟩ := Form.exists_roof (L := (kernel p).model) (kernel.ι p)
  have eg : ExactPair (Form.homQ g) p := by
    rw [← h, exactPair_epi_comp_iff]
    exact ExactPair.kernel _
  obtain ⟨G, t, ht, ht', hm⟩ := trim (cokernel g)
  have eg' : ExactPair (Form.homQ g) (Form.homQ (cokernel.π g ≫ t)) := by
    rw [Form.homQ_comp, exactPair_comp_mono_iff]
    exact (ExactPair.cokernel g).map (Form.rat P)
  obtain ⟨e, he, w⟩ := compare_epi eg' eg
  exact ⟨G, _, e, inferInstance, he, hm, w⟩

theorem Integral.push {L : Subobject X.generic} (h : Integral X L) (p : X ⟶ Y) [Epi p] :
    Integral Y (L.push (genericMap p)) := by
  obtain ⟨F, e, he, _, rfl⟩ := h
  obtain ⟨G, q, d, hq, hd, m, w⟩ := present (e ≫ p)
  refine ⟨G, d, hd, m, ?_⟩
  rw [← Subobject.push_comp, ← genericMap_comp, ← w, genericMap_comp, Subobject.push_comp,
    ← Subobject.image_comp _ (genericMap (Form.homQ q)), ← src_seed, image_epi]

theorem Integral.pull {L : Subobject X.generic} (h : Integral X L) (i : Y ⟶ X) [Mono i] :
    Integral Y (L.pull (genericMap i)) := by
  obtain ⟨F, e, he, m, rfl⟩ := h
  obtain ⟨G, q, d, _, hd, m', w⟩ := present (e ≫ cokernel.π i)
  let k := kernel.ι q
  have e1 : ExactPair (Form.homQ k) (Form.homQ q) :=
    (ExactPair.kernel q).map (Form.rat P)
  have e2 : ExactPair (Form.homQ k ≫ e) (cokernel.π i) :=
    (exactPair_iff (𝟙 _) e d (Category.id_comp _) w.symm).mp e1
  obtain ⟨a, ha, ha'⟩ := compare_mono e2 (ExactPair.cokernel i)
  refine ⟨kernel q, a, ha, ?_, ?_⟩
  · have : Mono (seed (kernel q) ≫ genericMap (Form.homQ k)) := by
      rw [← src_seed]; infer_instance
    exact mono_of_mono _ (genericMap (Form.homQ k))
  apply Subobject.push_injective (genericMap i)
  rw [← Subobject.push_comp, ← genericMap_comp, ha', Subobject.push_pull]
  have e3 : ExactPair (Form.srcMap k) (Form.srcMap q) :=
    (ExactPair.kernel q).map (Form.srcFunctor P)
  have e4 : ExactPair (genericMap i) (genericMap (cokernel.π i)) :=
    (ExactPair.cokernel i).map (genericFunctor P)
  rw [pair_iff.mp e4, genericMap_comp, Subobject.push_comp, ← Subobject.image_comp,
    ← src_seed, Subobject.image_comp, pair_iff.mp e3, ← Subobject.push_comp]
  rw [← Subobject.image_comp, inf_comm, ← Subobject.push_pull,
    ← Subobject.kernel_comp, Category.assoc, ← genericMap_comp, ← w, genericMap_comp,
    ← Category.assoc, kernelSubobject_comp_mono, ← src_seed, kernelSubobject_comp_mono]

def m : Stats (QForm P) where
  rank := QForm.rank
  e := .of QForm.entropy
  finite {X} := X.entropy_ne_top.mpr
  faithful {X} := X.entropy_eq_zero.mp

theorem Integral.full {L : Subobject X.generic} (h : Integral X L)
    (r : m.r X = 0) : L = ⊤ := by
  obtain ⟨F, e, he, _, rfl⟩ := h
  have : Epi (seed F) :=
    (F.toQ.finite_model_iff.mpr ((QForm.rank.len_iso (asIso e)).trans r)).epi_frac _
  rw [← Subobject.image_comp, Subobject.image_eq_top_iff]
  infer_instance

def Clean (X : QForm P) : Prop := Mono X.toArch

omit [P.Saturated] in
theorem clean (h : Mono X.model.hom) : Clean X := by
  have : Mono (X.toArch ≫ Frac.ι none _) := by
    have e : X.toArch ≫ Frac.ι none _ = (Frac.functor none).map X.model.hom := by
      apply Frac.hom_ext (Frac.isLocal_obj _ _)
      rw [X.ι_toArch_assoc, Frac.ι_map]
    rw [e]; infer_instance
  exact mono_of_mono _ (Frac.ι none _)

theorem Clean.of_mono (h : Clean X) (i : Y ⟶ X) [Mono i] : Clean Y := by
  unfold Clean at h
  have : Mono (Y.toArch ≫ archMap i) := by rw [← toArch_naturality]; infer_instance
  exact mono_of_mono _ (archMap i)

theorem Clean.eq_zero (h : Clean X) {f : Y ⟶ X} (e : archMap f = 0) : f = 0 := by
  unfold Clean at h
  apply genericMap_injective
  rw [← cancel_mono X.toArch, toArch_naturality, e, comp_zero, genericMap_zero, zero_comp]

theorem onto_clean (X : QForm P) :
    ∃ (Y : QForm P) (p : X ⟶ Y), Epi p ∧ Clean Y ∧ Mono (archMap p) ∧ m.r X = m.r Y := by
  refine ⟨X.lat.toQ, X.πLat, X.ses_T.epi, ?_, ?_, rfl⟩
  · exact (inferInstance : Mono X.lat.toArch)
  · rw [X.archMap_πLat]
    exact (inferInstance : Mono (𝟙 X.arch))

def Liquid (q : W ⟶ X) : Prop := Epi q ∧ Clean X

theorem saturation (A : Subobject W) :
    ∃ T, A ≤ T ∧ m.r.size A = m.r.size T ∧ Liquid T.proj ∧
      ∀ f, Subobject.MapsTo f A A → Subobject.MapsTo f T T := by
  obtain ⟨X, p, hp, c, j, r⟩ := onto_clean A.quot
  let T := kernelSubobject (A.proj ≫ p)
  have e1 : ExactPair T.arrow (A.proj ≫ p) :=
    pair_iff.mpr T.image_arrow
  obtain ⟨u, hu, _⟩ := compare_epi T.subSC_shortExact.exact.pair e1
  refine ⟨T, ?_, ?_, ⟨inferInstance, c.of_mono u⟩, ?_⟩
  · rw [Subobject.le_kernel_iff, ← Category.assoc, Subobject.le_iff_arrow_proj.mp (le_refl A), zero_comp]
  · have e : m.r A.quot = m.r T.quot := r.trans (QForm.rank.len_iso (asIso u)).symm
    rwa [m.r_quot, m.r_quot, sub_right_inj] at e
  · intro f h
    have z : archMap (T.arrow ≫ A.proj) = 0 := by
      rw [← cancel_mono (archMap p), ← archMap_comp, Category.assoc, e1.zero,
        archMap_zero, zero_comp]
    change T.push f ≤ kernelSubobject (A.proj ≫ p)
    rw [← T.image_arrow, ← Subobject.image_comp, Subobject.image_le_kernel_iff]
    apply c.eq_zero
    rw [Category.assoc, ← Category.assoc f, ← h.proj_quot, Category.assoc A.proj,
      ← Category.assoc, archMap_comp, z, zero_comp]

variable {ι : Type} [Fintype ι]

abbrev wide (u : Rows ι X W) : Rows ι X.generic W.generic :=
  u.fmap (genericFunctor P)

abbrev high (u : Rows ι X W) : Rows ι X.arch W.arch :=
  u.fmap (archFunctor P)

theorem matches_toArch (u : Rows ι X W) :
    (wide u).Matches (high u) X.toArch W.toArch :=
  ⟨fun i => (toArch_naturality (u.π i)).symm⟩

theorem Clean.rows (h : Clean W) (u : Rows ι X W) : Clean X :=
  letI : Mono W.toArch := h
  (matches_toArch u).mono

theorem Integral.rows {L : Subobject W.generic} (h : Integral W L)
    (u : Rows ι X W) : Integral X ((wide u).cut L) := by
  obtain ⟨F, e, he, hm, rfl⟩ := h
  let G := arr F ι
  let s : Rows ι G F := std F ι
  let v : Rows ι G.toQ F.toQ := s.fmap (Form.rat P)
  let d := v.diag u e
  let vs : Rows ι G.src F.src := s.fmap (Form.srcFunctor P)
  have h1 : vs.Matches (wide v) (seed G) (seed F) :=
    ⟨fun i => (src_seed (s.π i)).symm⟩
  have h2 := v.matches_diag u e
  have : Mono d := h2.mono
  have : Epi d := h2.epi
  refine ⟨G, d, isIso_of_mono_of_epi _, h1.mono, ?_⟩
  rw [h1.image]
  exact (h2.fmap (genericFunctor P)).push _

section Cut

variable (A B : Subobject X) (f : X ⟶ Y) (C : Subobject Y)

theorem cut_eq : rationalCut A = imageSubobject (genericMap A.arrow) := rfl

theorem cut_le_iff : rationalCut A ≤ rationalCut B ↔ A ≤ B :=
  Subobject.fmap_le_fmap_iff (genericFunctor P) A B

theorem cut_push : rationalCut (A.push f) = (rationalCut A).push (genericMap f) :=
  Subobject.fmap_push (genericFunctor P) f A

theorem cut_pull : rationalCut (C.pull f) = (rationalCut C).pull (genericMap f) :=
  Subobject.fmap_pull (genericFunctor P) f C

theorem cut_inf : rationalCut (A ⊓ B) = rationalCut A ⊓ rationalCut B :=
  Subobject.fmap_inf (genericFunctor P) A B

theorem cut_sup : rationalCut (A ⊔ B) = rationalCut A ⊔ rationalCut B :=
  Subobject.fmap_sup (genericFunctor P) A B

theorem cut_top : rationalCut (⊤ : Subobject X) = ⊤ :=
  Subobject.fmap_top (genericFunctor P)

theorem cut_bot : rationalCut (⊥ : Subobject X) = ⊥ :=
  Subobject.fmap_bot (genericFunctor P)

theorem cut_kernel : rationalCut (kernelSubobject f) = kernelSubobject (genericMap f) :=
  Subobject.fmap_kernel (genericFunctor P) f

theorem cut_image : rationalCut (imageSubobject f) = imageSubobject (genericMap f) :=
  Subobject.fmap_image (genericFunctor P) f

theorem cut_proj : rationalCut A = kernelSubobject (genericMap A.proj) := by
  rw [← cut_kernel, A.kernel_proj]

theorem cut_rows (u : Rows ι Y X) :
    rationalCut (u.cut A) = (wide u).cut (rationalCut A) :=
  u.fmap_cut (genericFunctor P) A

end Cut

end Ledger

end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
