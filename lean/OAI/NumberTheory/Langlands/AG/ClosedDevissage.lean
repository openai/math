module

public import OAI.NumberTheory.Langlands.AG.Length
import OAI.NumberTheory.Langlands.AG.Devissage
import OAI.NumberTheory.Langlands.PushExact
import OAI.NumberTheory.Langlands.AG.PushMapAt
import OAI.NumberTheory.Langlands.AG.PushScheme
import OAI.NumberTheory.Langlands.AG.QC.Abelian
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.K0.LES
import OAI.NumberTheory.Langlands.AG.ExactPair.Abelian

/-!
# Closed immersion dévissage on G
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace ClosedDevissage

open Space QC

variable {k : Type} [Field k]
    {X Y : Space k} [FTSep X] [FTSep Y] {f : X ⟶ Y} {s : Set X.Pt} {t : Set Y.Pt}
    {M N T : QC Y}

def e (f : X ⟶ Y) (M : QC Y) : M ⟶ (push f).obj ((pull f).obj M) :=
  (pullPushAdj f).unit.app M

lemma natural (f : X ⟶ Y) (a : M ⟶ N) :
    a ≫ e f N = e f M ≫ (push f).map ((pull f).map a) :=
  (pullPushAdj f).unit.naturality a

def Q (f : X ⟶ Y) (t : Set Y.Pt) (M : QC Y) : Prop :=
  M.CohOn t ∧ IsIso (e f M)

lemma unit_epi (hf : ClosedImm f) (M : QC Y) : Epi (e f M) :=
  (epi_iff _).mpr (surjective_pushUnit hf M)

lemma unit_mono (hf : ClosedImm f) (a : M ⟶ N) [Mono a]
    (h : IsIso (e f N)) : IsIso (e f M) := by
  have := unit_epi hf M
  have hm : Mono ((e f M) ≫ (push f).map ((pull f).map a)) := by
    rw [← natural f]; infer_instance
  have : Mono (e f M) := mono_of_mono _ ((push f).map ((pull f).map a))
  exact isIso_of_mono_of_epi _

lemma unit_quot (hf : ClosedImm f) (a : M ⟶ N) [Epi a]
    (h : IsIso (e f M)) : IsIso (e f N) := by
  have := hf.affine.preservesFiniteColimits_push
  have := unit_mono hf (kernel.ι a) h
  have s := ExactPair.kernel a
  obtain ⟨c,hc⟩ := s.exists_desc_iso
    ((s.map_right_exact (pull f) inferInstance).map_right_exact (push f) inferInstance)
    inferInstance (by infer_instance) (asIso (e f (kernel a)))
    (asIso (e f M)) (natural f _)
  have hh : e f N = c.hom :=
    (cancel_epi a).mp ((natural f a).trans hc.symm)
  rw [hh]; infer_instance

lemma unit_push (hf : ClosedImm f) (N : QC X) : IsIso (e f ((push f).obj N)) := by
  have := unit_epi hf ((push f).obj N)
  let a := (push f).map (pushCounit f N)
  have h : Mono (e f ((push f).obj N) ≫ a) := by
    rw [show e f ((push f).obj N) ≫ a = 𝟙 _ from
      (pullPushAdj f).right_triangle_components N]
    infer_instance
  have : Mono (e f _) := mono_of_mono _ a
  exact isIso_of_mono_of_epi _

lemma pull_exact (hf : ClosedImm f) {a : M ⟶ N} {b : N ⟶ T}
    (hs : SEPair a b) (hm : Q f t M) (hn : Q f t N) :
    SEPair ((pull f).map a) ((pull f).map b) := by
  have := hm.2
  have := hn.2
  have := hs.mono_f
  have := hs.epi_g
  refine ⟨hs.toExactPair.map_right_exact _ inferInstance, ?_, by infer_instance⟩
  have := hf.mono
  have := (fullyFaithfulPush hf.affine).faithful
  have h : (push f).map ((pull f).map a) = inv (e f M) ≫ a ≫ e f N := by
    rw [IsIso.eq_inv_comp]; exact (natural f a).symm
  have : Mono ((push f).map ((pull f).map a)) := by rw [h]; infer_instance
  exact (push f).mono_of_mono_map this

def counitIso (hf : ClosedImm f) (N : QC X) : (pull f).obj ((push f).obj N) ≅ N :=
  have := hf.mono
  have := isIso_pushCounit hf.affine N
  asIso (pushCounit f N)

variable [GBasic k]

lemma sq (hf : ClosedImm f) (t : Set Y.Pt) : K0.SQ (Q f t) where
  mono g _ h := ⟨(G.sq t).mono g ‹_› h.1, unit_mono hf g h.2⟩
  epi g _ h := ⟨(G.sq t).epi g ‹_› h.1, unit_quot hf g h.2⟩

lemma filtered [GLengthAPI k] (hf : ClosedImm f) (ht : t ⊆ Set.range (ptMap f))
    (hm : M.CohOn t) : K0.Filtered (Q f t) M := by
  have he : Devissage.Extensions t (K0.Filtered (Q f t)) := {
    zero := by
      intro N h
      have := unit_epi hf N
      have := h.mono (e f N)
      exact .of ⟨(G.serre t).zero h, isIso_of_mono_of_epi _⟩
    middle _ _ _ _ _ ses _ := K0.Filtered.ses ses }
  refine he.of_quotients ?_ hm
  intro N hn _ y hy
  refine ⟨_, e f N, unit_epi hf N, ?_, .of
    ⟨(G.sq t).epi _ (unit_epi hf N) hn, unit_push hf _⟩⟩
  obtain ⟨x,rfl⟩ := ht (hn.support hy)
  rw [← Set.mem_preimage, ← smallSupport_pull]
  rw [smallSupport_iso (counitIso hf _), smallSupport_pull]
  exact hy

lemma decoder (hf : ClosedImm f) (h : ptMap f ⁻¹' t ⊆ s) :
    ∃ g : K0 (Q f t) →ₗ[ℚ] G s, ∀ M, Q f t M →
      g (K0.cl (Q f t) M) = G.cl s ((pull f).obj M) := by
  refine ⟨K0.lift _ (fun M => G.cl s ((pull f).obj M)), fun M hm => K0.lift_cl ?_ hm⟩
  exact {
    iso := fun _ _ e => G.cl_iso s ((pull f).mapIso e)
    rel := fun hs hm hn _ =>
      G.rel (pull_exact hf (.of hs) hm hn) (hn.1.pull f h) }

public theorem bijective [GLengthAPI k] (hf : ClosedImm f) (h : ptMap f '' s = t)
    (m : G s →ₗ[ℚ] G t)
    (hm : ∀ N : QC X, N.CohOn s → ((push f).obj N).CohOn t ∧
      m (G.cl s N) = G.cl t ((push f).obj N)) :
    Function.Bijective m := by
  have hs : ptMap f ⁻¹' t ⊆ s := by rw [← h, Set.preimage_image_eq _ hf.pt.injective]
  have ht : t ⊆ Set.range (ptMap f) := by rw [← h]; exact Set.image_subset_range ..
  have hh : Q f t ≤ QC.CohOn t := fun _ b => b.1
  obtain ⟨g,hg⟩ := decoder hf hs
  have eq : m.comp g = K0.incl (Q f t) (QC.CohOn t) := by
    apply K0.ext
    intro M b
    have := b.2
    rw [LinearMap.comp_apply,hg M b,(hm _ (b.1.pull f hs)).2,K0.incl_cl hh b]
    exact G.cl_iso t (asIso (e f M)).symm
  have b : Function.Bijective (m.comp g) := eq.symm ▸
    K0.api.devissage (sq hf t) (G.sq t) hh (fun _ => filtered hf ht)
  have surj : Function.Surjective g := by
    intro x
    induction x using K0.induction with
    | cl N hn =>
      refine ⟨K0.cl _ ((push f).obj N), ?_⟩
      rw [hg _ ⟨(hm N hn).1,unit_push hf _⟩]
      exact G.cl_iso s (counitIso hf _)
    | zero => exact ⟨_, map_zero g⟩
    | add _ _ ha hb =>
      obtain ⟨_,rfl⟩ := ha
      obtain ⟨_,rfl⟩ := hb
      exact ⟨_, map_add g _ _⟩
    | smul _ _ ha =>
      obtain ⟨_,rfl⟩ := ha
      exact ⟨_, map_smul g _ _⟩
  constructor
  · intro x y e
    obtain ⟨x,rfl⟩ := surj x
    obtain ⟨y,rfl⟩ := surj y
    exact congrArg g (b.1 e)
  · intro y
    obtain ⟨x,rfl⟩ := b.2 y
    exact ⟨g x,rfl⟩

end ClosedDevissage
end OAI.NumberTheory.Langlands.AG
