module

public import OAI.NumberTheory.Langlands.AG.AffineLimitAPI
import OAI.NumberTheory.Langlands.AG.InvSystem.Bundles
import OAI.NumberTheory.Langlands.AG.QcqsMap
import OAI.NumberTheory.Langlands.AG.Spectral
import OAI.NumberTheory.Langlands.AG.Separated
import OAI.NumberTheory.Langlands.AG.BundleDesc
import OAI.NumberTheory.Langlands.AG.Cocycle
import OAI.NumberTheory.Langlands.AG.FpqcTools
import OAI.NumberTheory.Langlands.LocalBasis
import OAI.NumberTheory.Langlands.AG.QC.LocalFree
import OAI.NumberTheory.Langlands.AG.QC.FreeRank
import OAI.NumberTheory.Langlands.AG.QC.QCLocus

/-! # Proof of affine limit theorem -/

noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
open InvSystem Space QC
variable {k : Type} [CommRing k]

private instance : SchemeTools k where
  scheme_source h _ := h.scheme
  affine_source h := h.isAffine
  qcqs_of_affine h := h.qcqs
  qcqs_source h _ := h.qcqsMap.scheme
  qcSep_source h _ := h.qcSepScheme
  affine_basis ho _ hx := by
    obtain ⟨A, x, h, m, s⟩ := IsScheme.exists_chart_subset ho hx
    change OpenImm (ofPoint x) at h
    rw [← range_ptMap_ofPoint] at m s
    refine ⟨_, m, s, h.isOpen, A, ?_⟩
    have g := Cut.openImm_ι h.isOpen
    obtain ⟨a, u⟩ := h.exists_lift _ (Cut.range_ι _).subset
    obtain ⟨b, v⟩ := g.exists_lift _ (Cut.range_ι _).symm.subset
    have := h.mono
    refine ⟨b, a, (cancel_mono (ofPoint x)).mp ?_, (cancel_mono (Cut.ι _)).mp ?_⟩
    · rw [Category.assoc, u, v, Category.id_comp]
    · rw [Category.assoc, v, u, Category.id_comp]
  qcqs_cut := qcqs_onSet
  compact_inter {X} _ {_ _} a b c d := by
    have : QuasiSeparatedSpace X.Pt := QcqsScheme.quasiSeparated.pt_qs
    exact b.inter_of_isOpen d a c

private instance : SectionTools k where
  total_zariski _ := inferInstance
  rank_open {_ M} h n :=
    ⟨_, h.locally_constant {n}, fun p => by
      simp [(h.pull p).hasRank_iff, fiberRank_pull]⟩
  surjective_open h f := ⟨_, h.isOpen_surjLocus f, h.surjective_pull_iff f⟩
  iso_open h h' f := exists_open_iso f h h'

variable {X : Space k}
local notation:91 f:92 " ◃ " M:91 => CategoryTheory.Functor.obj (pull f) M

section
variable (U V : Set X.Pt)

private def patch : Bool → Set X.Pt
  | false => U
  | true => V

private abbrev j (i : Bool) : Cut (patch U V i) ⟶ Cut (U ∪ V) :=
  Cut.inc (by cases i; exact Set.subset_union_left; exact Set.subset_union_right)

private lemma joint (hu : IsOpen U) (hv : IsOpen V) : FpqcJoint (j U V) := by
  apply ZarJoint.fpqc
  refine .of_open (fun i => Cut.openImm_inc (by cases i; exact hu; exact hv) _) ?_
  intro x
  obtain ⟨i, hi⟩ : ∃ i, ptMap (Cut.ι _) x ∈ patch U V i :=
    (Cut.mem _ x).elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
  rw [← Cut.range_ι (patch U V i)] at hi
  obtain ⟨y, hy⟩ := hi
  exact ⟨i, y, (Cut.openImm_ι (hu.union hv)).injective (by rw [← ptMap_comp]; exact hy)⟩

variable {U V} (M : QC (Cut U)) (N : QC (Cut V))

private def piece : (i : Bool) → QC (Cut (patch U V i))
  | false => M
  | true => N

variable {M N} (e : leftInc U V ◃ M ≅ rightInc U V ◃ N)

private def tr {i l} {A} (x : Cut (patch U V i) |>.obj A) (y : Cut (patch U V l) |>.obj A)
    (h : x.val = y.val) :
    (piece M N i).obj x →ₗ[A] (piece M N l).obj y := by
  rcases x with ⟨x, hx⟩
  rcases y with ⟨y, hy⟩
  change x = y at h
  subst y
  cases i <;> cases l
  · exact LinearMap.id
  · exact e.hom.appL ⟨x, fun p => ⟨hx p, hy p⟩⟩
  · exact e.inv.appL ⟨x, fun p => ⟨hy p, hx p⟩⟩
  · exact LinearMap.id

private def binaryCocycle : Cocycle (j U V) (piece M N) where
  tr x y h := tr e x y (congrArg Subtype.val h)
  refl := by rintro (_ | _) A ⟨x, hx⟩ m <;> rfl
  trans := by
    rintro i l k A ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ a b m
    obtain rfl : x = y := congrArg Subtype.val a
    obtain rfl : x = z := congrArg Subtype.val b
    cases i <;> cases l <;> cases k <;> try rfl
    · exact (appEquiv e ⟨x, fun p => ⟨hx p, hy p⟩⟩).symm_apply_apply _
    · exact (appEquiv e ⟨x, fun p => ⟨hy p, hx p⟩⟩).apply_symm_apply _
  naturality := by
    rintro i l A B ⟨x, hx⟩ ⟨y, hy⟩ φ h m
    obtain rfl : x = y := congrArg Subtype.val h
    cases i <;> cases l
    · rfl
    · exact (e.hom.naturality (x := ⟨x, fun p => ⟨hx p, hy p⟩⟩) φ rfl m).symm
    · exact (e.inv.naturality (x := ⟨x, fun p => ⟨hy p, hx p⟩⟩) φ rfl m).symm
    · rfl

end

private instance : BundleTools k where
  rank_iso {_ _ _} e {_} h _ x := (h x).equiv (appEquiv e.symm x)
  empty {X} _ := by
    refine ⟨_, (free_fin_hasRank _ 0).isBundle, ?_⟩
    have h : FpqcJoint (fun _ : Empty => 𝟙 (Cut (∅ : Set X.Pt))) :=
      ZarJoint.fpqc (.of_open (fun i => i.elim) (fun p => (Cut.mem ∅ p).elim))
    suffices ∀ M N : QC (Cut (∅ : Set X.Pt)), Nonempty (M ≅ N) from this _ _
    intro M N
    have : IsIso (0 : M ⟶ N) := h.qc_isIso (fun i => i.elim)
    exact ⟨asIso 0⟩
  trivialize h x := by
    obtain ⟨A, y, hy, m, n, ⟨b⟩⟩ := h.exists_chart_basis x
    obtain ⟨e⟩ := free_of_basis b
    rw [← range_ptMap_ofPoint] at m
    change OpenImm (ofPoint y) at hy
    refine ⟨_, hy.isOpen, m, _, (free_fin_hasRank _ n).isBundle, ?_⟩
    obtain ⟨f, g⟩ := hy.exists_lift _ (Cut.range_ι _).subset
    rw [← g]
    exact ⟨(pull f).mapIso e.symm⟩
  glue_bundle {_ U V} hu hv {_ _} hm hn e := by
    have r := joint U V hu hv
    obtain ⟨P, a, h⟩ := (binaryCocycle e).exists_glue r
    refine ⟨P, r.isBundle ?_, a false, a true, ?_⟩
    · rintro (_ | _) _ x
      · exact (hm x).equiv (appEquiv (a false).symm x)
      · exact (hn x).equiv (appEquiv (a true).symm x)
    · ext A x m
      exact h false true ((leftInc U V).app x) ((rightInc U V).app x) rfl m
  glue_iso {_ U V} hu hv {M N} a b h := by
    have r := joint U V hu hv
    let iso (i : Bool) : j U V i ◃ M ≅ j U V i ◃ N := by
      cases i; exact a; exact b
    obtain ⟨f, hf⟩ := r.exists_qc_hom (fun i => (iso i).hom) (by
      rintro i l A ⟨x, hx⟩ ⟨y, hy⟩ e m
      obtain rfl : x = y := congrArg Subtype.val e
      cases i <;> cases l
      · rfl
      · exact congrArg (fun t => t.hom.app ⟨x, fun p => ⟨hx p, hy p⟩⟩ m) h
      · exact congrArg (fun t => t.hom.app ⟨x, fun p => ⟨hy p, hx p⟩⟩ m) h.symm
      · rfl)
    have : IsIso f := r.qc_isIso (by intro i; rw [hf]; infer_instance)
    exact ⟨asIso f⟩

public theorem affineLimitLaw : AffineLimitLaw :=
  ⟨fun h => h.properties⟩

end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.AG.Concrete
public section
attribute [scoped instance] affineLimitLaw
end
end OAI.NumberTheory.Langlands.AG.Concrete
