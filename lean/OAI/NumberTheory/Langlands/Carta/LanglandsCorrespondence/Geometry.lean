module

public import OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence.Full
public import OAI.NumberTheory.Langlands.Carta.Dictionary
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocCompatible.Compatible
public import OAI.NumberTheory.Langlands.LocalWeil.Degree
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.NumberField.InfinitePlace.Arch

/-!
# Build a Scene

Use the field motion group obtained from the absolute one with respect to a
marking. The localization data and their time/Galois properties are inputs.
Choose the inverse of a local arithmetic Frobenius, and use the whole local
inertia times SU(2) for the compact subgroup in the unramified criterion.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open NumberField Topology

namespace OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence

open Langlands

open Langlands.LocalWeil Langlands.WeilDegree Langlands.GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

def ground : Ground where
  X := TimeGroup K
  gal := TimeGroup.gal K

def step (v : FinPlace F) : LocalWeil v.Comp × SU2 := ((frob _)⁻¹, 1)

def degZero (v : FinPlace F) : Subgroup (LocalWeil v.Comp × SU2) :=
  (inertia _).prod ⊤

lemma deg_step (v : FinPlace F) : deg (step v).1 = -1 := by
  simp [step]

lemma mem_degZero (v : FinPlace F) (wu) : wu ∈ degZero v ↔ deg wu.1 = 0 :=
  ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩

variable [HasLoc K]

def phi (v : FinPlace F) : ZF K ι := locFin K ι v (step v)

def ram (v : FinPlace F) : Subgroup (ZF K ι) :=
  (degZero v).map (locFin K ι v).toMonoidHom

lemma mem_ram (v : FinPlace F) (x) :
    x ∈ ram K ι v ↔ ∃ wu, deg wu.1 = 0 ∧ locFin K ι v wu = x :=
  exists_congr fun wu => and_congr (mem_degZero v wu) Iff.rfl

def scene : Scene F where
  atlas := atlas F
  K := KF K ι
  frob := phi K ι
  inertia := ram K ι
  L := AlgClosure F
  gal := ZF.gal K ι
  finite := locFin K ι
  infinite := locInf K ι

def placed : Placed (ground K) F where
  toScene := scene K ι
  mark := (ι.barEquiv ι.finite).symm
  map := ZF.subtype K ι

lemma embedding : Embedding (placed K ι) := by
  refine ⟨ZF.subtype_isOpenEmbedding K ι, ?_, ?_⟩
  · intro g x
    change (ι.barEquiv _).symm (ZF.gal K ι g x) =
        TimeGroup.gal K (ZF.subtype K ι g) ((ι.barEquiv _).symm x)
    apply ι.bar.injective
    erw [← ZF.galMap_gal, ι.bar_galMap, ι.bar_barEquiv_symm, ι.bar_barEquiv_symm]
  · intro (g : TimeGroup K) h
    have hx : g.2 ∈ KF K ι :=
      (mem_KF _ _ _).mpr ((ι.mem_range_iff ι.finite).mpr h)
    exact ⟨(g.1, ⟨g.2, hx⟩), rfl⟩

/-! ## Places -/

variable [LocCompatible K]

private lemma retune {S A B : Type} [Field A] [Field B]
    {a : S → AbsGal A} {b : S → AbsGal B} {f : A →+* B}
    (h : ∀ l : ClosureHom A B, l.base = f →
      ∃ g, ∀ s, a s = g * l.galMap (b s) * g⁻¹) :
    ∃ l : ClosureHom A B, l.base = f ∧ ∀ s, a s = l.galMap (b s) := by
  obtain ⟨g, hg⟩ := h (.of f) rfl
  refine ⟨(ClosureHom.of f).comp (.auto g⁻¹), rfl, fun s => ?_⟩
  rw [hg, ClosureHom.comp_galMap_apply, ClosureHom.auto_galMap_apply, inv_inv]

lemma tuned (v : FinPlace F) :
    ∃ l : ClosureHom F v.Comp, l.base = algebraMap F v.Comp ∧
      ∀ wu, ZF.gal K ι (locFin K ι v wu) = l.galMap (toGalois _ wu.1) :=
  retune (LocCompatible.gal_fin ι v)

lemma time_fin (v : FinPlace F) (wu) :
    (locFin K ι v wu).1.toAdd = deg wu.1 * Real.log v.asIdeal.absNorm := by
  rw [LocCompatible.time_fin, ntime_apply_na, v.resCard_comp, deg_eq]
  rfl

lemma finite_geometry (v : FinPlace F) (e : IsClosedEmbedding (locFin K ι v)) :
    FiniteGeometry (scene K ι) v := by
  obtain ⟨l, b, h⟩ := tuned K ι v
  refine ⟨inferInstance, e, time_fin K ι v, ⟨_, deg_step v, rfl⟩, mem_ram K ι v, l.bar, ?_, ?_⟩
  · exact fun x => by rw [← b]; exact l.commutes x
  · intro wu x
    change l.bar (ZF.gal K ι (locFin K ι v wu) x) = _
    rw [h]
    exact l.bar_galMap _ _

lemma arch_degree (v : InfinitePlace F) :
    (v.IsReal ↔ absDegree v.Comp = 1) ∧ (¬v.IsReal ↔ absDegree v.Comp = 2) := by
  rw [v.absDegree_comp, InfinitePlace.mult]
  split <;> simp [*]

lemma infinite_geometry (v : InfinitePlace F) (e : IsClosedEmbedding (locInf K ι v)) :
    InfiniteGeometry (scene K ι) v := by
  have : ∃ l : ClosureHom F v.Comp, l.base = algebraMap F v.Comp ∧
      ∀ w, ZF.gal K ι (locInf K ι v w) = l.galMap (toGalois _ w) :=
    retune (LocCompatible.gal_inf ι v)
  obtain ⟨l, b, h⟩ := this
  refine ⟨fun _ _ => rfl, isOpenEmbedding_ofComplex _, ?_, e, ?_,
    fun hv => j_of_complex ((arch_degree v).2.mp hv), ?_⟩
  · intro w
    exact arch_cases w (fun z => ⟨z, .inl rfl⟩) (fun _ z => ⟨z, .inr rfl⟩)
  · intro z
    constructor
    · change (locInf K ι v _).1.toAdd = _
      rw [LocCompatible.time_inf]
      exact ntime_ofComplex _ _
    · exact (h _).trans (by rw [toGalois_ofComplex]; exact map_one _)
  · intro hv
    have hr := (arch_degree v).1.mp hv
    refine ⟨j_sq hr, j_mul_ofComplex hr,
      (archAlgEquiv v.Comp).toRingHom.comp l.bar, ?_, ?_⟩
    · intro x
      change archAlgEquiv _ (l.bar (algebraMap F _ x)) = _
      rw [l.commutes, b, archAlgEquiv_algebraMap]
    · intro x
      change archAlgEquiv _ (l.bar (ZF.gal K ι (locInf K ι v (j _)) x)) = _
      erw [h, toGalois_j, l.bar_galMap]
      exact AbsGal.archAlgEquiv_archConj hr _

end OAI.NumberTheory.Langlands.Carta.LanglandsCorrespondence
