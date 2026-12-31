module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Play
public import OAI.NumberTheory.Langlands.GeoAPI
public import OAI.NumberTheory.Langlands.GeomAPI
public import OAI.NumberTheory.Langlands.GeoTate
import OAI.NumberTheory.Langlands.FRep.GlobalDescent
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.GeomRes
import OAI.NumberTheory.Langlands.FRep.FRepRestriction
import OAI.NumberTheory.Langlands.FRep.Semisimple
import OAI.NumberTheory.Langlands.Chevalley
import OAI.NumberTheory.Langlands.FRep.Polynomial

/-! # Closure properties for admissible labels -/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC

variable {p : ℕ} [Fact p.Prime]
variable {K G : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [Group G] [TopologicalSpace G] [GalCompact G]
variable {F : Type} [Field F] [NumberField F]


open FRep

variable [PeriodRings]
variable {X Y : FRep (QpBar p) (AbsGal F)}
variable {L : Type} [Field L] [NumberField L]

namespace Eligible

variable [GeoAPI]

lemma of_embeds (h : Eligible X) (f : Y.Embeds X) : Eligible Y :=
  ⟨h.1.of_embeds f, f.semisimple h.2⟩

lemma iso (h : Eligible X) (f : X.Iso Y) : Eligible Y := h.of_embeds f.symm.embeds

lemma prod (h : Eligible X) (k : Eligible Y) : Eligible (X.prod Y) :=
  ⟨h.1.prod k.1, h.2.prod k.2⟩

lemma tensor (h : Eligible X) (k : Eligible Y) : Eligible (X.tensor Y) :=
  ⟨h.1.tensor k.1, h.2.tensor k.2⟩

lemma generated (h : Eligible X) (g : X.TensorGenerated Y) : Eligible Y :=
  ⟨h.1.tensorGenerated g, h.2.tensorGenerated g⟩

lemma dual (h : Eligible X) : Eligible X.dual := h.generated (.dual .self)

lemma exterior (h : Eligible X) (n : ℕ) : Eligible (X.exterior n) := h.generated (.exterior .self _)

lemma linHom (h : Eligible X) (k : Eligible Y) : Eligible (X.linHom Y) :=
  (h.dual.tensor k).iso (X.dual_tensor_hom Y)

lemma galRes (h : Eligible X) (e : ClosureHom F L) : Eligible (X.galRes e) :=
  ⟨h.1.galRes e, (X.semisimple_comp_iff_of_finiteIndex _).mpr h.2⟩

omit [GeoAPI] in
lemma galInd [IndGeomAPI] (h : Eligible X) (e : ClosureHom L F) : Eligible (X.galInd e) :=
  ⟨h.1.galInd e, h.2.ind _⟩


lemma of_openKer (h : X.OpenKer) : Eligible X := by
  refine ⟨h.geometric, ?_⟩
  have := X.ρ.ker.quotient_finite_of_isOpen h
  exact (FRep.of (QuotientGroup.lift X.ρ.ker X.ρ le_rfl)).semisimple_of_finite.comp_of_surjective
    (QuotientGroup.mk'_surjective _)

omit [GeoAPI] in
lemma of_simple (h : X.Geometric) (k : X.Simple) : Eligible X := ⟨h,k.semisimple⟩

end Eligible

variable [GeoAPI]

lemma eligible_one : Eligible (1 : FRep (QpBar p) (AbsGal F)) :=
  .of_openKer openKer_one

lemma eligible_zero : Eligible (0 : FRep (QpBar p) (AbsGal F)) :=
  .of_openKer openKer_zero

lemma eligible_tate (n : ℤ) : Eligible (tateLine F p n) :=
  .of_simple (geometric_tateLine n) (simple_line _)


lemma eligible_prod : Eligible (X.prod Y) ↔ Eligible X ∧ Eligible Y := by
  rw [Eligible, geometric_prod_iff, semisimple_prod]
  exact and_and_and_comm

lemma Eligible.induct {P : FRep (QpBar p) (AbsGal F) → Prop} (h : Eligible X)
    (iso : ∀ X Y, Eligible X → X.Iso Y → P X → P Y)
    (zero : P 0)
    (simple : ∀ X, Eligible X → X.Simple → P X)
    (prod : ∀ X Y, Eligible X → Eligible Y → P X → P Y → P (X.prod Y)) :
    P X := by
  refine h.2.induction (P := fun Y => Eligible Y → P Y) ?_ (fun _ => zero) ?_ h
  · intro X Y i k hy
    have hx := hy.iso i.symm
    exact iso _ _ hx i (k hx)
  · intro X Y x _ k g
    obtain ⟨gx,gy⟩ := eligible_prod.mp g
    exact prod _ _ gx gy (simple X gx x) (k gy)

end OAI.NumberTheory.Langlands.BlochKato.GCC
