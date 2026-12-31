module

public import OAI.NumberTheory.Langlands.MotionArc.Arc
public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.CompactURep

/-! # Labelings in the compact comparison -/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC

variable {p : ℕ} [Fact p.Prime]
variable {K G : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [Group G] [TopologicalSpace G] [GalCompact G]
variable {F : Type} [Field F] [NumberField F]

variable (K G) in
structure Cover where
  π : K →ₜ* G
  gal (k : K) : GalCompact.gal G (π k) = GalCompact.gal K k
  surj : Function.Surjective π

namespace Cover

open Langlands

variable (c : Cover K G) (e : ClosureHom ℚ F)

lemma mem_iff (k : K) : c.π k ∈ KF G e ↔ k ∈ KF K e := by
  rw [mem_KF, c.gal, mem_KF]

def map : KF K e →ₜ* KF G e :=
  (c.π.comp (KF.subtype K e)).codRestrict _ fun x => (c.mem_iff e _).mpr x.prop

@[simp] lemma coe_map (x) : (c.map e x : G) = c.π x := rfl

lemma map_surj : Function.Surjective (c.map e) := by
  rintro ⟨x,h⟩
  obtain ⟨y,rfl⟩ := c.surj x
  exact ⟨⟨y,(c.mem_iff e _).mp h⟩, rfl⟩

end Cover

variable (p G) in
structure Label where
  row {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    (X : FRep (QpBar p) (AbsGal F)) : FRep ℂ (KF G e)

def Label.atQ (A : Label p G)
    (X : FRep (QpBar p) (AbsGal ℚ)) : FRep ℂ G :=
  (A.row (.id ℚ) X).comp ((MonoidHom.id G).codRestrict _
    (fun g => (mem_KF G (.id ℚ) g).mpr ⟨_,ClosureHom.id_galMap_apply _⟩))


variable [PeriodRings]

structure Full (A : Label p G) : Prop where
  simple {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    {X : FRep (QpBar p) (AbsGal F)} :
    X.Geometric → X.Simple → (A.row e X).IsContinuous ∧ (A.row e X).Simple
  exists_iso {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    (Y : FRep ℂ (KF G e)) :
    Y.IsContinuous → Y.Simple → ∃ X : FRep (QpBar p) (AbsGal F),
      X.Geometric ∧ X.Simple ∧ (A.row e X).Iso Y
