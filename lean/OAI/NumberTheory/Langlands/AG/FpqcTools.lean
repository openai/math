module

public import OAI.NumberTheory.Langlands.AG.SheafBasic
public import OAI.NumberTheory.Langlands.AG.QC.Total
public import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf
public import OAI.NumberTheory.Langlands.AG.QC.Surjective
import OAI.NumberTheory.Langlands.IsBCExact
import OAI.NumberTheory.Langlands.AG.QC.FpqcGlue

public section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {X : Space k} {A : CommAlgCat.{0} k}
variable {M N : QC X} {f : M ⟶ N}

namespace QC.Hom

lemma app_injective_of_fLocal (f : M ⟶ N) (x : X A)
    (h : FLocal A fun φ => Function.Injective (f.app (X.map φ x))) :
    Function.Injective (f.app x) :=
  fun _ _ e => eq_of_fLocal (h.mono fun _ inj => inj (by simp [e]))

lemma app_surjective_of_fLocal (f : M ⟶ N) (x : X A)
    (h : FLocal A fun φ => Function.Surjective (f.app (X.map φ x))) :
    Function.Surjective (f.app x) := by
  intro n
  change n ∈ (f.appL x).range
  refine mem_of_near fun p => ?_
  obtain ⟨B, φ, q, rfl, flat, surj⟩ := h.exists_flat p
  apply (N.isBC φ rfl).nearMem flat q
  apply (M.isBC φ rfl).range_le_spanMap
    (j := f.appL (X.map φ x)) (f.naturality φ rfl)
  exact surj _

end QC.Hom

namespace FpqcJoint

open QC

variable {ι : Type*} {Y : ι → Space k} {a : ∀ i, Y i ⟶ X}

lemma qc_surjective (h : FpqcJoint a) (s : ∀ i, QC.Surjective ((pull (a i)).map f)) :
    QC.Surjective f := by
  intro A x
  refine f.app_surjective_of_fLocal x ((h x).mono ?_)
  rintro B φ ⟨i, y, hy⟩
  rw [← hy]
  exact s i y

lemma qc_isIso (h : FpqcJoint a) (s : ∀ i, IsIso ((pull (a i)).map f)) :
    IsIso f := by
  apply isIso_of_app_bijective
  intro A x
  refine ⟨f.app_injective_of_fLocal x ((h x).mono ?_),
    h.qc_surjective (fun _ => .of_isIso _) x⟩
  rintro B φ ⟨i, y, hy⟩
  rw [← hy]
  exact (((pull (a i)).map f).app_bijective y).1

end FpqcJoint


namespace QC

lemma gluable_total (M : QC X) (S : Subsp (Spec A)) (h : FLocal A S.mem)
    (glue : Gluable S X) : Gluable S M.total := by
  intro g
  obtain ⟨x, hx, ux⟩ := glue (g ≫ M.totalProj)
  have cover {B} (φ : A ⟶ B) (hp : S.mem φ) :
      ∃ m, (⟨X.map φ x, m⟩ : M.total B) = g.app ⟨φ, hp⟩ := by
    rw [hx φ hp]
    exact ⟨_, rfl⟩
  obtain ⟨t, ht⟩ := exists_value (M := M) (x := x)
    (fun φ y _ m => ∃ hp, (⟨y, m⟩ : M.total _) = g.app ⟨φ, hp⟩)
    (by
      rintro B C φ ψ y z _ hz m ⟨hp, e⟩
      refine ⟨S.map ψ hp, ?_⟩
      erw [← total_map_mk, e, ← g.naturality]
      rfl)
    (by
      rintro B φ y _ m n ⟨hp, e⟩ ⟨_, e'⟩
      exact (Sigma.mk.inj (e.trans e'.symm)).2.eq)
    (h.mono fun φ hp => (cover φ hp).imp (fun _ e => ⟨hp, e⟩))
  have ht' {B} (φ : A ⟶ B) (hp : S.mem φ) :
      M.total.map φ ⟨x, t⟩ = g.app ⟨φ, hp⟩ := by
    obtain ⟨m, e⟩ := cover φ hp
    rw [← ht φ rfl ⟨hp, e⟩] at e
    exact e
  refine ⟨_, fun _ => ht', ?_⟩
  rintro ⟨y, r⟩ hy
  have : y = x := ux _ fun _ _ hp => congrArg (·.fst) (hy _ hp)
  subst y
  exact congrArg (Sigma.mk x) (eq_of_fLocal (h.mono fun φ hp =>
    (Sigma.mk.inj ((hy φ hp).trans (ht' φ hp).symm)).2.eq))

instance [Zariski X] : Zariski M.total :=
  Zariski.mk_glue fun h => gluable_total _ _ h.fpqc (Zariski.gluable X h)

instance [FpqcSheaf X] : FpqcSheaf M.total :=
  FpqcSheaf.mk_glue fun h => gluable_total _ _ h (FpqcSheaf.gluable X h)

end QC
end OAI.NumberTheory.Langlands.AG
