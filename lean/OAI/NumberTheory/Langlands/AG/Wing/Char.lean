module

public import OAI.NumberTheory.Langlands.AG.QC.Line.Eval
public import OAI.NumberTheory.Langlands.AG.MorphismsClosed
public import OAI.NumberTheory.Langlands.AG.QC.Sec.TensorSec
public import OAI.NumberTheory.Langlands.AG.QC.Sec.Zeros
public import OAI.NumberTheory.Langlands.AG.Wing.Foot
import OAI.NumberTheory.Langlands.AG.ClosedMap
import OAI.NumberTheory.Langlands.AG.PerfectionPoint
import OAI.NumberTheory.Langlands.AG.ZerosTensor
import OAI.NumberTheory.Langlands.AG.Section

/-! # Cutting perfected wings -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Wing

open _root_.CategoryTheory Space QC

open perfection (proj homLift)

variable {k : Type} [CommRing k] {X D T : Space k} {ι : Type}

lemma Coords.hom_ext (a : Coords X ι) {M : QC X}
    {f g : a.L.sheaf ⟶ M}
    (e : ∀ i, (a.v i).map f = (a.v i).map g) : f = g :=
  QC.hom_ext fun _ x =>
    LinearMap.congr_fun (LinearMap.ext_on (a.span x) (fun _ ⟨i, hi⟩ =>
      hi ▸ congrArg (fun t => Sec.eval t x) (e i)) : f.appL x = g.appL x)

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

/-- Zero locus on perfect spaces. -/
structure Ribbon {M : QC X} (s : M.Sec) (i : D ⟶ X) : Prop where
  mono : Mono i
  zero : s.pull i = 0
  lift {Z : Space k} [IsPerfect p Z] (f : Z ⟶ X) : s.pull f = 0 → ∃ g, g ≫ i = f

variable {p}

namespace Ribbon

variable {i : D ⟶ X}

lemma range {M : QC X} {s : M.Sec} (h : Ribbon p s i) :
    s.zeroSet = Set.range (ptMap i) := by
  let P := proj p s.zeros.space
  obtain ⟨a, w⟩ := h.lift (P ≫ s.zeros.ι) (Sec.ext fun _ x => (P.app x).2)
  let b := s.zeros.lift i fun x => congrArg (fun t => Sec.eval t x) h.zero
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := (PerfectEquiv.proj p _).isHomeomorph.surjective x
    exact ⟨ptMap a y, by rw [← ptMap_comp, w, ptMap_comp]⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨ptMap b x, (ptMap_comp b s.zeros.ι x).symm⟩

lemma closed [IsPerfect p D] [IsPerfect p X] {L : Line X}
    {s : L.sheaf.Sec} (h : Ribbon p s i) : ClosedImm i := by
  let j := proj p _ ≫ s.zeros.ι
  obtain ⟨a, w⟩ := h.lift j (Sec.ext fun _ x => ((proj p _).app x).2)
  let b := homLift p (s.zeros.lift i fun x => congrArg (fun t => Sec.eval t x) h.zero)
  have e : b ≫ j = i := rfl
  have hj : ClosedImm j := by
    rw [show j = s.zeros.ι.perfection p ≫ proj p X from (s.zeros.ι.perfection_proj p).symm]
    exact ((L.closedImm_secZeros s).perfection p).comp (.of_isIso _)
  have := h.mono
  have := hj.defines.mono
  have : IsIso b :=
    ⟨a, by rw [← cancel_mono i, Category.assoc, w, e, Category.id_comp],
      by rw [← cancel_mono j, Category.assoc, e, w, Category.id_comp]⟩
  rw [← e]
  exact (ClosedImm.of_isIso _).comp hj

end Ribbon

namespace Fire

variable {u : Stem X ι} (F : Fire p u T)

lemma factor :
    (F.stamp.sec.tensor F.b).map F.v.L.evalIso.hom = F.δ.pull F.π :=
  F.eb

lemma split : (F.δ.pull F.π).zeroSet = F.stamp.sec.zeroSet ∪ F.b.zeroSet := by
  erw [← F.factor, Sec.zeroSet_iso, Sec.zeroSet_tensor]

/-- Restriction of the exceptional section. -/
lemma rs_stamp :
    ∃ e : (pull (proj p _)).obj u.stamp.L.dual.sheaf ≅ (pull F.rs).obj F.stamp.L.dual.sheaf,
      (u.stamp.sec.pull (proj p _)).map e.hom = F.stamp.sec.pull F.rs := by
  let s := F.stamp.pull F.rs
  let t := u.stamp.pull (proj p _)
  obtain ⟨e, w⟩ := F.rs_v
  have eq : e.hom ≫ t.e = s.e := by
    apply (F.v.pull F.rs).hom_ext
    intro i
    erw [Sec.map_comp, w]
    refine Eq.trans ?_ (congrArg (Sec.pull F.rs) (F.fac i)).symm
    change _ = (F.w.x i).pull (F.rs ≫ F.π)
    rw [F.rs_π]
    cases i with
    | none => rw [F.none_pull]; exact Sec.map_zero_sec _
    | some i => rw [F.some_pull, Hom.perfection_proj p]; exact u.fac_pull _ _
  refine ⟨dualIso t.L.bund s.L.bund e.symm, Sec.ext fun _ x => ?_⟩
  exact congrArg (fun f => QC.Hom.appL f x) eq

lemma e_zero {Z : Space k} (f : Z ⟶ F.Y) :
    F.stamp.sec.pull f = 0 ↔ ∀ i, (F.w.x i).pull (f ≫ F.π) = 0 := by
  have e {A} (x : Z A) :
      (F.stamp.sec.pull f).eval x = 0 ↔ ∀ i, ((F.w.x i).pull (f ≫ F.π)).eval x = 0 := by
    change F.stamp.sec.eval (f.app x) = 0 ↔ _
    rw [← F.stamp.zeros_mem_iff, F.ideal_stamp]
    exact F.w.mem_C _
  constructor
  · intro h i
    exact Sec.ext fun _ x => (e x).mp (by rw [h]; rfl) i
  · intro h
    exact Sec.ext fun _ x => (e x).mpr (fun i => by rw [h]; rfl)

variable {F} (h : F.Foot)
include h

namespace Foot

lemma spine : Ribbon p F.δ F.sp :=
  ⟨h.mono, F.none_sp, fun f => h.lift f⟩

lemma strict : Ribbon p F.b F.rs :=
  ⟨h.mono_rs, F.rs_b, fun f => (h.factors_rs f).mpr⟩

lemma bubble : Ribbon p F.stamp.sec F.rq where
  mono := h.mono_rq
  zero := (F.e_zero F.rq).mpr ((h.factors_ctr _).mp ⟨_, F.rq_π.symm⟩)
  lift f e := by
    obtain ⟨g, w⟩ := (h.factors_ctr _).mpr ((F.e_zero f).mp e)
    exact ⟨_, h.rq_isPullback.lift_fst _ _ w.symm⟩

lemma closed : ClosedImm F.sp :=
  letI := h.total
  Ribbon.closed (L := Line.one T) h.spine

end Foot

end Fire
end OAI.NumberTheory.Langlands.AG.Wing
