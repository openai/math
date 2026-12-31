module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LossAt
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PlaceLen
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank

/-!
# Addition loss is invariant by a bundle morphism monic at a place

Monic here means on generic fibers and all windows; works e.g. for isomorphisms,
strict inclusions or lattice changes at other places.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

open scoped Ac

variable {R : Arith} {v : R.Place} (s : Specialization v)

theorem _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Focus.eq_of_iso {len}
    (h : v.Focus len) {X Y : R.C} (e : IsoA X Y) : len X = len Y := by
  cases h with
  | total => exact v.len_iso e
  | eval t => rw [← t.eLength_toReal, ← t.eLength_toReal, t.eLength.iso e]

private def isoPush {C : Ac} [Abel C] {X Y : C} {f : Mor X Y} (hf : f.Monic)
    (S : Sb X) : IsoA (f.push S).obj S.obj :=
  (f.push S).incl_monic.iso (S.incl_monic.seq hf) (by rw [Mor.range_seq]; simp)

private lemma push_fsup {C : Ac} [Abel C] {X Y : C} (f : Mor X Y)
    {ι : Type*} (t : Finset ι) (x : ι → Sb X) :
    f.push (t.sup x) = t.sup fun i => f.push (x i) :=
  eq_of_forall_ge_iff fun y => by simp only [f.gc _ y, Finset.sup_le_iff]

/-- Monic generically and at a place. -/
structure MonicHere (v : R.Place) (A B : R.Bundle) (f : Mor A.obj B.obj) : Prop where
  gen : (A.map B f).Monic
  reduce (a b : ℝ) : ((v.reduce a b).map f).Monic

lemma monicHere_iso (v : R.Place) (A B : R.Bundle) (e : IsoA A.obj B.obj) :
    MonicHere v A B e.hom :=
  ⟨(A.mapIso B e).hom_monic, fun a b => ((v.reduce a b).iso e).hom_monic⟩

variable [s.Good] {A B : R.Bundle} {f : Mor A.obj B.obj}

theorem sp_push (hf : MonicHere v A B f) (a b) (x : A.Cut) :
    s.sp a b B ((A.map B f).push x) = ((v.reduce a b).map f).push (s.sp a b A x) := by
  symm
  apply eq_of_le_of_rk_ge (s.push_sp_le _ _ _ _ _ le_rfl)
  change R.deg _ ≤ R.deg _
  rw [R.deg_iso (isoPush (hf.reduce a b) _), deg_sp, deg_sp, R.rank_iso (isoPush hf.gen x)]

variable {len} {ι : Type*} [Fintype ι]

theorem deficitAt_push (hl : v.Focus len) (hf : MonicHere v A B f)
    (w : PosReal) (x : ι → A.Cut) :
    s.deficitAt len w B (fun i => (A.map B f).push (x i)) = s.deficitAt len w A x := by
  simp only [deficitAt, added, s.sp_push hf, ← push_fsup]
  rw [R.rank_iso (isoPush hf.gen _), hl.eq_of_iso (isoPush (hf.reduce _ _) _)]

theorem lossAt_push (hl : v.Focus len) (hf : MonicHere v A B f) (x : ι → A.Cut) :
    s.lossAt len B (fun i => (A.map B f).push (x i)) = s.lossAt len A x :=
  iSup_congr fun _ => s.deficitAt_push hl hf _ _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
