module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.SumWire
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Star.Foliage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame.Valid.MeasuredFrame
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Normal
import all OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Kite
import OAI.NumberTheory.Langlands.KraftPack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.WireBasic

/-!
# Towards sharp consequences of Recovery

Statement-side bridges to help apply the internal curvature and star-motion
results.

* The literal weighted assertion about motion implies the recursive
  version used in `Recovered`.
* A law known to be Gaussian on positive-mass wires is Gaussian
  (in total mass conventions) on all.
* The data of a clear charge on all sums is determined by the pure
  assignment; this automatically satisfies the pure-wire rules.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

open scoped NNReal

variable {m : ℕ} {I : Type} {c : Clock I} {D : Ac} [Tensor D] [Abel D] [Measured D]
  [LengthComplete D] [TensorMeasured D] {F : Frame c D} (h : F.Valid)

/-- Weighted star motion assertion as in `measurements:S:recovery`. -/
@[expose] def Sprouts (h : F.Valid) (f : Fin m → F.Flag c.bit) : Prop :=
    ∀ (s : Star m) (a : s.Leaf → ℝ≥0),
      let W := s.total f a
      let R := s.sprig f
      let T := s.turn h.toLaw
      dist W (T W) ^ 2 = (∑ i, (a i : ℝ)^2 * dist (R i) (T (R i)) ^ 2) ∧
      Real.log 2 * (∑ i, (a i : ℝ)^2) ≤ dist W (T W) ^ 2

private theorem paid {f : Fin m → F.Flag c.bit} (lb : Sprouts h f) (i : Fin m) :
    Real.log 2 ≤ motion h.toLaw (Control.add c) (f i) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    induction i using Fin.cases with
    | zero =>
      obtain ⟨e, a⟩ := lb (.one 1) (fun _ => 1)
      rw [e] at a
      let : Unique (@Star.one m 1).Leaf := inferInstanceAs (Unique Unit)
      erw [Fintype.sum_unique, Fintype.sum_unique, NNReal.coe_one, one_pow, mul_one, one_mul] at a
      exact a
    | succ i =>
      exact ih (f := fun j => f j.succ) (fun s => lb (.skip s)) i

private theorem weights (f : Fin m → F.Flag c.bit) (v : Fin m → ℝ) (s : Star m) :
    ∃ a, s.blend f a = s.score F f ∧
      (∑ i, (a i : ℝ)^2 * v (s.index i)) = s.cost v := by
  induction s with
  | skip s ih => exact ih (f ∘ Fin.succ) (v ∘ Fin.succ)
  | one b =>
    refine ⟨fun _ => b, rfl, ?_⟩
    exact Fintype.sum_unique (fun _ : Unit => _)
  | cons b s ih =>
    obtain ⟨a, ea, eb⟩ := ih (f ∘ Fin.succ) (v ∘ Fin.succ)
    refine ⟨fun i => Option.elim i b a, ?_, ?_⟩
    · exact congrArg (F.pack _ _ _) ea
    · erw [Fintype.sum_option]
      exact congrArg (_ + ·) eb

-- Also using Kite's two distance lemmas (hence `import all`).
private theorem cast_sprig (f : Fin m → F.Flag c.bit) (s : Star m) (i : s.Leaf) :
    motion h.toLaw (s.gate c) (s.stem f i) =
      motion h.toLaw (Control.add c) (f (s.index i)) := by
  induction s with
  | skip s ih => exact ih (f ∘ Fin.succ) i
  | one b => rfl
  | cons b s ih =>
    let p : Kite c := ⟨_, _, _, Control.add c, s.gate c, c.mass_bit, c.mass_bit, s.star_mass⟩
    cases i with
    | none =>
      have e := p.distL h (f 0)
      rw [Kite.port, Frame.zero_pack, Frame.pack_zero] at e
      exact e
    | some i =>
      refine Eq.trans ?_ (ih (f ∘ Fin.succ) i)
      have e := p.distR h (s.stem (f ∘ Fin.succ) i)
      rw [Kite.starboard, Frame.zero_pack, Frame.zero_pack] at e
      exact e

private theorem sprouts_law {f : Fin m → F.Flag c.bit} (lb : Sprouts h f) :
    MotionLaw h.toLaw f := by
  intro s
  obtain ⟨a, e, v⟩ := weights f (fun i => motion h.toLaw (Control.add c) (f i)) s
  rw [← e, ← v]
  refine (lb s a).1.trans (Finset.sum_congr rfl (fun i _ =>
    congrArg (_ * ·) (cast_sprig h f s i)))

/-- Reading `Recovered` with hypotheses only as in the recovery statement.
As usual charges are specified by the assignment on pure wires. -/
theorem recovered_of_motion (x : Fin m → Assignment F)
    (gaussian : ∀ i, (x i).Gaussian 1) (distinct : Function.Injective x)
    (movement : Sprouts h (fun i => (x i).flag c.bit)) :
    Recovered h.toLaw x := by
  refine ⟨gaussian, fun i j e => distinct ?_, paid h movement, sprouts_law h movement⟩
  refine (gaussian i).ext_of_d (gaussian j) h ?_
  dsimp only at e
  rw [Assignment.d, e, dist_self, zero_div]

open MeasureTheory ProbabilityTheory

include h in
omit [TensorMeasured D] in
/-- Filling the L² and law obligations when only requiring Gaussianity
where the wire has positive mass. -/
theorem gaussian_all (X : PureWire c) (s : Score (Sb (F X))) (v : ℝ≥0)
    (law : 0 < X.mass → s.law = ENNReal.ofReal X.mass • gaussianReal 0 v) :
    s.law = ENNReal.ofReal X.mass • gaussianReal 0 v ∧ s.L2 := by
  have e : s.law = ENNReal.ofReal X.mass • gaussianReal 0 v := by
    rcases X.mass_nonneg.eq_or_lt with z | hp
    · rw [← z, ENNReal.ofReal_zero, zero_smul, ← Measure.measure_univ_eq_zero,
        ← measureReal_eq_zero_iff, Score.law_real_univ, Sb.rk_top, h.len_obj, ← z]
    · exact law hp
  refine ⟨e, ?_⟩
  rw [Score.L2, e]
  exact (memLp_id_gaussianReal (2 : ℝ≥0)).integrable_sq.smul_measure
    ENNReal.ofReal_ne_top

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.SumWire.Extension

open scoped Ac
open Arith

variable {I : Type} {c : Clock I} {R : Arith} {F : Frame c R.B} [Full R]
  {g : F.Ground} {x : Assignment F.generic}

omit [Full R] in
private theorem in_one (X) : (single g X).fibre.incl () = aid _ := R.nGen.map_aid _
omit [Full R] in
private theorem out_one (X) : (single g X).fibre.proj () = aid _ := R.nGen.map_aid _

/-- Preservation, testing blockwise. -/
private theorem respects (e : Extension g x) (A B : SumWire g)
    (f : Mor A.fibre.obj B.fibre.obj)
    (h : ∀ i j, ∃ m, F.generic.map _ _ m = A.fibre.incl i ≫ₐ f ≫ₐ B.fibre.proj j) (t) :
    f.push ((e.flags A).ge t) ≤ (e.flags B).ge t := by
  choose m hm using h
  have : A.map B (fun j i => m i j) = f := by
    refine A.fibre.ext_out fun i => B.fibre.ext_in fun j => ?_
    rw [Mor.seq_assoc, block, hm, Mor.seq_assoc]
  rw [← this]
  exact e.natural _ _ _ _

omit [Full R] in
private theorem block_in_range (A : SumWire g) (i j : A.idx) :
    ∃ m, F.generic.map _ _ m = A.fibre.incl i ≫ₐ A.fibre.proj j := by
  have l := g.valid.toLaw
  by_cases h : i = j
  · subst j
    rw [A.fibre.diag]
    exact ⟨_, l.map_id _⟩
  · rw [A.fibre.off h]
    exact ⟨0, by simpa using (l.map_add (X := A.wire i) (Y := A.wire j) 0 0).symm⟩

/-- On all finite sums of wires, extension is forced. -/
theorem eq_direct (e : Extension g x) (A : SumWire g) :
    e.flags A = A.direct x := by
  apply Score2.toScore_injective
  apply Score.ext; funext t
  change (e.flags A).ge t = (A.direct x).ge t
  rw [ge]
  apply le_antisymm
  · refine A.fibre.toOn.le_collect.mpr fun i => ?_
    rw [← e.restrict]
    refine respects e A (single g (A.wire i)) (A.fibre.proj i) ?_ t
    rintro j ⟨⟩
    erw [out_one, Mor.seq_aid]
    exact block_in_range ..
  · refine A.fibre.toOn.collect_le.mpr fun i => ?_
    erw [← Mor.push_le_iff, ← e.restrict]
    refine respects e (single g (A.wire i)) A (A.fibre.incl i) ?_ t
    rintro ⟨⟩ j
    erw [in_one, Mor.aid_seq]
    exact block_in_range ..

/-- The pure part of a clear wire charge is necessarily a charge
for the pure-wire operations. -/
theorem pure (e : Extension g x) : x.Charge ∧ x.Clear := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro X Y m t
    rw [← e.restrict, ← e.restrict]
    refine respects e (single g X) (single g Y) (F.generic.map X Y m) ?_ t
    rintro ⟨⟩ ⟨⟩
    erw [in_one, out_one, Mor.seq_aid, Mor.aid_seq]
    exact ⟨m, rfl⟩
  · intro X Y
    let A := (single g X).tensor (single g Y)
    apply Score2.toScore_injective
    apply Score.ext; funext t
    have h : (A.fibre.proj ((), ())).push ((e.flags A).ge t) = (x.flag (X.tensor Y)).ge t := by
      rw [e.eq_direct, ge]
      exact A.fibre.toOn.push_collect (fun i => (x.flag (A.wire i)).ge t) _
    unfold A at h
    erw [tensor_proj, out_one, out_one, e.tensor, e.restrict, e.restrict,
      tMap_aid, Mor.aid_seq] at h
    erw [Frame.pack, carry_ge]
    exact h.symm
  · intro X t
    rw [← e.restrict]
    exact e.clear (single g X) t

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.SumWire.Extension
