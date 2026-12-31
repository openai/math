module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Strip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Strip.Switch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Strip.Block

/-!
# The strip residue factorization
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Strip

open Oscillator Literal Filter
open scoped NNRat

section axis

variable {s : OC.Scale} {f : Frame s} {q : ℚ≥0} (hq : 0 < q)
variable {t c : ℝ} {m n : ℕ} {A : Bundle s}
variable (a : AxisData f t c m A)

include a in
private lemma align : Aligned A (resWire f hq t c) t :=
  ⟨by simp [a.grade,resWire,resSpace], a.time, fun _ => rfl⟩

private lemma score {i : s.ι} (h : Exact f q i) (x : A.Row i)
    (d : Dots f q n i) (e : (a.idx i x).val = code d) :
    A.score i x = (resWire f hq t c).score i d.2 + Block.cost q n c d.1 := by
  rw [a.score, e, h.score, Bundle.score_leaf]
  rfl

private def packer (a : AxisData f t c m A) (le : small q m n) :
    Pack A (resWire f hq t c) (Block.cost q n c) where
  get i x := chop q n (a.idx i x)
  price := by
    filter_upwards [exact_eventually f hq] with i h x
    exact score hq a h _ _ (h.chop_ok le _)

private def opener (a : AxisData f t c m A) (le : big q m n) :
    Unpack A (resWire f hq t c) (Block.cost q n c) where
  get i j x := (a.idx i).symm (pack m (j,x))
  price := by
    filter_upwards [exact_eventually f hq] with i h j x
    refine score hq a h _ (j,x) ?_
    rw [Equiv.apply_symm_apply, h.pack_ok le]

end axis

variable {p : ℕ} [Fact p.Prime] {N : Type} (c : LocalScene p N)
variable (o : Var) (r : Port) (z : Caps) (t d : ℝ) {q : ℚ≥0} (hq : 0 < q)
variable (n k : ℕ)

private lemma validRaw :
    Valid c.budget (Raw.A c o r z) (Raw.B c o r z) (Raw.tag N t d q k)
      (Raw.entries c o r z t d q k) := by
  let a := Raw.axisA c o r z
  let b := Raw.axisB c o r z
  refine valid_bool (a.grade.trans b.grade.symm) ?_ ?_
  · intro i j
    rw [a.time i, b.time j]
    exact (min_le_left ..).trans (le_max_left ..)
  · intro j i y x
    rw [Raw.formula]
    dsimp only
    split <;> simp

private lemma agree {i : c.s.ι} (h : Exact c.frame q i)
    (x : (Raw.A c o r z).Row i) (y : (Raw.B c o r z).Row i)
    (X Y : Dots c.frame q n i)
    (hx : ((Raw.axisA c o r z).idx i x).val = code X)
    (hy : ((Raw.axisB c o r z).idx i y).val = code Y)
    (e : Range k) :
    Raw.entries c o r z t d q k () e i y x =
      Block.entries c r t d n k hq () ((X.1,e),Y.1) i Y.2 X.2 := by
  rw [Raw.formula,hx,hy]
  refine if_congr ?_ rfl rfl
  cases w : r.rowFirst
  · simpa [Block.matchUp,pick,w,eq_comm] using h.shift Y X e.val
  · simpa [Block.matchUp,pick,w] using h.shift X Y e.val

private def raw (q : ℚ≥0) (k : ℕ) :=
  c.reader.read (Raw.A c o r z) (Raw.B c o r z) (Raw.tag N t d q k)
    (Raw.entries c o r z t d q k)

private def blocked (hq : 0 < q) (n k : ℕ) :=
  c.reader.read (Block.A c r hq) (Block.B c r hq) (Block.tag N r t d q n k)
    (Block.entries c r t d n k hq)

private lemma forwards (l : small q (z.1 o) n) (r' : small q (z.2 o) n) :
    raw c o r z t d q k ≤ blocked c r t d hq n k := by
  let a := Raw.axisA c o r z
  let b := Raw.axisB c o r z
  refine Switch.pack c.readerLaw (Block.valid ..)
    (align hq a) (align hq b) (packer hq a l) (packer hq b r') ?_
  intro e
  filter_upwards [exact_eventually c.frame hq] with i h y x
  exact agree c o r z t d hq n k h x y _ _ (h.chop_ok l _) (h.chop_ok r' _) e

private lemma backwards (l : big q (z.1 o) n) (r' : big q (z.2 o) n) :
    blocked c r t d hq n k ≤ raw c o r z t d q k := by
  let a := Raw.axisA c o r z
  let b := Raw.axisB c o r z
  refine Switch.unpack c.readerLaw (validRaw ..)
    (align hq a) (align hq b) (opener hq a l) (opener hq b r') ?_
  rintro ⟨⟨j,e⟩,k'⟩
  filter_upwards [exact_eventually c.frame hq] with i h y x
  exact (agree c o r z t d hq n k h _ _ (j,x) (k',y)
    ((congrArg Fin.val ((a.idx i).apply_symm_apply _)).trans (h.pack_ok l _))
    ((congrArg Fin.val ((b.idx i).apply_symm_apply _)).trans (h.pack_ok r' _)) e).symm

private lemma quote_eq :
    quote c o r t d q k = ⨆ n, blocked c r t d hq n k := by
  apply le_antisymm
  · refine iSup_le fun z => ?_
    obtain ⟨n,l,r'⟩ := ((small_eventually hq (z.1 o)).and (small_eventually hq (z.2 o))).exists
    exact le_iSup_of_le n (forwards c o r z t d hq n k l r')
  · refine iSup_le fun n => ?_
    obtain ⟨m,l⟩ := big_exists q n
    exact le_iSup_of_le (fun _ => m, fun _ => m)
      (backwards c o r _ t d hq n k l l)

public theorem factors [Tensor.ScoreAPI] (a : Apt N) : Factors c a o r t d := by
  intro q hq
  refine ⟨Block.residue c r hq, fun k => ?_⟩
  rw [quote_eq c o r t d hq k]
  exact iSup_congr fun n => Block.read ..

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Strip
