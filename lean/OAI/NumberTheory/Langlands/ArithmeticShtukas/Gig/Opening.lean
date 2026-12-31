module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Ticket
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Film.Far
public import OAI.NumberTheory.Langlands.FundamentalCurve.CompactRead
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arco
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Plays

/-! Late + tangent gives Jump. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

open CategoryTheory.Langlands

open ArithmeticIntersections Arith FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
  [LMS.CompletionTheory.{0}]
variable {d : Donor T.K} {F : TFun B.R.N (FB C)} {w : Gig d F}
variable [Subsingleton (Eval C)] [Rack.NatTransferWorks.{0,0}] {X : B.R.N}

open Tower Cyc
local notation "L" => Level.full (T := T)

variable [B.Valid] [T.Valid] [SecondCountableTopology T.K] [HaveCompactRead]

abbrev row (d : Donor T.K) := (Level.full (T := T)).evalRead (some d.p) d.eval

abbrev origin (d : Donor T.K) := (Level.full (T := T)).compactPt (some d.p) d.eval

abbrev floor (d : Donor T.K) := (T.atLevel d.joined).incl

@[expose] def Fixed (x : (Choir d).pred X) := (L).constants.mem (floor d x)

section
omit [GenericKit.{0}] [LMS.CompletionTheory.{0}] [Rack.NatTransferWorks.{0,0}]

lemma floor_match (d : Donor T.K) :
    WinRead.Tangent (row d) (L).constants (origin d).residue :=
  (L).evalRead_tangent _ _

@[expose] def whisper (d : Donor T.K) (x : (L).unary.pred X) : (Choir d).pred X :=
  ⟨(origin d).residue x,T.mem_atLevel.mpr fun _ _ =>
    ((L).mem_constants.mp ((floor_match d).mem x)) _⟩

lemma fixed_whisper (d : Donor T.K) (x : (L).unary.pred X) : Fixed (whisper d x) :=
  (floor_match d).mem x

end
namespace Setlist

open Filter Topology

variable (b : w.Setlist) {x : (Choir d).pred X} {f : Film d.p (Choir d) F}

include b

omit [B.Valid] [T.Valid] [SecondCountableTopology T.K] [HaveCompactRead] in
lemma const (h : Fixed x) :
    w.check.Plays x (fun _ => w.still.genCut (floor d x)) := by
  refine ⟨fun i => ?_, (Arco.const b.valid.toValid (w.still.genCut (floor d x))).mood⟩
  exact congrArg w.still.genCut ((L).mem_constants.mp h _).symm

omit [B.Valid] [T.Valid] [SecondCountableTopology T.K] [HaveCompactRead] in
lemma const_has (h : Fixed x) : w.check.Has x := ⟨_,b.const h⟩

variable (hf : w.check.Shows f) {z y : K d.p}
include hf

omit [B.Valid] [T.Valid] [SecondCountableTopology T.K] [HaveCompactRead] in
lemma const_gen (h : Fixed x) (hz : Good z) (hy : Good y) :
    f.genCut z x = f.genCut y x :=
  ((hf x).eq (b.const h) b.valid hz).trans ((hf x).eq (b.const h) b.valid hy).symm

omit [B.Valid] [T.Valid] [SecondCountableTopology T.K] [HaveCompactRead] in
lemma const_cut (h : Fixed x) (hz : Good z) (hy : Good y) (t) :
    f.cut z t x = f.cut y t x :=
  congrArg (genRed t) (b.const_gen hf h hz hy)

omit [B.Valid] [T.Valid] [SecondCountableTopology T.K] in
lemma distance (hz : Good z) {r} (p : 0 ≤ r) (x y : (Choir d).pred X) :
    dist (f.cut z (r*v z) x) (f.cut z (r*v z) y) =
      dist ((row d (r*d.P)).sp (floor d x))
        ((row d (r*d.P)).sp (floor d y)) * (v z / d.P) := by
  rw [dist_eq_rdist,dist_eq_rdist,rdist,rdist,add_mul]
  exact congrArg₂ _ (b.trial_gap hf hz p (.cut x) (.cut y))
    (b.trial_gap hf hz p (.cut y) (.cut x))

lemma jump (h : f.Late x) : f.Jump x := by
  refine h.jump (fun ε he => ?_)
  obtain ⟨δ,p,small⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (((floor_match d).matches' (floor d x)).eventually
      (ge_mem_nhds (half_pos he)))
  let R := max 1 (d.P/δ)
  let u := whisper d (floor d x)
  have near {z} (hz : Good z) {t} (ht : 0 < t) (ht' : R*t ≤ v z) :
      dist (f.cut z t x) (f.cut z t u) ≤ (ε/2)*t := by
    obtain ⟨r,rfl⟩ : ∃ r, r*v z = t := ⟨_,div_mul_cancel₀ _ hz.vpos.ne'⟩
    have s := pos_of_mul_pos_left ht hz.vpos.le
    have i := mul_pos s d.P_pos
    have j : r*d.P ≤ δ := by
      rw [← div_le_one p, mul_div_assoc,mul_comm, ← mul_le_mul_iff_left₀ hz.vpos,
        one_mul, mul_assoc]
      exact (mul_le_mul_of_nonneg_right (le_max_right ..) ht.le).trans ht'
    rw [b.distance hf hz s.le]
    apply (mul_le_mul_of_nonneg_right ((div_le_iff₀ i).mp (small ⟨i,j⟩))
      (div_nonneg hz.vpos.le d.P_pos.le)).trans
    rw [mul_assoc,mul_assoc r,mul_div_cancel₀ _ d.P_pos.ne']
  refine ⟨R,le_max_left ..,fun z y hz hy _ ht k j => ?_⟩
  apply (dist_triangle _ (f.cut z _ u) _).trans
  rw [dist_comm (f.cut _ _ u)]
  conv_lhs => rhs; rw [b.const_cut hf (fixed_whisper d (floor d x)) hz hy]
  exact (add_le_add (near hz ht k) (near hy ht j)).trans_eq (by rw [← add_mul,add_halves])

end Setlist
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
