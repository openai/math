module

public import OAI.NumberTheory.Langlands.WireSys.SpanPair
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Twins
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.InSub
public import OAI.NumberTheory.Langlands.OfCategoryIndependent
public import OAI.NumberTheory.Langlands.WireSys.OfCategoryComplete
public import OAI.NumberTheory.Langlands.WireSys.Image
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.WireSys.FlagLift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Flag
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
A binary relation on generic states: the two flags are obtained by
two embeddings from a common flag.

Flag identities here are similar to `CutOps`, `Gen`.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift

open EN Arith ArithmeticShtukas WireSys

variable {K : LabelKit} {B : Base} [HaveSys] [Coherent B.R] [NeutralTensor B.R]
variable {N : Sky K B.R} (G : GLift N) (t : PosReal)
variable {A A' : Lab K} {x x' : State N.gen A} {y y' : State N.gen A'}

private lemma mass (A : Lab K) :
    B.R.wires.mass ((G.regs t).onNeutral A) = 1 := by
  rw [← (G.regs t).onNeutral_rank A]
  exact (len B.R.G).sb_top _

omit [HaveSys] [B.R.Coherent] in
private lemma pair_wires (X Y : B.R.N) :
    B.R.wires.pair X Y = Sb.pair (B.R.nGen X) (B.R.nGen Y) := by
  ext
  · exact B.R.wires_cyl _ _
  · exact B.R.wires_lcyl _ _

public noncomputable abbrev strum (x : State N.gen A) :
    B.R.wires.Flag ((G.regs t).onNeutral A) := G.flag t x

private lemma tens :
    G.strum t (x ⊗ₑ y) =
      (B.R.wires.trans ((G.regs t).onNeutral.mul A A')
        (B.R.wires.tensor (G.strum t x) (G.strum t y))) := by
  unfold strum
  apply Score2.toScore_injective
  rw [tensor, pair_wires, flag, (G.gen t).map_tens, Row.toScore_act, Row.toScore_mul]
  rfl

private lemma pushed (g : Lab.Gate A A') :
    G.strum t (push g x) = B.R.wires.trans ((G.regs t).onNeutral.map g) (G.strum t x) := by
  unfold strum
  apply Score2.toScore_injective
  rw [flag, (G.gen t).map_push, Row.toScore_act]
  rfl

private lemma sep :
    dist (G.strum t x) (G.strum t x') = √t.val * dist x x' := by
  unfold strum
  rw [← Real.sqrt_sq dist_nonneg, dist_flag_sq, Real.sqrt_mul t.prop.le,
    Real.sqrt_sq dist_nonneg]

variable {S : WireSys B.R.N} [S.Complete] {e f : S.Emb B.R.wires}

@[expose] public def Double (e f : S.Emb B.R.wires) : Duple N.gen :=
  fun _ x x' => ∀ t, Paired e f (G.strum t x) (G.strum t x')

variable {G}

private lemma horiz (h : G.Double e f A x x') : G.InSub e.range A x := by
  intro t s
  obtain ⟨a,ha,_⟩ := h t
  change e.range.mem ((G.strum t x).ge s)
  rw [← ha, Emb.ge_flag]
  exact ⟨_,rfl⟩

variable [S.Independent] {E : GField} (hh : Horizontal B N E (G.InSub e.range))

private lemma tensor_double (h : G.Double e f A x x') (h' : G.Double e f A' y y') :
    G.Double e f _ (x ⊗ₑ y) (x' ⊗ₑ y') := by
  intro t
  rw [tens, tens]
  exact ((h t).tensor (h' t)).trans _

include hh

-- First get the archive for x (one-sided erase). For x', we don't need
-- any new catalyst argument: we just need the flag to equal the one
-- predicted from x. Test in the metric, also after tensoring with 0.
private lemma erase
    (h : ∀ ε > (0 : ℝ), ∃ C, ∃ y y', G.Double e f (A.prod C) y y' ∧
      dist y (x ⊗ₑ 0) ≤ ε ∧ dist y' (x' ⊗ₑ 0) ≤ ε) :
    G.Double e f A x x' := by
  have hx : G.InSub e.range A x := hh.erase (fun ε hε => by
    obtain ⟨C,y,y',p,q,_⟩ := h ε hε
    exact ⟨C,y,horiz p,q⟩)
  intro t
  obtain ⟨a,ha⟩ := e.exists_flag_eq (G.strum t x) (fun r _ => hx t r)
  refine ⟨a,ha,dist_le_zero.mp (le_of_forall_pos_le_add (fun ε hε => ?_))⟩
  have ax : Paired e f (G.strum t x) (f.flag a) := ⟨a,ha,rfl⟩
  have ht := Real.sqrt_pos.mpr t.prop
  obtain ⟨C,y,y',p,q,r⟩ := h _ (div_pos (half_pos hε) ht)
  let u := (G.regs t).onNeutral.mul A C
  have b := (ax.tensor Paired.zero).trans u
  rw [← dist_trans_tensor (mass G t C) u 0]
  refine (dist_triangle _ (G.strum t y') _).trans ?_
  rw [dist_comm _ (G.strum t y'), ← (p t).dist_eq b, ← G.flag_zero t C, ← tens, ← tens, sep, sep]
  exact (add_le_add ((le_div_iff₀' ht).mp q) ((le_div_iff₀' ht).mp r)).trans_eq (by ring)

private lemma closed_double (A : Lab K) :
    IsClosed {z : State N.gen A × State N.gen A | G.Double e f A z.1 z.2} := by
  apply isClosed_of_closure_subset
  intro z hz
  refine erase hh (fun ε hε => ?_)
  obtain ⟨⟨y,y'⟩,p,q⟩ := Metric.mem_closure_iff.mp hz ε hε
  rw [dist_comm, Prod.dist_eq, max_lt_iff] at q
  have o : G.Double e f A 0 0 := by
    intro t
    rw [strum, flag_zero]
    exact Paired.zero
  exact ⟨A,_,_,tensor_double p o,
    by rw [dist_tens_tens_right]; exact q.1.le,
    by rw [dist_tens_tens_right]; exact q.2.le⟩

public lemma stable_double [IsCone N.gen]
    (c : ∀ {A x}, N.height x = 0 → G.Double e f A x x) :
    (G.Double e f).Stable N.height where
  closed := closed_double hh
  clear := c
  dilate h u _ t := by
    simp only [strum, flag_dilate]
    exact (h t).dilate u
  tens := tensor_double
  push g h t := by
    rw [pushed, pushed]
    exact (h t).trans _
  interp h h' u _ t := by
    simp only [strum, flag_interp]
    exact (h t).interp (h' t) u
  erase := erase hh

end OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift
