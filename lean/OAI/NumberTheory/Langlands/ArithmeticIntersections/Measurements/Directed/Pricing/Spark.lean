module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Panel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Tab
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Scroll.ScrollBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.SafeBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Block

/-!
# Visible catalysts

The two clean boundary connectors in the dueling plan are visible
in the limiting prices, by their macroscopic atom at 0.

Also the closing operation on a y-step is clean, since it takes place
in uniform tint.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

open scoped NNReal
open _root_.MeasureTheory

variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H] {w : World I C H}

/-- A safe positive observation. -/
structure Spark (w : World I C H) (A B : Rack I C H) (f : Arr A.obj B.obj)
    (z : ℝ) : Prop where
  safe : w.Safe A B f
  pos : 0 < w.b.call A B f z

variable {A B D E : Rack I C H} {f : Arr A.obj B.obj} {z : ℝ}

lemma Spark.not_shut (h : Spark w A B f z) (k : Shut w A B f z) : False :=
  h.pos.not_ge k.le

lemma Spark.tensor {g : Arr D.obj E.obj} {y} (h : Spark w A B f z) (k : Spark w D E g y) :
    Spark w (A.pair D) (B.pair E) (fun i => f i ⊗ₐ g i) (z+y) :=
  ⟨h.safe.tensor k.safe, w.law.tensor h.safe k.safe h.pos k.pos⟩

lemma Spark.right (h : Spark w A B f z) : ∃ x > z, Spark w A B f x := by
  have : ∀ᶠ x in 𝓝[>] z, 0 < w.b.call A B f x :=
    ((w.law.continuous h.safe).continuousAt.eventually (lt_mem_nhds h.pos)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨x,pos,hx⟩ := (this.and self_mem_nhdsWithin).exists
  exact ⟨x,hx,h.safe,pos⟩

namespace Duel

open Probability.Langlands

private lemma witness_bound {μ : Measure ℝ} (c : Capped μ) {N E r : ℝ} (n : 0 < N) (neg : z < 0)
    (a : r/2 ≤ μ.real {0}) :
    r * exp (-E) * (-z / 4) ≤ exp (-E) / N * callPayoff μ (N*z) := by
  have := c.finite
  have m := mul_neg_of_pos_of_neg n neg
  have k : N*z ≤ N*z/2 := by linarith
  have l : ({0} : Set ℝ) ⊆ Set.Ioi (N*z/2) := Set.singleton_subset_iff.mpr (div_neg_of_neg_of_pos m (by norm_num))
  have h := le_trans (mul_le_mul_of_nonneg_right (a.trans (measureReal_mono l)) (sub_nonneg.mpr k))
    (c.tail_call k)
  rw [show r * exp (-E) * (-z / 4) = exp (-E) / N * (r/2 * (N*z/2 - N*z)) by
    field_simp
    ring]
  exact mul_le_mul_of_nonneg_left h (by positivity)

variable {X Y : Tank I C} {q : Arr X.obj Y.obj}

lemma Witness.spark (h : Witness w.t w.k w.b.obs X Y q) (c : ℝ≥0) (neg : z < 0) :
    Spark w (X.tintRack c) (Y.tintRack c) q z := by
  let X' : Rack I C H := X.tintRack c
  have s : w.Safe X' (Y.tintRack c) q :=
    ⟨Rack.valid_vert h.src c,Rack.valid_vert h.tgt c,h.balance,.of_free h.free⟩
  have p : 0 < w.mass X' * (-z / 4) :=
    mul_pos s.src.mass_pos (div_pos (neg_pos.mpr neg) (by norm_num))
  refine ⟨s,p.trans_le ?_⟩
  have obs := w.law.observation
  apply le_of_tendsto_of_tendsto ((s.src.size_limit.comp obs.tendsto).mul_const _)
    (w.law.scan s trivial trivial z)
  filter_upwards [h.atom c, obs.tendsto.eventually s.src.dress, obs.tendsto.eventually s.tgt.dress]
    with j atom x y
  exact witness_bound ((obs.reads j).capped x y _) (w.t.N_pos _) neg atom

abbrev Duo.rack (U : Duo I C) (c : ℝ≥0) : Rack I C H :=
  (U.a.tintRack c).pair (U.b.tintRack c)

variable {U V : Duo I C} {r : ℝ}

lemma Movement.src (h : Movement w.t w.k U V r) (c : ℝ≥0) :
    w.Valid (U.rack c) :=
  (Rack.valid_vert h.srcA c).pair (Rack.valid_vert h.srcB c)

lemma Movement.tgt (h : Movement w.t w.k U V r) (c : ℝ≥0) :
    w.Valid (V.rack c) :=
  (Rack.valid_vert h.tgtA c).pair (Rack.valid_vert h.tgtB c)

lemma Plan.Valid.spark {Z : I → C} {p : Plan Z Z} {ε T}
    (h : p.Valid w.t w.k w.b.obs ε T)
    (s : Spark w A B f z) (c : ℝ≥0) :
    Spark w (A.pair (p.src.rack c)) (B.pair (p.tgt.rack c))
      (fun i => f i ⊗ₐ p.qa i ⊗ₐ p.qb i) z := by
  obtain ⟨x,e,v⟩ := s.right
  have l : (z-x)/2 < 0 := by linarith
  rw [show z = x + ((z-x)/2 + (z-x)/2) by ring]
  exact v.tensor ((h.qa.spark c l).tensor (h.qb.spark c l))

/-! ### Closing on the y side -/

section
variable {a b a' b' Z : C}

def rejoin (t : Mor (a ⊗ₒ Z) a') (e : Mor b (b' ⊗ₒ Z)) :
    Mor (a ⊗ₒ b) (a' ⊗ₒ b') :=
  a ◁ₐ (e ≫ₐ (tBraid ..).hom) ≫ₐ (tAssoc ..).inv ≫ₐ t ▷ₐ b'

omit [QLinear C] in
private lemma clean_pair {k : Kit C} {s : Scroll C} (h : s.Law k)
    (u : k.good a) (v : k.good b) (r : k.good a') (l : k.good b')
    {f : Mor (a ⊗ₒ b) (a' ⊗ₒ b')} (free : k.Free f) (c : ℝ≥0) :
    s.clean (.pair (.leaf a c) (.leaf b c)) (.pair (.leaf a' c) (.leaf b' c)) f := by
  have M := h.move_leaf (u.tensor v) (r.tensor l) free c
  have w := (h.move_seq (h.move_seq (h.fuse_pair' u v c).hom M)
    (h.fuse_pair' r l c).inv).clean
  rw [show f = (aid _ ≫ₐ f) ≫ₐ aid _ by rw [Mor.seq_aid,Mor.aid_seq]]
  exact w

end

abbrev Duo.obj (U : Duo I C) (i : I) : C := U.a.obj i ⊗ₒ U.b.obj i

variable {Z : I → C} {S : Label I}

def YStep.turn (y : YStep S Z Z U V) : Arr U.obj V.obj :=
  fun i => ∑ᶠ l, rejoin (y.take i l) (y.emit i l)

lemma YStep.Valid.shut {y : YStep S Z Z U V} (h : y.Valid w.t w.k r)
    (c : ℝ≥0) :
    Shut w (U.rack c) (V.rack c) y.turn 0 := by
  have free : ∀ᶠ i in w.t.fl, w.k.Free (y.turn i) := by
    filter_upwards [h.free] with i hf
    apply Kit.free_finsum
    intro l
    exact (((hf l).2.seq (w.k.free_braid ..).1).wl _).seq
      ((w.k.free_assoc ..).2.seq ((hf l).1.wr _))
  have s : w.Safe (U.rack c) (V.rack c) y.turn :=
    ⟨h.src c,h.tgt c,h.balance,.of_free free⟩
  refine ⟨s,le_of_eq ?_⟩
  apply w.clean_flat s ⟨trivial,trivial⟩ ⟨trivial,trivial⟩
  have ten := w.law.observation.tendsto
  filter_upwards [ten.eventually s.src.dress, ten.eventually s.tgt.dress, ten.eventually free]
    with j a b f
  exact clean_pair (w.law.observation.reads j) a.1 a.2 b.1 b.2 f c

end Duel

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
