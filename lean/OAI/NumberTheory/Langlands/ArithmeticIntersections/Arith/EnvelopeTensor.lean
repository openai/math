module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EnvelopeBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Gen.GenMeasure
public import OAI.NumberTheory.Langlands.ProtoAdd.Env
public import OAI.NumberTheory.Langlands.TensorSq
import OAI.NumberTheory.Langlands.Sq.SqLength
import Mathlib.Tactic.Ring
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Tensor structure on the saturated additive envelope

For the arithmetic envelope theorem (`amb:envelope`, Paper 1). We tensor segments
by tensoring their symbols and the spans presenting their subquotient relations.
To check the endpoints are rational, and the degree formula for cylinders, we use
the L-strip formula from the original symbols.

This gives tensor operations not just on segments but also on integral maps, by the
graph criterion. Here we're using that the cylinder formula applies at *finite*
degree, not assuming all cuts rational.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ProtoTensor

open CategoryTheory.Langlands

open scoped Ac

variable {g : Gen} (P : ProtoTensor g) {X Y Z W : g.G}

theorem _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Gen.rect_tensor (U : Sb X) (V : Sb Y) :
    g.rect U V = U.tensor V := rfl

theorem rect_coe {x : P.Sym X} {y : P.Sym Y}
    {U : Sb X} {V : Sb Y} {a b : ℝ}
    (ha : P.d x U = a) (hb : P.d y V = b) :
    P.d (P.tensor x y) (U.tensor V) =
      (((len g.G).sb U * b + a * (len g.G).sb V : ℝ) : EReal) := by
  change P.d _ (g.rect U V) = _
  rw [P.d_rect _ _ _ _ (by simp [ha]) (by simp [hb]), ha, hb, g.rank_eq_len]
  rw [EReal.coe_add, EReal.coe_mul, EReal.coe_mul]
  rfl

variable (s : P.env.Sym X) (t : P.env.Sym Y) (u : P.env.Sym Z)

private theorem finite_of {x : P.Sym X} {U : Sb X} (h : P.d x U ≠ ⊥) :
    ∃ a : ℝ, P.d x U = a :=
  ⟨_, (EReal.coe_toReal (P.d_ne_top _ _) h).symm⟩

private theorem pull_eq {U : Sb X} {a b : ℝ} (ha : P.env.d s U = a)
    (hb : P.d s.sym s.q.lo = b) :
    P.d s.sym (s.q.pull U) = ((a + b : ℝ) : EReal) := by
  rw [EReal.coe_add, ← ha, ← hb]
  exact (s.d_add U).symm

-- Cylinder degree calculation in the ambient tensor, up to a real constant.
private theorem cyl_affine :
    ∃ c : ℝ, ∀ (U : Sb X) (a : ℝ), P.env.d s U = a →
      P.d (P.tensor s.sym t.sym) ((s.q.tensor t.q).pull (U.tensor ⊤)) =
        (((len g.G).sb U * P.env.deg t + a * len g.G Y + c : ℝ) : EReal) := by
  obtain ⟨x, hx⟩ := P.finite_of s.lo
  obtain ⟨z, hz⟩ := P.finite_of s.hi
  obtain ⟨y, hy⟩ := P.finite_of t.lo
  use (len g.G).sb s.q.lo * P.env.deg t + x * len g.G Y +
    ((len g.G).sb s.q.hi * y + z * (len g.G).sb t.q.lo)
  intro U a ha
  have hb := P.pull_eq s ha hx
  have hc := P.pull_eq t (P.env.coe_deg t).symm hy
  rw [Sq.pull_top] at hc
  have he := P.d_strip _ _ _ _ _ _ (s.q.pull_le_hi U) t.q.lo_le_hi
    (by rw [hb]; simp) s.hi t.lo t.hi
  simp only [Gen.rect_tensor, P.rect_coe hb hy, P.rect_coe hb hc, P.rect_coe hz hy] at he
  rw [Sq.tensor_pull_cyl]
  apply (EReal.addLECancellable_coe _).inj_left.mp
  refine he.trans ?_
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff, Sq.sb_pull, t.q.sb_hi]
  ring

/-- Tensor on segments. -/
@[instance_reducible]
def tens : P.env.Sym (X ⊗ₒ Y) where
  X := s.X ⊗ₒ t.X
  sym := P.tensor s.sym t.sym
  q := s.q.tensor t.q
  lo := by
    obtain ⟨_, h⟩ := P.cyl_affine s t
    have he := h ⊥ 0 (by simp)
    rw [Sb.bot_tensor, Sq.pull_bot] at he
    rw [he]
    exact EReal.coe_ne_bot _
  hi := by
    obtain ⟨_, h⟩ := P.cyl_affine s t
    have he := h ⊤ _ (P.env.coe_deg s).symm
    rw [Sb.top_tensor_top, Sq.pull_top] at he
    rw [he]
    exact EReal.coe_ne_bot _

theorem d_cyl {U : Sb X} {a : ℝ} (ha : P.env.d s U = a) :
    P.env.d (P.tens s t) (U.tensor ⊤) =
      (((len g.G).sb U * P.env.deg t + a * len g.G Y : ℝ) : EReal) := by
  obtain ⟨_, h⟩ := P.cyl_affine s t
  have he := h ⊥ 0 (by simp)
  rw [Sb.bot_tensor, Sq.pull_bot, Length.sb_bot, zero_mul, zero_mul,
    zero_add, zero_add] at he
  rw [P.env_d]
  dsimp only [tens]
  rw [h _ _ ha, he, ← EReal.coe_sub, add_sub_cancel_right]

theorem deg_tens : P.env.deg (P.tens s t) =
    len g.G X * P.env.deg t + P.env.deg s * len g.G Y := by
  have he := P.d_cyl s t (P.env.coe_deg s).symm
  rwa [Length.sb_top, Sb.top_tensor_top, ← P.env.coe_deg, EReal.coe_eq_coe_iff] at he

theorem tens_whole (x : P.Sym X) (y : P.Sym Y) :
    P.tens (P.whole x) (P.whole y) = P.whole (P.tensor x y) := by
  simp only [tens, ProtoAdd.whole, ProtoAdd.Seg.whole, Sq.tensor_refl_refl]

/-- Tensor unit segment. -/
@[instance_reducible]
def one : P.env.Sym (tUnit g.G) :=
  P.whole P.unit

theorem deg_one : P.env.deg P.one = 0 := by
  have h : P.env.Respects (P.tens P.one P.one) P.one (tLUnit _) := by
    rw [one, tens_whole, P.respects_whole]
    exact P.lunit _
  have he := h.total
  rw [← P.env.coe_deg, ← P.env.coe_deg, EReal.coe_eq_coe_iff,
    deg_tens, len_tUnit, one_mul, mul_one] at he
  simpa using he.symm

private theorem respects_of_square {s : P.env.Sym X} {t : P.env.Sym Y}
    {e : IsoA s.X t.X} {i : IsoA X Y} (he : P.Respects s.sym t.sym e)
    (hi : s.q.Square t.q e.hom i.hom)
    (hd : P.env.deg s = P.env.deg t) :
    P.env.Respects s t i :=
  (P.env_intg s t he.1 hi).respects (by rw [← P.env.coe_deg, ← P.env.coe_deg, hd])

theorem respects_lunit : P.env.Respects (P.tens P.one s) s (tLUnit X) := by
  apply P.respects_of_square (P.lunit s.sym) s.q.square_lunit
  simp [deg_tens, deg_one]

theorem respects_runit : P.env.Respects (P.tens s P.one) s (tRUnit X) := by
  apply P.respects_of_square (P.runit s.sym) s.q.square_runit
  simp [deg_tens, deg_one]

theorem respects_braid : P.env.Respects (P.tens s t) (P.tens t s) (tBraid X Y) := by
  apply P.respects_of_square (P.braid s.sym t.sym) (s.q.square_braid t.q)
  rw [deg_tens, deg_tens]
  ring

theorem respects_tAssoc :
    P.env.Respects (P.tens (P.tens s t) u) (P.tens s (P.tens t u)) (tAssoc X Y Z) := by
  apply P.respects_of_square (P.assoc s.sym t.sym u.sym) (s.q.square_assoc t.q u.q)
  simp only [deg_tens, len_tObj]
  ring

theorem respects_distrib :
    P.env.Respects (P.tens (P.env.plus s t) u) (P.env.plus (P.tens s u) (P.tens t u))
      ((tRight Z).bipIso X Y) := by
  apply P.respects_of_square (P.distrib s.sym t.sym u.sym) (s.q.square_distrib t.q u.q)
  simp only [deg_tens, ProtoAdd.deg_plus, Length.bip]
  ring

variable {s t} {f : Mor X Y}

theorem intg_wr (h : P.env.Intg s t f) :
    P.env.Intg (P.tens s u) (P.tens t u) (f ▷ₐ Z) := by
  have hg : (len g.G).sb f.graph = len g.G X := by
    rw [← bip.range_graph, ← Length.rk]
    exact (len g.G).rk_monic (bip.monic_graph f)
  change P.env.d _ _ ≤ P.env.d _ ((tRight Z).map f).graph
  rw [← AF.sub_graph, (P.respects_distrib s t u).d, ← Sb.tensor_top,
    P.d_cyl _ _ (h.graph.trans (P.env.coe_deg _).symm), hg, ← P.env.coe_deg, deg_tens]

theorem intg_wl (h : P.env.Intg s t f) :
    P.env.Intg (P.tens u s) (P.tens u t) (Z ◁ₐ f) := by
  have k := ((P.respects_braid u s).1.seq (P.intg_wr u h)).seq
    (P.respects_braid u t).2
  rwa [← tBraid_nat, Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid] at k

variable {u} {v : P.env.Sym W}

theorem intg_tens {k : Mor Z W} (hf : P.env.Intg s t f) (hk : P.env.Intg u v k) :
    P.env.Intg (P.tens s u) (P.tens t v) (f ⊗ₐ k) := by
  rw [← wl_seq_wr]
  exact (P.intg_wl s hk).seq (P.intg_wr v hf)

theorem respects_tens {e : IsoA X Y} {i : IsoA Z W}
    (he : P.env.Respects s t e) (hi : P.env.Respects u v i) :
    P.env.Respects (P.tens s u) (P.tens t v) (e.tensor i) :=
  ⟨P.intg_tens he.1 hi.1, P.intg_tens he.2 hi.2⟩

/-- Tensor product of saturated subquotient relations. -/
theorem sat_tensor {x : P.Sym X} {y : P.Sym Y} {z : P.Sym Z} {w : P.Sym W}
    {q : Sq X Y} {r : Sq Z W} (h : P.Sat x y q) (k : P.Sat z w r) :
    P.Sat (P.tensor x z) (P.tensor y w) (q.tensor r) := by
  rw [← P.sat_whole_whole]
  let s : P.env.Sym Y := ⟨X, x, q, h.lo, h.hi⟩
  let u : P.env.Sym W := ⟨Z, z, r, k.lo, k.hi⟩
  have he := P.respects_tens
    ((P.sat_segment s).unique ((P.sat_whole_whole ..).mpr h))
    ((P.sat_segment u).unique ((P.sat_whole_whole ..).mpr k))
  rw [tens_whole, IsoA.tensor_refl] at he
  rw [← Sq.seq_refl (q.tensor r)]
  exact (P.sat_segment (P.tens s u)).seq ((P.env.sat_iso ..).mpr he)

variable (u)

theorem strict_wr (h : P.env.Strict s t f) :
    P.env.Strict (P.tens s u) (P.tens t u) (f ▷ₐ Z) where
  intg := P.intg_wr u h.intg
  total := by
    obtain ⟨a, ha⟩ : ∃ a : ℝ, P.env.d t f.range = a :=
      ⟨_, (EReal.coe_toReal (P.env.d_ne_top _ _) h.intg.endpoints.1).symm⟩
    obtain ⟨b, hb⟩ : ∃ b : ℝ, P.env.d s f.ker = b :=
      ⟨_, (EReal.coe_toReal (P.env.d_ne_top _ _) h.intg.endpoints.2).symm⟩
    have hd : P.env.deg s = a + b := by
      rw [← EReal.coe_eq_coe_iff, P.env.coe_deg, h.total, ha, hb, EReal.coe_add]
    change _ = P.env.d _ ((tRight Z).map f).range + P.env.d _ ((tRight Z).map f).ker
    rw [← (tRight_exact Z).sub_range, ← (tRight_exact Z).sub_ker, ← Sb.tensor_top,
      ← Sb.tensor_top, P.d_cyl _ _ ha, P.d_cyl _ _ hb, ← P.env.coe_deg, deg_tens,
      ← EReal.coe_add, EReal.coe_eq_coe_iff, hd, ← (len g.G).ker_add_rk f, Length.rk]
    ring

theorem strict_wl (h : P.env.Strict s t f) :
    P.env.Strict (P.tens u s) (P.tens u t) (Z ◁ₐ f) := by
  have k := ((P.respects_braid u s).strict.seq_epi (P.strict_wr u h)
    (IsoA.hom_epic _)).seq_mono (P.respects_braid u t).symm.strict (IsoA.hom_monic _)
  rwa [← tBraid_nat, Mor.seq_assoc, IsoA.symm_hom, IsoA.hom_inv, Mor.seq_aid] at k

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ProtoTensor
