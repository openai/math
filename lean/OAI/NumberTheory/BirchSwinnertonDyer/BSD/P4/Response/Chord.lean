module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Hang
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Guide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.IArch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Gaussian
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Postage
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Construct


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Response
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P2 Short SharedCat Common

abbrev Ax := Plus Unit
abbrev x : Ax := Plus.old ()
abbrev y : Ax := Plus.new
lemma x_ne_y : x ≠ y := Plus.old_ne_new ()
lemma y_ne_x : y ≠ x := x_ne_y.symm

variable {α : Type} {u : α → ℝ}

structure Scale (u : α → ℝ) where
  val : α → ℝ
  lin : Lin u val

namespace Scale

instance : CoeFun (Scale u) (fun _ => α → ℝ) := ⟨val⟩

variable (c : Scale u)

/-- Physical unit of length. -/
def unit : Ctrl u ℝ := ⟨_, c.lin.exp⟩

@[simp]
lemma unit_apply (i) : c.unit i = Real.exp (c i) := rfl

lemma unit_nonneg : 0 ≤ c.unit := fun _ => (Real.exp_pos _).le

def times : ℝ →+o Ctrl u ℝ where
  toFun t := Ctrl.const u t * c.unit
  map_zero' := by ext i; exact zero_mul _
  map_add' a b := by ext i; exact add_mul ..
  monotone' := fun _ _ h _ => mul_le_mul_of_nonneg_right h (c.unit_nonneg _)


@[simp]
lemma times_apply (t : ℝ) (i) : c.times t i = t * Real.exp (c i) := rfl

lemma times_unit {t : ℝ} (ht : 0 < t) : UnitScale u (c.times t) :=
  (UnitScale.const _ ht).mul (UnitScale.exp c.lin)

def span (t : ℝ) (ht : 0 ≤ t) : Span u :=
  ⟨c.times t, map_nonneg c.times ht⟩

@[simp]
lemma coe_span (t ht) : (c.span t ht).val = c.times t := rfl

lemma span_le {s t : ℝ} {hs ht} (h : s ≤ t) : c.span s hs ≤ c.span t ht :=
  c.times.monotone' h

lemma span_add {s t v : ℝ} {hs ht hv} (h : s + t = v) :
    c.span s hs + c.span t ht = c.span v hv := by
  subst v
  exact Subtype.ext (map_add c.times ..).symm

/-- Seam at scale. -/
def seam (e : Seam) : Ctrl u Seam :=
  c.unit • Ctrl.const u e

@[simp]
lemma seam_apply (e : Seam) (i) : c.seam e i = Real.exp (c i) • e := rfl

lemma seam_sub (e e' : Seam) : c.seam (e - e') = c.seam e - c.seam e' := by
  ext
  simp [smul_sub]

lemma seam_nonneg {e : Seam} (h : 0 ≤ e) : 0 ≤ c.seam e :=
  fun _ => smul_nonneg (c.unit_nonneg _) h

lemma rev_seam (e : Seam) : rev (c.seam e) = c.seam (rev e) := by
  ext
  simp

@[simp]
lemma mass_seam (e : Seam) : mass (c.seam e) = c.times (mass e) := by
  ext
  simp [mul_comm]


lemma guides {e : Seam} {s t : ℝ} (h : Guard e s t) :
    Guides (c.seam e) (c.times s) (c.times t) := by
  intro i
  simpa [mul_comm] using h.smul (c.unit_nonneg i)

/-- The initial rectangle twist for the edge seed.
Top x-width `r`, fixed y-width `v₀`, times unit. -/
def initial (r v₀ : ℝ) : Tw u Ax :=
  hang (iheft () (c.times r)) (c.times v₀)

lemma initial_eq (r v₀ : ℝ) :
    c.initial r v₀ = heft u x (c.times r) + heft u y (c.times v₀) := by
  simp [initial, hang, iheft_eq, x, y]

end Scale

structure Chord where
  E : Seam
  nonneg : 0 ≤ E
  time : ∀ z, E z ≠ 0 → |z.t| ≤ 0.01
  green : ∀ z, E z ≠ 0 → gaussChar z.g = 1
  thick : ∀ z, E z ≤ 0.01
  thick' : ∀ z, rev E z ≤ 0.01
  pos : 0 < mass (rev E)
  le_one : mass (rev E) ≤ 1

namespace Chord

variable (e : Chord) (c : Scale u)

def m : ℝ := mass (rev e.E)

lemma m_pos : 0 < e.m := e.pos
lemma m_le : e.m ≤ 1 := e.le_one

def cut : Cut (Tw u Ax) :=
  seamCut x y ⟨c.seam e.E, c.seam_nonneg e.nonneg⟩

lemma coe_cut : (e.cut c).val = Twist.pair x y (c.seam e.E) := rfl

lemma width_x : (e.cut c).val.width x = c.times (mass e.E) := by
  simp [coe_cut, x, y]


lemma width_y : (e.cut c).val.width y = c.times e.m := by
  simp [coe_cut, x, y, c.rev_seam, m]

lemma short : Seam.Short u (c.seam e.E) :=
  ⟨_,Lin.const u (0.01),fun _ z h => e.time z (right_ne_zero_of_mul h)⟩

end Chord

private lemma guard_affine {E : Seam} (hn : 0 ≤ E)
    (ht : ∀ z, E z ≠ 0 → |z.t| ≤ 0.01) :
    ∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ ∀ t, 0 ≤ t → Guard E t (a*t + b) :=
  ⟨_,max (Real.exp 0.01 * (6 * E.decayNorm (1/2) 1)) 0,
   (Real.exp_pos 0.01).le, le_max_right ..,
   fun _ h => Guard.of_cap hn (fun z hz => le_of_abs_le (ht z hz)) h (by
     rw [mul_add]; exact add_le_add le_rfl (le_max_left ..))⟩

private lemma guides_any (c : Scale u) {E : Seam} (hn : 0 ≤ E)
    (ht : ∀ z, E z ≠ 0 → |z.t| ≤ 0.01) (s : Span u) :
    ∃ l : Span u, Guides (c.seam E) s.val l.val := by
  obtain ⟨a,b,ha,hb,h⟩ := guard_affine hn ht
  refine ⟨⟨Ctrl.const u a * s.val + c.times b, add_nonneg
    (mul_nonneg (fun _ => ha) s.property) (map_nonneg _ hb)⟩, fun i => ?_⟩
  have hpos := Real.exp_pos (c i)
  have hz := (h _ (div_nonneg (s.property i) hpos.le)).smul hpos.le

  change Guard (Real.exp (c i) • E) _ (a * s.val i + b * Real.exp (c i))
  rw [mul_add, mul_left_comm _ a, mul_div_cancel₀ _ hpos.ne', mul_comm _ b] at hz
  exact hz

namespace Chord

variable (e : Chord) (c : Scale u)

lemma rev_time (z : TimeAxis) (hz : rev e.E z ≠ 0) : |z.t| ≤ 0.01 := by
  simpa using e.time z⁻¹ (right_ne_zero_of_mul hz)

lemma guards {t : ℝ} (ht : 0 ≤ t) : ∃ b, Guard e.E t b :=
  (guard_affine e.nonneg e.time).elim fun _ h =>
    h.elim fun _ h => ⟨_,h.2.2 _ ht⟩

/-- Propagate the guard hypothesis with shorter markers allowed. -/
lemma rule {s l : Span u} {a b : ℝ} (h : Guard e.E a b)
    (hs : s.val ≤ c.times a) (hl : c.times b ≤ l.val) :
    FrameRule (e.cut c) (iarch x s) (iarch y l) := by
  rw [iarch_eq, iarch_eq]
  exact Guides.rule (Plus.ends ()) (((c.guides h).le hs).mono hl)

lemma guards_x (s : Span u) :
    ∃ l, FrameRule (e.cut c) (iarch x s) (iarch y l) := by
  obtain ⟨l,h⟩ := guides_any c e.nonneg e.time s
  refine ⟨l, ?_⟩
  rw [iarch_eq, iarch_eq]
  exact Guides.rule (Plus.ends ()) h

lemma guards_y (s : Span u) :
    ∃ l, FrameRule (e.cut c) (iarch y s) (iarch x l) := by
  have hn : 0 ≤ rev e.E := rev_nonneg.mpr e.nonneg
  obtain ⟨l,h⟩ := guides_any c hn e.rev_time s

  refine ⟨l, ?_⟩
  have : e.cut c = (Plus.ends ()).flip.seam ⟨_,c.seam_nonneg hn⟩ := by
    apply Subtype.ext
    change _ = Twist.pair y x (c.seam (rev e.E))
    simp [← c.rev_seam, coe_cut]
  rw [iarch_eq, iarch_eq, this]
  exact Guides.rule (Plus.ends ()).flip h

end Chord

instance : Nonempty Chord := by
  obtain ⟨_,E,_,_,green',_⟩ :=
    (hasEdges (fun _ : Unit => 0) Short.green (fun _ => true) zero_lt_one).exists
  have he : E.ε () ^ 2 ≤ 0.01 := by
    nlinarith [E.ε_small (), E.ε_unit.pos ()]
  exact ⟨⟨E.s (), E.nonneg (), fun _ h => (E.left.radius _ _ h).trans he,
    green'.green (), fun z => (E.left.thickness _ z).trans he,
    fun z => (E.right.thickness _ z).trans he,
    lt_of_lt_of_le (by
      change 0 < E.w () - 4*E.ε ()*E.w ()
      nlinarith [E.unit.pos (),E.ε_small ()])
    (E.right.thin ()), ((E.right.mass_le E.w_nonneg E.ε_nonneg ()).trans
      (E.w_small ())).trans ((E.ε_small ()).trans (by norm_num))⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Response
