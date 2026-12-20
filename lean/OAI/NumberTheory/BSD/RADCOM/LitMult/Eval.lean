module
public import OAI.Algebra.Order.MultiplicationBounds
public import OAI.NumberTheory.BSD.RADCOM.LitMult.Defs
public import OAI.NumberTheory.BSD.RADCOM.C15.SectionEval
import OAI.NumberTheory.BSD.RADCOM.EC.Width.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Standard

/-!
# Literal image tests via evaluation

`ImgLE.of_eval`, `ImgLEAt.of_eval`: it suffices to deduce a homogeneous
zero value from vanishing of assigned values of generators in any
evaluation of the graded ring. The local test allows vanishing of
a q-power; the evaluation then need cover only small sections.
-/

namespace OAI.NumberTheory.BSD.RADCOM.LitMult
open Filter AG

variable {E : Curve}

variable {S : Type*} [CommRing S]
variable {q : Nat.Primes}

@[expose] public section

/-- An evaluation covers all standard sections. -/
def Covers (u : SectionEval (HMat ℕ) E.world.Fn S) : Prop :=
  ∀ ⦃W x⦄, W.Standard True color → x ∈ (E.wLine W).sects → ∃ y, u.Val W x y

/-- An evaluation covers small sections at v. -/
def CoversAt (v : Abs (some q)) (u : SectionEval (HMat ℕ) E.world.Fn S) : Prop :=
  ∀ ⦃W x⦄, W.Standard True color → (E.wLine W).Small v x → ∃ y, u.Val W x y

end

private lemma zero : E.wLine 0 = 0 := E.width_zero ..

private lemma add {W V : HMat ℕ} (h : V.Standard True color) :
    E.wLine (W + V) = E.wLine W + E.wLine V := E.width_add _ h

private def RingGrade (W : HMat ℕ) (x : E.world.Fn) : Prop :=
  x ∈ (E.wLine W).sects ∧ (x = 0 ∨ W.Standard True color)

private theorem closed : SectionEval.Closed (RingGrade (E := E)) where
  zero _ := ⟨zero_mem _, .inl rfl⟩
  neg hx := ⟨neg_mem hx.1, hx.2.imp_left neg_eq_zero.mpr⟩
  add hx hy := ⟨add_mem hx.1 hy.1,
    (or_iff_not_imp_right.mpr fun h => by rw [hx.2.resolve_right h, hy.2.resolve_right h, add_zero])⟩
  one := ⟨by rw [zero]; exact Line.one_mem, .inr .zero⟩
  mul := by
    intro W V x y hx hy
    rcases hx.2 with rfl | hW
    · rw [zero_mul]; exact ⟨zero_mem _, .inl rfl⟩
    rcases hy.2 with rfl | hV
    · rw [mul_zero]; exact ⟨zero_mem _, .inl rfl⟩
    exact ⟨by rw [add hV]; exact Line.mul_mem hx.1 hy.1, .inr (hW.add hV)⟩

private def SmallGrade (v : Abs (some q)) (W : HMat ℕ) (x : E.world.Fn) : Prop :=
  RingGrade W x ∧ (E.wLine W).LE v x 1

private theorem closedAt (v : Abs (some q)) :
    SectionEval.Closed (SmallGrade (E := E) v) where
  zero _ := ⟨closed.zero _, fun _ => by rw [Line.size_zero]; exact zero_le_one⟩
  neg hx := ⟨closed.neg hx.1, fun _ => by rw [Line.size_neg]; exact hx.2 _⟩
  add hx hy := ⟨closed.add hx.1 hy.1, fun _ => (Line.size_add_le ..).trans <| by
    rw [show archLoss (some q) 2 = 1 from rfl, one_mul]
    exact max_le (hx.2 _) (hy.2 _)⟩
  one := ⟨closed.one, fun _ => by rw [zero]; simp⟩
  mul := by
    intro W V x y hx hy
    refine ⟨closed.mul hx.1 hy.1, fun _ => ?_⟩
    rcases hx.1.2 with rfl | hW
    · rw [zero_mul,Line.size_zero]; exact zero_le_one
    rcases hy.1.2 with rfl | hV
    · rw [mul_zero,Line.size_zero]; exact zero_le_one
    rw [add hV, Line.size_mul]
    exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (hx.2 _) (Line.size_nonneg ..) (hy.2 _)

variable {ι : Type} [Fintype ι] {A d : HMat ℕ} {m : LitMult E}
  {e : ι → HMat ℕ} {t : ι → LitMult E}

/-- To prove an image containment, it suffices that any evaluation covering
standard sections, for which generator values must be zero when defined,
assigns zero to the multiplier. -/
public theorem ImgLE.of_eval (h : (A - d).Allowed)
    (test : ∀ᶠ (D : ℕ) in divFilter,
      ∀ (S : Type 1) [CommRing S] (u : SectionEval (HMat ℕ) E.world.Fn S),
        Covers u →
        (∀ i {b}, u.Val (D^2 • e i) (t i D) b → b = 0) →
        u.Val (D^2 • d) (m D) 0) :
    ImgLE A d m e t := by
  filter_upwards [test, h.eventually_doubled_sq] with D ht hd
  intro f hf
  obtain ⟨g,hg,he⟩ := SectionEval.decompose closed (d := D^2 • A) (x := m D * f)
    (e := fun i => D^2 • e i) (y := fun i => t i D) (by
      intro S _ u hc hz
      have cv : Covers u := fun _ _ hw hx => hc ⟨hx,.inr hw⟩
      obtain ⟨a,ha⟩ := cv hd.standard hf
      exact (((ht S u cv hz).mul ha).cast (by rw [← smul_add, add_sub_cancel])).congr (zero_mul a))
  refine ⟨g,fun i => ?_,he⟩
  rw [Curve.dLine, smul_sub]
  exact (hg i).1

private lemma error_LE (v : Abs (some q)) (L : Line E.world) (k : ℕ) (b : ℝ) (D : ℕ)
    (hk : b * D ^ 2 ≤ k * Real.log q.val) {x : E.world.Fn} (hx : L.LE v x 1) :
    L.LE v (q.val ^ k * x) (Real.exp (-b * D^2)) := by
  intro p
  rw [show (q.val : E.world.Fn)^k * x = (q.val : KB)^k • x by
        rw [Algebra.smul_def,map_pow,map_natCast],
    Line.size_smul]
  refine (mul_le_of_le_one_right (v.abs.nonneg _) (hx p)).trans ?_
  rw [map_pow, v.abs_p, neg_mul]
  refine le_trans ?_ (Real.exp_le_exp.mpr (neg_le_neg hk))
  rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by exact_mod_cast q.prop.pos), inv_pow]

/-- The local image test. The extra ideal generator `q ^ k` supplies
the error term. -/
public theorem ImgLEAt.of_eval {v : Abs (some q)} {b : ℝ}
    (h : (A - d).Allowed)
    (test : ∀ᶠ (D : ℕ) in divFilter, ∃ k : ℕ, b * D ^ 2 ≤ k * Real.log q.val ∧
      ∀ (S : Type 1) [CommRing S] (u : SectionEval (HMat ℕ) E.world.Fn S),
        CoversAt v u →
        (q.val : S) ^ k = 0 →
        (∀ i {b}, u.Val (D^2 • e i) (t i D) b → b = 0) →
        u.Val (D^2 • d) (m D) 0) :
    ImgLEAt v b A d m e t := by
  filter_upwards [test, h.eventually_doubled_sq] with D ht hd
  intro f hf
  obtain ⟨k,hk,ht⟩ := ht
  obtain ⟨g,hg,he⟩ := SectionEval.decompose (closedAt v) (d := D^2 • A) (x := m D * f)
    (e := fun i => Option.elim i 0 fun j => D^2 • e j)
    (y := fun i => Option.elim i (q.val^k) fun j => t j D) (by
      intro S _ u hc hz
      have cv : CoversAt v u := fun _ _ hw hx => hc ⟨⟨hx.1,.inr hw⟩,hx.2⟩
      obtain ⟨a,ha⟩ := cv hd.standard hf
      have hy := ht S u cv (hz none ((u.natCast q.val).pow₀ k)) (fun i {_} => hz (some i))
      exact ((hy.mul ha).cast (by rw [← smul_add, add_sub_cancel])).congr (zero_mul a))
  refine ⟨fun i => g (some i), fun i => ?_, ?_⟩
  · rw [Curve.dLine, smul_sub]
    exact ⟨(hg (some i)).1.1, (hg (some i)).2⟩
  · rw [he,Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some, add_sub_cancel_right]
    apply error_LE _ _ _ _ _ hk
    simpa [Curve.dLine] using (hg none).2

variable {u : SectionEval (HMat ℕ) E.world.Fn S}

public lemma Covers.scalar (h : Covers u) (c : KB) :
    ∃ y, u.Val 0 (algebraMap _ _ c) y := by
  apply h .zero
  rw [zero, Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_of_tower_mem _ _ Line.one_mem

public lemma CoversAt.scalar {v : Abs (some q)} (h : CoversAt v u)
    {c : KB} (hc : v.abs c ≤ 1) :
    ∃ y, u.Val 0 (algebraMap _ _ c) y := by
  apply h .zero
  rw [zero, Algebra.algebraMap_eq_smul_one]
  refine ⟨Submodule.smul_of_tower_mem _ _ Line.one_mem, fun _ => ?_⟩
  rw [Line.size_smul]
  simpa using hc

public lemma Covers.isUnit (h : Covers u) {c : KB} {y : S} (hc : c ≠ 0)
    (hy : u.Val 0 (algebraMap _ _ c) y) : IsUnit y := by
  obtain ⟨z,hz⟩ := h.scalar c⁻¹
  have hw := hy.mul hz
  rw [zero_add, ← map_mul, mul_inv_cancel₀ hc,map_one] at hw
  exact .of_mul_eq_one _ (hw.unique u.one)

public lemma CoversAt.isUnit {v : Abs (some q)} (h : CoversAt v u)
    {c : KB} {y : S} (hc : v.abs c = 1)
    (hy : u.Val 0 (algebraMap _ _ c) y) : IsUnit y := by
  obtain ⟨z,hz⟩ := h.scalar (c := c⁻¹) (by simp [hc])
  have hw := hy.mul hz
  rw [zero_add, ← map_mul, mul_inv_cancel₀ (by rintro rfl; simp at hc),map_one] at hw
  exact .of_mul_eq_one _ (hw.unique u.one)

end OAI.NumberTheory.BSD.RADCOM.LitMult

namespace OAI.NumberTheory.BSD.RADCOM.SectionEval.Val
open LitMult

variable {E : Curve} {S : Type*} [CommRing S]
variable {u : SectionEval (HMat ℕ) E.world.Fn S}
variable {d : HMat ℕ} {x : E.world.Fn} {a : S}

public lemma smul {c : KB} {y : S} (hc : u.Val 0 (algebraMap _ _ c) y)
    (h : u.Val d x a) : u.Val d (c • x) (y * a) := by
  rw [Algebra.smul_def]
  exact (hc.mul h).cast (zero_add _)

public lemma bake (h : u.Val d x a)
    {r : ℚ} {D : ℕ} (hk : (k r D : ℚ) = r * D ^ 2) :
    u.Val (D^2 • r • d) (bake x r D) (a ^ k r D) := by
  refine (h.pow _).cast ?_
  rw [← Nat.cast_smul_eq_nsmul ℚ, hk, mul_comm, mul_smul,
    ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

end OAI.NumberTheory.BSD.RADCOM.SectionEval.Val
