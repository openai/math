module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthNeumann
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover

/-!
# Disc estimates

For the central circuit we work in many weighted finite-order profile
norms. Rather than building nested normed spaces we use their disc
families directly on ambient (unbundled) profiles. Internal disc
estimates plus ordinary asymptotics.

* Basic tools (`O`, `Tiny`) to do estimates as if in normed spaces.
  E.g. estimates on all internal coordinates suffice to control a
  sup norm (`pi`); summed estimates with ℓ¹ weights (`O.hsum`).
* Maps with first variation (`Op`): `Regular` denotes a kind of
  C¹·¹-boundedness on limited discs. Defined using chords, so that
  composition is immediate; proved for diagonals of bounded
  multilinear maps of standard arity in `MultiBdd.regular`.
* `Op.Regular.picard`: if, at an infinitesimally good approximate
  fixed point, the derivative of the **second iterate** has
  infinitesimal norm, Picard iteration stays infinitesimally close
  and gives geometric residual bounds. Also `Faint.series` for the
  linear problem: resolvent series when the square has infinitesimal
  norm. Both for **hyperfinite** depth — this replaces taking infinite
  series or appealing to literal fixed points. Both use half-contraction
  every two steps (`stable`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Accelerate FastAdditive

/-- Family of discs; think “‖x‖ ≤ r” for some norm on a subspace.
Not assuming the gauge separates points, is finite everywhere,
or has closed discs. -/
structure Disc (E : Type) [AddCommGroup E] [Module ℝ E] where
  le : E → ℝ → Prop
  zero : le 0 0
  nonneg {x a} : le x a → 0 ≤ a
  mono {x a b} : le x a → a ≤ b → le x b
  add {x y a b} : le x a → le y b → le (x + y) (a + b)
  smul {x a} : le x a → ∀ c : ℝ, le (c • x) (|c| * a)

namespace Disc

variable {E : Type} [AddCommGroup E] [Module ℝ E] {D : Disc E}
variable {ι : Type}

namespace le
variable {x y : E} {a b : ℝ}

theorem nonneg (h : D.le x a) : 0 ≤ a := D.nonneg h

theorem mono (h : D.le x a) (h' : a ≤ b) : D.le x b := D.mono h h'

theorem zero (h : 0 ≤ a) : D.le 0 a := D.zero.mono h

theorem add (hx : D.le x a) (hy : D.le y b) : D.le (x + y) (a + b) := D.add hx hy

theorem smul (h : D.le x a) (c : ℝ) : D.le (c • x) (|c| * a) := D.smul h c

theorem neg (h : D.le x a) : D.le (-x) a := by
  simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using h.smul (-1)

theorem sub (hx : D.le x a) (hy : D.le y b) : D.le (x - y) (a + b) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

theorem sum {s : Finset ι} {f : ι → E} {w : ι → ℝ} (h : ∀ i ∈ s, D.le (f i) (w i)) :
    D.le (∑ i ∈ s, f i) (∑ i ∈ s, w i) :=
  sum_induction₂ _ D.add D.zero h

end le

def pi (D : Disc E) (ι : Type) : Disc (ι → E) where
  le x a := 0 ≤ a ∧ ∀ i, D.le (x i) a
  zero := ⟨le_rfl, fun _ => D.zero⟩
  nonneg h := h.1
  mono h h' := ⟨h.1.trans h', fun i => (h.2 i).mono h'⟩
  add hx hy := ⟨add_nonneg hx.1 hy.1, fun i => (hx.2 i).add (hy.2 i)⟩
  smul h c := ⟨mul_nonneg (abs_nonneg _) h.1, fun i => (h.2 i).smul c⟩

/-- Ordinary O in the disc family. -/
def O (D : Disc E) (x : ℋ E) (a : ℋ ℝ) : Prop :=
  ∃ r : ℋ ℝ, ordinary.Dom r a ∧ Ev (D.le x r)

variable {a b : ℋ ℝ} {x y : ℋ E}

namespace O

theorem of_le (h : Ev (D.le x a)) : D.O x a := ⟨a, .refl, h⟩

theorem zero : D.O 0 a := ⟨0, .zero, .all D.zero⟩

theorem trans (hx : D.O x a) (h : ordinary.Dom a b) : D.O x b :=
  let ⟨_, hr, hx⟩ := hx
  ⟨_, hr.trans h, hx⟩

theorem congr (hx : D.O x a) (h : Ev (x = y)) : D.O y a :=
  let ⟨_, hr, hx⟩ := hx
  ⟨_, hr, by evt [hx, h]; exact h ▸ hx⟩

theorem congr_right (hx : D.O x a) (h : Ev (a = b)) : D.O x b :=
  hx.trans (.congr_right .refl h)

theorem add (hx : D.O x a) (hy : D.O y a) : D.O (x + y) a :=
  let ⟨_, hr, hx⟩ := hx
  let ⟨_, hs, hy⟩ := hy
  ⟨_, hr.add hs, by evt [hx, hy]; exact hx.add hy⟩

theorem neg (hx : D.O x a) : D.O (-x) a :=
  let ⟨_, hr, hx⟩ := hx
  ⟨_, hr, hx.mono fun h => h.neg⟩

theorem sub (hx : D.O x a) (hy : D.O y a) : D.O (x - y) a :=
  (hx.add hy.neg).congr (.all (sub_eq_add_neg ..).symm)

theorem smul {c : ℋ ℝ} (hx : D.O x a) (hc : ordinary.Dom c b) :
    D.O (c • x) (b * a) :=
  let ⟨_, hr, hx⟩ := hx
  ⟨_, hc.abs_left.mul_real hr, hx.mono fun h => h.smul c⟩

theorem factor (hx : D.O x a) : ∃ c : ℝ, 0 < c ∧ Ev (D.le x (c * |a|)) := by
  obtain ⟨r, ⟨c, hr⟩, hx⟩ := hx
  refine ⟨max c 1, zero_lt_one.trans_le (le_max_right ..), ?_⟩
  evt [hx, hr]
  exact hx.mono ((le_abs_self _).trans (hr.trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) (abs_nonneg _))))

theorem apply {c : ℋ ℝ} (hc : ordinary.Dom c 1) (hx : Ev (D.le x (c * |a|))) : D.O x a :=
  ⟨_, (hc.mul_real (.abs_left .refl)).congr_right (.all (one_mul _)), hx⟩

theorem uniform {p : ℋ (ι → Prop)} {f : ℋ (ι → E)} {w : ℋ (ι → ℝ)}
    (h : ∀ i : ℋ ι, Ev (p i) → D.O (f i) (w i)) :
    ∃ c : ℋ ℝ, ordinary.Dom c 1 ∧ Ev (1 ≤ c ∧ ∀ i, p i → D.le (f i) (c * |w i|)) := by
  apply Gauge.Dom.underspill (p := fun c => ∀ i, p i → D.le (f i) (c * |w i|))
  intro c hc hc1
  rw [Ev.forall_iff]
  intro i
  rw [Ev.imp_iff]
  intro hi
  obtain ⟨r, hr, h⟩ := h i hi
  evt [h, hc1, hr.factor_big hc] with h hc1 hr
  rw [abs_of_pos (zero_lt_one.trans_le hc1)] at hr
  exact h.mono ((le_abs_self _).trans hr)

theorem pi {f : ℋ (ι → E)} (h : ∀ i : ℋ ι, D.O (f i) a) : (D.pi ι).O f a := by
  obtain ⟨c, hc, h⟩ :=
    uniform (p := fun _ => True) (f := f) (w := fun _ => a) (fun i _ => h i)
  refine apply hc ?_
  evt [h]
  exact ⟨mul_nonneg (zero_le_one.trans h.1) (abs_nonneg _), fun i => h.2 i trivial⟩

theorem eval {f : ℋ (ι → E)} (h : (D.pi ι).O f a) (i : ℋ ι) : D.O (f i) a :=
  let ⟨_, hr, h⟩ := h
  ⟨_, hr, h.mono fun h => h.2 i⟩

theorem sum (s : Finset ι) {f : ℋ (ι → E)} (h : ∀ i ∈ s, D.O (f i) a) :
    D.O (∑ i ∈ s, f i) a :=
  seq_sum_induction (fun x => D.O x a) add zero h

theorem hsum {s : ℋ (Finset ι)} (w : ℋ (ι → ℝ)) {f : ℋ (ι → E)}
    (hw : ordinary.Dom (∑ i ∈ s, |w i|) 1)
    (h : ∀ i : ℋ ι, Ev (i ∈ s) → D.O (f i) (w i * a)) :
    D.O (∑ i ∈ s, f i) a := by
  obtain ⟨c, hc, h⟩ :=
    uniform (p := fun i => i ∈ s) (w := fun i => w i * a) (f := f) h
  refine apply ((hc.mul_real hw).congr_right (.all (one_mul _))) ?_
  evt [h]
  rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  exact le.sum fun i hi => abs_mul (w i) a ▸ h.2 i hi

end O

/-- Infinitesimal. -/
def Tiny (D : Disc E) (x : ℋ E) : Prop :=
  ∀ ε : ℝ, 0 < ε → Ev (D.le x ε)

namespace Tiny

theorem zero : D.Tiny 0 := fun _ hε => .all (.zero hε.le)

theorem congr (hx : D.Tiny x) (h : Ev (x = y)) : D.Tiny y := by
  intro ε hε
  evt [hx ε hε, h] with hx h
  exact h ▸ hx

theorem limited (hx : D.Tiny x) : D.O x 1 := .of_le (hx _ zero_lt_one)

theorem add (hx : D.Tiny x) (hy : D.Tiny y) : D.Tiny (x + y) := by
  intro ε hε
  evt [hx _ (half_pos hε), hy _ (half_pos hε)] with hx hy
  exact (hx.add hy).mono (add_halves _).le

theorem neg (hx : D.Tiny x) : D.Tiny (-x) :=
  fun _ hε => (hx _ hε).mono fun h => h.neg

theorem sub (hx : D.Tiny x) (hy : D.Tiny y) : D.Tiny (x - y) :=
  (hx.add hy.neg).congr (.all (sub_eq_add_neg ..).symm)

theorem pi {f : ℋ (ι → E)} (h : ∀ i : ℋ ι, D.Tiny (f i)) : (D.pi ι).Tiny f := by
  intro ε hε
  have : Ev (∀ i, D.le (f i) ε) := Ev.forall_iff.mpr fun i => h i ε hε
  exact this.mono fun h => ⟨hε.le, h⟩

theorem eval {f : ℋ (ι → E)} (h : (D.pi ι).Tiny f) (i : ℋ ι) : D.Tiny (f i) :=
  fun ε hε => (h ε hε).mono fun h => h.2 i

end Tiny

theorem O.tiny (hx : D.O x a) (ha : Cv a 0) : D.Tiny x := by
  obtain ⟨r, hr, hx⟩ := hx
  intro ε hε
  evt [hx, (hr.cv_zero ha).ev (ge_mem_nhds hε)] with hx hr
  exact hx.mono hr

end Disc

/-! ## Maps with linearization -/

/-- Operator equipped with first variation (candidate). -/
structure Op (E F : Type)
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] where
  f : E → F
  d : E → E →ₗ[ℝ] F

variable {E F G : Type}
  [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
variable {A : Disc E} {B : Disc F} {C : Disc G}
variable {ι : Type}

/-- A bounded jet `(x,v)` and a chord `[y,z]` approximating it
to accuracy `s`: `a • (z-y)` approximates `v`. -/
structure Disc.Chord (A : Disc E) (s a : ℋ ℝ) (x v y z : ℋ E) : Prop where
  point : A.O x 1
  speed : A.O v 1
  left : A.O (y - x) s
  right : A.O (z - x) s
  delta : A.O (a • (z - y) - v) s

namespace Op

/-- Maps bounded jets to bounded jets and preserves
chord estimates (strict differentiability with rate). -/
def Regular (A : Disc E) (B : Disc F) (T : ℋ (Op E F)) : Prop :=
  ∀ {s a : ℋ ℝ}, ordinary.Dom s 1 → Ev (s ≠ 0) →
  ∀ {x v y z : ℋ E}, A.Chord s a x v y z →
    B.Chord s a (T.f x) (T.d x v) (T.f y) (T.f z)

def comp (U : Op F G) (T : Op E F) : Op E G :=
  ⟨fun x => U.f (T.f x), fun x => (U.d (T.f x)).comp (T.d x)⟩

def linear (L : E →ₗ[ℝ] F) : Op E F := ⟨L, fun _ => L⟩

def pi (T : ι → Op E F) : Op E (ι → F) :=
  ⟨fun x i => (T i).f x, fun x => LinearMap.pi fun i => (T i).d x⟩

namespace Regular

variable {T : ℋ (Op E F)}

theorem comp {U : ℋ (Op F G)} (hU : Regular B C U) (hT : Regular A B T) :
    Regular A C (U.comp T) :=
  fun hs hn _ _ _ _ h => hU hs hn (hT hs hn h)

theorem pi {T : ℋ (ι → Op E F)} (hT : ∀ i : ℋ ι, Regular A B (T i)) :
    Regular A (B.pi ι) (pi T) := by
  intro s a hs hn x v y z h
  have hj := fun i : ℋ ι => hT i hs hn h
  exact ⟨.pi fun i => (hj i).point, .pi fun i => (hj i).speed,
    .pi fun i => (hj i).left, .pi fun i => (hj i).right, .pi fun i => (hj i).delta⟩

theorem linear {L : ℋ (E →ₗ[ℝ] F)}
    (hL : ∀ {x : ℋ E} {s : ℋ ℝ}, A.O x s → B.O (L x) s) :
    Regular A B (linear L) := by
  intro s a _ _ x v y z h
  exact ⟨hL h.point, hL h.speed, (hL h.left).congr (.all (map_sub L ..)),
    (hL h.right).congr (.all (map_sub L ..)),
    (hL h.delta).congr (by evt []; rw [map_sub, map_smul, map_sub]; rfl)⟩

theorem congr {U : ℋ (Op E F)} (hT : Regular A B T) (e : Ev (T = U)) :
    Regular A B U := by
  intro s a hs hn x v y z h
  have hj := hT hs hn h
  refine ⟨hj.point.congr ?_, hj.speed.congr ?_, hj.left.congr ?_, hj.right.congr ?_,
    hj.delta.congr ?_⟩ <;> evt [e] <;> rw [e]

variable {x v y : ℋ E} {s : ℋ ℝ}

theorem bounded (hT : Regular A B T) (hx : A.O x 1) (hv : A.O v 1) :
    B.O (T.f x) 1 ∧ B.O (T.d x v) 1 :=
  have hj := hT .refl (.all one_ne_zero)
    (show A.Chord 1 0 x v x x from ⟨hx, hv, hx.sub hx, hx.sub hx,
      hv.neg.congr (by evt []; rw [zero_smul, zero_sub])⟩)
  ⟨hj.point, hj.speed⟩

theorem value (hT : Regular A B T) (hx : A.O x 1) : B.O (T.f x) 1 :=
  (hT.bounded hx .zero).1

theorem lip (hT : Regular A B T) (hx : A.O x 1) (hy : A.O (y - x) s)
    (hs : ordinary.Dom s 1) (hn : Ev (s ≠ 0)) :
    B.O (T.f y - T.f x) s :=
  (hT hs hn (show A.Chord s 0 x 0 y y from
    ⟨hx, .zero, hy, hy, .congr .zero (by evt []; rw [zero_smul, sub_zero])⟩)).left

theorem tiny (hT : Regular A B T) (hx : A.O x 1) (hy : A.Tiny (y - x)) :
    B.Tiny (T.f y - T.f x) :=
  let ⟨_, hs, hp, h⟩ := Spillover.tiny_pos (fun s => A.le (y - x) s) hy
  (hT.lip hx (.of_le h) hs.dom (hp.mono fun h => h.ne')).tiny hs

end Regular
end Op

namespace Disc.O

variable {x : ℋ E} {s : ℋ ℝ}

theorem normalize (hx : A.O x s) (h : Ev (s ≠ 0)) : A.O (s⁻¹ • x) 1 :=
  (hx.smul .refl).congr_right (h.mono fun h => inv_mul_cancel₀ h)

theorem scale (hx : A.O x 1) (s : ℋ ℝ) : A.O (s • x) s :=
  (hx.smul .refl).congr_right (.all (mul_one _))

theorem denormalize (hx : A.O (s⁻¹ • x) 1) (h : Ev (s ≠ 0)) : A.O x s :=
  (hx.scale s).congr (h.mono fun h => smul_inv_smul₀ h _)

theorem of_sub {y : ℋ E} (hy : A.O (y - x) s) (hs : ordinary.Dom s 1) (hx : A.O x 1) :
    A.O y 1 :=
  ((hy.trans hs).add hx).congr (.all (sub_add_cancel ..))

end Disc.O

theorem Op.Regular.taylor {T : ℋ (Op E F)} (hT : Regular A B T) {x v : ℋ E} {s : ℋ ℝ}
    (hx : A.O x 1) (hv : A.O v s) (hs : ordinary.Dom s 1) (hn : Ev (s ≠ 0)) :
    B.O (T.f (x + v) - T.f x - T.d x v) (s * s) := by
  have hz : A.Chord s s⁻¹ x (s⁻¹ • v) x (x + v) :=
    ⟨hx, hv.normalize hn, .congr .zero (.all (sub_self _).symm),
      hv.congr (.all (add_sub_cancel_left ..).symm),
      .congr .zero (by evt []; rw [add_sub_cancel_left, sub_self])⟩
  refine ((hT hs hn hz).delta.smul .refl).congr ?_
  evt [hn]
  rw [map_smul, ← smul_sub, smul_inv_smul₀ hn]

namespace Op
open Function

/-! ### Diagonal of a bounded multilinear map -/

variable [Fintype ι] [LinearOrder ι]

def diag (M : MultilinearMap ℝ (fun _ : ι => E) F) : Op E F :=
  ⟨fun x => M fun _ => x, fun x =>
    (M.linearDeriv fun _ => x).comp (LinearMap.pi fun _ => LinearMap.id)⟩

theorem diag_d (M : MultilinearMap ℝ (fun _ : ι => E) F) (x v : E) :
    (diag M).d x v = ∑ i : ι, M (update (fun _ => x) i v) :=
  M.linearDeriv_apply (fun _ => x) (fun _ => v)

/-- Input tuple in a telescoping difference, except at index i. -/
private def mix (i : ι) (u v : ι → E) (j : ι) := if j < i then u j else v j

private theorem telesc (M : MultilinearMap ℝ (fun _ : ι => E) F)
    (a : ℝ) (u v : ι → E) :
    a • (M u - M v) = ∑ i, M (update (mix i u v) i (a • (u i - v i))) := by
  have h := M.map_piecewise_sub_map_piecewise u v u Finset.univ
  simp only [Finset.piecewise_univ, Finset.mem_univ, ite_true] at h
  rw [h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [M.map_update_smul]
  refine congrArg (fun w => a • M w) (funext fun j => ?_)
  by_cases h : j = i
  · subst j
    rw [update_self, ite_eq_right (lt_irrefl _), ite_eq_left rfl]
  · rw [update_of_ne h, ite_eq_right h]; rfl

def MultiBdd (A : Disc E) (B : Disc F) (M : ℋ (MultilinearMap ℝ (fun _ : ι => E) F)) : Prop :=
  ∀ u : ℋ (ι → E), (∀ i : ι, A.O (u i) 1) → B.O (M u) 1

variable {M : ℋ (MultilinearMap ℝ (fun _ : ι => E) F)}

omit [Fintype ι] in
private theorem mix_limited {i : ι} {u v : ℋ (ι → E)} {x : ℋ E}
    (hu : ∀ j : ι, A.O (u j) 1) (hv : ∀ j : ι, A.O (v j) 1) (hx : A.O x 1) (j : ι) :
    A.O (update (mix i u v) i x j) 1 := by
  by_cases h : j = i
  · simpa only [h, update_self] using hx
  simp only [update_of_ne h, mix]
  split
  · exact hu j
  · exact hv j

theorem MultiBdd.lip (hM : MultiBdd A B M) (u v : ℋ (ι → E)) {s : ℋ ℝ}
    (hs : ordinary.Dom s 1) (hn : Ev (s ≠ 0))
    (hv : ∀ i : ι, A.O (v i) 1) (hd : ∀ i : ι, A.O (u i - v i) s) :
    B.O (M u - M v) s := by
  refine Disc.O.denormalize ?_ hn
  simp only [telesc]
  exact .sum _ fun i _ => hM _ (mix_limited (fun j => (hd j).of_sub hs (hv j))
    hv ((hd i).normalize hn))

theorem MultiBdd.regular (hM : MultiBdd A B M) : Regular A B (diag M) := by
  intro s a hs hn x v y z h
  have hi (i j : ι) : A.O (update (fun _ => x) i v j) 1 := by
    by_cases e : j = i
    · simpa only [e, update_self] using h.speed
    · simpa only [update_of_ne e] using h.point
  refine ⟨hM (fun _ => x) (fun _ => h.point), ?_,
    hM.lip (fun _ => y) (fun _ => x) hs hn (fun _ => h.point) (fun _ => h.left),
    hM.lip (fun _ => z) (fun _ => x) hs hn (fun _ => h.point) (fun _ => h.right), ?_⟩
  · simp only [diag_d]
    exact .sum _ fun i _ => hM _ (hi i)
  · simp only [diag_d]
    simp only [diag, telesc, ← Finset.sum_sub_distrib]
    refine .sum _ fun i _ => hM.lip _ _ hs hn (hi i) (fun j => ?_)
    by_cases e : j = i
    · simpa only [e, update_self] using h.delta
    simp only [update_of_ne e, mix]
    split
    · exact h.right
    · exact h.left

end Op

/-! ### Picard iteration when the second iterate is contractive -/

namespace Disc

private def Contracts (A : Disc E) (f : E → E) (x : E) (r : ℝ) : Prop :=
  ∀ y z t, (A.le (y - x) r ∧ A.le (z - x) r ∧ 0 < t ∧ A.le (z - y) t) →
    A.le (f z - f y) (t/2)

private theorem stable {f : E → E} {x : E} {r : ℝ} (hr : 0 < r)
    (h₁ : A.le (f x - x) r) (h₂ : A.le (f (f x) - x) (r/2))
    (hc : A.Contracts (fun y => f (f y)) x r)
    (p : ℕ → E) (h₀ : p 0 = x) (hs : ∀ i, p (i+1) = f (p i)) (n : ℕ) :
    A.le (p (2*n) - x) r ∧ A.le (p (2*n+1) - x) r ∧
    A.le (p (2*n+1) - p (2*n)) (r * (1/2)^n) := by
  have hx : A.le (x - x) r := by rw [sub_self]; exact .zero hr.le
  have step (y : E) (hy : A.le (y - x) r) : A.le (f (f y) - x) r := by
    have h := (hc x y r ⟨hx, hy, hr, hy⟩).add h₂
    rwa [sub_add_sub_cancel, add_halves] at h
  induction n with
  | zero =>
    rw [Nat.mul_zero, hs 0, h₀, pow_zero, mul_one]
    exact ⟨hx, h₁, h₁⟩
  | succ n ih =>
    have step₂ (i : ℕ) : p (i + 2) = f (f (p i)) := by rw [hs (i+1), hs i]
    rw [Nat.mul_succ, step₂ (2*n), step₂ (2*n+1), pow_succ, ← mul_assoc, mul_one_div]
    exact ⟨step _ ih.1, step _ ih.2.1, hc _ _ _ ⟨ih.1, ih.2.1, by positivity, ih.2.2⟩⟩

private theorem of_tiny_secants {f : ℋ (E → E)} {x : ℋ E} {r : ℋ ℝ}
    (h : ∀ (y z : ℋ E) (a : ℋ ℝ), A.O (y - x) r → A.O (z - x) r →
      A.O (a • (z - y)) 1 → A.Tiny (a • (f z - f y))) :
    Ev (A.Contracts f x r) := by
  simp only [Contracts, Ev.forall_iff, Ev.imp_iff, Ev.and_iff]
  rintro y z t ⟨hy, hz, ht, hd⟩
  have hb := h y z t⁻¹ (.of_le hy) (.of_le hz)
    ((O.of_le hd).normalize (ht.mono fun h => h.ne')) _ (half_pos zero_lt_one)
  evt [hb, ht]
  have hs := hb.smul t
  rwa [smul_inv_smul₀ ht.ne', abs_of_pos ht, mul_one_div] at hs

private theorem stable_ev {f : ℋ (E → E)} {x : ℋ E} {r : ℋ ℝ}
    (hr : ordinary.Dom r 1)
    (hx : Ev (0 < r ∧ A.le (f x - x) r ∧ A.le (f (f x) - x) (r/2)))
    (hc : Ev (A.Contracts (fun y => f (f y)) x r))
    (p : ℋ (ℕ → E)) (h₀ : Ev (p 0 = x)) (hs : Ev (∀ i, p (i+1) = f (p i))) (n : ℋ ℕ) :
    A.O (p (2*n) - x) r ∧ A.O (p (2*n+1) - x) r ∧
    A.O (p (2*n+1) - p (2*n)) ((1/2)^n) := by
  have h : Ev (A.le (p (2*n) - x) r ∧ A.le (p (2*n+1) - x) r ∧
      A.le (p (2*n+1) - p (2*n)) (r * (1/2)^n)) := by
    evt [hx, hc, h₀, hs]
    exact stable hx.1 hx.2.1 hx.2.2 hc p h₀ hs n
  rw [Ev.and_iff, Ev.and_iff] at h
  exact ⟨.of_le h.1, .of_le h.2.1, (O.of_le h.2.2).trans
    ((hr.mul_right _).congr_right (.all (one_mul _)))⟩

end Disc

/-- Picard iteration to arbitrary internal depth from an approximate
fixed point x: if the second iterate has infinitesimal derivative
there, the orbit stays close and the residual decays geometrically. -/
theorem Op.Regular.picard {T : ℋ (Op E E)} (hT : Regular A A T) {x : ℋ E} (hx : A.O x 1)
    (h : A.Tiny (T.f x - x))
    (hd : ∀ v : ℋ E, A.O v 1 → A.Tiny (T.d (T.f x) (T.d x v))) (n : ℋ ℕ) :
    A.Tiny ((T.f)^[2*n] x - x) ∧ A.O (T.f ((T.f)^[2*n] x) - (T.f)^[2*n] x) ((1/2)^n) := by
  have h₂ : A.Tiny (T.f (T.f x) - x) :=
    ((hT.tiny hx h).add h).congr (.all (sub_add_sub_cancel ..))
  obtain ⟨r, hr, hrpos, hr'⟩ := Spillover.tiny_pos
    (fun r => A.le (T.f x - x) r ∧ A.le (T.f (T.f x) - x) (r/2))
    (fun _ hε => (h _ hε).and (h₂ _ (half_pos hε)))
  have hc : Ev (A.Contracts (fun y => T.f (T.f y)) x r) := by
    apply Disc.of_tiny_secants
    intro y z a hy hz hv
    have hj : A.Chord r a x (a • (z - y)) y z :=
      ⟨hx, hv, hy, hz, .congr .zero (.all (sub_self _).symm)⟩
    have he := (hT.comp hT hr.dom (hrpos.mono fun h => h.ne') hj).delta.tiny hr
    exact (he.add (hd _ hv)).congr (.all (sub_add_cancel ..))
  have hp := Disc.stable_ev hr.dom (hrpos.and hr') hc (fun i => (T.f)^[i] x)
    (.all rfl) (.all fun _ => Function.iterate_succ_apply' ..) n
  exact ⟨hp.1.tiny hr, by simpa only [Function.iterate_succ_apply'] using hp.2.2⟩

/-! ### Neumann inverse -/

open Neumann

/-- Bounded with square infinitesimal. -/
structure Disc.Faint (A : Disc E) (L : ℋ (E →ₗ[ℝ] E)) : Prop where
  bounded {v : ℋ E} : A.O v 1 → A.O (L v) 1
  square {v : ℋ E} : A.O v 1 → A.Tiny (L (L v))

namespace Disc.Faint
variable {L : ℋ (E →ₗ[ℝ] E)} {v : ℋ E}

private theorem init {x y : ℋ E} (hx : A.O x 1) (hy : A.O y 1) :
    ∃ r : ℝ, Ev (0 < r ∧ A.le x r ∧ A.le y (r/2)) := by
  obtain ⟨c, hc, hx⟩ := hx.factor
  obtain ⟨d, _, hy⟩ := hy.factor
  simp only [abs_one, mul_one] at hx hy
  refine ⟨max c (d * 2), ?_⟩
  evt [hx, hy]
  exact ⟨hc.trans_le (le_max_left ..), hx.mono (le_max_left ..),
    hy.mono ((le_div_iff₀ zero_lt_two).mpr (le_max_right ..))⟩

/-- Hyperfinite series bounded with geometrically small residual. -/
theorem series (h : A.Faint L) (hv : A.O v 1) (n : ℋ ℕ) :
    A.O (neumann L (2*n) v) 1 ∧ A.O (neumann L (2*n+1) v) 1 ∧
    A.O (neumann L (2*n+1) v - neumann L (2*n) v) ((1/2)^n) := by
  let f : ℋ (E → E) := fun x => v + L x
  obtain ⟨r, hr⟩ := init (x := f 0 - 0) (y := f (f 0) - 0)
    (by simpa only [f, map_zero, add_zero, sub_zero] using hv)
    (by simpa only [f, map_zero, add_zero, sub_zero] using hv.add (h.bounded hv))
  have hc : Ev (A.Contracts (fun y => f (f y)) 0 r) := by
    apply of_tiny_secants
    intro y z a _ _ hw
    refine (h.square hw).congr ?_
    evt []
    simp only [f, add_sub_add_left_eq_sub, ← map_sub, map_smul]
  have hp := stable_ev (.const r) hr hc (fun n => neumann L n v)
    (.all rfl) (.all fun _ => rfl) n
  simp only [sub_zero] at hp
  exact ⟨hp.1.trans (.const r), hp.2.1.trans (.const r), hp.2.2⟩

end Disc.Faint

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master
