module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Solver for formal germs

These are the Schwarz lemma and solver theorem for the CPU operators. They
abstract a useful pattern. When a field-valued output

* satisfies a certain bound, and
* qualitatively preserves regular paths,

it automatically satisfies a Lipschitz estimate (even with enhancements of
the ball system in which the bound is stated). In particular a formal
system with strict improvement on a ball can be solved by fixed point.
The solver is itself path-preserving in parameters.

* `Sound.schwarz`: the basic Lipschitz statement
* `Sound.solve`: the solver. The strict improvement hypothesis only has to
  hold for a fixed iterate, up to an additive constant

The file also gives enhancements by regular detectors, and product and
translation rules for sound ball systems.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Ultra.Grow Ultra.LocalTactic

open Ultra Param
open scoped ContDiff Topology

variable [Clock] {E F : Type} [AddCommGroup E] [Module ℝ E]
  {B : Hy ℝ → Hy E → Prop}
  {P : [Scale] → Hy ℝ → Hy (ℝ → E) → Prop}

namespace Sound
variable (S : Sound B P) {a b c d : Hy ℝ} {x y z : Hy E}
include S

lemma b_congr (hx : B a x) (e : Ev (x = y)) : B a y :=
  (S.local_b.congr (x := (a, x)) (y := (a, y))
    (e.mono fun e => Prod.ext rfl e)).mp hx

lemma cost_congr (hx : B a x) (e : Ev (a = b)) : B b x :=
  (S.local_b.congr (x := (a, x)) (y := (b, x))
    (e.mono fun e => Prod.ext e rfl)).mp hx

lemma p_congr [Scale] {z w : Hy (ℝ → E)} (h : P c z) (e : Ev (z = w)) : P c w :=
  (S.local_p.congr (x := (c, z)) (y := (c, w))
    (e.mono fun e => Prod.ext rfl e)).mp h

lemma neg (ha : Std YY a) (hx : B a x) : B a (-x) :=
  S.b_congr (S.smul ha ((Std.const (-1 : ℝ)).level_bound) hx) (.of_forall (neg_one_smul ..))

protected lemma sub (ha : Std YY a) (hx : B a x) (hy : B a y) : B a (x - y) :=
  S.b_congr (S.add ha hx (S.neg ha hy)) (.of_forall (sub_eq_add_neg ..).symm)

lemma trans (ha : Std YY a) (h : B a (x - y)) (g : B a (y - z)) : B a (x - z) :=
  S.b_congr (S.add ha h g) (.of_forall (sub_add_sub_cancel ..))

lemma symm (ha : Std YY a) (h : B a (x - y)) : B a (y - x) :=
  S.b_congr (S.neg ha h) (.of_forall (neg_sub ..))

lemma path_sub [Scale] {z w : Hy (ℝ → E)} (hc : Alive c) (hz : P c z) (hw : P c w) :
    P c (fun t => z t - w t) := by
  simpa only [sub_eq_add_neg] using S.path_add hc hz (S.path_neg hc hw)

lemma spike_ball {s t : Hy ℝ} (ha : Std YY a) (hx : B a x) (hy : B a y) (ht : Lim t) :
    B a (spike y x s t) := by
  by_cases e : Ev (t = s)
  · exact S.b_congr hx (e.mono fun e => (ite_eq_left e).symm)
  · exact S.b_congr (S.smul ha ht hy) ((ev_not.mpr e).mono fun e => (ite_eq_right e).symm)

section Schwarz
variable [ClockOK]

lemma connect [Scale] (ha : Std YY a) (hd : Std YY d) (pd : Ev (0 < d))
    (hx : B a x) (hy : B a y) (h : B (a + d) (x - y)) (ac : Alive c) :
    ∃ z : Hy (ℝ → E), P c z ∧
      (∀ t : Hy ℝ, Lim t → B a (z t)) ∧ Ev (z 0 = y ∧ z (hc c ^ d) = x) := by
  obtain ⟨v, hv, pv⟩ := S.stretch ha hd pd h
  refine ⟨fun t => spike v (x - y) (hc c ^ d) t + y,
    S.path_add ac (pv c ac) (S.const ac ha hy),
    fun _ ht => S.add ha (S.spike_ball ha (S.sub ha hx hy) hv ht) hy, ?_⟩
  filter_upwards [hc_pos c] with i pos
  simp [spike, (Real.rpow_pos_of_pos pos d).ne]

variable [AddCommGroup F] [Module ℝ F]
  {B' : Hy ℝ → Hy F → Prop}
  {P' : [Scale] → Hy ℝ → Hy (ℝ → F) → Prop}

/-- Automatic Lipschitz continuity. No positivity hypothesis on the extra gain
`d`; of course the theorem is interesting in the positive case. -/
theorem schwarz (T : Sound B' P') (f : Hy (E → F))
    (ha : Std YY a) (hb : Std YY b)
    (map : ∀ x : Hy E, B a x → B' b (f x))
    (path : ∀ [Scale] (c : Hy ℝ), Alive c → ∀ z : Hy (ℝ → E),
      (∀ t : Hy ℝ, Lim t → B a (z t)) → P c z → P' c (fun t => f (z t)))
    (hd : Std YY d) (hx : B a x) (hy : B a y) (h : B (a + d) (x - y)) :
    B' (b + d) (f x - f y) := by
  by_cases pd : Ev (0 < d)
  · apply T.tighten hb hd pd (map _ hy) (map _ hx)
    intro _ c ac
    obtain ⟨z, pz, mz, ez⟩ := S.connect ha hd pd hx hy h ac
    exact ⟨fun t => f (z t), path c ac z mz pz, fun t ht => map _ (mz t ht),
      ez.mono fun e => ⟨congrArg _ e.1, congrArg _ e.2⟩⟩
  · apply T.mono hb (hb.map₂ hd (· + ·)) _ (T.sub hb (map _ hx) (map _ hy))
    exact (ev_not.mpr pd).mono fun e => add_le_of_nonpos_right (le_of_not_gt e)

end Schwarz

omit S [Clock] in
private lemma ind {k : ℕ} {Q : Hy ℕ → Prop} (h : Local k Q) (h₀ : Q 0)
    (hs : ∀ n : Hy ℕ, Std k n → Q n → Q (n + 1)) :
    ∀ n : Hy ℕ, Std k n → Q @n :=
  h.induction h₀ hs

lemma iterate_mem (f : Hy (E → E))
    (h : ∀ x : Hy E, B a x → B a (f x)) (hx : B a x) :
    ∀ n : Hy ℕ, Std YY n → B a (f^[n] x) := by
  apply ind
  · show_local [S.local_b]
  · exact hx
  intro n _ ih
  simp only [Function.iterate_succ_apply']
  exact h _ ih

lemma iterate_path [Scale] (f : Hy (ℝ → E → E))
    (h : ∀ t : Hy ℝ, Lim t → ∀ x : Hy E, B a x → B a (f t x))
    (p : ∀ z : Hy (ℝ → E),
      (∀ t : Hy ℝ, Lim t → B a (z t)) → P c z → P c (fun t => f t (z t)))
    (z : Hy (ℝ → E)) (mz : ∀ t : Hy ℝ, Lim t → B a (z t)) (pz : P c z) :
    ∀ n : Hy ℕ, Std YY n → P c (fun t => (f t)^[n] (z t)) := by
  apply ind
  · show_local [S.local_p]
  · exact pz
  intro n hn ih
  simp only [Function.iterate_succ_apply']
  exact p _ (fun t ht => S.iterate_mem (f t) (h t ht) (mz t ht) n hn) ih

section Solver
variable [ClockOK]

lemma iterate_contract (g : Hy (E → E))
    (ha : Std YY a) (hd : Std YY d)
    (map : ∀ x : Hy E, B a x → B a (g x))
    (path : ∀ [Scale] (c : Hy ℝ), Alive c → ∀ z : Hy (ℝ → E),
      (∀ t : Hy ℝ, Lim t → B a (z t)) → P c z → P c (fun t => g (z t)))
    (gain : ∀ x : Hy E, B a x → B (a + d) (g x - g 0))
    (hx : B a x) (hy : B a y) :
    ∀ n : Hy ℕ, Std YY n → B (a + n * d) (g^[n] x - g^[n] y) := by
  apply ind
  · show_local [S.local_b]
  · simpa using S.sub ha hx hy
  intro n hn ih
  have h := S.schwarz S (fun x => g x - g 0) ha (ha.map₂ hd (· + ·)) gain
    (fun c ac z mz pz => S.path_sub ac (path c ac z mz pz)
      (S.const ac ha (map _ (S.zero ha))))
    (hn.map₂ hd (fun n d => n * d))
    (S.iterate_mem g map hx n hn) (S.iterate_mem g map hy n hn) ih
  simp only [sub_sub_sub_cancel_right] at h
  simp only [Function.iterate_succ_apply', Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  exact S.cost_congr h (.of_forall (by intro; abel))

omit S [Clock] [ClockOK] in
lemma progress (ha : Std YY a) (hd : Std YY d) (pd : Ev (0 < d)) (hb : Std YY b) :
    ∃ n : Hy ℕ, Std YY n ∧ Ev (b ≤ a + n * d) := by
  refine ⟨⌈(b - a) / d⌉₊, by ustd [ha, hd, hb], ?_⟩
  exact pd.mono fun p => sub_le_iff_le_add'.mp ((div_le_iff₀ p).mp (Nat.le_ceil _))

/-- Solver theorem. The parameter may range over an arbitrary class (no locality
needed). `f r` maps the ball to itself, preserves paths there, and one of its iterates
(the `k`th) maps into a strictly smaller ball (up to translation).

The resulting solution function also preserves paths. This is stated one
parameter path at a time: along it, if applying `f` preserves paths, the
solution itself satisfies `P`. -/
theorem solve {D : Type} (good : Hy D → Prop) (f : Hy (D → E → E)) (k : ℕ)
    (ha : Std YY a) (hd : Std YY d) (pd : Ev (0 < d))
    (map : ∀ r : Hy D, good r → ∀ x : Hy E, B a x → B a (f r x))
    (path : ∀ r : Hy D, good r → ∀ [Scale] (c : Hy ℝ), Alive c →
      ∀ z : Hy (ℝ → E), (∀ t : Hy ℝ, Lim t → B a (z t)) →
        P c z → P c (fun t => f r (z t)))
    (gain : ∀ r : Hy D, good r → ∀ x : Hy E, B a x →
      B (a + d) ((f r)^[k] x - (f r)^[k] 0)) :
    ∃ sol : Hy (D → E),
      (∀ r : Hy D, good r → B a (sol r)) ∧
      (∀ r : Hy D, good r → ∀ b : Hy ℝ, Std YY b → B b (f r (sol r) - sol r)) ∧
      ∀ [Scale] (c : Hy ℝ), Alive c → ∀ r : Hy (ℝ → D),
        (∀ t : Hy ℝ, Lim t → good (r t)) →
        (∀ z : Hy (ℝ → E), (∀ t : Hy ℝ, Lim t → B a (z t)) →
          P c z → P c (fun t => f (r t) (z t))) →
        P c (fun t => sol (r t)) := by
  obtain ⟨lim, conv⟩ := S.complete ha hd pd
  let u : Hy (D → ℕ → E) := fun r n => ((f r)^[k])^[n] 0
  let sol : Hy (D → E) := fun r => lim (u r)
  have iterateMem (r : Hy D) (hr : good r) (n : Hy ℕ) (hn : Std YY n) : B a (u r n) := by
    simp only [u, ← Function.iterate_mul]
    exact S.iterate_mem (f r) (map r hr) (S.zero ha) (k * n) (hn.map (k * ·))
  have estimates (r : Hy D) (hr : good r) :
      (∀ n : Hy ℕ, Std YY n → B (a + n * d) (sol r - u r n)) ∧
      (∀ n : Hy ℕ, Std YY n → B (a + n * d) (f r (u r n) - u r n)) := by
    have gmem (x : Hy E) (hx : B a x) : B a ((f r)^[k] x) :=
      S.iterate_mem (f r) (map r hr) hx k (.const _)
    have pair (x : Hy E) (hx : B a x) :=
      S.iterate_contract ((f r)^[k]) ha hd gmem
        (fun c ac z mz pz => S.iterate_path (fun _ => f r)
          (fun _ _ => map r hr) (path r hr c ac) z mz pz k (.const _))
        (gain r hr) hx (S.zero ha)
    constructor
    · exact conv (u r) (pair _ (gmem _ (S.zero ha)))
    · intro n hn
      apply S.b_congr (pair _ (map r hr _ (S.zero ha)) n hn)
      exact .of_forall (congrArg (· - _)
        ((((Function.Commute.refl (f r)).iterate_left k).iterate_left n) 0))
  have mem (r : Hy D) (hr : good r) : B a (sol r) := by
    simpa [u] using (estimates r hr).1 0 (.const _)
  refine ⟨sol, mem, ?_, ?_⟩
  · intro r hr b hb
    obtain ⟨n, hn, hn'⟩ := progress ha hd pd hb
    obtain ⟨limEst, err⟩ := estimates r hr
    have sa : Std YY (a + n * d) := by ustd [hn, hd, ha]
    apply S.mono sa hb hn'
    exact S.trans sa
      (S.schwarz S (f r) ha ha (map r hr) (path r hr)
        (hn.map₂ hd (fun n d => n * d)) (mem r hr) (iterateMem r hr n hn) (limEst n hn))
      (S.trans sa (err n hn) (S.symm sa (limEst n hn)))
  · intro _ c ac r hr pathAlong
    refine S.closed ac ha (fun t ht => mem _ (hr t ht)) fun b hb => ?_
    obtain ⟨n, hn, hn'⟩ := progress ha hd pd hb
    refine ⟨fun t => u (r t) n, ?_, fun t ht => ⟨iterateMem _ (hr t ht) n hn,
      S.mono (by ustd [hn, hd, ha]) hb hn' ((estimates _ (hr t ht)).1 n hn)⟩⟩
    simp only [u, ← Function.iterate_mul]
    exact S.iterate_path (fun t => f (r t)) (fun t ht => map _ (hr t ht)) pathAlong
      (fun _ => 0) (fun _ _ => S.zero ha) (S.const ac ha (S.zero ha))
      (k * n) (hn.map (k * ·))

/-- Two candidate fixed points: their difference has the same cost
as their residuals. -/
lemma stable (f : Hy (E → E))
    (ha : Std YY a) (hd : Std YY d) (pd : Ev (0 < d))
    (map : ∀ x : Hy E, B a x → B a (f x))
    (path : ∀ [Scale] (c : Hy ℝ), Alive c →
      ∀ z : Hy (ℝ → E), (∀ t : Hy ℝ, Lim t → B a (z t)) →
        P c z → P c (fun t => f (z t)))
    (gain : ∀ x : Hy E, B a x → B (a + d) (f x - f 0))
    (hx : B a x) (hy : B a y) (hb : Std YY b)
    (ex : B b (f x - x)) (ey : B b (f y - y)) : B b (x - y) := by
  have iter {z : Hy E} (hz : B a z) (ez : B b (f z - z)) :
      ∀ n : Hy ℕ, Std YY n → B b (f^[n] z - z) := by
    apply ind
    · show_local [S.local_b]
    · simpa using S.zero hb
    intro n hn ih
    simp only [Function.iterate_succ_apply']
    apply S.trans hb _ ez
    have h := S.schwarz S f ha ha map path (hb.map₂ ha (· - ·))
      (S.iterate_mem f map hz n hn) hz
    simpa using h (by simpa using ih)
  obtain ⟨n, hn, e⟩ := progress ha hd pd hb
  exact S.trans hb (S.symm hb (iter hx ex n hn)) (S.trans hb
    (S.mono (by ustd [ha, hn, hd]) hb e (S.iterate_contract f ha hd map path gain hx hy n hn))
    (iter hy ey n hn))

end Solver

end Sound

/-! ### Enhancement -/

section Detector

variable [Scale] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A detector used to enhance a ball system. It has some raw bound,
preserves paths as seen at a particular zone, and is linear on the raw
balls. For instance, the detector can involve derivatives even though
these need not be additive on the entire ambient space. -/
structure Detector
    (B : Hy ℝ → Hy E → Prop) (P : [Scale] → Hy ℝ → Hy (ℝ → E) → Prop)
    (c : Hy ℝ) (m : Hy (E → F)) : Prop where
  add {a : Hy ℝ} {x y : Hy E} : Std YY a → B a x → B a y → Ev (m (x + y) = m x + m y)
  smul {a t : Hy ℝ} {x : Hy E} : Std YY a → B a x → Lim t → Ev (m (t • x) = t • m x)
  raw : ∃ d : Hy ℝ, Std YY d ∧ ∀ a : Hy ℝ, Std YY a →
    ∀ x : Hy E, B a x → ‖m x‖ ≲[sub] hh ^ (a + d)
  path {a : Hy ℝ} {z : Hy (ℝ → E)} : Std YY a → (∀ t : Hy ℝ, Lim t → B a (z t)) →
    P c z → Regular (fun t => m (z t))

def Reward (B' : Hy ℝ → Hy E → Prop) (m : Hy (E → F)) (b : Hy ℝ) :=
  ∀ a : Hy ℝ, Std YY a → ∀ x : Hy E, B' a x → ‖m x‖ ≲[sub] hh ^ (a + b)

variable {a b d c : Hy ℝ} {m : Hy (E → F)}

lemma Detector.zero (D : Detector B P c m) (S : Sound B P) : Ev (m 0 = 0) := by
  simpa using D.smul (.const 0) (S.zero (.const _)) (Std.const (0 : ℝ)).level_bound

protected lemma Detector.sub (D : Detector B P c m) (S : Sound B P)
    (ha : Std YY a) {x y : Hy E} (hx : B a x) (hy : B a y) :
    Ev (m (x - y) = m x - m y) :=
  (D.add ha (S.sub ha hx hy) hy).mono fun e =>
    eq_sub_of_add_eq (e.symm.trans (congrArg _ (sub_add_cancel ..)))

omit [Clock] in
lemma Detector.moderate [Fact Scale.Ok] (D : Detector B P c m)
    (ha : Std YY a) {x : Hy E} (hx : B a x) :
    ‖m x‖ ≲[powb] 1 := by
  obtain ⟨e, he, bound⟩ := D.raw
  exact scaleOk.moderate_iff.mpr ⟨a + e, ha.map₂ he (· + ·), bound _ ha _ hx⟩

lemma Detector.spike_value [Fact Scale.Ok] (D : Detector B P c m) (S : Sound B P)
    (ha : Std YY a) {x v : Hy E} (hx : B a x) (hv : B a v)
    {t : Hy ℝ} (ht : Lim t) (p : P c (spike v x t)) :
    ‖m x - t • m v‖ ≺[powb] 1 := by
  have g := D.path ha (fun _ hu => S.spike_ball ha hx hv hu) p
  have g' := Regular.id.smul (Regular.const (D.moderate ha hv))
  have h := g.puncture g' ht
  simp only [spike, ite_true] at h
  apply h
  intro u hu ne
  have e : Ev (‖m (if u = t then x else u • v) - u • m v‖ = 0) := by
    filter_upwards [D.smul ha hv hu, ne] with i e ne
    rw [ite_eq_right ne, e, sub_self, norm_zero]
  ugrow [e]

end Detector

namespace Sound

omit [Clock] [Module ℝ E] in
lemma cauchy_of_steps (lb : Local₂ YY B)
    (zero : ∀ {a : Hy ℝ}, Std YY a → B a 0)
    (add : ∀ {a : Hy ℝ} {x y : Hy E}, Std YY a → B a x → B a y → B a (x + y))
    (mono : ∀ {a b : Hy ℝ} {x : Hy E}, Std YY a → Std YY b → Ev (b ≤ a) → B a x → B b x)
    {a d : Hy ℝ} (ha : Std YY a) (hd : Std YY d) (pd : Ev (0 < d))
    {x : Hy (ℕ → E)}
    (step : ∀ n : Hy ℕ, Std YY n → B (a + n * d) (x (n + 1) - x n))
    (n : Hy ℕ) (hn : Std YY n) :
    ∀ k : Hy ℕ, Std YY k → Ev (n ≤ k) → B (a + n * d) (x k - x n) := by
  have sa : Std YY (a + n * d) := by ustd [ha, hn, hd]
  have localB : Local YY (B (a + n * d)) := by show_local [lb]
  have base (k : Hy ℕ) (e : Ev (n = k)) : B (a + n * d) (x k - x n) :=
    (localB.congr (x := 0) (e.mono fun e => (sub_eq_zero.mpr (congrArg _ e.symm)).symm)).mp
      (zero sa)
  apply ind
  · show_local [lb]
  · exact fun e => base _ (e.mono Nat.eq_zero_of_le_zero)
  intro k hk ih e
  by_cases eq : Ev (n = k + 1)
  · exact base _ eq
  have le : Ev (n ≤ k) := by
    filter_upwards [e, ev_not.mpr eq] with i h g
    exact Nat.le_of_lt_succ (lt_of_le_of_ne h g)
  have le' : Ev (a + n * d ≤ a + k * d) := by
    filter_upwards [le, pd] with i l p
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l) p.le)
  simpa using add sa (mono (by ustd [ha, hk, hd]) sa le' (step k hk)) (ih le)

/-- Enhance a sound system by detectors. To use the theorem one can choose a
particular family of detectors giving the stronger system. Indeed, `mk`
is the hypothesis that detector bounds (for detectors guaranteeing such
bounds throughout the stronger system) suffice for membership.

This formulation facilitates e.g. side conditions on detectors and the
use of many kinds of detectors at once, rather than an indexed family as
data. -/
theorem enhance [ClockOK] (S : Sound B P)
    {B' : Hy ℝ → Hy E → Prop} (lb : Local₂ YY B')
    (raw : ∀ {a : Hy ℝ} {x : Hy E}, Std YY a → B' a x → B a x)
    (mk : ∀ {a : Hy ℝ} {x : Hy E}, Std YY a → B a x →
      (∀ [Scale] (c : Hy ℝ), Alive c →
        ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (m : Hy (E → F)),
        Detector B P c m → ∀ b : Hy ℝ, Std YY b → Reward B' m b →
        ‖m x‖ ≲[sub] hh ^ (a + b)) → B' a x) :
    Sound B' P := by
  have zero {a : Hy ℝ} (ha : Std YY a) : B' a 0 := by
    refine mk ha (S.zero ha) ?_
    intro _ c ac F _ _ m D b hb pay
    have e : Ev (‖m 0‖ = 0) := (D.zero S).mono fun h => norm_eq_zero.mpr h
    ugrow [e]
  have add {a : Hy ℝ} {x y : Hy E} (ha : Std YY a)
      (hx : B' a x) (hy : B' a y) : B' a (x + y) := by
    refine mk ha (S.add ha (raw ha hx) (raw ha hy)) ?_
    intro _ c ac F _ _ m D b hb pay
    have e : Ev (‖m (x + y)‖ ≤ ‖m x‖ + ‖m y‖) := by
      filter_upwards [D.add ha (raw ha hx) (raw ha hy)] with i e
      rw [e]
      exact norm_add_le _ _
    ugrow [e, pay _ ha _ hx, pay _ ha _ hy]
  have mono {a d : Hy ℝ} {x : Hy E} (ha : Std YY a) (hd : Std YY d)
      (le : Ev (d ≤ a)) (hx : B' a x) : B' d x := by
    refine mk hd (S.mono ha hd le (raw ha hx)) ?_
    intro _ c ac F _ _ m D b hb pay
    exact (pay _ ha _ hx).trans (ac.ok.rpow_le (le.mono fun g => add_le_add g le_rfl))
  refine ⟨lb, S.local_p, zero, add, ?_, mono, fun ac ha hx => S.const ac ha (raw ha hx),
    S.path_add, S.path_neg, ?_, ?_, ?_, ?_⟩
  · intro a t x ha ht hx
    refine mk ha (S.smul ha ht (raw ha hx)) ?_
    intro _ c ac F _ _ m D b hb pay
    have e : Ev (‖m (t • x)‖ = |t| * ‖m x‖) := by
      filter_upwards [D.smul ha (raw ha hx) ht] with i e
      rw [e, norm_smul, Real.norm_eq_abs]
    ugrow [e, ht.mono level_le_sub, pay _ ha _ hx]
  · intro _ a c z ac ha hz approx
    apply S.closed ac ha (fun t ht => raw ha (hz t ht))
    intro d hd
    obtain ⟨w, pw, hw⟩ := approx d hd
    exact ⟨w, pw, fun t ht => ⟨raw ha (hw t ht).1, raw hd (hw t ht).2⟩⟩
  · intro a d ha hd pd
    obtain ⟨lim, conv⟩ := S.complete ha hd pd
    refine ⟨lim, ?_⟩
    intro x step n hn
    have sa (k : Hy ℕ) (hk : Std YY k) : Std YY (a + k * d) := by ustd [ha, hd, hk]
    have val := conv x (fun k hk => raw (sa _ hk) (step k hk))
    refine mk (sa _ hn) (val n hn) ?_
    intro _ c ac F _ _ m D b hb pay
    -- Test the raw limit with a detector: approximate far enough along the
    -- sequence to beat its raw loss.
    obtain ⟨e, he, bound⟩ := D.raw
    obtain ⟨i, hi, hi'⟩ := progress ha hd pd (b := a + n * d + b - e) (by ustd [ha, hn, hd, hb, he])
    let k : Hy ℕ := max i n
    have hk : Std YY k := hi.map₂ hn max
    have le : Ev (n ≤ k) := .of_forall (le_max_right ..)
    have ge (j : Hy ℕ) (g : Ev (j ≤ k)) : Ev (a + j * d ≤ a + k * d) := by
      filter_upwards [pd, g] with u p g
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr g) p.le)
    have ge' : Ev (a + n * d + b ≤ a + k * d + e) := by
      filter_upwards [hi', ge i (.of_forall (le_max_left ..))] with u g g'
      exact sub_le_iff_le_add.mp (g.trans g')
    have close := cauchy_of_steps lb zero add mono ha hd pd step n hn k hk le
    have g : Ev (‖m (lim x - x n)‖ ≤ ‖m (lim x - x k)‖ + ‖m (x k - x n)‖) := by
      have addm := D.add (sa _ hn)
        (S.mono (sa _ hk) (sa _ hn) (ge n le) (val k hk)) (raw (sa _ hn) close)
      simp only [sub_add_sub_cancel] at addm
      filter_upwards [addm] with u hu
      rw [hu]
      exact norm_add_le _ _
    ugrow [g, bound _ (sa _ hk) _ (val k hk), ac.ok.rpow_le ge', pay _ (sa _ hn) _ close]
  · intro a d x ha hd pd hx
    have s := ha.map₂ hd (· + ·)
    obtain ⟨v, hv, pv⟩ := S.stretch ha hd pd (raw s hx)
    refine ⟨v, mk ha hv ?_, pv⟩
    intro _ c ac F _ _ m D b hb pay
    -- At this detector's zone, the spike in the stretch path is invisible.
    let := ac.ok.fact
    have hx' := S.mono s ha (pd.mono fun p => le_add_of_nonneg_right p.le) (raw s hx)
    have ht : Lim (hc c ^ d) := (ac.same_rpow hd).1.trans
      ((Budget.level YY).of_bound (ac.ok.strict_rpow hd pd).strict.bound)
    have e := D.spike_value S ha hx' hv ht (pv c ac)
    have g : Ev (|hc c ^ d| * ‖m v‖ ≤ ‖m x‖ + ‖m x - hc c ^ d • m v‖) := by
      apply Ev.of_forall
      intro
      rw [← Real.norm_eq_abs, ← norm_smul, norm_sub_rev]
      exact norm_le_insert' _ _
    ugrow [g, ac.ok.pos, ac.ok.negl_iff.mp e _ (s.map₂ hb (· + ·)),
      pay _ s _ hx, (ac.same_rpow hd).2.mono level_le_sub]
  · intro a d x y ha hd pd hx hy conn
    have si := ha.map₂ hd (· + ·)
    have rawDiff : B (a + d) (y - x) := by
      apply S.tighten ha hd pd (raw ha hx) (raw ha hy)
      intro _ c ac
      obtain ⟨z, pz, mz, ez⟩ := conn c ac
      exact ⟨z, pz, fun t ht => raw ha (mz t ht), ez⟩
    refine mk si rawDiff ?_
    intro _ c ac F _ _ m D b hb pay
    let := ac.ok.fact
    obtain ⟨z, pz, mz, ez⟩ := conn c ac
    have sharp := (D.path ha (fun t ht => raw ha (mz t ht)) pz).sharpen
      (ha.map₂ hb (· + ·)) (fun t ht => pay _ ha _ (mz t ht))
    have g := sharp.lip (u := hc c ^ d) (Std.const (0 : ℝ)).level_bound hd pd
      (by simpa using (ac.same_rpow hd).1.mono level_le_sub)
    have e : Ev (‖m (y - x)‖ = ‖m (z (hc c ^ d)) - m (z 0)‖) := by
      filter_upwards [D.sub S ha (raw ha hy) (raw ha hx), ez] with i e e'
      rw [e, e'.1, e'.2]
    ugrow [g, e, ac.ok.pos]

/-! ### Products and changes of variables -/

lemma offset (S : Sound B P) {e : Hy ℝ} (he : Std YY e) :
    Sound (fun a x => B (a + e) x) P where
  local_b := by show_local [S.local_b]
  local_p := S.local_p
  zero ha := S.zero (ha.map₂ he (· + ·))
  add ha := S.add (ha.map₂ he (· + ·))
  smul ha := S.smul (ha.map₂ he (· + ·))
  mono ha hb le := S.mono (ha.map₂ he (· + ·)) (hb.map₂ he (· + ·))
    (le.mono fun g => add_le_add g le_rfl)
  const ac ha := S.const ac (ha.map₂ he (· + ·))
  path_add := S.path_add
  path_neg := S.path_neg
  closed ac ha mz approx := by
    refine S.closed ac (ha.map₂ he (· + ·)) mz fun d hd => ?_
    simpa using approx _ (hd.map₂ he (· - ·))
  complete {a d} ha hd pd := by
    simpa only [add_right_comm] using S.complete (ha.map₂ he (· + ·)) hd pd
  stretch {a d x} ha hd pd := by
    simpa only [add_right_comm] using
      S.stretch (x := x) (ha.map₂ he (· + ·)) hd pd
  tighten {a d x y} ha hd pd hx hy conn := by
    simpa only [add_right_comm] using S.tighten (ha.map₂ he (· + ·)) hd pd hx hy conn

lemma prod [AddCommGroup F] [Module ℝ F]
    {C : Hy ℝ → Hy F → Prop}
    {Q : [Scale] → Hy ℝ → Hy (ℝ → F) → Prop}
    (S : Sound B P) (T : Sound C Q) :
    Sound (fun a (x : Hy (E × F)) => B a x.1 ∧ C a x.2)
      (fun c z => P c (fun t => (z t).1) ∧ Q c (fun t => (z t).2)) where
  local_b := by show_local [S.local_b, T.local_b]
  local_p := by intro; show_local [S.local_p, T.local_p]
  zero ha := ⟨S.zero ha, T.zero ha⟩
  add ha x y := ⟨S.add ha x.1 y.1, T.add ha x.2 y.2⟩
  smul ha t x := ⟨S.smul ha t x.1, T.smul ha t x.2⟩
  mono ha hb le x := ⟨S.mono ha hb le x.1, T.mono ha hb le x.2⟩
  const ac ha x := ⟨S.const ac ha x.1, T.const ac ha x.2⟩
  path_add ac z w := ⟨S.path_add ac z.1 w.1, T.path_add ac z.2 w.2⟩
  path_neg ac z := ⟨S.path_neg ac z.1, T.path_neg ac z.2⟩
  closed ac ha hz ap := by
    refine ⟨S.closed ac ha (fun t h => (hz t h).1) ?_, T.closed ac ha (fun t h => (hz t h).2) ?_⟩
    · intro d hd
      obtain ⟨w, pw, g⟩ := ap d hd
      exact ⟨_, pw.1, fun t h => ⟨(g t h).1.1, (g t h).2.1⟩⟩
    · intro d hd
      obtain ⟨w, pw, g⟩ := ap d hd
      exact ⟨_, pw.2, fun t h => ⟨(g t h).1.2, (g t h).2.2⟩⟩
  complete ha hd pd := by
    obtain ⟨l₁, h₁⟩ := S.complete ha hd pd
    obtain ⟨l₂, h₂⟩ := T.complete ha hd pd
    refine ⟨fun x => (l₁ (fun n => (x n).1), l₂ (fun n => (x n).2)), ?_⟩
    exact fun x h n hn =>
      ⟨h₁ (fun k => (x k).1) (fun k hk => (h k hk).1) n hn,
       h₂ (fun k => (x k).2) (fun k hk => (h k hk).2) n hn⟩
  stretch ha hd pd hx := by
    obtain ⟨v, hv, pv⟩ := S.stretch ha hd pd hx.1
    obtain ⟨w, hw, pw⟩ := T.stretch ha hd pd hx.2
    refine ⟨(v, w), ⟨hv, hw⟩, ?_⟩
    intro _ c ac
    refine ⟨S.p_congr (pv c ac) ?_, T.p_congr (pw c ac) ?_⟩
    all_goals
      apply Ev.of_forall
      intro i
      funext t
      dsimp only [spike]
      split <;> rfl
  tighten ha hd pd hx hy h := by
    refine ⟨S.tighten ha hd pd hx.1 hy.1 ?_, T.tighten ha hd pd hx.2 hy.2 ?_⟩
    · intro _ c ac
      obtain ⟨z, p, m, e⟩ := h c ac
      exact ⟨_, p.1, fun t h => (m t h).1, e.mono fun g => ⟨congrArg _ g.1, congrArg _ g.2⟩⟩
    · intro _ c ac
      obtain ⟨z, p, m, e⟩ := h c ac
      exact ⟨_, p.2, fun t h => (m t h).2, e.mono fun g => ⟨congrArg _ g.1, congrArg _ g.2⟩⟩

section Pi
variable {I : Type} [Fintype I]

omit [Clock] in
lemma local_forall_fintype {A : Type} {k : ℕ} {p : I → Hy A → Prop}
    (h : ∀ i, Local k (p i)) : Local k (fun x => ∀ i, p i x) := by
  classical
  suffices ∀ s : Finset I, Local k (fun x => ∀ i ∈ s, p i x) from by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (Local.const (α := A) (k := k) True)
  | insert i s _ ih => simpa using (h i).and ih

lemma pi {G : I → Type} [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]
    {C : ∀ i, Hy ℝ → Hy (G i) → Prop}
    {Q : ∀ i, [Scale] → Hy ℝ → Hy (ℝ → G i) → Prop}
    (S : ∀ i, Sound (C i) (Q i)) :
    Sound (fun a (x : Hy (∀ i, G i)) => ∀ i, C i a (x i))
      (fun c z => ∀ i, Q i c (fun t => z t i)) where
  local_b := local_forall_fintype fun i => (S i).local_b.comp
    (.internal fun x : ℝ × (∀ j, G j) => (x.1, x.2 i))
  local_p := local_forall_fintype fun i => (S i).local_p.comp
    (.internal fun x : ℝ × (ℝ → ∀ j, G j) => (x.1, fun t => x.2 t i))
  zero ha i := (S i).zero ha
  add ha x y i := (S i).add ha (x i) (y i)
  smul ha t x i := (S i).smul ha t (x i)
  mono ha hb le x i := (S i).mono ha hb le (x i)
  const ac ha x i := (S i).const ac ha (x i)
  path_add ac z w i := (S i).path_add ac (z i) (w i)
  path_neg ac z i := (S i).path_neg ac (z i)
  closed ac ha hz ap i := by
    apply (S i).closed ac ha (fun t h => hz t h i)
    intro d hd
    obtain ⟨w, pw, g⟩ := ap d hd
    exact ⟨_, pw i, fun t h => ⟨(g t h).1 i, (g t h).2 i⟩⟩
  complete ha hd pd := by
    choose l h using fun i => (S i).complete ha hd pd
    exact ⟨fun x i => l i (fun n => x n i), fun x s n hn i =>
      h i (fun k => x k i) (fun k hk => s k hk i) n hn⟩
  stretch ha hd pd hx := by
    choose v hv pv using fun i => (S i).stretch ha hd pd (hx i)
    refine ⟨fun i => v i, hv, ?_⟩
    intro _ c ac i
    apply (S i).p_congr (pv i c ac)
    apply Ev.of_forall
    intro
    funext t
    dsimp only [spike]
    split <;> rfl
  tighten ha hd pd hx hy h i := by
    apply (S i).tighten ha hd pd (hx i) (hy i)
    intro _ c ac
    obtain ⟨z, p, m, e⟩ := h c ac
    exact ⟨_, p i, fun t h => m t h i, e.mono fun g => ⟨congrFun g.1 i, congrFun g.2 i⟩⟩

end Pi

lemma equiv [AddCommGroup F] [Module ℝ F] (S : Sound B P)
    (e : Hy (F ≃ₗ[ℝ] E)) :
    Sound (fun a x => B a (e x)) (fun c z => P c (fun t => e (z t))) where
  local_b := by show_local [S.local_b]
  local_p := by intro; show_local [S.local_p]
  zero ha := by simpa using S.zero ha
  add ha x y := by simpa using S.add ha x y
  smul ha t x := by simpa using S.smul ha t x
  mono ha hb le x := S.mono ha hb le x
  const ac ha x := S.const ac ha x
  path_add ac z w := by simpa using S.path_add ac z w
  path_neg ac z := by simpa using S.path_neg ac z
  closed ac ha hz ap := by
    apply S.closed ac ha hz
    intro d hd
    obtain ⟨w, p, g⟩ := ap d hd
    exact ⟨_, p, by simpa using g⟩
  complete ha hd pd := by
    obtain ⟨l, g⟩ := S.complete ha hd pd
    refine ⟨fun x => e.symm (l (fun n => e (x n))), ?_⟩
    intro x h n hn
    simpa using g (fun k => e (x k)) (by simpa using h) n hn
  stretch ha hd pd hx := by
    obtain ⟨v, hv, pv⟩ := S.stretch ha hd pd hx
    refine ⟨e.symm v, by simpa using hv, ?_⟩
    intro _ c ac
    apply S.p_congr (pv c ac)
    apply Ev.of_forall
    intro
    funext t
    dsimp only [spike]
    split
    · rfl
    · simp
  tighten ha hd pd hx hy h := by
    simp only [map_sub]
    apply S.tighten ha hd pd hx hy
    intro _ c ac
    obtain ⟨z, p, m, g⟩ := h c ac
    exact ⟨_, p, m, g.mono fun g => ⟨congrArg _ g.1, congrArg _ g.2⟩⟩

lemma congr (S : Sound B P)
    {B' : Hy ℝ → Hy E → Prop}
    {P' : [Scale] → Hy ℝ → Hy (ℝ → E) → Prop}
    (lb : Local₂ YY B') (lp : ∀ [Scale], Local₂ YY P')
    (ball : ∀ {a : Hy ℝ} {x : Hy E}, Std YY a → (B a x ↔ B' a x))
    (path : ∀ [Scale] {c : Hy ℝ} {z : Hy (ℝ → E)}, Alive c → (P c z ↔ P' c z)) :
    Sound B' P' where
  local_b := lb
  local_p := lp
  zero ha := (ball ha).mp (S.zero ha)
  add ha x y := (ball ha).mp (S.add ha ((ball ha).mpr x) ((ball ha).mpr y))
  smul ha t x := (ball ha).mp (S.smul ha t ((ball ha).mpr x))
  mono ha hb le x := (ball hb).mp (S.mono ha hb le ((ball ha).mpr x))
  const ac ha x := (path ac).mp (S.const ac ha ((ball ha).mpr x))
  path_add ac z w := (path ac).mp (S.path_add ac ((path ac).mpr z) ((path ac).mpr w))
  path_neg ac z := (path ac).mp (S.path_neg ac ((path ac).mpr z))
  closed ac ha hz ap := by
    apply (path ac).mp
    apply S.closed ac ha (fun t h => (ball ha).mpr (hz t h))
    intro d hd
    obtain ⟨w, p, g⟩ := ap d hd
    exact ⟨w, (path ac).mpr p, fun t h => ⟨(ball ha).mpr (g t h).1, (ball hd).mpr (g t h).2⟩⟩
  complete {a d} ha hd pd := by
    obtain ⟨l, g⟩ := S.complete ha hd pd
    have s {n : Hy ℕ} (hn : Std YY n) : Std YY (a + n * d) := by ustd [ha, hd, hn]
    exact ⟨l, fun x h n hn =>
      (ball (s hn)).mp (g x (fun k hk => (ball (s hk)).mpr (h k hk)) n hn)⟩
  stretch ha hd pd hx := by
    obtain ⟨v, hv, pv⟩ := S.stretch ha hd pd ((ball (ha.map₂ hd (· + ·))).mpr hx)
    exact ⟨v, (ball ha).mp hv, fun c ac => (path ac).mp (pv c ac)⟩
  tighten ha hd pd hx hy h := by
    apply (ball (ha.map₂ hd (· + ·))).mp
    apply S.tighten ha hd pd ((ball ha).mpr hx) ((ball ha).mpr hy)
    intro _ c ac
    obtain ⟨z, p, m, g⟩ := h c ac
    exact ⟨z, (path ac).mpr p, fun t ht => (ball ha).mpr (m t ht), g⟩

end Sound

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
