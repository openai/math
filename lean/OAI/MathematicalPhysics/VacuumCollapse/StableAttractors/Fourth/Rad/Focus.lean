module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rad.Evolution
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds

/-!
# Frequency escape criterion and applications

Within the proof of the radiative solver.
For the evolution constructed in Rad.Evolution we prove:

* A frequency escape criterion using rational weights.
* Preservation of the sharp spatial frequency bands.
* In the Born regime, the temporal detuning alternative: either near a
  forcing frequency, or nearly on shell.
* Upgrade principle for the single-coset assertion, from local confinement.

The proof builds on exact identities with rational weights in the Q
algebra. The criterion (dichotomy for momentum escape) is also used
in a later file to prove the steering result.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rad

set_option autoImplicit false

open scoped Price

open Scale Torus Q Window
open scoped Real

open Galerkin

/-! ## Testing for frequency escape

Suppose an output frequency is far from the inputs. To exclude the
frequency, we can localize to it (possibly only in selected coordinates)
with rational weights. We choose arbitrarily high fixed powers as needed.
This achieves gain to any required depth on inputs, and yields a field
concentrated to any required depth in the narrower band. Meanwhile the
weight has good *relative* commutator bounds.

Each weight is a product of simple resolvent factors. Their composition
identities, rather than a pseudodifferential calculus, let us cheaply
control error terms even for quite small dressed fields.
-/

namespace Stage

variable (s : Stage)

/-- Frequency test parameters. -/
structure Focus where
  k : ℋ (Z 4)
  dirs : List (Fin 4)
  /-- Resolvent frequency width exponent = m - d. -/
  d : ℝ
  /-- Margin to gain per block. -/
  ε : ℝ
  work : s.Working k
  upper : d ≤ 4 * s.δ
  pos : 0 < ε
  born : 0 ∈ dirs → Ev s.W.Born

lemma Working.all {s : Stage} {k : ℋ (Z 4)} (h : s.Working k) (i : Fin 4) :
    s.K.Bd (s.cap+s.δ) (lat k i) := by
  cases i using Fin.cases with
  | zero => exact h.u
  | succ i => exact (h.space i).mono (by price [s.sc])

namespace Focus

variable {s} (F : s.Focus)

def Space : Prop := 0 ∉ F.dirs

lemma slow {l : ℋ (Z 4)} (h : s.Slow l) {i : Fin 4} (hi : i ∈ F.dirs) :
    s.K.Bd s.low (lat l i) := by
  cases i using Fin.cases with
  | zero => exact h.born (F.born hi)
  | succ i => exact h.space i

@[price_unfold] abbrev width := s.m-F.d+F.ε

def Near (l : ℋ (Z 4)) : Prop :=
  ∀ i ∈ F.dirs, s.K.Bd F.width (lat l i - lat F.k i)

lemma near_stable : s.Stable F.Near :=
  fun _ _ hl h i hi => gain_lat_sub (h i hi)
    ((F.slow hl hi).mono (by price [F.upper, F.pos, s.sc]))

def α := ar s.K (s.K.val ^ (F.d-s.m))

lemma α_bd : A.Bd (F.d-s.m) F.α := ar_bd (s.K.pow_mag _).bd

def pole (i : Fin 4) : ℋ (Z 4 → ℂ) :=
  fun l => (1 + Complex.I * ((s.K.val ^ (F.d-s.m) * (lat l i - lat F.k i) : ℝ) : ℂ))⁻¹

def symbol (i : Fin 4) (l : ℋ (Z 4)) : s.K.A ℂ :=
  s.K.asc (F.pole i l)

private lemma re_bound (x : ℝ) : 1 ≤ ‖1 + Complex.I * (x : ℂ)‖ := by
  simpa using Complex.re_le_norm (1 + Complex.I * (x : ℂ))

lemma pole_bd (i : Fin 4) (l : ℋ (Z 4)) : s.K.Bd 0 (F.pole i l) := by
  unfold pole
  apply Bd.of_le
  evt []
  rw [norm_inv, Real.rpow_zero]
  exact inv_le_one_of_one_le₀ (re_bound _)

lemma symbol_bd (i : Fin 4) (l : ℋ (Z 4)) : A.Bd 0 (F.symbol i l) := (F.pole_bd i l).asc

lemma symbol_center (i : Fin 4) : F.symbol i F.k = 1 :=
  (asc_congr (by unfold pole; evt []; simp)).trans s.K.asc_one

lemma symbol_gain {i : Fin 4} {l : ℋ (Z 4)} (h : s.K.Lo F.width (lat l i - lat F.k i)) :
    A.Bd (-F.ε) (F.symbol i l) := by
  have ht := (s.K.pow_mag (F.d-s.m)).lo.mul h
  unfold symbol pole
  apply Bd.asc
  apply Lo.inv
  apply (ht.mono (by price)).mono_left
  evt []
  generalize s.K.val ^ (F.d-s.m) * (lat l i - lat F.k i) = x
  simpa using Complex.abs_im_le_norm (1 + Complex.I * (x : ℂ))

lemma symbol_id {l : ℋ (Z 4)} (i : Fin 4) (h : s.K.Modt (lat l i)) :
    F.symbol i l *
      (1 + F.α * (ii s.K * ar s.K (lat l i) - ii s.K * ar s.K (lat F.k i))) = 1 := by
  have hk := (F.work.all i).modt
  have ha := (s.K.pow_mag (F.d-s.m)).bd.modt
  have ht := (s.K.const_bd Complex.I).modt.mul (modt_real (ha.mul (h.sub hk)))
  rw [← mul_sub, ← ar_sub h hk, mul_left_comm F.α, α]
  rw [← ar_mul ha (h.sub hk), ii_ar (ha.mul (h.sub hk)),
    ← s.K.asc_one, ← asc_add (s.K.const_bd 1).modt ht]
  unfold symbol
  rw [← asc_mul (F.pole_bd i l).modt ((s.K.const_bd 1).modt.add ht)]
  apply asc_congr
  unfold pole
  evt []
  exact inv_mul_cancel₀ (norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (re_bound _)))

/-- Resolvent factor `(1 + α (∂ᵢ - i kᵢ))⁻¹`. -/
def factor (i : Fin 4) : Op s.K := mult (F.pole i)

lemma factor_diag (i : Fin 4) : Diag (F.factor i) (F.symbol i) :=
  mult_diag (.of_modt fun _ => (F.pole_bd i _).modt)

lemma factor_cost (i : Fin 4) {z : Q s.K} {p : ℝ} (hz : L p z) :
    L p (F.factor i z) :=
  ((F.factor_diag i).cost hz (fun _ _ => F.symbol_bd i _)).mono (by price)

private def undo (i : Fin 4) (z : Q s.K) :=
  z + F.α • (dv i z - (ii s.K * ar s.K (lat F.k i)) • z)

private lemma left_inv (i : Fin 4) (z : Q s.K) : F.factor i (F.undo i z) = z := by
  apply cf_ext
  intro l
  rw [F.factor_diag i, undo, map_add, map_smul, map_sub, map_smul, cf_dv, smul_eq_mul,
    smul_eq_mul, ← sub_mul, ← mul_assoc, ← one_add_mul, ← mul_assoc]
  by_cases h : cf l z = 0
  · rw [h, mul_zero]
  · rw [F.symbol_id i ((show Sp z l from h).modt_i i), one_mul]

private lemma right_inv (i : Fin 4) (z : Q s.K) : F.undo i (F.factor i z) = z := by
  have h := F.left_inv i z
  rw [undo, map_add, map_smul, map_sub, map_smul, (F.factor_diag i).comm (dv_diag i)] at h
  exact h

private lemma undo_mul (i : Fin 4) (f z : Q s.K) :
    F.undo i (f*z) = f * F.undo i z + F.α • (dv i f * z) := by
  rw [undo, undo, dv_mul, mul_add, mul_smul_comm, mul_sub, mul_smul_comm,
    add_sub_assoc, smul_add]
  abel

lemma factor_mul (i : Fin 4) (f z : Q s.K) :
    F.factor i (f*z) = f * F.factor i z - F.α • F.factor i (dv i f * F.factor i z) := by
  have h := F.left_inv i (f * F.factor i z)
  rw [undo_mul, right_inv, map_add, map_smul] at h
  exact eq_sub_of_add_eq h

/-! ### Products of factors -/

abbrev Dir := {i // i ∈ F.dirs}

/-- Rational weight, using only the selected directions. -/
def wt : List F.Dir → Op s.K
  | [] => 1
  | i :: l => wt l * F.factor i

def sym : List F.Dir → (ℋ (Z 4)) → s.K.A ℂ
  | [] => fun _ => 1
  | i :: l => fun k => sym l k * F.symbol i k

lemma diag (l : List F.Dir) : Diag (F.wt l) (F.sym l) := by
  induction l with
  | nil =>
    intro k z
    simp only [wt, sym, Module.End.one_apply, one_mul]
  | cons i l ih =>
    intro k z
    rw [wt, Module.End.mul_apply, ih, F.factor_diag i, ← mul_assoc]
    simp only [sym]

lemma center (l : List F.Dir) (z : Q s.K) :
    cf F.k (F.wt l z) = cf F.k z := by
  induction l generalizing z with
  | nil => simp only [wt, Module.End.one_apply]
  | cons i l ih => rw [wt, Module.End.mul_apply, ih, F.factor_diag i, F.symbol_center, one_mul]

lemma sym_bd (l : List F.Dir) (k : ℋ (Z 4)) : A.Bd 0 (F.sym l k) := by
  induction l with
  | nil => simp only [sym]; exact A.Mag.one.bd
  | cons i l ih => simp only [sym]; exact (ih.mul (F.symbol_bd i _)).mono (by price)

lemma keeps (l : List F.Dir) : s.Keeps (F.wt l) :=
  Keeps.diag (F.diag l)

/-- Frequencies at which a block of factors gains. Near and Far can overlap. -/
def Far (k : ℋ (Z 4)) : Prop :=
  ∃ i ∈ F.dirs, s.K.Lo F.width (lat k i - lat F.k i)

lemma far {k : ℋ (Z 4)} (h : ¬ F.Near k) : F.Far k := by
  unfold Near at h
  push Not at h
  obtain ⟨i, hi, h⟩ := h
  exact ⟨i, hi, (s.K.bd_or_lo _ _).resolve_left h⟩

private lemma sym_gain {l : List F.Dir} {k : ℋ (Z 4)}
    {i : F.Dir} (hi : i ∈ l) (h : s.K.Lo F.width (lat k i - lat F.k i)) :
    A.Bd (-F.ε) (F.sym l k) := by
  induction l with
  | nil => cases hi
  | cons j l ih =>
    simp only [sym]
    rcases List.mem_cons.mp hi with rfl|hl
    · exact ((F.sym_bd _ _).mul (F.symbol_gain h)).mono (by price)
    · exact ((ih hl).mul (F.symbol_bd _ _)).mono (by price)

lemma sym_append (l l' : List F.Dir) (k : ℋ (Z 4)) :
    F.sym (l ++ l') k = F.sym l' k * F.sym l k := by
  induction l with
  | nil => simp [sym]
  | cons i l ih => simp only [List.cons_append, sym, ih, mul_assoc]

lemma suppress (a : ℝ) :
    ∃ l : List F.Dir, ∀ k : ℋ (Z 4), F.Far k → A.Bd a (F.sym l k) := by
  let P (a : ℝ) := ∃ l : List F.Dir, ∀ k : ℋ (Z 4), F.Far k → A.Bd a (F.sym l k)
  have p : P 0 := ⟨[], fun _ _ => F.sym_bd _ _⟩
  have step : ∀ a, P a → P (a-F.ε) := by
    rintro a ⟨l, h⟩
    refine ⟨F.dirs.attach ++ l, fun k hk => ?_⟩
    rw [sym_append]
    apply (h k hk).mul
    obtain ⟨i, hi, hd⟩ := hk
    exact F.sym_gain (List.mem_attach _ (⟨i, hi⟩ : F.Dir)) hd
  obtain ⟨_, hab, l, h⟩ := iterate_improvement F.pos P ⟨_, p⟩ step a
  exact ⟨l, fun k hk => (h k hk).mono hab⟩

/-! ### Concentrated waves -/

/-- L²-small tail relative to the focus box. -/
def Tight (p : ℝ) (z : Q s.K) : Prop :=
  ∃ w : Q s.K, Fq F.Near w ∧ s.Work w ∧ L p (z - w)

private def region : ℋ (Set (Z 4)) :=
  {k | ∀ i ∈ F.dirs, |lat k i - lat F.k i| ≤ s.K.val ^ F.width}

private lemma near_proj (z : Q s.K) : Fq F.Near (proj F.region z) := by
  intro k hk i hi
  apply Bd.of_le
  evt [(sp_proj.mp hk).2] with h
  exact h i hi

private lemma far_tail (z : Q s.K) : Fq F.Far (z - proj F.region z) := by
  intro k hk
  by_contra hn
  apply (sp_sub_proj hk).2
  unfold region
  apply Filter.eventually_all.mpr
  intro i
  apply Ev.imp_iff.mpr
  intro hi
  by_contra he
  exact hn ⟨i, Ev.const_iff.mp hi, Lo.of_ge (by
    evt [Ev.not_iff.mpr he] with h
    exact (not_le.mp h).le)⟩

variable {F} {z : Q s.K} {l : List F.Dir} {p q : ℝ}

lemma tight_wt (hw : s.Work z) (hz : L p z)
    (hl : ∀ k : ℋ (Z 4), F.Far k → A.Bd q (F.sym l k)) :
    F.Tight (p+q) (F.wt l z) := by
  refine ⟨_, (F.near_proj z).diag (F.diag l), (F.keeps l).work (hw.proj _), ?_⟩
  rw [← map_sub]
  exact (F.diag l).cost (hz.sub (hz.proj _)) (fun k hk => hl k (F.far_tail z k hk))

lemma Tight.mono (hz : F.Tight p z) (hpq : p ≤ q) : F.Tight q z := by
  obtain ⟨w, hf, hw, h⟩ := hz
  exact ⟨w, hf, hw, h.mono hpq⟩

lemma Tight.mul (hz : F.Tight p z) {g : Q s.K} (hg : s.Low g) (hu : U q g) :
    F.Tight (q+p) (g*z) := by
  obtain ⟨w, hf, hw, h⟩ := hz
  exact ⟨_, F.near_stable.mul hg hf, hg.work hw, by rw [← mul_sub]; exact hu.mulL h⟩

/-- A field concentrated in the focal frequencies, with precise L² exponent. -/
structure Packet (F : s.Focus) (p : ℝ) (z : Q s.K) : Prop where
  work : s.Work z
  lm : LM p z
  tight : F.Tight (p-5*s.cap) z

/-- Build a packet from the solution by applying a suitable
weight. The lower bound supplied by a significant Fourier coefficient
at the center is retained; applying enough factors kills Far
frequencies to the required precision relative to that lower bound. -/
theorem pick (F : s.Focus) (w : s.Wave) (hw : Sp w.u F.k) :
    ∃ (l : List F.Dir) (p : ℝ), F.Packet p (F.wt l w.u) ∧
      (Fq F.Far w.d → L p (F.wt l w.d)) ∧ (Fq F.Far w.f → L p (F.wt l w.f)) := by
  obtain ⟨a, ha⟩ := A.exists_mag hw
  obtain ⟨u, hu⟩ := exists_l w.u
  obtain ⟨d, hd⟩ := exists_l w.d
  obtain ⟨f, hf⟩ := exists_l w.f
  obtain ⟨l, h⟩ := F.suppress (a - max (u+5*s.cap) (max d f))
  have hn : F.wt l w.u ≠ 0 := by
    intro heq; exact hw (by rw [← F.center l, heq, map_zero])
  obtain ⟨p, hp⟩ := lm_exists hn
  have hav := hp.l.cf F.k
  rw [F.center] at hav
  have le := ha.lo.le hav
  refine ⟨_, _, ⟨(F.keeps l).work w.work, hp, (tight_wt w.work hu h).mono
    (by price only [le])⟩, fun g => ?_, fun g => ?_⟩
  · exact ((F.diag l).cost hd (fun k hk => h k (g k hk))).mono (by price only [le])
  · exact ((F.diag l).cost hf (fun k hk => h k (g k hk))).mono (by price only [le])

lemma Tight.deviation (hz : F.Tight (p-s.cap) z) (hw : s.Work z)
    (hl : L p z) {i : Fin 4} (hi : i ∈ F.dirs) :
    L (p-F.d+F.ε) (s.D i z - s.freq F.k i • z) := by
  obtain ⟨w, hf, hww, h⟩ := hz
  have lw : L p w := by
    rw [← sub_sub_cancel z w]
    exact hl.sub (h.mono (by price [s.sc]))
  have hk := F.work.all i
  have h₁ := lw.dv_shift i hk.modt (fun k h => hf k h i hi)
  have h₂ := h.dv_shift i hk.modt (fun k h => ((hw.sub hww k h).all i).sub hk)
  have hv : L (p+F.width) (dv i z - (ii s.K * ar s.K (lat F.k i)) • z) := by
    rw [← sub_add_cancel z w, map_add, smul_add, add_sub_add_comm]
    exact (h₂.mono (by price [F.upper, F.pos, s.sc])).add h₁
  rw [D_apply]
  unfold Stage.freq
  rw [← smul_smul, ← smul_sub]
  exact (hv.smul s.Mi_bd).mono (by price)

lemma Packet.deviation (hz : F.Packet p z) {i : Fin 4} (hi : i ∈ F.dirs) :
    L (p-F.d+F.ε) (s.D i z - s.freq F.k i • z) :=
  (hz.tight.mono (by price [s.sc])).deviation hz.work hz.lm.l hi

lemma slow_dv {g : Q s.K} (hg : s.Low g) (hu : U p g) {i : Fin 4} (hi : i ∈ F.dirs) :
    U (p+s.low) (dv i g) :=
  hu.dv i (fun k hk => F.slow (hg k hk) hi)

/-- In the deviation estimate on this packet, after localizing
against a low multiplier g, we can get the gain relative to the
localized L² size (as long as that size is above a floor). -/
lemma Packet.localized (hz : F.Packet p z) {i : Fin 4} (hi : i ∈ F.dirs)
    {g : Q s.K} (hg : s.Low g) (hu : U s.δ g) (hq : p ≤ q) (hl : L q (g*z)) :
    L (q-F.d+F.ε) (g * (s.D i z - s.freq F.k i • z)) := by
  have ht : F.Tight (q-s.cap) (g*z) :=
    (hz.tight.mul hg hu).mono (by price [s.sc])
  have hd := ht.deviation (hg.work hz.work) hl hi
  rw [D_mul] at hd
  rw [mul_sub, mul_smul_comm,
    ← add_sub_cancel_left (s.D i g * z) (_ - _), ← add_sub_assoc]
  exact hd.sub ((((slow_dv hg hu hi).smul s.Mi_bd).mulL hz.lm.l).mono
    (by price [F.upper, F.pos, s.sc]))

/-! ### Relative commutators -/

/-- Refined bound: one can test the leading drift just on the
fully weighted field. A derivative may cost more in general (`q`)
than on that field (`e`). -/
lemma refined {g : Q s.K} (hg : s.Low g)
    (hd : ∀ i ∈ F.dirs, U q (dv i g)) (hz : L p (F.wt l z))
    {e : ℝ} (he : q-90*s.δ ≤ e)
    (test : ∀ i ∈ F.dirs, L (p+e) (dv i g * F.wt l z)) :
    L (p+e+F.d-s.m) (F.wt l (g*z) - g * F.wt l z) := by
  induction l generalizing g q e z with
  | nil =>
    simp only [wt, Module.End.one_apply, sub_self]
    exact L.zero
  | cons i l ih =>
    have hi := i.property
    rw [wt, Module.End.mul_apply] at hz
    simp only [wt, Module.End.mul_apply] at test
    have h₁ := ih hg hd hz he test
    have hd' := hd i hi
    have hd'' := fun j hj => slow_dv (hg.dv_low i) hd' (show j ∈ F.dirs from hj)
    have h₂ := ih (hg.dv_low i) hd'' hz (e := q+s.low) (by price [s.sc])
      (fun j hj => ((hd'' j hj).mulL hz).mono (by price))
    have h₃ : L (p+e) (F.wt l (dv i g * F.factor i z)) := by
      rw [← sub_add_cancel (F.wt l _) (dv i g * F.wt l (F.factor i z))]
      exact (h₂.mono (by price only [he, F.upper, s.sc])).add (test i hi)
    rw [wt, Module.End.mul_apply, Module.End.mul_apply, factor_mul, map_sub, map_smul,
      (F.diag l).comm (F.factor_diag i), sub_right_comm]
    exact h₁.sub (((F.factor_cost i h₃).smul F.α_bd).mono (by price))

lemma twist {g : Q s.K} (hg : s.Low g)
    (hd : ∀ i ∈ F.dirs, U q (dv i g)) (hz : L p (F.wt l z)) :
    L (p+q+F.d-s.m) (cm (F.wt l) (mx g) z) :=
  refined hg hd hz (by price [s.sc])
    (fun i hi => ((hd i hi).mulL hz).mono (by price))

lemma cm_D (F : s.Focus) (l : List F.Dir) (i : Fin 4) :
    cm (F.wt l) (s.D i) = 0 :=
  cm_zero _ _ ((F.diag l).comm (s.D_diag i))

lemma wt_mul {g : Q s.K} (hg : s.Low g) (hu : U q g)
    (hz : L p (F.wt l z)) : L (p+q) (F.wt l (g*z)) := by
  rw [← sub_add_cancel (F.wt l (g*z)) (g * F.wt l z)]
  exact ((twist hg (fun _ hi => slow_dv hg hu hi) hz).mono
    (by price only [F.upper, s.sc])).add ((hu.mulL hz).mono (by price))

lemma Space.all {P : Fin 4 → Prop} (hs : F.Space)
    (h : ∀ i : Fin 3, P i.succ) : ∀ j ∈ F.dirs, P j := by
  intro j
  cases j using Fin.cases with
  | zero => exact fun hj => False.elim (hs hj)
  | succ i => exact fun _ => h i

/-- A derivative in a focus direction costs an extra low-frequency
price on Soft multipliers; for spatial foci it costs nothing.
Thus the relative commutator gain: (m-d) minus that price. -/
lemma gentle (a : ℝ) (ha : a = s.low ∨ a = 0 ∧ F.Space) :
    s.Gentle (F.wt l) (s.m-F.d-a) (F.wt l) where
  keeps := F.keeps l
  relative := .inr ⟨rfl, by price [s.sc, F.upper]⟩
  mult {p g} hg := by
    refine ⟨(F.keeps l).cm (.mx hg.low), ?_⟩
    have hd : ∀ i ∈ F.dirs, U (p+a) (dv i g) := by
      rcases ha with rfl | ⟨rfl, hs⟩
      · exact fun _ hi => slow_dv hg.low hg.size hi
      · rw [add_zero]; exact hs.all hg.space
    intro z q _ hz
    exact (twist hg.low hd hz).mono (by price)
  deriv i := by rw [dx, F.cm_D]; exact .zero

/-- Twisting the generator. The only potentially costly term
is from the spatial gradient of the vertical transport coefficient.
We state the estimate with a hypothesis controlling the relevant
components of that gradient on the dressed wave. -/
lemma Space.cm_gen (hs : F.Space) (hw : s.Work z)
    (hz : L p (F.wt l z)) {e : ℝ} (he : 3*s.slack ≤ e)
    (test : ∀ i ∈ F.dirs, L (p+e) (dv i s.v * F.wt l z)) :
    L (p+F.d+e) (cm (F.wt l) s.gen z) := by
  have g := gentle (l := l) 0 (.inr ⟨rfl, hs⟩)
  have hv := refined s.v_ok.low (hs.all s.v_ok.space) hz
    (by price only [he, s.sc]) test
  have h₁ := s.dx0_good.cost0
    ((g.keeps.cm (Keeps.mx s.v_ok.low)).work hw) hv
  have h₂ := (s.dx0_v_soft.regular.comm g).rel hw hz
  have h₃ := (s.par_adj.comm g).rel hw hz
  have h : L (p+e+F.d-s.m) (cm (F.wt l) s.vert z) := by
    rw [vert_swap, map_sub, cm_mul,
      show cm (F.wt l) (s.dx 0) = 0 from F.cm_D l _, zero_mul, zero_add]
    exact h₁.sub (h₂.mono (by price only [he, s.sc]))
  rw [gen, map_smul, map_sub]
  exact (((h₃.mono (by price only [he])).sub h).smul s.M_bd).mono (by price)

lemma Space.spatial (hs : F.Space) : Spatial (F.sym l) := by
  intro k k' h
  have he : ∀ i ∈ F.dirs, F.symbol i k = F.symbol i k' := by
    refine hs.all ?_
    intro i
    apply asc_congr
    unfold pole
    evt [h]
    have he : lat k i.succ = lat k' i.succ :=
      congrArg (fun j => lat j i) h
    rw [he]
  induction l with
  | nil => simp only [sym]
  | cons i l ih =>
    simp only [sym, ih, he i i.property]

/-- Twist equation, with an optional spatial projection. -/
lemma Space.eqn (hs : F.Space)
    (box : ℋ (Set (Z 3))) (b : s.Shutter) {u f : Q s.K}
    (he : dv 0 u = b.a * u + projS box (s.gen u) + b.ζ * f) :
    dv 0 (F.wt l u) = b.a * F.wt l u + projS box (s.gen (F.wt l u))
      + (projS box (cm (F.wt l) s.gen u) + b.ζ * F.wt l f) := by
  have d := F.diag l
  have ds := hs.spatial (l := l)
  rw [(dv_diag _).comm d, he, map_add, map_add, d.comm_time ds b.time_a,
    d.comm_time ds b.time, cm_apply, map_sub]
  rw [show F.wt l (projS box (s.gen u)) = projS box (F.wt l (s.gen u)) from d.proj _ _]
  abel

/-- Test: if dressed inputs are small enough and `d+e < δ`,
then the force bound cannot hold at the stated rate. -/
lemma Space.escape (hs : F.Space) (w : s.Wave)
    (hm : LM p (F.wt l w.u)) (hd : L p (F.wt l w.d)) (hf : L p (F.wt l w.f))
    {e : ℝ} (he : 3*s.slack ≤ e) (he' : F.d + e < s.δ)
    (test : ∀ i ∈ F.dirs, L (p+e) (dv i s.v * F.wt l w.u)) : False := by
  have d := F.diag l
  have ds := hs.spatial (l := l)
  have trace : tr s.start (F.wt l w.u) = F.wt l w.d := by
    rw [← d.comm_tr ds, w.trace]
  have hp : projS s.shell (F.wt l w.u) = F.wt l w.u := by
    exact (d.proj _ w.u).symm.trans (congrArg (F.wt l) w.proj)
  have h := admissible w.shutter s.shell ((F.keeps l).work w.work)
    (w.short.diag d ds) trace hp (hs.eqn _ w.shutter w.eqn)
  have g := hs.cm_gen w.work hm.l he test
  have hh := h.witness hm hd
    (((g.proj _).mono (le_max_left ..)).add
      ((w.shutter.size.mulL_free hf).mono (le_max_right ..)))
  price! only [hh, he', s.sc]

end Focus

/-! ## First propagation: sharp band -/

namespace Wave

variable {s} (w : s.Wave) {k : ℋ (Z 4)}

def Incoming (k : ℋ (Z 4)) : Prop := Sp w.d k ∨ Sp w.f k

lemma incoming_narrow (h : w.Incoming k) : s.Narrow k :=
  h.elim (w.sharp_d k) (w.sharp_f k)

/-- Escape in selected spatial directions implies a focused packet
with a large momentum force in at least one such direction. -/
theorem dichotomy (F : s.Focus) (hs : F.Space) (hk : Sp w.u F.k)
    (e : ℝ) (he : 3*s.slack ≤ e) (he' : F.d + e < s.δ) :
    (∃ k : ℋ (Z 4), w.Incoming k ∧ F.Near k) ∨
    ∃ (l : List F.Dir) (p : ℝ), F.Packet p (F.wt l w.u) ∧
      L p (F.wt l w.f) ∧
      ∃ i ∈ F.dirs, ∃ q > p+e, LM q (dv i s.v * F.wt l w.u) := by
  apply or_iff_not_imp_left.mpr
  intro hoff
  obtain ⟨l, p, hp, hd, hf⟩ := F.pick w hk
  have h (j : ℋ (Z 4)) (hj : w.Incoming j) : F.Far j :=
    F.far (fun he => hoff ⟨j, hj, he⟩)
  have hd := hd (fun _ hj => h _ (.inl hj))
  have hf := hf (fun _ hj => h _ (.inr hj))
  refine ⟨l, p, hp, hf, ?_⟩
  by_contra! h
  exact hs.escape w hp.lm hd hf he he' (fun i hi => L.absorb (h i hi))

private lemma one_axis (hk : Sp w.u k) (i : Fin 3)
    (d ε e : ℝ) (hε : 0 < ε)
    (he : 3*s.slack ≤ e) (he' : d+e < s.δ) (hv : U e (dv i.succ s.v)) :
    ∃ l : ℋ (Z 4), w.Incoming l ∧ s.K.Bd (s.m-d+ε) (lat k i.succ - lat l i.succ) := by
  have h0 : 0 ∉ [i.succ] := fun he => Fin.succ_ne_zero _ (List.mem_singleton.mp he).symm
  let F : s.Focus := {
    k := k, dirs := [i.succ], d := d, ε := ε, pos := hε, work := w.work _ hk,
    upper := by price only [he, he', s.sc]
    born := fun h => False.elim (h0 h) }
  have hs : F.Space := h0
  rcases w.dichotomy F hs hk e he he' with ⟨l, hl, h⟩ | ⟨l, p, hp, -, j, hj, q, hq, hm⟩
  · have hj : s.K.Bd (s.m-d+ε) (lat l i.succ - lat k i.succ) :=
      h _ (List.mem_cons_self ..)
    exact ⟨l, hl, hj.neg.congr (by evt []; abel)⟩
  · have hji : j = i.succ := List.mem_singleton.mp hj
    subst j
    price only [hq, hm.le (hv.mulL hp.lm.l)]

lemma long (hk : Sp w.u k) :
    ∃ l : ℋ (Z 4), w.Incoming l ∧ s.K.Bd (s.m-0.55*s.δ) (lat k 1 - lat l 1) := by
  obtain ⟨l, hl, h⟩ := w.one_axis hk 0 (0.8*s.δ) (0.2*s.δ) (0.1*s.δ)
    (by price [s.sc]) (by price [s.sc]) (by price [s.sc])
    (s.v_ok.t.mono (by price [s.sc]))
  exact ⟨l, hl, h.mono (by price [s.sc])⟩

lemma sharp : s.Sharp w.u := by
  intro k hk
  refine ⟨w.cap k hk, ?_, fun i => ?_⟩
  · obtain ⟨l, hl, h⟩ := w.long hk
    exact ((h.mono (by price [s.sc])).add (w.incoming_narrow hl).long).congr
      (by evt []; abel)
  · apply Bd.close
    intro c hc
    obtain ⟨l, hl, h⟩ := w.one_axis hk i ((s.m-c)/2) ((c-s.m)/2) s.δ
      (by price) (by price [s.sc]) (by price) (s.v_ok.space i)
    exact ((h.mono (by price)).add (((w.incoming_narrow hl).space i).mono hc.le)).congr
      (by evt []; abel)

/-- The projection has dropped out of the differential equation. -/
lemma evolve :
    dv 0 w.u = w.shutter.a * w.u + s.gen w.u + w.shutter.ζ * w.f := by
  rw [w.eqn, (s.gen_good.keeps.sharp w.sharp).projS_eq]

end Wave

/-- Residual from unmodified evolution. -/
def residual : Op s.K := dv 0 - s.gen

lemma residual_apply (z : Q s.K) : s.residual z = dv 0 z - s.gen z := rfl

lemma residual_keeps : s.Keeps s.residual :=
  (Keeps.diag (dv_diag _)).sub s.gen_good.keeps

namespace Wave

variable {s} (w : s.Wave) {p : ℝ}

lemma residual_eq :
    s.residual w.u = w.shutter.a * w.u + w.shutter.ζ * w.f := by
  rw [residual_apply, w.evolve]
  abel

lemma residual_bound (hu : L p w.u) (hf : L p w.f) :
    L (p+s.δ) (s.residual w.u) := by
  rw [residual_eq]
  exact ((w.shutter.size_a.mulL hu).mono (by price)).add
    ((w.shutter.size.mulL hf).mono (by price [s.sc]))

lemma residual_wt {F : s.Focus} {l : List F.Dir}
    (a : ℝ) (ha : a = s.low ∨ a = 0 ∧ F.Space)
    (hu : L p (F.wt l w.u)) (hf : L p (F.wt l w.f)) :
    L (p + (a + 6*s.δ)) (s.residual (F.wt l w.u)) := by
  have h := Focus.gentle (l := l) a ha
  have he := (s.gen_regular.comm h).rel w.work hu
  have h₁ := Focus.wt_mul w.shutter.low_a w.shutter.size_a hu
  have h₂ := Focus.wt_mul w.shutter.low w.shutter.size hf
  rw [residual_apply, (dv_diag _).comm (F.diag l), w.evolve, map_add, map_add,
    add_sub_right_comm, add_sub_assoc]
  exact ((h₁.mono (by price [s.sc])).add (he.mono (by price [s.sc, F.upper]))).add
    (h₂.mono (by price [s.sc]))

end Wave
end Stage

/-! ## Approximate identities -/

namespace Q

variable {K : Scale} {a b : ℝ} {z w : Q K}

/-- An approximate identity, with a power error in L². -/
def Approx (a : ℝ) (z w : Q K) : Prop := L a (z-w)

namespace Approx

variable {x y : Q K}

lemma error (h : Approx a z w) : L a (z-w) := h

lemma mono (h : Approx a z w) (hab : a ≤ b) : Approx b z w := h.error.mono hab

lemma refl : Approx a z z := by unfold Approx; rw [sub_self]; exact L.zero

lemma symm (h : Approx a z w) : Approx a w z :=
  show L a (w-z) from (neg_sub z w) ▸ h.error.neg

lemma trans (h : Approx a z w) (h' : Approx a w x) : Approx a z x :=
  show L a (z-x) from (sub_add_sub_cancel z w x) ▸ h.error.add h'.error

lemma transport (h : Approx a z w) (hw : L a w) : L a z := by
  rw [← sub_add_cancel z w]; exact h.error.add hw

lemma add (h : Approx a z w) (h' : Approx a x y) : Approx a (z+x) (w+y) := by
  unfold Approx; rw [add_sub_add_comm]; exact h.error.add h'.error

lemma sub (h : Approx a z w) (h' : Approx a x y) : Approx a (z-x) (w-y) := by
  unfold Approx; rw [sub_sub_sub_comm]; exact h.error.sub h'.error

lemma total {ι : Type*} [Fintype ι] {z w : ι → Q K}
    (h : ∀ i, Approx a (z i) (w i)) : Approx a (∑ i, z i) (∑ i, w i) := by
  unfold Approx; rw [← Finset.sum_sub_distrib]; exact L.total h

lemma smul (h : Approx b z w) {c : K.A ℂ} (hc : A.Bd a c) : Approx (a+b) (c • z) (c • w) := by
  unfold Approx; rw [← smul_sub]; exact h.error.smul hc

lemma mul (h : Approx b z w) (hx : U a x) : Approx (a+b) (x*z) (x*w) := by
  unfold Approx; rw [← mul_sub]; exact hx.mulL h.error

lemma mul_free (h : Approx b z w) (hx : U 0 x) : Approx b (x*z) (x*w) :=
  (zero_add b) ▸ h.mul hx

end Approx

end Q

namespace Stage

variable {s : Stage}

lemma Bound.approx {a b : ℝ} {S : Op s.K} {z w : Q s.K} (h : s.Good a S)
    (hz : s.Work z) (hw : s.Work w) (he : Approx b z w) :
    Approx (b+a) (S z) (S w) := by
  unfold Approx; rw [← map_sub]; exact h.cost (hz.sub hw) he.error

/-! ## Temporal detuning

When the coefficients also have slow temporal frequencies, we test for
escape in *all* frequencies. Away from forcing, a significant frequency
must be nearly on shell somewhere. The focused wave at that frequency
has a small residual, while on such narrow frequencies the operator is
approximated in L² by multiplication by the symbol.

There is no reference to initial data in this conclusion: cutoff and
damping are already part of the equation, and sufficiently slow too.
-/

variable (s)

def latQ (k : ℋ (Z 4)) (i : Fin 4) := ar s.K (lat k i)

def quadRaw (k : ℋ (Z 4)) : Q s.K :=
  (s.latQ k 1)⁻¹ • (half s.K •
    (∑ i, ∑ j, s.latQ k j.succ.succ • (s.latQ k i.succ.succ • (s.b * s.γ i j))))

/-- Detuning gap using the simplified principal frequency formula. -/
def gap (k : ℋ (Z 4)) : Q s.K :=
  qc (s.latQ k 0) -
    (-(∑ i, s.latQ k i.succ.succ • s.c i) - s.latQ k 1 • s.v + s.quadRaw k)

variable {s} {k : ℋ (Z 4)}

lemma gap_rep (hk : s.Working k) :
    Rep (cx (fun x => lat k 0 - s.P.freq x (X.tail (lat k)))) (s.gap k) := by
  have hn (i) := (hk.all i).modt
  refine (Rep.real_const (hn 0)).real_sub (Rep.real_add
    ((Rep.real_total (fun i => (s.c_ok i).rep.real_smul (hn _))).real_neg.real_sub
      (s.v_ok.rep.real_smul (hn 1))) ?_)
  exact (Rep.real_total (fun i => Rep.real_total (fun j =>
    ((s.metric_rep i j).real_smul (hn _)).real_smul (hn _)))).real_div2 hk.mag

def η (s : Stage) := s.M⁻¹ * ii s.K

lemma η_mag (s : Stage) : A.Mag (-s.m) s.η := by
  have h := s.M_mag.inv.mul (ii_mag _)
  rw [add_zero] at h
  exact h

lemma η_mul (s : Stage) (k : ℋ (Z 4)) (i : Fin 4) :
    s.η * s.latQ k i = s.freq k i :=
  mul_assoc ..

lemma gap_mul (k : ℋ (Z 4)) (z : Q s.K) :
    s.η • (s.gap k * z) = s.freq k 0 • z -
      (s.η • (s.quadRaw k * z) - (∑ i, s.freq k i.succ.succ • (s.c i * z)) -
        s.freq k 1 • (s.v * z)) := by
  rw [gap, sub_mul, ← smul_eq]
  simp only [add_mul, sub_mul, neg_mul, Finset.sum_mul, smul_mul_assoc, smul_sub, smul_add,
    smul_neg, Finset.smul_sum, smul_smul, η_mul]
  abel

lemma quadRaw_mul (hk : s.Working k) (z : Q s.K) :
    s.freq k 1 • (s.η • (s.quadRaw k * z)) =
      half s.K • ∑ i, ∑ j,
        (s.b * s.γ i j) * (s.freq k j.succ.succ • (s.freq k i.succ.succ • z)) := by
  have hn : s.latQ k 1 ≠ 0 := (ar_mag hk.mag).lo.ne_zero
  rw [quadRaw, ← η_mul, smul_mul_assoc, smul_comm s.η (s.latQ k 1)⁻¹,
    smul_smul, mul_inv_cancel_right₀ hn]
  simp only [Finset.sum_mul, smul_mul_assoc, Finset.smul_sum, mul_smul_comm, smul_smul]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [← η_mul, ← η_mul]
  congr 1
  ring

lemma gen_alt (z : Q s.K) :
    s.gen z = s.M • (s.quad z - s.cross s.c z - s.v * s.T z) := by
  rw [gen, par, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.sub_apply, vert_apply,
    T, LinearMap.add_apply, mul_add]
  simp only [cross_apply, e, add_mul, mul_assoc, Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  abel

/-- Approximate-symbol calculation: small residual plus frequency
localization implies multiplying by the gap is cheap.

To approximate the (normalized) quadratic piece by its symbol, we
first pay for the longitudinal denominator by composing on the
right with T. This reduces to the operator identity with simple
quadratic form (`quad_T`). -/
lemma gap_estimate (hk : s.Working k) {p : ℝ} {z : Q s.K} (hw : s.Work z) (hz : L p z)
    (dev : ∀ i, Approx (p-3*s.δ) (s.D i z) (s.freq k i • z))
    (hr : L (p+s.m-2*s.δ) (s.residual z)) :
    L (p+s.m-2*s.δ) (s.gap k * z) := by
  have hT : Approx (p-3*s.δ) (s.T z) (s.freq k 1 • z) := by
    unfold Approx
    rw [T, LinearMap.add_apply, add_sub_right_comm]
    exact (dev 1).error.add ((s.drift_small.cost hw hz).mono (by price [s.sc]))
  have hform : Approx (p-2*s.δ) (s.form z)
      (s.freq k 1 • (s.η • (s.quadRaw k * z))) := by
    rw [form_apply, quadRaw_mul hk]
    rw [← zero_add (p-2*s.δ)]
    refine (Approx.total (fun i => Approx.total (fun j => ?_))).smul half_bd
    apply Approx.mul_free _ (s.b_ok.size.mul_free (s.γ_ok i j).size)
    have h₁ := (s.dx_good i.succ).approx (hw.dx_work j.succ) (hw.smul _) (dev j.succ.succ)
    rw [map_smul] at h₁
    exact (h₁.mono (by price [s.sc])).trans
      (((dev i.succ.succ).smul (hk.freq_space j.succ)).mono (by price [s.sc]))
  have hquad : Approx (p-2*s.δ) (s.quad z) (s.η • (s.quadRaw k * z)) := by
    have h₁ := s.quad_adj.toBound.approx (s.T_good.work hw) (hw.smul _) hT
    rw [map_smul] at h₁
    have h₂ : Approx (p-2*s.δ) (s.quad (s.T z)) (s.form z) :=
      (s.quad_T.cost hw hz).mono (by price [s.sc])
    have e := ((h₁.symm.mono (by price [s.sc])).trans (h₂.trans hform)).error
    rw [← smul_sub] at e
    exact (L.of_smul hk.freq_mag.lo e).mono (by price)
  have happ : Approx (p-2*s.δ) (s.M⁻¹ • s.residual z) (s.η • (s.gap k * z)) := by
    rw [residual_apply, gen_alt, smul_sub, smul_smul, inv_mul_cancel₀ s.M_ne, one_smul,
      cross_apply, gap_mul]
    refine ((dev 0).mono (by price [s.sc])).sub ((hquad.sub (Approx.total ?_)).sub ?_)
    · intro i
      rw [← mul_smul_comm]
      exact ((dev _).mul_free (s.c_ok i).size).mono (by price [s.sc])
    · rw [← mul_smul_comm]
      exact (hT.mul_free s.v_ok.size).mono (by price [s.sc])
  have h := happ.symm.transport ((hr.smul s.Mi_bd).mono (by price [s.sc]))
  exact (L.of_smul s.η_mag.lo h).mono (by price)

theorem Wave.detune (w : s.Wave) (hb : Ev s.W.Born) (hk : Sp w.u k) :
    (∃ l : ℋ (Z 4), Sp w.f l ∧ s.K.Bd (s.m-s.δ) (lat k - lat l)) ∨
    (∃ x : ℋ (X 4), s.K.Bd (s.m-s.δ) (lat k 0 - s.P.freq x (X.tail (lat k)))) := by
  classical
  let F : s.Focus := {
    k := k, dirs := Finset.univ.toList
    d := 4*s.δ, ε := s.δ
    work := w.work k hk, pos := s.δ_pos, upper := le_rfl, born := fun _ => hb }
  have hd (i : Fin 4) : i ∈ F.dirs := Finset.mem_toList.mpr (Finset.mem_univ _)
  by_cases h : ∃ l : ℋ (Z 4), Sp w.f l ∧ F.Near l
  · obtain ⟨l, hl, hn⟩ := h
    have he : s.K.Bd F.width (lat l - lat k) := Bd.pi (fun i => hn i (hd i))
    have hw : F.width ≤ s.m-s.δ := by
      change s.m - 4*s.δ + s.δ ≤ _
      price [s.sc]
    exact Or.inl ⟨l, hl, (he.neg.mono hw).congr (by evt []; abel)⟩
  right
  obtain ⟨l, p, hp, -, hf⟩ := F.pick w hk
  have hfar : Fq F.Far w.f :=
    fun j hj => F.far (fun hj' => h ⟨j, hj, hj'⟩)
  have hr := w.residual_wt _ (.inl rfl) hp.lm.l (hf hfar)
  have hdv : p-F.d+F.ε ≤ p-3*s.δ := by
    change p - 4*s.δ + s.δ ≤ _
    price
  have hw := w.work _ hk
  have he := gap_estimate hw hp.work hp.lm.l
    (fun i => (hp.deviation (hd i)).mono hdv) (hr.mono (by price [s.sc]))
  obtain ⟨x, hx⟩ := hp.lm.find_small he (c := s.m-s.δ) (by price [s.sc])
  exact ⟨x, ((gap_rep hw).real_bd_iff x).mp hx⟩

/-! ## Upgrade principle: one frequency coset

If the inputs are in a single coset, it suffices to prove *local*
momentum confinement: frequencies of the solution **in that coset**
must be close to the inputs (to strictly better accuracy). Then in
fact all frequencies are in that coset. Indeed, use a spatial Fourier
projection to separate the component in the coset from the rest.
Both constraints are stable under coefficient shifts. The remaining
component then solves a homogeneous evolution and is zero.

There need not exist a projection implementing the coset cut on all
frequencies. We only need one on the spectra at hand, obtained with
the aid of the local statement.
-/

def Cell (s : Stage) (a : ℝ) (p : ℋ (X 3)) (k : ℋ (Z 4)) : Prop :=
  s.K.Bd a (X.tail (lat k) - p)

variable {a : ℝ} {p : ℋ (X 3)}

private lemma step_lat_tail (k l : Z 4) (p : X 3) :
    X.tail (lat (k-l)) - p = X.tail (lat k) - p - X.tail (lat l) := by
  funext i
  simp only [Pi.sub_apply, X.tail_apply, lat, Int.cast_sub]
  abel

lemma cell_stable (ha : s.low ≤ a) : s.Stable (s.Cell a p) := by
  intro k l hl hk
  have ht : s.K.Bd a (X.tail (lat l)) := (Bd.pi hl.space).mono ha
  exact (Bd.add hk ht).congr (by evt []; rw [step_lat_tail, sub_add_cancel])

lemma outside_stable (ha : s.low ≤ a) : s.Stable (fun k => ¬s.Cell a p k) := by
  intro k l hl hnk hk
  have ht : s.K.Bd a (X.tail (lat l)) := (Bd.pi hl.space).mono ha
  exact hnk ((Bd.sub hk ht).congr (by evt []; rw [step_lat_tail]))

namespace Wave
open scoped Sat.Tactic

variable (w : s.Wave)

private lemma short_diff (box : ℋ (Set (Z 3))) :
    Short (-s.δ) (w.u - projS box w.u) := by
  rw [short_iff_tr]
  intro t ht h
  apply short_iff_tr.mp w.short t ht
  intro he
  exact h (by rw [map_sub, ← projS_comm_tr, he, map_zero, sub_self])

private lemma split (ha : s.low ≤ a) (box : ℋ (Set (Z 3))) (hd : projS box w.d = w.d)
    (hf : Fq (s.Cell a p) w.f)
    (hin : Fq (s.Cell a p) (projS box w.u))
    (hout : Fq (fun k => ¬s.Cell a p k) (w.u - projS box w.u)) :
    Fq (s.Cell a p) w.u := by
  let T := s.residual - mx w.shutter.a
  have keep : s.Keeps T := s.residual_keeps.sub (.mx w.shutter.low_a)
  have eqn : T w.u = w.shutter.ζ * w.f := by
    dsimp only [T, LinearMap.sub_apply, mx_apply]
    rw [w.residual_eq, add_sub_cancel_left]
  let z := w.u - projS box w.u
  have h₁ : Fq (s.Cell a p) (T z) := by
    unfold z
    rw [map_sub, eqn]
    exact ((cell_stable ha).mul w.shutter.low hf).sub (keep (cell_stable ha) hin)
  have h₂ := keep (outside_stable ha) hout
  have h : T z = 0 := eq_zero_of_sp (fun k hk => h₂ k hk (h₁ k hk))
  have he : dv 0 z = w.shutter.a * z + s.gen z + 0 := by
    rw [add_zero, ← sub_eq_iff_eq_add, ← sub_eq_zero]
    exact h
  have hz : z = 0 :=
    (admissible_free w.shutter (w.work.sub (w.work.proj _)) (w.short_diff box)
      (by rw [map_sub, ← projS_comm_tr, w.trace, hd, sub_self]) he).vanishes
  rw [show w.u = projS box w.u from sub_eq_zero.mp hz]
  exact hin

theorem one_cell (ha : s.low ≤ a) {b : ℝ} (hb : b < a)
    (hin : ∀ k : ℋ (Z 4), w.Incoming k → s.Cell a p k)
    (localize : ∀ k : ℋ (Z 4), Sp w.u k → s.Cell a p k →
      ∃ l : ℋ (Z 4), w.Incoming l ∧ s.K.Bd b (X.tail (lat k) - X.tail (lat l))) :
    Fq (s.Cell a p) w.u := by
  -- Construct a projection subordinate to a cover by two saturable
  -- predicates: being in the cell; being separated from all inputs.
  let R (k : ℋ (Z 3)) (t : ℋ Prop) :=
    (Ev t → s.K.Bd a (lat k - p)) ∧
    (¬ Ev t → ∀ l : ℋ (Z 4), w.Incoming l → s.K.Lo a (lat k - X.tail (lat l)))
  obtain ⟨box, h⟩ := Sat.selector (R := R) (by
    simp only [R, Incoming, w.d.r.sp, w.f.r.sp, Spec]
    sati)
  have rule (k : ℋ (Z 3)) : R k (box k) := by
    apply h
    by_cases hk : s.K.Bd a (lat k - p)
    · exact ⟨True, fun _ => hk, fun hn => False.elim (hn (Ev.all trivial))⟩
    refine ⟨False, fun he => False.elim (Ev.const_iff.mp he), fun _ l hl => ?_⟩
    apply (s.K.bd_or_lo _ _).resolve_left
    exact fun h => hk ((h.add (hin l hl)).congr (by evt []; abel))
  -- Thus the spatial projection only retains frequencies in
  -- the cell, and it retains all frequencies near an input.
  have yes (k l : ℋ (Z 4)) (hl : w.Incoming l)
      (hd : s.K.Bd b (X.tail (lat k) - X.tail (lat l))) : Ev (box (tailZ k)) := by
    by_contra hn
    exact hb.not_ge (((rule (tailZ k)).2 hn l hl).le hd)
  apply w.split ha box
  · exact proj_eq_iff.mpr fun k hk => yes k k (.inl hk) (Bd.zero.congr (by evt []; abel))
  · exact fun k hk => hin k (.inr hk)
  · exact fun k hk => (rule (tailZ k)).1 (sp_proj.mp hk).2
  · intro k hk he
    obtain ⟨hs, hn⟩ := sp_sub_proj hk
    obtain ⟨l, hl, hd⟩ := localize k hs he
    exact hn (yes k l hl hd)

end Wave
end Stage

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rad
