module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Pencil
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondPinnedPristine
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondPinnedChart
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.WorldImpl

/-!
# The playback identity [V M2.1]

We isolate one property of a seed: prescribe a history of free
evolutions, and record what the dual sees on each block (end minus
start, weighted). Then we can play this back, i.e. realize the
sequence by differences of a scalar sequence with the same weight,
up to negligible errors, without growth.

Pure recurrence analysis (`Replayable`) lets us derive, from this property:
* free invariance (giving a `Loop`);
* vanishing of a doubled-block combination on smooth lab pulses.

By shift and additivity we go from doubled blocks to short slabs.
This yields the desired `Shade` (`Playback.shade`).

See `Playback.lean` for how to produce the property.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned

set_option autoImplicit false
@[expose] public section
noncomputable section

open Focus Aug Set Filter Pencil
open Aug renaming work_working → wk

variable {c : Source.Config} {j : Job c} {v : j.Venue}
  {K : Scale} {p : ℋ (Play c)} {w : ℋ ℂ} {ℓ : ℋ (Covector c)}

/-- A playback sequence. -/
def Replayable (K : Scale) (w : ℋ ℂ) (z : ℋ (ℕ → ℂ)) : Prop :=
  ∃ b : ℋ (ℕ → ℂ), Ev (b 0 = 0) ∧
    (∀ n : ℋ ℕ, K.Modt (b n)) ∧
    (∀ n : ℋ ℕ, K.Negl (w * b (n+1) - b n - z n))

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Past and clearance requirements on a lab field (not necessarily
periodic). -/
structure Clear (j : Job c) (f : ℋ (X 4 → E)) : Prop where
  past : Ev (∀ x : X 4, x 0 ≤ 0 → f x = 0)
  clear : ∃ d > 0, Ev (∀ x : X 4, dist x (j.base.ray (x 0)) ≤ d → f x = 0)

/-- Regularity requirements on a lab field. -/
structure Quiet (K : Scale) (f : ℋ (X 4 → E)) : Prop where
  smooth : Ev (COn ⊤ f univ)
  cost (x : ℋ (X 4)) : K.g.Sym ⊤ f x 1 1

end

namespace Tape

def seam (p : Play c) (n : ℕ) : ℝ := n * p.L

def read (p : Play c) (w : ℂ) (ℓ : Covector c) (f : Field)
    (y : ℕ → State c) (n : ℕ) :=
  w * ℓ (p.prop true (seam p n) (seam p (n+1)) (.ofForce f) (y n)) - ℓ (y n)

end Tape

open Pinned.Tape

/-- Playback identity. -/
def Playback (j : Job c) (K : Scale) (p : ℋ (Play c)) (w : ℋ ℂ) (ℓ : ℋ (Covector c)) : Prop :=
  ∀ (f : ℋ Field) (y : ℋ (ℕ → State c)),
    Clear j f → Quiet K f → (∀ n : ℋ ℕ, Test K (work c) (y n)) →
    Replayable K w (read p w ℓ f y)

/-! ## Resonance -/

namespace Replayable

variable {z z' : ℋ (ℕ → ℂ)}

theorem congr (h : Replayable K w z) (he : ∀ n : ℋ ℕ, Ev (z n = z' n)) : Replayable K w z' :=
  let ⟨b, hb, bd, hz⟩ := h
  ⟨b, hb, bd, fun n => (hz n).congr ((he n).mono fun e => congrArg (fun z => _ - z) e)⟩

theorem add (h : Replayable K w z) (h' : Replayable K w z') :
    Replayable K w (fun n => z n + z' n) := by
  obtain ⟨b, hb, bd, hz⟩ := h
  obtain ⟨b', hb', bd', hz'⟩ := h'
  refine ⟨fun n => b n + b' n, ?_, fun n => (bd n).add (bd' n), fun n =>
    ((hz n).add (hz' n)).congr ?_⟩
  · evt [hb, hb']
    rw [hb, hb', add_zero]
  · evt []
    rw [mul_add]; abel

theorem mul (h : Replayable K w z) {a : ℋ ℂ} (ha : K.Modt a) :
    Replayable K w (fun n => a * z n) := by
  obtain ⟨b, hb, bd, hz⟩ := h
  refine ⟨fun n => a * b n, ?_, fun n => ha.mul (bd n), fun n => (ha.mul_negl (hz n)).congr ?_⟩
  · evt [hb]; rw [hb, mul_zero]
  · apply Ev.all
    intro
    ring

private theorem double (h : Replayable K w z) (hw : K.Modt w) :
    Replayable K (w ^ 2) (fun n => z (2*n) + w * z (2*n+1)) := by
  obtain ⟨b, hb, bd, hz⟩ := h
  refine ⟨fun n => b (2*n), hb, fun n => bd _, fun n =>
    ((hz (2*n)).add (hw.mul_negl (hz (2*n+1)))).congr ?_⟩
  evt []
  rw [show 2 * (n+1) = 2*n+1+1 by omega]
  ring

/-- On the positive radius, 1 can't play back: real parts would grow
unboundedly (the recurrence and bound hold uniformly in the index). -/
private theorem impossible {r : ℋ ℝ} (hr : Ev (0 < r ∧ r ≤ 1)) :
    ¬ Replayable K r (fun _ => 1) := by
  rintro ⟨b, hb, bd, hz⟩
  obtain ⟨k, hk⟩ := Scale.Modt.uniform (f := b) (Sat.ev fun _ : ℕ => True)
    (fun n _ => bd n)
  have up : Ev (∀ n, ‖b n‖ ≤ K.val ^ k) := Ev.forall_iff.mpr fun n => hk n (Ev.all trivial)
  have lo : Ev (∀ n, ‖(r : ℂ) * b (n+1) - b n - 1‖ < 1 / 2) :=
    Ev.forall_iff.mpr fun n =>
      (hz n).cv.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < 1 / 2 by norm_num))
  obtain ⟨_, ⟨⟨hr, hb⟩, up⟩, lo⟩ := (((hr.and hb).and up).and lo).exists
  have grow (n : ℕ) : n / 2 ≤ (b n).re := by
    induction n with
    | zero => simp [hb]
    | succ n ih =>
      have h := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt (lo n)) |>.1
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im] at h
      apply le_of_mul_le_mul_left _ hr.1
      have hh := mul_le_of_le_one_left (show 0 ≤ ((n : ℝ)+1)/2 by positivity) hr.2
      push_cast
      linarith only [hh, h, ih]
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * K.val ^ k)
  linarith only [hn, (grow n).trans ((Complex.re_le_norm _).trans (up n))]

/-- A non-negligible note can't play back at *every* frequency:
untwist the phase that hits the positive radius. -/
private theorem resonate {s : ℋ ℂ} (hw : Ev (w ≠ 0 ∧ ‖w‖ ≤ 1))
    (h : ∀ q : ℋ ℂ, Ev (‖q‖ = 1) → Replayable K w (fun n => q ^ n * s)) : K.Negl s := by
  let q : ℋ ℂ := ‖w‖ / w
  have hq : Ev (‖q‖ = 1) := by
    evt [hw]
    simp [q, hw.1]
  obtain ⟨b, hb, bd, hz⟩ := h q hq
  have hs : Replayable K (Complex.ofReal ‖w‖) (fun _ => s) := by
    have m (n : ℋ ℕ) : K.Modt ((q ^ n)⁻¹) := by
      apply (K.const_bd (1 : ℝ)).modt.mono_norm
      evt [hq]
      simp [hq]
    refine ⟨fun n => (q ^ n)⁻¹ * b n, ?_, fun n => (m n).mul (bd n), fun n =>
      ((m n).mul_negl (hz n)).congr ?_⟩
    · evt [hb]
      rw [hb, mul_zero]
    · evt [hw, hq]
      have e : (‖w‖ : ℂ) = q * w := (div_mul_cancel₀ _ hw.1).symm
      have nq : q ≠ 0 := norm_ne_zero_iff.mp (by rw [hq]; norm_num)
      rw [e, pow_succ]
      field_simp
  by_contra hn
  obtain ⟨_, lo⟩ := Scale.not_negl_iff.mp hn
  exact impossible (K := K) (hw.mono fun h => ⟨norm_pos_iff.mpr h.1, h.2⟩)
    ((hs.mul lo.inv.modt).congr fun _ => lo.ne_zero.mono inv_mul_cancel₀)

end Replayable

/-! ## Forcing basics -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : ℋ (X 4 → E)} {g : ℋ (X 4 → F)}

theorem Clear.zero : Clear j (0 : ℋ (X 4 → E)) :=
  ⟨Ev.all fun _ _ => rfl, 1, one_pos, Ev.all fun _ _ => rfl⟩

theorem Clear.map (h : Clear j f)
    (he : Ev (∀ x, f x = 0 → g x = 0)) : Clear j g :=
  let ⟨d, hd, hc⟩ := h.clear
  ⟨(h.past.and he).mono fun h _ hx => h.2 _ (h.1 _ hx), d, hd,
    (hc.and he).mono fun h _ hx => h.2 _ (h.1 _ hx)⟩

theorem Clear.prod (h : Clear j f) (h' : Clear j g) : Clear j (fun x => (f x, g x)) :=
  let ⟨a, ha, hc⟩ := h.clear
  let ⟨b, hb, hc'⟩ := h'.clear
  ⟨(h.past.and h'.past).mono fun h _ hx => Prod.ext (h.1 _ hx) (h.2 _ hx),
    min a b, lt_min ha hb, (hc.and hc').mono fun h _ hx =>
      Prod.ext (h.1 _ (le_min_iff.mp hx).1) (h.2 _ (le_min_iff.mp hx).2)⟩

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

theorem Quiet.zero : Quiet K (0 : ℋ (X 4 → E)) :=
  ⟨Ev.all fun _ _ => contDiffAt_const, fun _ => Gauge.Sym.const .zero⟩

theorem Quiet.clm (h : Quiet K f) (L : E →L[ℝ] F) : Quiet K (fun x => L (f x)) :=
  ⟨h.smooth.mono fun h x hx => L.contDiff.comp_contDiffAt _ (h x hx),
    fun x => (h.cost x).clm L⟩

theorem Quiet.prod (h : Quiet K f) (h' : Quiet K g) : Quiet K (fun x => (f x, g x)) :=
  ⟨(h.smooth.and h'.smooth).mono fun h x hx => (h.1 x hx).prodMk (h.2 x hx),
    fun x => (h.cost x).prodMk (h'.cost x)⟩

theorem Quiet.limit (h : Quiet K f) (k : ℕ) : Ev (CBd k f K.val) := by
  evt [cb_sym (k := k) (fun x => (h.cost x).lower le_top) (Ev.all zero_le_one)] with h
  rwa [mul_one] at h

theorem Quiet.mod (h : Quiet K f) (k : ℕ) : Tail.CMod K k f :=
  ⟨K.val, K.val_mag.bd.modt, h.limit k⟩

end

theorem Quiet.admits {f : ℋ Field} (h : Quiet K f) (p : ℋ (Play c)) :
    Ev (p.AdmitsC (work c) (.ofForce f)) :=
  (h.limit _).mono fun h => force_admits p h

namespace Tape
variable {q : Play c}

theorem seam_step (n : ℕ) : seam q (n+1) = seam q n + q.L := by
  simp [seam, add_mul]

theorem short (h : 0 < q.L) (n : ℕ) : Short q.L (seam q n) (seam q (n+1)) := by
  rw [seam_step]
  exact ⟨le_add_of_nonneg_right h.le, le_rfl⟩

end Tape

/-! ## Free invariance -/

/-- Use arbitrary phased repetitions of a seam state for resonance. -/
theorem Playback.loop [c.Ready] (play : Playback j K p w ℓ) (d : Seed v K p w ℓ) :
    ∃ Λ, Loop v K p w ℓ Λ := by
  apply d.loop
  intro y hy
  refine Replayable.resonate d.disk fun q hq => ?_
  have t (n : ℋ ℕ) := hy.smul (b := q ^ n) ((K.const_bd 1).modt.mono_norm (by
    evt [hq]
    simp [hq]))
  apply (play 0 (fun n => q ^ n • y) .zero .zero t).congr
  intro n
  evt [hy.has, d.host] with hy hp
  let z := q ^ n
  have ht : Short p.L 0 p.L := ⟨hp.stage.pos.le, (zero_add _).ge⟩
  have sh := free_shift hp ht (hy.smul z) n
  rw [zero_add, Int.cast_natCast, add_comm p.L] at sh
  rw [Tape.read, seam_step]
  change w * ℓ (p.freeProp _ _ (z • y)) - _ = _
  rw [seam, sh]
  have e : p.freeProp 0 p.L (z • y) = z • p.freeProp 0 p.L y := by
    simpa only [Play.freeProp, smul_zero, zero_smul] using hp.prop_smul wk ht.window ht.1 .zero hy z
  rw [e, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-! ## Acceleration cancellation across two blocks -/

namespace Tape

/-- Response to pure acceleration. -/
private def out (p : Play c) (a b : ℝ) (f : Field) :=
  p.prop true a b (.ofForce f) 0

section
variable [c.Ready] {p : Play c} (hp : p.Host) {a b : ℝ} (hab : Short p.L a b)
include hp hab

private theorem out_congr {f g : Field} (hf : p.AdmitsC (work c) (.ofForce f))
    (hg : p.AdmitsC (work c) (.ofForce g)) (he : ∀ x : X 4, x 0 ∈ Icc a b → f x = g x) :
    out p a b f = out p a b g := by
  rcases hab.1.eq_or_lt with rfl | lt
  · simp [out, Play.prop]
  have h0 : (0 : State c).Has (work c) := (Aug.level c).has_zero _
  obtain ⟨hx, hi, _⟩ := hp.response wk hab.window lt hf h0
  have hx' := hx.change_feed (v := .ofForce g) rfl fun x hx =>
    he x (by obtain ⟨y, hy, rfl⟩ := hx; exact hy.2)
  have hb := hp.holdsC wk hab.window lt hf h0 hx hi (right_mem_Icc.mpr hab.1)
  exact hb.unique hp.stage five_work
    (hp.holdsC wk hab.window lt hg h0 hx' hi (right_mem_Icc.mpr hab.1))

private theorem out_shift {f : Field} (hf : p.AdmitsC (work c) (.ofForce f)) (n : ℤ) :
    out p (a + n*p.L) (b + n*p.L) f = out p a b (ER.shift (n*p.L) f) :=
  hp.prop_shift wk hab.window hab.1 hf ((Aug.level c).has_zero _) rfl n

omit [c.Ready] hp hab in
private theorem force_smul (z : ℂ) (f : Field) :
    z • Feed.ofForce f = Feed.ofForce (z • f) := by
  simp [Feed.ofForce, Prod.smul_mk]

private theorem echo_out {f g : Field} (hf : p.AdmitsC (work c) (.ofForce f))
    (hg : p.AdmitsC (work c) (.ofForce g)) (n : ℤ) (z : ℂ)
    (he : ∀ x : X 4, x 0 ∈ Icc a b → ER.shift (n*p.L) f x = z • g x) :
    out p (a + n*p.L) (b + n*p.L) f = z • out p a b g := by
  rw [out_shift hp hab hf]
  have hm := hg.smul z
  rw [force_smul] at hm
  rw [out_congr (f := ER.shift _ f) hp hab (hf.shift _) hm he]
  simpa only [out, smul_zero, force_smul] using
    hp.prop_smul wk hab.window hab.1 hg ((Aug.level c).has_zero _) z

private theorem out_dead {f : Field} (hf : p.AdmitsC (work c) (.ofForce f))
    (he : ∀ x : X 4, x 0 ∈ Icc a b → f x = 0) :
    out p a b f = 0 := by
  rw [out_congr hp hab hf (g := 0) (show p.AdmitsC (work c) 0 from .zero) he]
  obtain ⟨_, h⟩ := hp.prop_op wk hab.window hab.1
  exact h.zero

end

private theorem pair_read [c.Ready] {p : Play c} (hp : p.Host)
    (w : ℂ) (ℓ : Covector c) {f g : Field}
    (hf : p.AdmitsC (work c) (.ofForce f))
    (hg : p.AdmitsC (work c) (.ofForce g)) (n : ℕ) (z : ℂ)
    (he : ∀ x : X 4, x 0 ∈ Icc 0 (2*p.L) →
      ER.shift (n * (2*p.L)) f x = z • g x) :
    read p w ℓ f 0 (2*n) + w * read p w ℓ f 0 (2*n+1) =
      z * (w * ℓ (out p 0 p.L g) + w ^ 2 * ℓ (out p p.L (2*p.L) g)) := by
  let t : ℤ := ↑(2*n)
  have tz : (t : ℝ) = ((2*n : ℕ) : ℝ) := by unfold t; push_cast; rfl
  have te : t * p.L = n * (2*p.L) := by rw [tz]; push_cast; ring
  rw [← te] at he
  have pos := hp.stage.pos
  have h₁ : Short p.L 0 p.L := ⟨pos.le, by simp⟩
  have h₂ : Short p.L p.L (2*p.L) := by constructor <;> linarith only [pos]
  have h₃ := echo_out hp h₁ hf hg t z (fun x hx => he x ⟨hx.1, hx.2.trans h₂.1⟩)
  have h₄ := echo_out hp h₂ hf hg t z (fun x hx => he x ⟨pos.le.trans hx.1, hx.2⟩)
  simp only [Tape.read, Pi.zero_apply, map_zero, sub_zero, seam_step]
  rw [zero_add] at h₃
  rw [← out, ← out, seam, ← tz,
      show t * p.L + p.L + p.L = 2*p.L + t*p.L by ring, add_comm _ p.L,
      h₃, h₄, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

end Tape

variable [c.Ready]

/-- Cancellation for a pulse that can be repeated on double blocks
with arbitrary phase. -/
private theorem Playback.pair (play : Playback j K p w ℓ) (d : Seed v K p w ℓ)
    {g : ℋ Field} (hg : Quiet K g)
    (pulse : ∀ q : ℋ ℂ, Ev (‖q‖ = 1) → ∃ f : ℋ Field,
      Clear j f ∧ Quiet K f ∧
      Ev (∀ (n : ℕ) (x : X 4), x 0 ∈ Icc 0 (2*j.root.L) →
        ER.shift (n * (2*j.root.L)) f x = q ^ n • g x)) :
    K.Negl (w * ℓ (out p 0 j.root.L g) + w ^ 2 * ℓ (out p j.root.L (2*j.root.L) g)) := by
  refine Replayable.resonate (w := w ^ 2) ?_ fun q hq => ?_
  · evt [d.disk] with hw
    exact ⟨pow_ne_zero _ hw.1, by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hw.2⟩
  obtain ⟨f, hc, hf, he⟩ := pulse q hq
  apply ((play f 0 hc hf fun _ => .zero).double d.weight).congr
  intro n
  evt [hf.admits p, hg.admits p, d.host, d.follows, he] with hf hg hp h he
  rw [← h] at he ⊢
  exact pair_read hp _ _ hf hg _ _ (he n)

/-! ## Tiling future forcing -/

namespace Tape
open Topology

section Tiling
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def stitch (L : ℝ) (F : ℕ → X 4 → E) (x : X 4) :=
  if 0 ≤ x 0 then F ⌊x 0 / L⌋₊ x else 0

def tile (L : ℝ) (n : ℕ) := Icc (n * L) ((n+1) * L)

/-- Permits stitching on the future slabs with zero past:
vanish in neighborhoods of both seams. -/
structure Hemmed (L : ℝ) (F : ℕ → X 4 → E) : Prop where
  pos : 0 < L
  zero (n : ℕ) (x : X 4) : x 0 = n * L ∨ x 0 = (n+1) * L → F n =ᶠ[𝓝 x] 0
  reg (n : ℕ) (x : X 4) : x 0 ∈ tile L n → CAt ⊤ (F n) x

namespace Hemmed
variable {L : ℝ} {F : ℕ → X 4 → E} (h : Hemmed L F)
include h

theorem floor_mem {t : ℝ} (ht : 0 ≤ t) : t ∈ tile L ⌊t/L⌋₊ :=
  ⟨(le_div_iff₀ h.pos).mp (Nat.floor_le (div_nonneg ht h.pos.le)),
    ((div_lt_iff₀ h.pos).mp (Nat.lt_floor_add_one _)).le⟩

theorem seam_zero {x : X 4} {m : ℕ} (hx : x 0 = m * L) :
    stitch L F =ᶠ[𝓝 x] 0 := by
  have left : x 0 = (m-1 : ℕ) * L ∨ x 0 = ((m-1 : ℕ)+1) * L := by
    rw [hx]; cases m <;> simp
  have near : x 0 / L ∈ Ioo ((m : ℝ)-1) (m+1) := by
    rw [hx, mul_div_cancel_right₀ _ h.pos.ne']
    simp
  filter_upwards [h.zero m x (.inl hx), h.zero _ x left,
      ((continuous_apply 0).continuousAt.div_const L).eventually (Ioo_mem_nhds near.1 near.2)]
    with y h₁ h₂ hy
  unfold stitch
  split
  · rename_i hp
    have lo : m ≤ ⌊y 0 / L⌋₊ + 1 := by
      rw [← Nat.floor_add_one (div_nonneg hp h.pos.le)]
      exact Nat.le_floor (sub_le_iff_le_add.mp hy.1.le)
    have hi : ⌊y 0 / L⌋₊ < m+1 := by
      exact_mod_cast lt_of_le_of_lt (Nat.floor_le (div_nonneg hp h.pos.le)) hy.2
    rcases show ⌊y 0 / L⌋₊ = m ∨ ⌊y 0 / L⌋₊ = m-1 by omega with e | e
    · rw [e]; exact h₁
    · rw [e]; exact h₂
  · rfl

theorem past {x : X 4} (hx : x 0 ≤ 0) : stitch L F =ᶠ[𝓝 x] 0 := by
  rcases hx.eq_or_lt with e | e
  · exact h.seam_zero (m := 0) (by rw [e]; simp)
  filter_upwards [(continuous_apply 0).continuousAt.eventually (gt_mem_nhds e)] with y hy
  rw [stitch, ite_eq_right (not_le.mpr hy)]
  rfl

theorem matching {x : X 4} {n : ℕ} (hx : x 0 ∈ tile L n) :
    stitch L F =ᶠ[𝓝 x] F n := by
  rcases hx.1.eq_or_lt with e | l
  · exact (h.seam_zero e.symm).trans (h.zero _ _ (.inl e.symm)).symm
  rcases hx.2.eq_or_lt with e | r
  · exact (h.seam_zero (m := n+1) (by rw [e]; push_cast; rfl)).trans (h.zero _ _ (.inr e)).symm
  filter_upwards [(continuous_apply 0).continuousAt.eventually (Ioo_mem_nhds l r)] with y hy
  have hp := le_of_lt (lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) h.pos.le) hy.1)
  rw [stitch, ite_eq_left hp, Nat.floor_eq_on_Ico _ _ ⟨(le_div_iff₀ h.pos).mpr hy.1.le,
    (div_lt_iff₀ h.pos).mpr hy.2⟩]

theorem smooth : COn ⊤ (stitch L F) univ := by
  intro x _
  rcases le_total (x 0) 0 with hx | hx
  · exact contDiffAt_const.congr_of_eventuallyEq (h.past hx)
  have hm := h.floor_mem hx
  exact (h.reg _ _ hm).congr_of_eventuallyEq (h.matching hm)

end Hemmed

theorem stitch_sym {L : ℋ ℝ} {F : ℋ (ℕ → X 4 → E)}
    (h : Ev (Hemmed L F)) {a : ℋ ℝ} (x : ℋ (X 4))
    (hf : ∀ n : ℋ ℕ, Ev (x 0 ∈ tile L n) → K.g.Sym ⊤ (F n) x 1 a) :
    K.g.Sym ⊤ (stitch L F) x 1 a := by
  by_cases hx : Ev (x 0 ≤ 0)
  · have z : K.g.Sym ⊤ (fun _ => (0 : E)) x 1 a := Gauge.Sym.const .zero
    exact z.congr ((h.and hx).mono fun e => e.1.past e.2)
  have hm := (h.and (Ev.not_iff.mpr hx)).mono fun e =>
    e.1.floor_mem (not_le.mp e.2).le
  exact (hf _ hm).congr ((h.and hm).mono fun e => e.1.matching e.2)

end Tiling

private theorem smooth_shift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : X 4 → E} (hg : COn ⊤ g univ) (a : ℝ) :
    COn ⊤ (ER.shift a g) univ :=
  fun x _ => (hg _ trivial).comp x (contDiffAt_id.add contDiffAt_const)

private theorem shift_quiet {g : ℋ Field} (hg : Quiet K g) (a : ℋ ℝ) :
    Quiet K (ER.shift a g) :=
  ⟨hg.smooth.mono fun h => smooth_shift h a, fun _ => (hg.cost _).translate⟩

variable (d : World v K p)
include d

private theorem ray_gap (m : ℤ) (x : X 4) :
    dist (x + X.cons (m*j.root.L) 0)
      (j.base.ray ((x + X.cons (m*j.root.L) 0 : X 4) 0)) = dist x (j.base.ray (x 0)) := by
  change dist (x + X.cons (m*j.base.L) 0) (j.base.ray (x 0 + m*j.base.L)) = _
  have host : j.base.Host := d.deck.host
  rw [host.solves.charts.ray_shift, dist_add_right]

/-- Make arbitrary phased repetitions by stitching. -/
private theorem repeat_pair {g : ℋ Field} (hg : Quiet K g)
    (hend : Ev (∀ x ∈ tsupport g, x 0 ∈ Ioo 0 (2*j.root.L)))
    (hclear : ∃ r > 0, Ev (∀ x, dist x (j.base.ray (x 0)) ≤ r → g x = 0))
    (q : ℋ ℂ) (hq : Ev (‖q‖ = 1)) :
    ∃ f : ℋ Field, Clear j f ∧ Quiet K f ∧
      Ev (∀ (n : ℕ) (x : X 4), x 0 ∈ Icc 0 (2*j.root.L) →
        ER.shift (n * (2*j.root.L)) f x = q ^ n • g x) := by
  let L := 2*j.root.L
  let F : ℋ (ℕ → Field) := fun n => q ^ n • ER.shift (-(n * L)) g
  have h : Ev (Hemmed L F) := by
    evt [hg.smooth, hend] with hg hend
    refine ⟨mul_pos (by norm_num) d.positive, ?_, fun n x _ =>
      contDiffAt_const.smul (smooth_shift hg _ x trivial)⟩
    intro n x e
    have he : x + X.cons (-(n*L)) 0 ∉ tsupport g := by
      intro hs
      have ht : x 0 + -(n*L) ∈ Ioo 0 L := hend _ hs
      rcases e with e | e <;> linarith only [e, ht.1, ht.2]
    filter_upwards [(continuousAt_id.add continuousAt_const).eventually
      (notMem_tsupport_iff_eventuallyEq.mp he)] with y hy
    change g (y + _) = 0 at hy
    change q ^ n • g (y + _) = 0
    rw [hy, smul_zero]
  obtain ⟨r, hr, hc⟩ := hclear
  refine ⟨stitch L F,
    ⟨h.mono fun h _ hx => (h.past hx).self_of_nhds, r, hr, ?_⟩,
    ⟨h.mono Hemmed.smooth, ?_⟩, ?_⟩
  · evt [hc]
    intro x hx
    have fx (n : ℕ) : F n x = 0 := by
      change q ^ n • g (x + X.cons (-(n*L)) 0) = 0
      rw [show -(n*L) = ((-(n*2) : ℤ) : ℝ) * j.root.L by unfold L; push_cast; ring,
        hc _ (by rw [ray_gap d]; exact hx), smul_zero]
    simp only [stitch, fx, ite_self]
  · refine fun x => stitch_sym h x fun n _ => ?_
    have hq' : K.g.Dom (q ^ n) 1 := .of_le (by
      evt [hq]; simp [hq])
    simpa only [mul_one] using! (Gauge.Sym.const hq').smul
      ((shift_quiet hg (-(n * L))).cost x)

  · evt [h]
    intro n x hx
    let v : X 4 := X.cons (n * L) 0
    have ht : (x + v) 0 ∈ tile L n := by
      change x 0 + n * L ∈ tile L n
      change x 0 ∈ Icc 0 L at hx
      constructor <;> linarith only [hx.1, hx.2]
    change stitch L F (x + v) = _
    rw [(h.matching ht).self_of_nhds]
    have e : X.cons (-(n * L)) 0 = -v := by simpa using! X.cons_neg (n * L) (0 : X 3)
    change q ^ n • g (x + v + X.cons (-(n * L)) 0) = _
    rw [e, add_neg_cancel_right]

end Tape

/-! ## Smooth pulse testing -/

namespace Loop

variable {Λ : ℋ (ℝ → Covector c)} (d : Loop v K p w ℓ Λ)
    {f : ℋ Field} (hf : Quiet K f)
include d hf

local notation "L" => (j.root.L)

/-- Like `Shade.listen` before packaging a valid shade, testing a
lab pulse instead of the aligned pulse. -/
private def listen (p : Play c) (Λ : ℝ → Covector c) (f : Field) (a b : ℝ) :=
  Λ b (out p a b f)

local notation "I" => (listen p Λ f)

variable {a b t : ℝ}

private theorem test (hab : Short L a b) : Test K (work c) (out p a b f) := by
  apply d.prop_lab wk (hf.mod _) Test.zero _ (Ev.all hab.1)
  evt [d.follows] with e
  exact Short.window (by rw [e]; exact hab)

private theorem dead (hab : Short L a b)
    (he : Ev (∀ x : X 4, x 0 ∈ Icc a b → f x = 0)) :
    K.Negl (I a b) := by
  apply Scale.Negl.zero.congr
  evt [hf.admits p, d.host, d.follows, he] with hf hp e he
  rw [listen, out_dead hp (by rw [e]; exact hab) hf he, map_zero]

/-- Additivity on short intervals. -/
private theorem split (hab : Short L a b) (ht : t ∈ Icc a b) :
    K.Negl (I a b - I a t - I t b) := by
  have ht' : Short L a t := ⟨ht.1, ht.2.trans hab.2⟩
  have hm : Ev (Short p.L t b) := by
    evt [d.follows] with e
    rw [e]
    exact ⟨ht.2, by linarith only [hab.2, ht.1]⟩
  have hy := d.test hf ht'
  apply (d.move (.const _) hm hy).congr
  evt [hy.has, hf.admits p, d.host, d.follows, hm] with hy hf hp e hm
  have w := (show Short p.L a b by rw [e]; exact hab).window (p := p)
  unfold listen out
  unfold out at hy
  rw [← hp.prop_comp wk w hab.1 hf ((Aug.level c).has_zero _) rfl ht,
    hp.prop_split wk hm.window ht.2 hf hy, map_add, Play.freeProp]
  abel

private theorem seam (hab : Short L a b) (n : ℤ) (hb : b = n * L) :
    Ev (I a b = w ^ n * ℓ (out p a b f)) := by
  evt [(d.test hf hab).has, d.zero, d.pull, d.follows] with hy hz hp e
  have shift := hp.shift 0 n
  rw [zero_add, e, ← hb] at shift
  rw [listen, shift, LinearMap.smul_apply, hz _ hy, smul_eq_mul]

/-- Cancel a pulse supported within [a,b] in the double block:
split listeners and use cancellation on the double block. -/
private theorem within (play : Playback j K p w ℓ)
    (hab : Short L a b) (ha : a ∈ Icc 0 L)
    (hs : Ev (∀ x ∈ tsupport f, x 0 ∈ Ioo a b))
    (hc : ∃ r > 0, Ev (∀ x, dist x (j.base.ray (x 0)) ≤ r → f x = 0)) :
    K.Negl (I a b) := by
  have hl : Short L 0 L := ⟨d.positive.le, (zero_add _).ge⟩
  have hr : Short L L (2*L) := by constructor <;> linarith only [d.positive]
  have hb : b ≤ 2*L := by linarith only [hab.2, ha.2]
  have he := repeat_pair d.toWorld hf
    (hs.mono fun h x hx => Ioo_subset_Ioo ha.1 hb (h x hx)) hc
  have pair : K.Negl (I 0 L + I L (2*L)) := by
    apply (play.pair d.toSeed hf he).congr
    evt [d.seam hf hl 1 (by simp), d.seam hf hr 2 (by norm_num)] with l r
    rw [l, r, zpow_one, zpow_ofNat]
  -- Split each block and split [a,t] two ways.
  let t := max L b
  have l : L ≤ t := le_max_left ..
  have r : b ≤ t := le_max_right ..
  have u : t ≤ 2*L := max_le hr.1 hb
  have ht : Short L a t := ⟨hab.1.trans r, max_le (by linarith only [ha.1]) hab.2⟩
  have p₁ := d.split hf hl ha
  have p₂ := d.split hf hr ⟨l, u⟩
  have p₃ := d.split hf ht ⟨ha.2, l⟩
  have p₄ := d.split hf ht ⟨hab.1, r⟩

  have d₁ : K.Negl (I 0 a) :=
    d.dead hf ⟨ha.1, (ha.2.trans hl.2)⟩
      (hs.mono fun h x hx => image_eq_zero_of_notMem_tsupport
        (fun hs => (h _ hs).1.not_ge hx.2))
  have after {x y} (h : Short L x y) (hx : b ≤ x) : K.Negl (I x y) :=
    d.dead hf h (hs.mono fun h z hz => image_eq_zero_of_notMem_tsupport
      (fun hs => (h _ hs).2.not_ge (hx.trans hz.1)))
  have d₂ := after ⟨r, ht.2.trans (add_le_add_left hab.1 _)⟩ le_rfl
  have d₃ := after ⟨u, by linarith only [l]⟩ r
  -- Cancel all other intervals.
  apply (((pair.sub (p₁.add p₂)).add (p₃.sub p₄)).sub ((d₁.add d₂).add d₃)).congr
  evt []
  abel

/-- Shift an arbitrary interval into the double block. -/
private theorem anywhere (play : Playback j K p w ℓ)
    (hab : Short L a b)
    (hs : Ev (∀ x ∈ tsupport f, x 0 ∈ Ioo a b))
    (hc : ∃ r > 0, Ev (∀ x, dist x (j.base.ray (x 0)) ≤ r → f x = 0)) :
    K.Negl (I a b) := by
  obtain ⟨m, hm⟩ := (existsUnique_sub_zsmul_mem_Ico d.positive a 0).exists
  rw [zsmul_eq_mul, zero_add] at hm
  have ht : Short L (a - m*L) (b - m*L) := by constructor <;> linarith only [hab.1, hab.2]
  have hh : K.Negl (listen p Λ (ER.shift (m*L) f) (a-m*L) (b-m*L)) := by
    refine d.within (shift_quiet hf _) play ht ⟨hm.1, hm.2.le⟩ ?_ ?_
    · evt [hs]
      intro x hx
      have h : x 0 + m*L ∈ Ioo a b := hs (x + X.cons (m*L) 0)
        (tsupport_comp_subset_preimage f (continuous_id.add continuous_const) hx)
      constructor <;> linarith only [h.1, h.2]
    · obtain ⟨r, hr, hc⟩ := hc
      exact ⟨r, hr, hc.mono fun h x hx => h _ (by rw [ray_gap d.toWorld]; exact hx)⟩
  apply ((d.power m).mul_negl hh).congr
  evt [hf.admits p, d.host, d.pull, d.follows] with hf hp h e
  have shift := out_shift hp (by rw [e]; exact ht) hf m
  have tick := h.shift (b - m*L) m
  rw [e, sub_add_cancel] at shift tick
  rw [sub_add_cancel] at shift
  rw [listen, listen, tick, shift, LinearMap.smul_apply, smul_eq_mul]

end Loop

/-- With an aligned pulse in a single monad, return to lab frame,
get the necessary gap and finish constructing the shade. -/
theorem Playback.shade (play : Playback j K p w ℓ) (seed : Seed v K p w ℓ) :
    ∃ D : Shade j K p, D.Valid v := by
  obtain ⟨Λ, d⟩ := play.loop seed
  refine ⟨_, d.valid ?_⟩
  intro a b x f hx ha hb hba smooth cost hs
  let g : ℋ Field := f ∘ p.psi
  have chart : j.base.Host := d.deck.host
  have hg : Quiet K g := by
    refine ⟨?_, fun y => (cost _).comp (d.full y).psi.fits_one⟩
    evt [smooth, d.smooth_psi] with hf hp
    exact fun y _ => (hf _ trivial).comp y (hp _ trivial)
  have cv (y : ℋ (X 4)) (hy : Ev (y ∈ tsupport g)) : Cv y (j.base.phi x) := by
    have ht : Cv (p.psi y) x := by
      apply hs
      evt [d.host, hy] with hp hy
      exact tsupport_comp_subset_preimage f hp.solves.charts.homeo.symm.continuous hy
    apply (d.cv_phi ht).val.congr'
    evt [d.host] with hp
    exact hp.solves.charts.phi_psi _
  let gap (y : X 4) := dist y (j.base.ray (y 0))
  have cont : Continuous gap :=
    continuous_id.dist ((continuous_iff_continuousAt.mpr fun _ =>
      (chart.solves.charts.ray_reg _).continuousAt).comp (continuous_apply _))
  have pos : 0 < gap (j.base.phi x) := by
    refine dist_pos.mpr fun h => hx.2 ?_
    have e : x = X.cons (x 0) Cyl.focus := chart.solves.charts.homeo.injective h
    conv_lhs => rw [e]
    rw [X.tail_cons]
    exact d.deck.nest.sturdy.choose_spec.center.symm
  obtain ⟨r, hr, hr'⟩ := exists_between pos
  have s : Ev (∀ y ∈ tsupport g, r < gap y) :=
    Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy =>
      (cont.tendsto _ |>.comp (cv y hy)).eventually (lt_mem_nhds hr')
  refine d.anywhere hg play ⟨(ha.trans hb).le, hba.le⟩ ?_
    ⟨r, hr, s.mono fun h _ hy => image_eq_zero_of_notMem_tsupport fun hs => (h _ hs).not_ge hy⟩
  refine Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => ?_
  have t : Cv (y 0) (x 0) := ((continuous_apply 0).tendsto (j.base.phi x)).comp (cv y hy)
  exact t.eventually (Ioo_mem_nhds ha hb)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned
