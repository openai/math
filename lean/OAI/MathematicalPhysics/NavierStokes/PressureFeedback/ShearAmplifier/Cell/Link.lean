module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Cell.Window
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Cell.FamilyPorts
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Cell.Amplification.SolvingContourEquation


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Flow
open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open scoped OAI.Analysis.AsymptoticField.MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.ShearAmplifier.Cell

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol Estimates Costs

section
variable [Scale]

/-! ## Analytic families of center flows -/

section
namespace Family

open Filter Topology

/-- Analytic dependence of the homogeneous flow on the disc parameter,
given small generator variation and a common multiplicative price for
propagation along segments. Price itself can be huge. -/
lemma disc_cflow
    {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E] [FiniteDimensional 𝓡 E]
    {E₀ : ℕ → Type} [Model E E₀] [ModelVectorSpace E E₀]
    {A : 𝓡 → 𝓡 → E → E} {a b : 𝓡} {r : ℝ} {w : 𝓡 → 𝓡 → ℝ}
    (stable : ∀ z, ‖z‖ < 1 → ∀ {i j}, uIcc i j ⊆ uIcc a b →
      LinStable (A z) i j (w i j))
    (mul : ∀ i j k, j ∈ uIcc i k → w i j * w j k = w i k)
    (short : ∀ t ∈ uIcc a b, ‖t - a‖ ≤ 1)
    (rate : r ∈ Ioo 0 1)
    (small : ∀ z, ‖z‖ < 1 → ∀ t ∈ uIcc a b, ∀ x, ‖A z t x - A 0 t x‖ ≤ r * ‖x‖)
    (step : ∀ t ∈ uIcc a b, ∀ {x}, Disc x → Disc (fun z => A z t (x z)))
    {v} (hv : Disc v) :
    Disc (fun z => cflow (A z) a b (v z)) := by
  have : IsUltrametricDist E := ModelVectorSpace.ultraDist
  have zero : ‖(0 : 𝓡)‖ < 1 := by simp
  have whole z hz := stable z hz (Subset.refl _)
  have base := whole 0 zero
  -- For each z, write variation of constants around the base generator:
  -- x = T x. Build Picard iterates y, staying slice-wise NI.
  let x z t := cflow (A z) a t (v z)
  let g z (u : 𝓡 → E) t := A z t (u t) - A 0 t (u t)
  let k z t u i := cflow (A 0) i t (g z u i)
  let T z u t := cflow (A 0) a t (v z) + intervalIntegral a t (k z t u)
  let y (n : ℕ) z := (T z)^[n] (fun _ => 0)
  have nx z hz : NearlyInternalOn (x z) (uIcc a b) := ((whole z hz).traj _).ni
  have ng z hz {u} (hu : NearlyInternalOn u (uIcc a b)) : NearlyInternalOn (g z u) (uIcc a b) :=
    ((whole z hz).ni.comp (NearlyInternalOn.id.prod hu) (fun _ ht => ⟨ht, trivial⟩)).sub
      (base.ni.comp (NearlyInternalOn.id.prod hu) (fun _ ht => ⟨ht, trivial⟩))
  have nk z hz {u t} (hu : NearlyInternalOn u (uIcc a b)) (ht : t ∈ uIcc a b) :
      NearlyInternalOn (k z t u) (uIcc a t) :=
    (base.left ht).niOn_cflow .id (.const _) ((ng z hz hu).mono (uIcc_subset_uIcc_left ht))
      (fun _ h => h) (fun _ _ => right_mem_uIcc)
  have iter n z : y (n + 1) z = T z (y n z) := Function.iterate_succ_apply' ..
  have ny n z (hz : ‖z‖ < 1) : NearlyInternalOn (y n z) (uIcc a b) := by
    induction n with
    | zero => exact NearlyInternalOn.const _
    | succ n ih =>
      rw [iter]
      exact (base.duhamel_traj (ng z hz ih) _).ni
  -- Each iteration preserves Disc (integral of analytic discs).
  have dy n : ∀ t ∈ uIcc a b, Disc (fun z => y n z t) := by
    induction n with
    | zero => exact fun _ _ => Disc.const 0
    | succ n ih =>
      intro t ht
      simp only [iter, T]
      have l := base.left ht
      refine (hv.map l.prop).add (Disc.ci ?_ (fun z hz => nk z hz (ny n z hz) ht))
      intro i hi
      have ib := uIcc_subset_uIcc_left ht hi
      have d : Disc (fun z => g z (y n z) i) := by
        refine (step i ib (ih i ib)).sub ?_
        obtain ⟨L, hL⟩ := base.linear i ib
        rw [hL]
        exact (ih i ib).map L
      exact d.map (l.right hi).prop
  -- Pointwise convergence suffices for the Disc limit theorem.
  -- Variation-of-constants plus weight multiplicativity gives it
  -- directly: improve the induction bound for error by a factor r.
  refine Disc.of_tendsto (l := atTop) (fun n => dy n b right_mem_uIcc) fun z hz => ?_
  have fixed t (ht : t ∈ uIcc a b) : x z t = T z (x z) t := by
    have tr : CTraj (A z) (x z) (uIcc a t) := ((whole z hz).left ht).traj _
    have d := (base.left ht).duhamel tr.ni (f := g z (x z))
      (fun i hi => by simpa [g] using tr.deriv i hi)
    rw [show x z a = v z from cflow_self] at d
    exact d
  have err n : ∀ t ∈ uIcc a b, ‖y n z t - x z t‖ ≤ r ^ n * (w a t * ‖v z‖) := by
    induction n with
    | zero =>
      intro t ht
      simpa [y, x] using (stable z hz (uIcc_subset_uIcc_left ht)).cflow_bound (v z)
    | succ n ih =>
      intro t ht
      have s := uIcc_subset_uIcc_left ht
      have d := (nk z hz (ny n z hz) ht).hasCI.sub (nk z hz (nx z hz) ht).hasCI
      rw [fixed t ht, iter]
      unfold T
      rw [add_sub_add_left_eq_sub]
      have zero_le : 0 ≤ r ^ (n + 1) * (w a t * ‖v z‖) :=
        mul_nonneg (pow_nonneg rate.1.le _) (mul_nonneg (stable z hz s).nonneg (norm_nonneg _))
      refine (d.bound ?_).trans (mul_le_of_le_one_left zero_le (short t ht))
      intro i hi
      have ib := s hi
      have l := stable 0 zero ((uIcc_subset_uIcc_right hi).trans s)
      let b' := y n z i - x z i
      have sub : g z (y n z) i - g z (x z) i = A z i b' - A 0 i b' := by
        obtain ⟨_, m⟩ := base.linear _ ib
        obtain ⟨_, m'⟩ := (whole z hz).linear _ ib
        simp only [g, b', m, m', map_sub]; abel
      simp only [k]
      rw [← l.cflow_sub, sub]
      refine (l.cflow_bound _).trans ?_
      have e : ‖b'‖ ≤ _ := ih i ib
      rw [pow_succ]
      trop [e, rate.1, pow_pos rate.1 n, l.nonneg, mul a i t hi,
        (stable z hz (uIcc_subset_uIcc_left ib)).nonneg, small z hz i ib b']
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => err n b right_mem_uIcc) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one rate.1.le rate.2).mul_const (w a b * ‖v z‖)

end Family

/-! ## Comparing central generators -/

variable [cfg : Params] {n : ℕ}

lemma tone_eq (f n) : tone f n = (f, (1 : 𝓡), (n : 𝓡), (n : 𝓡)) :=
  congrArg (fun e => (f, (1 : 𝓡), (n : 𝓡), e))
    (mul_div_cancel_right₀ _ mu_pos.ne')

variable [Separated cfg]

open Amplification

lemma Run.tone_ok {w f s} (r : Run w (full f) s) (hn : 1 ≤ n) :
    (tone f n).OK :=
  (valid_probe r hn).tone

open Tone (Nearby)

open Family

open scoped DiffRules in
lemma Tempered.nearby {f f' s s'} (h : Tempered f f') (hf : f.OK) (hs : LateOK s)
    (like : Sharp.Likes s s' (cap 749)⁻¹)
    (time : ‖s'.T - s.T‖ ≤ ‖B‖ ^ 2 / cap 749) :
    Nearby (tone f n) s (tone f' n) s' := by
  obtain ⟨-, r, j, -⟩ := h.control hf
  have m := IsUltrametricDist.norm_natCast_le_one 𝓡 n
  simp only [Nearby, Tone.amp, Tone.phase, Tone.k,
    ShearAmplifier.height, tone_eq, Tone.f, Tone.eff, Tone.χ,
    mul_one, one_mul, ← max_le_iff]
  trop [h.height, h.lens, like.D, like.r, like.eta, m, time, j, hf.norm, hs.norm, r]

omit [Separated cfg] in
lemma disc_off {k : 𝓡 → 𝓡} (d : Disc k) (hk : 0 ≤ k 0)
    (sm : ∀ z, ‖z‖ < 1 → ‖k z - k 0‖ < 1) :
    Disc (fun z => off (k z)) := by
  refine (Disc.const _).mul (disc_cexp ((Disc.const _).sub d)
    (DiffRules.exp_one_ok.mono (sub_le_self _ hk)) (fun z hz => ?_))
  rw [sub_sub_sub_cancel_left, norm_sub_rev]
  exact sm z hz

namespace View.Look

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
variable {w : View X} {l : Scan X} {f : X → Focus} {s : X → Path}
variable (h : w.Look l f s)
include h

lemma observe {r : 𝓡 → Row} (hr : ∀ z, ‖z‖ < 1 → Loop (r z)) (dr : Sifts l.dirs r) :
    Disc (fun z => (full (f (l.point z))).Z 0 (r z)) := by
  have both (i) : Disc (fun z => (full (f (l.point z))).mean i (Tip 0 (r z) i)) := by
    refine Disc.ci ?_ (fun z hz => ((full _).Z_spec (hr z hz).ni 0 i).integral.ni)
    intro y _
    have d : Disc (fun z => r z y) := by simpa using dr y 0 h.zero
    simp only [tip_zero, ← Algebra.smul_def]
    exact (h.soft.bump y i).smul ((Disc.const _).smul d)
  exact (both _).prodMk (both _)

lemma spread {x} (dx : Disc x) : Sifts l.dirs (fun z => (full (f (l.point z))).spread (x z)) := by
  intro y v hv
  simp only [Pulse.spread, div_eq_mul_inv, ← Algebra.smul_def]
  have m := h.soft.mask y (h.dirs v hv)
  exact ((m _).smul (dx.fst.mul (.const _))).add ((m _).smul (dx.snd.mul (.const _)))

variable {t : 𝓡}

omit [Separated cfg] in
lemma focus_ok : (f (l.point 0)).OK := (h.run _ h.center).pulse.focus

lemma temper_height z (hz : ‖z‖ < 1) :
    ‖(f (l.point z)).r‖ = ‖(f (l.point 0)).r‖ :=
  ((h.temper z hz).control h.focus_ok).2.1

lemma inv_height : Disc (fun z => (f (l.point z)).r⁻¹) :=
  h.focus.fst.snd.inv_of_norm_le fun z hz => (h.temper_height z hz).le

lemma near (n) (ht : t ∈ w.late) {z} (hz : ‖z‖ < 1) :
    Nearby (tone (f (l.point 0)) n) (s (l.point 0) t)
      (tone (f (l.point z)) n) (s (l.point z) t) :=
  let k := h.close t (h.late ht) z hz
  (h.temper z hz).nearby h.focus_ok ((h.run _ h.center).focus.late t ht) (k.2.2 ht) k.2.1

lemma phase (n) (ht : t ∈ w.late) :
    Disc (fun z => wave ((tone (f (l.point z)) n).phase (s (l.point z) t))) := by
  refine Disc.wave ?_ (fun _ hz => (h.near n ht hz).2.1.trans (by trop []))
  simp only [Tone.phase, div_eq_mul_inv]
  have k := h.late ht
  exact ((Disc.const _).mul h.inv_height).mul ((h.clear h.basic.eta k).add
    ((((Disc.const 1).mul h.soft.burst).sub h.focus.snd.snd).mul (h.clear h.basic.T k)))

lemma gen (hn : 1 ≤ n) (ht : t ∈ w.late) {x} (dx : Disc x) :
    Disc (fun z => (tone (f (l.point z)) n).gen (s (l.point z)) 0 t (x z)) := by
  let d z := tone (f (l.point z)) n
  let r z := s (l.point z) t
  have amp : Disc (fun z => (d z).amp (r z)) := by
    simp only [Tone.amp, div_eq_mul_inv]
    exact (((h.clear h.basic.axis (h.late ht)).mul (.const 1)).mul h.soft.burst).mul (.const _)
  have offd : Disc (fun z => off ((d z).k (r z))) := by
    refine disc_off ?_ (((h.run _ h.center).tone_ok hn).k_pos ((h.run _ h.center).pos _ ht.1)).le
      (fun _ hz => (h.near n ht hz).2.2.trans_lt (by trop []))
    simp only [Tone.k, height, div_eq_mul_inv]
    exact (Disc.const _).mul ((h.clear h.r (h.late ht)).mul h.inv_height)
  have pos := h.phase n ht
  have neg := pos.star
  simp only [star_wave] at neg
  have m : Disc (fun z => (d z).H (r z) (x z)) :=
    amp.smul ((((Disc.const _).smul dx.fst).sub (offd.smul (neg.mul dx.snd))).prodMk
      ((offd.smul (pos.mul dx.fst)).sub ((Disc.const _).smul dx.snd)))
  simp only [Tone.gen, Pi.zero_apply, zero_smul, sub_zero]
  exact (Disc.const (-cI)).smul m

lemma gen_small (hn : 1 ≤ n) (ht : t ∈ w.late) {z} (hz : ‖z‖ < 1) (x) :
    ‖(tone (f (l.point z)) n).gen (s (l.point z)) 0 t x -
      (tone (f (l.point 0)) n).gen (s (l.point 0)) 0 t x‖ ≤ (cap 730)⁻¹ * ‖x‖ := by
  have i := h.runs z hz
  have j := h.run _ h.center
  exact (h.near n ht hz).gen_small (j.tone_ok hn) (i.tone_ok hn)
    (j.focus.late t ht) (i.focus.late t ht) 0 x

omit [Separated cfg] in
lemma cost (n) {z} (hz : ‖z‖ < 1) :
    (tone (f (l.point z)) n).cost = (tone (f (l.point 0)) n).cost := by
  funext a b
  simp only [Tone.cost, Tone.boost, tone_eq, Tone.f, h.time z hz]
  rfl

/-- Late-season center propagators preserve discs. -/
lemma flow (hn : 1 ≤ n)
    {u t : 𝓡} (e : uIcc u t ⊆ w.late) {x} (dx : Disc x) :
    Disc (fun z => cflow ((tone (f (l.point z)) n).gen (s (l.point z)) 0) u t (x z)) := by
  refine disc_cflow (A := fun z => (tone (f (l.point z)) n).gen (s (l.point z)) 0)
    (w := (tone (f (l.point 0)) n).cost) ?_
    (fun _ _ _ => Tone.cost_comp _) ?_ ⟨by trop [], by trop []⟩
    (fun _ hz _ hi => h.gen_small hn (e hi) hz) (fun _ hi => h.gen hn (e hi)) dx
  · intro z hz i j ij
    rw [← h.cost n hz]
    exact (valid_probe (h.runs z hz) hn).late_all.stable (probe_clear ..).fog
      (e (ij left_mem_uIcc)) (e (ij right_mem_uIcc)) (.inr rfl)
  · exact fun i hi => short_norm (h.timing.short _ (e left_mem_uIcc).1 i (e hi).1)

lemma cut_late (i) : cut i (f (l.point 0)).time ∈ w.late := by
  cases i
  · exact h.timing.cuts_late.2
  · exact h.timing.cuts_late.1

lemma launch_disc (i) :
    Disc (fun z => launch i (tone (f (l.point z)) 1) (s (l.point z))) := by
  have ht := h.cut_late i
  have g := h.phase 1 ht
  let c := if i then -cI else cI
  refine ((Disc.const 1).prodMk (g.mul (Disc.const c))).congr fun z hz => ?_
  have e : (tone (f (l.point z)) 1).f.time = (f (l.point 0)).time := h.time z hz
  cases i <;> simp only [launch, Bool.false_eq_true, ↓reduceIte,
    Tone.launchPlus, Tone.launchMinus, e] <;> rfl

lemma mode_cut [BatteryTheory] (i) :
    Sifts l.dirs (fun z => battery.mode (f (l.point z)) (s (l.point z)) i
      (cut i (f (l.point 0)).time)) := by
  intro y v hv
  refine ((Disc.const gain⁻¹).smul (h.spread (h.launch_disc i) y v hv)).congr fun z hz => ?_
  dsimp only
  rw [← h.time z hz, wired.launches (h.runs z hz)]
  rfl

end View.Look
end

namespace View

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
variable {w : View X}

open Family Amplification

/-! ## Scalar trajectories -/
section
open Filter Topology

variable [cfg : Params]

/-- A family of trajectories with a Disc seed on each line. -/
structure SentOn (w : View X) (f : X → Focus) (s : X → Path)
    (n : ℕ) (g v : X → Cloth 𝓒) (M : ℝ) : Prop extends w.Guided f s where
  harmonic_pos : 1 ≤ n
  source : w.Rate g M
  travels : ∀ x ∈ w.dom, Amplification.Ray (channel (f x) (s x)) (harmonic n) 0 w.I (g x) (v x)
  bound : ∀ x ∈ w.dom, Within w.I (v x) M
  joint : Joint w.dom w.I v
  seed : ∀ l ∈ w.line, ∃ t ∈ insert w.start l.clear, Sifts l.dirs (fun z => v (l.point z) t)

omit [Params] in
lemma glow_from_end {a b : 𝓡} {H : Hue a b} {f : 𝓡 × 𝓡 → 𝓒} (hf : Glow H f)
    {c} (hc : c ∈ ({a, b} : Set 𝓡)) :
    Glow H (fun p => intervalIntegral c p.1 fun t => f (t, p.2)) := by
  rcases hc with rfl | rfl
  · exact hf.prim
  · exact hf.back

namespace SentOn

variable {l : Scan X} {f : X → Focus} {s : X → Path} {n : ℕ} {g v : X → Cloth 𝓒} {M : ℝ}
variable (h : w.SentOn f s n g v M)
include h

variable [Separated cfg]

/-! ### Approximation on either season

Given the direct or corrected step with fixed point v,
to preserve some property it is enough that

1. it is closed under uniform limits,
2. it's true of zero,
3. the step preserves it.
-/

variable {I : Set 𝓡} {a : 𝓡}

def Circuit (w : View X) (v : X → Cloth 𝓒) (I : Set 𝓡) (F : X → Cloth 𝓒 → Cloth 𝓒) (C : ℝ) :=
  ∀ x ∈ w.dom, Iterates I (F x) C ratio ∧ EqOn (v x) (F x (v x)) I

lemma close (sub : I ⊆ w.I) {F C} (iter : Circuit w v I F C)
    (P : (X → Cloth 𝓒) → Prop)
    (base : P 0)
    (update : ∀ u N, (∀ x ∈ w.dom, Wrap I (u x)) →
      (∀ x ∈ w.dom, Within I (u x) N) → P u → P (fun x => F x (u x)))
    (lim : ∀ (u : ℕ → X → Cloth 𝓒), (∀ i, P (u i)) →
      ∀ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) →
      (∀ i x, x ∈ w.dom → Within I (v x - u i x) (r i)) → P v) :
    P v := by
  let u i x := (F x)^[i] 0
  have e i x (hx : x ∈ w.dom) : Within I (v x - u i x) (C * M * ratio ^ i) :=
    (iter x hx).1.error_fixed ((h.travels x hx).wrap.mono sub) (iter x hx).2
      (fun _ ht => h.bound x hx _ (sub ht)) i
  refine lim u ?_ _ ?_ e
  · intro i
    induction i with
    | zero => exact base
    | succ i ih =>
      simp only [u, Function.iterate_succ_apply']
      refine update _ (max M (C * M * ratio ^ i))
        (fun x hx => (iter x hx).1.closed wrap_zero _) (fun x hx t ht y => ?_) ih
      have c := e i x hx t ht y
      change ‖v x t y - _‖ ≤ _ at c
      trop [c, h.bound x hx t (sub ht) y]
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ratio_ok.1.le ratio_ok.2).const_mul (C * M)

lemma program (x) (hx : x ∈ w.dom) :
    Amplification.Valid w.toSpan (probeAt (f x) (s x) n) :=
  valid_probe (h.run x hx) h.harmonic_pos

lemma direct (ord : I.OrdConnected) (sub : I ⊆ w.early) (ha : a ∈ I) :
    Circuit w v I (fun x => step (channel (f x) (s x)) (harmonic n) a (v x a) (g x))
      (cap 811.68) := by
  intro x hx
  have r := (h.travels x hx).mono (sub.trans inter_subset_left)
  exact ⟨((h.program x hx).direct ord sub).iterates ha (r.wrap.loop ha) r.source, r.fixed ord ha⟩

lemma session (ord : I.OrdConnected) (sub : I ⊆ w.late) (ha : a ∈ I)
    (x) (hx : x ∈ w.dom) :
    Session (probeAt (f x) (s x) n) I a (v x a) (g x) :=
  let r := (h.travels x hx).mono (sub.trans inter_subset_left)
  ⟨(h.program x hx).late ord sub, probe_clear .., ha, r.wrap.loop ha, r.source⟩

variable (hl : l ∈ w.line)
include hl

def SeenAt (l : Scan X) (u : X → Cloth 𝓒) (t : 𝓡) :=
  Sifts l.dirs (fun z => u (l.point z) t)

/-- Glow propagates from either endpoint of a prefix (direct iteration). -/
lemma backlight {b : 𝓡} {H : Hue a b} (hue : l.hue a b H)
    (seed : SeenAt l v a ∨ SeenAt l v b) (d) (hd : d ∈ l.dirs) :
    ∀ y, Glow H (fun p => v (l.point p.2) p.1 (y + p.2 * d)) := by
  have q := h.peek hl
  obtain ⟨i, e, disc⟩ : ∃ i ∈ ({a, b} : Set 𝓡), SeenAt l v i := by
    rcases seed with k | k <;> exact ⟨_, by simp, k⟩
  have ei : i ∈ Icc a b := by rcases e with rfl | rfl <;> simp [H.le]
  have sub := q.prefix_sub hue
  refine h.close sub (h.direct ordConnected_Icc (q.prefix_ok hue).2.2 ei)
    (fun u => ∀ y, Glow H (fun p => u (l.point p.2) p.1 (y + p.2 * d)))
    (fun _ => Glow.const _) ?_ ?_
  · intro u N wu bu gu y
    have raw := q.drive_glow hue h.harmonic_pos hd (g := fun z => u (l.point z))
      ⟨fun z hz => (wu _ (q.stays z hz)).ni, ⟨N, fun z hz => bu _ (q.stays z hz)⟩, gu⟩ y
    have seed := (disc y d hd).bdisc (fun z hz => h.bound _ (q.stays z hz) i (sub ei) (y + z * d))
    exact (Glow.static seed).add
      (glow_from_end (raw.add ((h.source.lines _ hl).glow hue y d hd)) e)
  · intro u p r lim err y
    refine .approx fun ε hε => ?_
    obtain ⟨n, hn⟩ := (lim.eventually (gt_mem_nhds hε)).exists
    exact ⟨_, p n y, fun _ hz => (err n _ (q.stays _ hz.2) _ hz.1 _).trans hn.le⟩

lemma seeded : ∃ t ∈ l.clear, SeenAt l v t := by
  have q := h.peek hl
  obtain ⟨t, (e | k), d⟩ := h.seed l hl
  · subst t
    rcases q.reach with e | ⟨a, b, H, hue⟩
    · exact ⟨_, e.symm ▸ q.timing.start, d⟩
    · obtain ⟨e, k, -⟩ := q.prefix_ok hue
      subst a
      refine ⟨_, k, fun y _ hs => ?_⟩
      obtain ⟨_, p⟩ := (h.backlight hl hue (.inl d) _ hs y).ends (t := b) (by simp)
      exact p.disc
  · exact ⟨_, k, d⟩

/-- Disc propagation on a clear interval inside either season. -/
lemma spread (ord : I.OrdConnected) (clear : I ⊆ l.clear)
    (season : I ⊆ w.early ∨ I ⊆ w.late) (ha : a ∈ I) (seed : SeenAt l v a) :
    ∀ t ∈ I, SeenAt l v t := by
  have q := h.peek hl
  have sub := clear.trans q.sub
  let b z := probeAt (f (l.point z)) (s (l.point z)) n
  let P u := ∀ t ∈ I, SeenAt l u t
  have src t (ht : t ∈ I) : SeenAt l g t := (h.source.lines _ hl).disc t (clear ht)
  have go {F C} (iter : Circuit w v I F C)
      (step : ∀ u, (∀ z, ‖z‖ < 1 → Wrap I (u (l.point z))) → P u → P (fun x => F x (u x))) :
      P v := by
    refine h.close sub iter P (fun _ _ _ _ _ => Disc.const _)
      (fun u _ wu _ => step u (fun z hz => wu _ (q.stays z hz))) ?_
    intro u p r lim err t ht y d hd
    refine Disc.of_tendsto (l := atTop) (fun i => p i t ht y d hd) fun z hz => ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun i => (norm_sub_rev ..).trans_le (err i _ (q.stays z hz) t ht _)) lim
  have line z hz := (h.program _ (q.stays z hz)).line.mono sub ord
  have r z hz := (h.travels _ (q.stays z hz)).mono sub
  have dir u (wu : ∀ z, ‖z‖ < 1 → Wrap I (u (l.point z))) (du : P u) t (ht : t ∈ I) :
      Sifts l.dirs (fun z => (b z).c.drive (b z).q (u (l.point z)) t) :=
    fun y d hd => (Disc.const (-cI)).mul (q.action (clear ht) h.harmonic_pos
      (fun z hz => (wu z hz).loop ht) (du t ht) y d hd)
  have raw u (wu : ∀ z, ‖z‖ < 1 → Wrap I (u (l.point z))) (du : P u) t (ht : t ∈ I) :
      Sifts l.dirs (fun z => step (b z).c (b z).q a (v (l.point z) a) (g (l.point z))
        (u (l.point z)) t) := by
    have seg := ord.uIcc_subset ha ht
    intro y d hd
    refine (seed y d hd).add (Disc.ci ?_ ?_)
    · exact fun i hi => (dir u wu du i (seg hi) y d hd).add (src i (seg hi) y d hd)
    · exact fun z hz => ((line z hz).rhsNI (r z hz).source (wu z hz) _).mono seg
  rcases season with early | late
  · exact go (h.direct ord early ha) raw
  refine go (F := fun x => redo (probeAt (f x) (s x) n) a (v x a) (g x))
    (fun x hx =>
      let j := h.session ord late ha x hx
      ⟨j.iterates, j.fixed ((h.travels x hx).mono sub) rfl⟩) ?_
  intro u wu du t ht
  have j z hz := h.session ord late ha _ (q.stays z hz)
  -- The central Duhamel prediction.
  have seg := ord.uIcc_subset ha ht
  have ctr : Disc (fun z => (b z).center 0 a (v (l.point z) a) (g (l.point z))
      (u (l.point z)) t) := by
    unfold Program.center
    refine (q.flow h.harmonic_pos (seg.trans late)
      (q.observe (fun z hz => (j z hz).initial) seed)).add (Disc.ci ?_ ?_)
    · intro i hi
      refine q.flow h.harmonic_pos ((ord.uIcc_subset (seg hi) ht).trans late) ?_
      have gd := q.observe (fun z hz => (j z hz).source.loop (seg hi)) (src i (seg hi))
      have kd := q.observe (fun z hz => ((j z hz).drive (wu z hz)).loop (seg hi))
        (dir u wu du i (seg hi))
      have ud := q.observe (fun z hz => (wu z hz).loop (seg hi)) (du i (seg hi))
      exact gd.add (kd.sub (q.gen h.harmonic_pos (late (seg hi)) ud))
    · intro z hz
      have k := j z hz
      exact (k.stable k.fog ha ht (.inr rfl)).niOn_cflow .id (.const _)
        ((k.ni_src k.source (wu z hz)).mono seg) (fun _ hx => hx) (fun _ _ => right_mem_uIcc)
  have out := raw u wu du t ht
  have obs := q.observe (fun z hz => ((j z hz).raw (wu z hz)).loop ht) out
  exact fun y d hd => (out y d hd).add (q.spread (ctr.sub obs) y d hd)

lemma sees : l.Sees v := by
  have q := h.peek hl
  let D := SeenAt l v
  let E := l.clear ∩ Iic w.gate
  have gl : w.gate ∈ w.late := ⟨q.timing.gate, le_rfl⟩
  have ge : w.gate ∈ E := ⟨q.late gl, le_rfl⟩
  have early : ∀ {a}, a ∈ E → D a → ∀ t ∈ E, D t :=
    fun {_} => h.spread hl (q.ord.inter ordConnected_Iic)
      inter_subset_left (.inl fun _ ht => ⟨q.sub ht.1, ht.2⟩)
  have late : ∀ {a}, a ∈ w.late → D a → ∀ t ∈ w.late, D t :=
    fun {_} => h.spread hl (q.timing.ord.inter ordConnected_Ici) q.late (.inr .rfl)
  have split t (ht : t ∈ l.clear) : t ∈ E ∨ t ∈ w.late :=
    (le_total t w.gate).imp (fun k => ⟨ht, k⟩) (fun k => ⟨q.sub ht, k⟩)
  obtain ⟨a, ha, d⟩ := h.seeded hl
  have p : D w.gate :=
    (split a ha).elim (fun k => early k d _ ge) (fun k => late k d _ gl)
  have all t (ht : t ∈ l.clear) : D t := (split t ht).elim (early ge p t) (late gl p t)
  exact ⟨all, fun hue y d hd =>
    h.backlight hl hue (.inr (all _ (q.prefix_ok hue).2.1)) d hd y⟩

omit hl in
lemma rate : w.Rate v (cap 812 * M) where
  nonneg := by trop [h.source.nonneg]
  joint := h.joint
  loops x hx := (h.travels x hx).wrap.periodic
  bound x hx t ht y := (h.bound x hx t ht y).trans (by trop [h.source.nonneg])
  lines _ hl := h.sees hl
  fare x hx _ ht _ hd y :=
    ((h.beats hx ht hd).solves h.harmonic_pos (h.travels x hx) (h.bound x hx)
      (h.toll h.source hx ht hd)).fare y

end SentOn

/-! ## Battery responses -/

def instrument (w : View X) (f : X → Focus) (s : X → Path) (x : X) :=
  battery.rig w.toSpan (full (f x)) (s x)

omit [Params] in
lemma Rate.conj {g : X → Cloth 𝓒} {M} (hg : w.Rate g M) :
    w.Rate (fun x t y => star (g x t y)) M :=
  hg.clm (starL' 𝓡).toContinuousLinearMap (fun z hz => (norm_star z).trans_le hz)

namespace Guided

variable {f : X → Focus} {s : X → Path} {n : ℕ} (h : w.Guided f s)
include h

lemma journey (hn : 1 ≤ n) {x} (hx : x ∈ w.dom) {g v} (wg : Wrap w.I g) (wv : Wrap w.I v)
    (init : Row)
    (eqn : ∀ t ∈ w.I, ∀ y, v t y = init y +
      intervalIntegral w.start t (fun u => (channel (f x) (s x)).drive (harmonic n) v u y + g u y)) :
    Amplification.Ray (channel (f x) (s x)) (harmonic n) 0 w.I g v :=
  let r := h.run x hx
  ((r.whole hn).ray_of_fixed (f := init) r.span.start wg wv (fun _ ht => funext (eqn _ ht))).1

variable [Separated cfg] [BatteryTheory]

lemma primed {x} (hx : x ∈ w.dom) : (w.instrument f s x).Primed w.I :=
  wired.primed (h.run _ hx)

lemma mode (i) : w.Rate (fun x => (w.instrument f s x).mode i) (cap 812.1) := by
  suffices w.SentOn f s 1 (fun _ _ _ => 0) (fun x => (w.instrument f s x).mode i) (cap 811.72)
    from this.rate.mono (by trop [])
  refine ⟨h, le_rfl, (Rate.const _ _).mono (by trop []), ?_, ?_,
    wired.ni_mode _ h.family h.run, ?_⟩
  · intro x hx
    let d := w.instrument f s x
    have p := h.primed hx
    refine h.journey le_rfl hx (.const _) (p.wrap i) (d.mode i d.start) (fun t ht y => ?_)
    simp only [add_zero]
    exact p.eqn i t ht y
  · intro x hx t ht y
    refine ((h.primed hx).bound i t ht y).trans ?_
    unfold Rig.weight weight
    split <;> trop []
  · intro l hl
    have q := h.peek hl
    exact ⟨_, .inr (q.late (q.cut_late i)), q.mode_cut i⟩

lemma projection {g} {M} (hg : w.Rate g M) :
    w.Rate (fun x t _ =>
      (w.instrument f s x).pair ((w.instrument f s x).mode false t) (g x t))
        (cap 812.11 * M) :=
  let c := h.basic.edge.smul (h.mode false)
  ((c.conj.mul hg).mean h.valid).mono (by trop [hg.nonneg])

omit [Separated cfg] [BatteryTheory] in
lemma invert {b : X → 𝓒} {M N} (hn : 0 < N)
    (raw : w.Rate (fun x _ _ => b x) M)
    (bounds : ∀ x ∈ w.dom, ‖b x‖ ∈ Icc N⁻¹ N)
    (norms : ∀ l ∈ w.line, ∀ z, ‖z‖ < 1 → ‖b (l.point z)‖ ≤ ‖b (l.point 0)‖) :
    w.Rate (fun x _ _ => (b x, (b x)⁻¹)) N := by
  have ni : NearlyInternalOn b w.dom := raw.joint.comp (S := w.dom)
    (NearlyInternalOn.id.prod (.const (w.start, 0))) fun _ hx => ⟨hx,
      (h.run _ hx).span.start, trivial⟩
  have lower x (hx : x ∈ w.dom) := norm_pos_iff.mp (lt_of_lt_of_le (inv_pos.mpr hn) (bounds x hx).1)
  refine Rate.static h.valid hn.le (ni.prod (ni.inv lower)).liftLeft (fun _ _ _ => rfl) ?_ ?_
  · intro x hx _
    trop [(bounds x hx).1, (bounds x hx).2, hn]
  · intro l hl y v hv
    have q := h.peek hl
    have d : Disc (fun z => b (l.point z)) :=
      q.start q.timing.start (raw.lines l hl) y v hv
    exact d.prodMk (d.inv_of_norm_le (norms l hl))

/-- Key non-polynomial step in charging the tuning coefficient.
Cross-pairing formula controls the inverse (norm fixed on a line). -/
lemma bridge :
    w.Rate (fun x _ _ =>
      ((w.instrument f s x).bridge, (w.instrument f s x).bridge⁻¹)) (cap 742) := by
  refine h.invert (by trop []) ((Rate.const _ gain).smul ((h.projection (h.mode true)).stop h))
    (fun _ hx => (h.primed hx).bridge) ?_
  intro l hl z hz
  have q := h.peek hl
  have j x (hx : x ∈ w.dom) : ‖(w.instrument f s x).bridge‖ = ‖J (f x)‖ := wired.cross (h.run _ hx)
  rw [j _ (q.stays _ hz), j _ q.center, Estimates.norm_J, Estimates.norm_J,
    ((q.temper z hz).control q.focus_ok).1]

variable {g : X → Cloth 𝓒} {M : ℝ}

lemma coeff (n) (hg : w.Rate g M) :
    w.Rate (fun x _ _ => (w.instrument f s x).coeff n (g x)) (cap 812.12 * M) := by
  by_cases en : n = 1
  · simp only [Rig.coeff, ite_eq_left en, div_eq_mul_inv]
    exact ((((h.projection hg).prim h).stop h).mul h.bridge.snd).mono (by trop [hg.nonneg])
  · simp only [Rig.coeff, ite_eq_right en]
    exact (Rate.const _ _).mono (by trop [hg.nonneg])

lemma answer (hn : 1 ≤ n) (hg : w.Rate g M) :
    w.Rate (fun x => (w.instrument f s x).answer n (g x)) (cap 812.1 * M) := by
  let d := w.instrument f s
  have play x (hx : x ∈ w.dom) := (h.primed hx).plays hn (hg.wrap hx) ⟨M, hg.bound x hx⟩
  suffices w.SentOn f s n g (fun x => (d x).answer n (g x)) (cap 811.72 * M) from
    this.rate.mono (by trop [hg.nonneg])
  let init x y := -(gain * (d x).coeff n (g x)) * (d x).mode true w.start y
  refine ⟨h, hn, hg.mono (by trop [hg.nonneg]),
    fun x hx => h.journey hn hx (hg.wrap hx) (play x hx).wrap (init x) (play x hx).eqn,
    fun x hx => ((play x hx).bound (hg.bound x hx)).2,
    wired.ni_answer hn h.family h.run ⟨hg.joint, fun _ hx => hg.wrap hx, M, hg.bound⟩,
    fun l hl => ⟨_, .inl rfl, ?_⟩⟩
  intro y v hv
  have q := h.peek hl
  have call := ((Rate.const _ (gain : 𝓒)).mul (h.coeff n hg)).neg.mul (h.mode true)
  refine (q.start q.timing.start (call.lines l hl) y v hv).congr fun z hz => ?_
  have hx := q.stays z hz
  refine Eq.trans ?_ ((play _ hx).eqn w.start q.timing.start _).symm
  rw [show (w.instrument f s (l.point z)).start = w.start from rfl]
  simp

end Guided

omit [Params] in
lemma Rate.amps {u v : X → Cloth 𝓒} {A B} (hu : w.Rate u A) (hv : w.Rate v B) :
    w.Rate (fun x t y => amplitudes (u x t y) (v x t y)) (max A B) := by
  have a := (hu.sub hv).div_const 2
  have b := (hu.add hv).div_const 2
  exact (a.prod ((Rate.const _ cI).mul b)).mono (by trop [hu.nonneg, hv.nonneg])

variable [Separated cfg] [BatteryTheory]

lemma Guided.charges {f : X → Focus} {s : X → Path} (h : w.Guided f s) :
    w.Charges f s where
  clip i := (h.clip_rate i).mono (by trop [])
  spot i :=
    let d := h.mode i
    let c := h.basic.edge.smul d
    (((h.pipe le_rfl sign_pos c).neg.amps (h.pipe le_rfl sign_neg c).neg).prod
      (d.prod (h.basic.P.prod h.basic.edge))).mono (by trop [])

end

/-! ## The velocity formulas -/

open Velocity SeedResponse
open scoped Matrix Matrix.Norms.Elementwise

variable {M : ℝ}

lemma Rate.cx {u : X → Cloth AsymptoticVector3} (hu : w.Rate u M) :
    w.Rate (fun x t y => cVec (u x t y)) M :=
  Rate.pi hu.nonneg (fun i => (hu.apply i).ofReal)

lemma Rate.test {u : X → Cloth AsymptoticVector3} {b : X → Cloth VecC} {A}
    (hu : w.Rate u A) (hb : w.Rate b M) :
    w.Rate (fun x t y => SeedResponse.dot (u x t y) (b x t y)) (A * M) :=
  hu.cx.dot hb

variable [cfg : Params] [Separated cfg]

namespace Mounted

variable {f : X → Focus} {s : X → Path} {c : X → Scene} (h : w.Mounted f s c)

/-- The mounted Scene, definitionally with the canonical rig.
On-domain, equals the actual Scene. -/
def stand (_h : w.Mounted f s c) (x : X) : Scene :=
  { c x with toRig := w.instrument f s x }

def deck (n : ℕ) (x : X) := (h.stand x).desk (harmonic n)

omit [Separated cfg] in
lemma matchUp {x} (hx : x ∈ w.dom) : h.stand x = c x :=
  congrArg (fun r => { c x with toRig := r }) (h.rig _ hx).symm

lemma tri : w.Rate (fun x _ _ => (h.stand x).tri) (cap 812.11) := by
  have a : w.Rate (fun x _ _ => mk3 (c x).e α₂) (cap 812.1) := by
    refine Rate.pi (by trop []) fun i => ?_
    fin_cases i
    · exact h.direction.apply 0
    · exact h.direction.apply 1
    · exact (Rate.const _ α₂).mono (by trop [])
  have d : w.Rate (fun x _ _ => mk3 (![-(c x).e 1, (c x).e 0]) 0) (cap 812.1) := by
    refine Rate.pi (by trop []) fun i => ?_
    fin_cases i
    · exact (h.direction.apply 1).neg
    · exact h.direction.apply 0
    · exact (Rate.const _ (0 : 𝓡)).mono (by trop [])
  exact ((a.prod (Rate.const _ (asymptoticUnitVec 2))).prod d).mono
    (by simp only [asymptoticUnitVec, Pi.norm_single]; trop [])

lemma omega : w.Rate (fun x _ => (h.stand x).spinAt) (cap 812.11) :=
  (h.spin.add h.basic.W).mono (by trop [])

section

variable (n : ℕ)

lemma out {a} (ha : w.Rate a (cap 812.11)) :
    w.Rate (fun x t y => ((h.deck n x t).leg y).out (a x t y)) (cap 812.12) :=
  let F : w.Rate (fun x => (h.stand x).film.F) _ :=
    h.frame.congr h.valid fun x hx _ _ => by rw [h.matchUp hx]
  let k := (F.mulVec h.tri.snd).dot (F.mulVec ha)
  (ha.sub ((k.mul h.basic.inv.square).smul h.tri.snd)).mono (by trop [])

lemma A : w.Rate (fun x t y => ((h.deck n x t).leg y).A) (cap 812.12) :=
  h.out n h.tri.fst.fst

lemma B : w.Rate (fun x t y => ((h.deck n x t).leg y).B) (cap 812.13) :=
  let slope := h.basic.eta.add (h.basic.T.mul h.basic.W)
  ((h.out n h.tri.fst.snd).sub (slope.smul (h.A n))).mono (by trop [])

lemma velocity {r v b} (hr : w.Rate r M) (hv : w.Rate v M) (hb : w.Rate b M) :
    w.Rate (fun x t y => ((h.deck n x t).leg y).velocity (r x t y) (v x t y) (b x t y))
      (cap 812.14 * M) := by
  have a := (h.basic.Q.smul (hr.add ((h.A n).test hb))).smul_vec (h.A n).cx
  have b := (h.basic.axis.smul hv).smul_vec (h.B n).cx
  have c := (h.basic.inv.square.smul (h.tri.snd.test hb)).smul_vec h.tri.snd.cx
  exact ((a.add b).add c).mono (by trop [hr.nonneg])

end

variable {n : ℕ} {g : X → SeedResponse.Lag}

lemma ik (hn : 1 ≤ n) : w.Rate (fun x t _ => (h.deck n x t).ik) (cap 812.12) := by
  exact ((Rate.const _ cI).mul ((Rate.const _ (harmonic n).ν).mul h.r).ofReal).mono
    (by trop [pitch_norm hn])

omit [Separated cfg] in
lemma j_fee (hn : 1 ≤ n) : ‖(harmonic n).j‖ = ‖mu‖ := by
  simp [Pitch.j, norm_cI, pitch_norm hn]

lemma message (hn : 1 ≤ n) (hg : w.Rate g M) {σ} (hs : sign σ) :
    w.Rate (fun x t => (h.deck n x t).message (g x t) ((h.stand x).memory (g x) t) σ)
      (cap 812.14 * M) := by
  have inv : w.Rate (fun x t _ => ((h.deck n x t).s.D : 𝓒)⁻¹) (cap 811.8) := by
    simp only [← map_inv₀]
    exact h.basic.inv.ofReal
  have mh := (h.omega.ofReal.mul (hg.snd.prim h.toGuided))
  have mm := ((Rate.const _ (harmonic n).j).mul ((h.B n).test hg.fst)).neg.sub mh
  have nn := (inv.mul hg.snd).sub ((h.ik hn).mul ((h.A n).test hg.fst))
  exact (mm.sub ((Rate.const _ (σ • cI)).mul nn)).mono
    (by trop [hg.nonneg, sign_norm hs, j_fee hn])

lemma direct (hn : 1 ≤ n) (hg : w.Rate g M) {σ} (hs : sign σ) :
    w.Rate (fun x t => (h.deck n x t).direct (g x t) ((h.stand x).memory (g x) t) σ)
      (cap 812.15 * M) :=
  (h.pipe hn hs (h.message hn hg hs)).mono (by trop [hg.nonneg])

lemma source (hn : 1 ≤ n) (hg : w.Rate g M) :
    w.Rate (fun x => (h.stand x).source (harmonic n) (g x)) (cap 812.16 * M) :=
  (h.basic.axis.smul
    ((h.direct hn hg sign_pos).amps (h.direct hn hg sign_neg)).snd).mono (by trop [hg.nonneg])

variable {u : X → Cloth 𝓒}

lemma mix (hn : 1 ≤ n) (hg : w.Rate g M) (hu : w.Rate u M) :
    w.Rate (fun x t => (h.deck n x t).mix (g x t) ((h.stand x).memory (g x) t) (u x t))
      (cap 812.16 * M) := by
  have p {σ} (hs : sign σ) :=
    (h.direct hn hg hs).sub (h.pipe hn hs (h.basic.edge.smul hu))
  exact ((p sign_pos).amps (p sign_neg)).mono (by trop [hg.nonneg])

lemma seat (hu : w.Rate u M) :
    w.Rate (fun x _ => (h.stand x).seat (u x)) (cap 812.1 * M) :=
  (h.vert (h.basic.edge.smul hu)).mono (by trop [hu.nonneg])

lemma play (hn : 1 ≤ n) (hg : w.Rate g M) (hu : w.Rate u M) :
    w.Rate (fun x => (h.stand x).play (harmonic n) (g x) (u x)) (cap 812.17 * M) := by
  have m := h.mix hn hg hu
  have v := h.velocity n m.fst m.snd (hg.fst.mono (by trop [hg.nonneg]))
  have hist := ((Rate.const _ (α₂ : 𝓒)).mul (h.seat hu)).sub
    (h.omega.ofReal.mul (hu.sub (hu.start h.toGuided)))
  exact (v.prod ((m.fst.sub hist).div_const (harmonic n).j)).mono (by trop [hg.nonneg, j_fee hn])

variable [BatteryTheory]

lemma contour (hn : 1 ≤ n) (hg : w.Rate g M) :
    w.Rate (fun x => (h.stand x).contour n (g x)) (cap 812.17 * M) :=
  (h.answer hn (h.source hn hg)).mono (by trop [hg.nonneg])

lemma exact_pays : w.Pays h.stand where
  amp := (h.bridge.fst.div_const (harmonic 1).j).mono (by trop [j_fee le_rfl])
  ray i := by
    have nil : w.Rate (fun _ => (0 : Lag)) (cap 812.1) :=
      (Rate.const _ 0).mono (by trop [])
    exact (h.play le_rfl nil (h.mode i)).mono (by trop [])
  seat i := (h.seat (h.mode i)).mono (by trop [])
  take hn hg := by
    have k := h.contour hn hg
    have s := h.play hn (hg.mono (by trop [hg.nonneg])) k
    exact (s.prod ((h.seat k).prod (h.coeff _ (h.source hn hg)))).mono (by trop [hg.nonneg])

include h in
lemma pays : w.Pays c where
  amp := h.exact_pays.amp.congr h.valid (fun _ hx _ _ => by rw [h.matchUp hx])
  ray i := (h.exact_pays.ray i).congr h.valid (fun _ hx _ _ => by rw [h.matchUp hx])
  seat i := (h.exact_pays.seat i).congr h.valid (fun _ hx _ _ => by rw [h.matchUp hx])
  take hn hg := (h.exact_pays.take hn hg).congr h.valid (fun _ hx _ _ => by rw [h.matchUp hx])

end Mounted

end View

end

public theorem familyTheory [BatteryTheory] :
    FamilyTheory where
  charges := View.Guided.charges
  pays h := h.pays

end PressureFeedback.ShearAmplifier.Cell

end

end OAI.MathematicalPhysics.NavierStokes
