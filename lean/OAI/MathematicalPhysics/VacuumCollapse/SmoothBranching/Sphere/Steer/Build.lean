module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer.Sky
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.SteerMotor

/-!
# Assembling angular steering

First we solve the tangent design problem by linear combinations, once
the spanning results are known. This includes positivity implementation.
An abstract **ticket** relation (linear) will include all the pointwise
constraints on tangents and their two readings.

* `ESpan.approx`: Approximate a target at E with zero response at I,
  using tangents costing no positivity (ordinary, not root-new probes).
* `ISpan.design`: Solve for low modes at I with zero response at E.
  Allow the new probes. Combine them in disjoint bands. Realize their
  signed variations using extra positive isotropic probes in the same
  bands. This adds an inconsequential isotropic term at I.

Then combine with the nonlinear correction lemma:

* `Build.intro_exists`: initial tangent, realizing desired leading-order
  readings I and E. At E the value is exactly zero.
* `pass_one`: nonlinear correction results in the first exact family
  (throughout, families come equipped with error terms divided smoothly
  by appropriate powers). At homotopy zero this is exactly shot.
* `preload_stop`, `two_aim`: form the E-value error to correct at the next
  order, calculated at zero I reserve. It's compatible with shot.
* `pass_two`: second nonlinear correction.
* `readingOK`: final E readings are good even after tuning.
* `steer`: given `Tools` (tangent spans for both ends, two nonlinear
  corrections in the budget), assemble `Steered`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer

set_option autoImplicit false
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

section

open Secondary
variable {Ω : Type} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [Secondary Ω]

open Set Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Render

abbrev Datum := SO → Trio
abbrev Slot := Bool × ℕ

/-- Relation at primary parameter `a`: a seed tangent, a signed launch
density, and the two framed metric readings. The tickets are a linear space.
The slot labelling marks many disjoint bands where new probes can be put;
we only need the combinatorial disjointness here. -/
structure Booth where
  ticket : ℝ → Seed → Launch → Datum → Datum → Prop
  zero (a) : ticket a 0 0 0 0
  add {a t d i e t' d' i' e'} : ticket a t d i e → ticket a t' d' i' e' →
    ticket a (t + t') (d + d') (i + i') (e + e')
  smul {a t d i e} (c : ℝ) : ticket a t d i e →
    ticket a (c • t) (c • d) (c • i) (c • e)
  label : ℝ → V 3 → V 3 → Option Slot

namespace Booth
open SmoothBranching.Extensions

variable {B : Booth} {j k n : ℕ} {a : ℝ}

lemma neg {t d i e} (h : B.ticket a t d i e) : B.ticket a (-t) (-d) (-i) (-e) := by
  simpa only [neg_smul, one_smul] using B.smul (-1) h

lemma sum {ι : Type*} {s : Finset ι} {t : ι → Seed} {d : ι → Launch}
    {i e : ι → Datum}
    (h : ∀ r ∈ s, B.ticket a (t r) (d r) (i r) (e r)) :
    B.ticket a (∑ r ∈ s, t r) (∑ r ∈ s, d r) (∑ r ∈ s, i r) (∑ r ∈ s, e r) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact B.zero a
  | insert _ _ hn ih =>
    simp only [Finset.sum_insert hn]
    exact B.add (h _ (by simp)) (ih (fun r hr => h _ (by simp [hr])))

/-! ## E synthesis -/

structure SpanData (k n : ℕ) (a : ℝ) where
  t : ℝ → Seed
  v : ℝ → Datum
  smooth : SeedAt 1 k t a
  cd (g) : ContDiffAt ℝ k (fun b => v b g) a
  mem : ∀ᶠ b in 𝓝 a, v b ∈ good n

def EGood (B : Booth) (u : SpanData k n a) : Prop :=
  ∀ᶠ b in 𝓝 a, B.ticket b (u.t b) 0 0 (u.v b)

/-- E-only rank. -/
def ESpan (B : Booth) (k : ℕ) : Prop :=
  ∀ (a : ℝ) (n : ℕ) (M : Submodule ℝ Datum), M ≤ good n →
    (∀ u : SpanData k n a, B.EGood u → u.v a ∈ M) → M = good n

/-- Local E-only synthesis operator dependence. -/
structure Synth (B : Booth) (k n : ℕ) (solve : ℝ → Datum → Seed) (a : ℝ) : Prop where
  zero : solve a 0 = 0
  ticket {e} : e ∈ good n → B.ticket a (solve a e) 0 0 e
  smooth {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : P} {b : P → ℝ} {f : P → Datum} : b p = a → ContDiffAt ℝ k b p →
      (∀ g, ContDiffAt ℝ k (fun q => f q g) p) →
      SeedAt 1 k (fun q => solve (b q) (f q)) p

lemma ESpan.exists_synth (h : B.ESpan k) (a n) :
    ∃ solve, ∀ᶠ b in 𝓝 a, B.Synth k n solve b := by
  let J := {u : SpanData k n a // B.EGood u} × ℕ
  obtain ⟨m, j, fit, -, hf⟩ := exists_fit (good n) (J := J) Prod.snd
    (fun r => r.1.1.v) (fun r => r.1.1.mem) (fun r => r.1.1.cd)
    fun N M hm hs => h a n M hm (fun u hu => hs (⟨u, hu⟩, N) le_rfl)
  let u (r : Fin m) := (j r).1.1
  have hn (r) : ∀ᶠ b in 𝓝 a, B.ticket b ((u r).t b) 0 0 ((u r).v b) ∧
      SeedAt 1 k (u r).t b :=
    (j r).1.2.and ((u r).smooth.eventually one_ne_zero)
  refine ⟨fun b e => ∑ r, fit b e r • (u r).t b, ?_⟩
  filter_upwards [hf, eventually_all.mpr hn] with b hb hu
  constructor
  · simp [hb.zero]
  · intro e he
    have eq : ∑ r, fit b e r • (u r).v b = e := hb.exact_fit he
    simpa only [smul_zero, Finset.sum_const_zero, eq] using
      B.sum (s := Finset.univ) fun r _ => B.smul (fit b e r) (hu r).1
  · intro P _ _ p x f hx cx cf
    subst b
    exact .sum fun r _ => ((hu r).2.comp cx).smul
      (contDiffAt_pi.mp (hb.smooth rfl cx cf) r)

/-- Approximate E-only steering of a general target T. -/
structure EResult (B : Booth) (k j : ℕ) (T : Entry Ω) (e : ℝ → ℝ)
    (t : Setting Ω → Seed) (R : Entry Ω) (p : Setting Ω) : Prop where
  smooth : SeedAt 1 k t p
  ticket : B.ticket p.1 (t p) 0 0 (framed (R p))
  tan : ∀ θ, rad θ = 1 → θ ⬝ᵥ (R p θ).2.2 = 0
  hit : Hit j T R (e p.1) p
  zero : Secondary.blend p.2 = 0 → t p = 0

variable {T : Entry Ω} {e : ℝ → ℝ}

private lemma ESpan.approx_source (h : B.ESpan k) (hT : Aim k T) (hj : j ≤ k)
    (he : Continuous e) (hp : ∀ a, 0 < e a) (a : ℝ) :
    ∃ t R, Along (rack Ω) a (B.EResult k j T e t R) := by
  obtain ⟨n, R, hR⟩ := exists_approx ((hT a).mono (fun _ ht => ht.1)) hj
    he.continuousAt (hp a)
  obtain ⟨s, hs⟩ := h.exists_synth a n
  refine ⟨fun p => s p.1 (framed (R p)), R, fun w hw => ?_⟩
  filter_upwards [hT a w hw, hR w hw, continuous_fst.continuousAt.eventually hs]
    with p ht hr hs
  refine ⟨hs.smooth (f := fun q => framed (R q)) rfl contDiffAt_fst ?_,
    hs.ticket hr.good, hr.valid.tan, hr.hit, fun he => ?_⟩
  · intro g
    have hg : ContDiffAt ℝ k (fun q => R q g.ang) p :=
      (hr.valid.cd _ (SO.rad_ang g)).comp (f := fun q => (q, g.ang)) p
        (contDiffAt_id.prodMk contDiffAt_const)
    exact hg.fst.prodMk (hg.snd.fst.prodMk (contDiffAt_const.matrix_mulVec hg.snd.snd))
  · have hv : framed (R p) = framed 0 := framed_congr (hr.van (ht.2 he))
    rw [hv, show framed 0 = 0 from map_zero frameMap, hs.zero]

private lemma EResult.mix {t u v : Setting Ω → Seed} {R U V : Entry Ω} {p : Setting Ω}
    (ht : B.EResult k j T e t R p) (hu : B.EResult k j T e u U p)
    {c d : ℝ → ℝ} (hc : 0 ≤ c p.1) (hd : 0 ≤ d p.1) (hs : c p.1 + d p.1 = 1)
    (cc : ContDiffAt ℝ k c p.1) (cd : ContDiffAt ℝ k d p.1)
    (hv : ∀ᶠ q in 𝓝 p, v q = c q.1 • t q + d q.1 • u q)
    (hV : ∀ᶠ q in 𝓝 p, V q = c q.1 • R q + d q.1 • U q) :
    B.EResult k j T e v V p where
  smooth := ((ht.smooth.smul (cc.comp p contDiffAt_fst)).add
    (hu.smooth.smul (cd.comp p contDiffAt_fst))).congr hv
  ticket := by
    rw [hv.self_of_nhds, hV.self_of_nhds, framed_add, framed_smul, framed_smul]
    simpa only [smul_zero, add_zero] using
      B.add (B.smul (c p.1) ht.ticket) (B.smul (d p.1) hu.ticket)
  tan θ hθ := by
    rw [hV.self_of_nhds]
    change θ ⬝ᵥ (c p.1 • (R p θ).2.2 + d p.1 • (U p θ).2.2) = 0
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, ht.tan θ hθ, hu.tan θ hθ,
      smul_zero, smul_zero, add_zero]
  hit := (ht.hit.blend hu.hit hc hd hs).congr_slice (by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hV] with w hw
    exact fun θ _ => congrFun hw θ)
  zero h := by rw [hv.self_of_nhds, ht.zero h, hu.zero h, smul_zero, smul_zero, add_zero]

lemma ESpan.approx (h : B.ESpan k) (hT : Aim k T) (hj : j ≤ k)
    (he : Continuous e) (hp : ∀ a, 0 < e a) :
    ∃ t R, ∀ a, Along (rack Ω) a (B.EResult k j T e t R) := by
  have src (a : ℝ) : ∃ u : (Setting Ω → Seed) × Entry Ω, ∀ᶠ b in 𝓝 a,
      Along (rack Ω) b (B.EResult k j T e u.1 u.2) := by
    obtain ⟨t, R, h⟩ := h.approx_source hT hj he hp a
    exact ⟨(t, R), h.eventually (Secondary.compact (Ω := Ω))⟩
  obtain ⟨r, hr⟩ := glue_real src src (fun u v _ c =>
    ((1-c) • u.1 + c • v.1, (1-c) • u.2 + c • v.2))
    (by intros; simp) (by intros; simp)
  refine ⟨fun p => (r p.1).1 p, fun p => (r p.1).2 p, fun a w hw => ?_⟩
  obtain ⟨u, v, χ, hu, hv, hχ, I, h⟩ := hr a
  filter_upwards [hu w hw, hv w hw,
    continuous_fst.continuousAt.eventually h.eventually_nhds] with p hu hv hp
  have cd : ContDiffAt ℝ k χ p.1 :=
    (hχ.of_le (by exact_mod_cast (le_top : (k:ℕ∞) ≤ ⊤))).contDiffAt (x := p.1)
  refine hu.mix hv (c := fun a => 1 - χ a) (d := χ)
    (sub_nonneg.mpr (I _).2) (I _).1 (sub_add_cancel _ _) (contDiffAt_const.sub cd) cd ?_ ?_
  all_goals
    filter_upwards [continuous_fst.continuousAt.eventually hp] with q eq
    rw [eq]
    rfl

/-! ## Positive combinations -/

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A tangent playing the reading `i` at I and zero at E. The launch
variable in this play is the *root* of the signed density in the ticket. -/
structure Play (B : Booth) (k : ℕ) (a : ℝ) (t : P → Seed) (f : P → Launch)
    (i : Datum) (S : Set Slot) (p : P) : Prop where
  t_sm : SeedAt 1 k t p
  f_sm : PhaseAt 1 k f p
  ticket : B.ticket a (t p) ((f p)^2) i 0
  supp (x y) : f p x y ≠ 0 → ∃ s ∈ S, B.label a x y = some s

namespace Play
variable {t u : P → Seed} {f g : P → Launch} {i v : Datum} {S T : Set Slot} {p : P}

lemma mono (h : B.Play k a t f i S p) (ss : S ⊆ T) : B.Play k a t f i T p where
  t_sm := h.t_sm
  f_sm := h.f_sm
  ticket := h.ticket
  supp x y hx := by
    obtain ⟨s, hs, e⟩ := h.supp x y hx
    exact ⟨s, ss hs, e⟩

lemma congr (h : B.Play k a t f i S p) (hu : u =ᶠ[𝓝 p] t) (hg : g =ᶠ[𝓝 p] f) :
    B.Play k a u g i S p where
  t_sm := h.t_sm.congr hu
  f_sm := h.f_sm.congr hg
  ticket := by rw [hu.self_of_nhds, hg.self_of_nhds]; exact h.ticket
  supp x y := by rw [hg.self_of_nhds]; exact h.supp x y

lemma comp {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {m : Q → P} {q : Q}
    (h : B.Play k a t f i S (m q)) (hm : ContDiffAt ℝ k m q) :
    B.Play k a (t ∘ m) (f ∘ m) i S q :=
  ⟨h.t_sm.comp hm, h.f_sm.comp hm, h.ticket, h.supp⟩

protected lemma zero : B.Play k a (fun _ => 0) (fun _ => 0) 0 S p where
  t_sm := .zero
  f_sm := .zero
  ticket := by simpa using B.zero a
  supp _ _ hx := (hx rfl).elim

lemma scale (h : B.Play k a t f i S p) {c : P → ℝ} (hc : ContDiffAt ℝ k c p) :
    B.Play k a (fun q => c q ^ 2 • t q) (fun q => c q • f q) (c p ^ 2 • i) S p where
  t_sm := h.t_sm.smul (hc.pow _)
  f_sm := h.f_sm.smul hc
  ticket := by
    have e : (c p • f p)^2 = (c p)^2 • f p ^ 2 := by
      funext x y
      simp only [Pi.pow_apply, Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [e]
    simpa only [smul_zero] using B.smul (c p ^ 2) h.ticket
  supp x y hx := h.supp x y (fun e => hx (by rw [Pi.smul_apply, Pi.smul_apply, e, smul_zero]))

lemma cross (h : B.Play k a t f i S p) (h' : B.Play k a u g v T p)
    (disj : Disjoint S T) (x y) : f p x y = 0 ∨ g p x y = 0 := by
  by_contra! e
  obtain ⟨s, hs, es⟩ := h.supp x y e.1
  obtain ⟨t, ht, et⟩ := h'.supp x y e.2
  cases Option.some.inj (es.symm.trans et)
  exact disjoint_left.mp disj hs ht

protected lemma add (h : B.Play k a t f i S p) (h' : B.Play k a u g v T p)
    (disj : Disjoint S T) :
    B.Play k a (fun q => t q + u q) (fun q => f q + g q) (i + v) (S ∪ T) p where
  t_sm := h.t_sm.add h'.t_sm
  f_sm := h.f_sm.add h'.f_sm
  ticket := by
    have e : (f p + g p)^2 = f p ^ 2 + g p ^ 2 := by
      funext x y
      rcases h.cross h' disj x y with r|r <;> simp [r]
    rw [e]
    simpa only [add_zero] using B.add h.ticket h'.ticket
  supp x y hx := by
    by_cases hf : f p x y = 0
    · have hg : g p x y ≠ 0 := by simpa [hf] using hx
      obtain ⟨s, hs, e⟩ := h'.supp x y hg
      exact ⟨s, .inr hs, e⟩
    · obtain ⟨s, hs, e⟩ := h.supp x y hf
      exact ⟨s, .inl hs, e⟩

protected lemma sum {ι : Type*} {tag : ι → Slot} (inj : Function.Injective tag)
    {u : ι → P → Seed} {f : ι → P → Launch} {v : ι → Datum}
    (h : ∀ b, B.Play k a (u b) (f b) (v b) {tag b} p)
    (s : Finset ι) :
    B.Play k a (fun q => ∑ b ∈ s, u b q) (fun q => ∑ b ∈ s, f b q) (∑ b ∈ s, v b) (tag '' s) p := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert b s hn ih =>
    simp only [Finset.sum_insert hn, Finset.coe_insert, image_insert_eq]
    have d : Disjoint {tag b} (tag '' s) := by
      rw [disjoint_singleton_left]
      rintro ⟨c, hc, e⟩
      exact hn ((inj e) ▸ hc)
    exact ((h b).add ih d).mono (by simp)

end Play

/-! ## I rank and positive synthesis -/

structure Iso (k : ℕ) (i : ℝ → Datum) (a : ℝ) : Prop where
  mem : i a ∈ good 0
  cd (g) : ContDiffAt ℝ k (fun b => i b g) a

lemma Iso.congr {i j : ℝ → Datum} (h : Iso k i a) (he : j =ᶠ[𝓝 a] i) :
    Iso k j a where
  mem := he.self_of_nhds.symm ▸ h.mem
  cd g := (h.cd g).congr_of_eventuallyEq (he.mono fun _ e => congrFun e g)

lemma Iso.add {i j : ℝ → Datum} (h : Iso k i a) (h' : Iso k j a) :
    Iso k (fun b => i b + j b) a :=
  ⟨(good 0).add_mem h.mem h'.mem, fun g => (h.cd g).add (h'.cd g)⟩

lemma Iso.smul {i : ℝ → Datum} {c : ℝ → ℝ} (h : Iso k i a) (hc : ContDiffAt ℝ k c a) :
    Iso k (fun b => c b • i b) a :=
  ⟨(good 0).smul_mem _ h.mem, fun g => hc.smul (h.cd g)⟩

lemma Iso.sum {ι : Type*} {i : ι → ℝ → Datum} (h : ∀ r, Iso k (i r) a) (s : Finset ι) :
    Iso k (fun b => ∑ r ∈ s, i r b) a where
  mem := (good 0).sum_mem (fun r _ => (h r).mem)
  cd g := by simp only [Finset.sum_apply]; exact ContDiffAt.sum (fun r _ => (h r).cd g)

/-- Variable I-reading generator, with free coefficient parameter in (-1, 1)
at the cost of an isotropic shift. -/
structure Stroke (B : Booth) (k n : ℕ) (a : ℝ) (color : Bool) where
  v : ℝ → Datum
  cd (g) : ContDiffAt ℝ k (fun b => v b g) a
  mem : ∀ᶠ b in 𝓝 a, v b ∈ good n
  i : ℝ → Datum
  iso : ∀ᶠ b in 𝓝 a, Iso k i b
  tag : ℕ
  t : ℝ × ℝ → Seed
  f : ℝ × ℝ → Launch
  play : ∀ᶠ b in 𝓝 a, ∀ x : ℝ, |x| < 1 →
    B.Play k b t f (i b + x • v b) {(color, tag)} (b, x)

/-- I rank in degree `n`. -/
def ISpan (B : Booth) (k n : ℕ) : Prop :=
  ∀ (a : ℝ) (c : Bool) (N : ℕ) (M : Submodule ℝ Datum), M ≤ good n →
    (∀ u : B.Stroke k n a c, N ≤ u.tag → u.v a ∈ M) →
    M = good n

variable {K : Set P} {T : ℝ × P → Datum}

/-- Realize prescribed readings up to isotropic shift `i`. -/
def Plays (B : Booth) (k : ℕ) (K : Set P) (T : ℝ × P → Datum) (S : Set Slot)
    (t : ℝ × P → Seed) (f : ℝ × P → Launch) (i : ℝ → Datum) (a : ℝ) : Prop :=
  (∀ᶠ b in 𝓝 a, Iso k i b) ∧
    Along K a fun q => B.Play k q.1 t f (i q.1 + T q) S q

def band (c : Bool) : Set Slot := {s | s.1 = c}

lemma Stroke.realize {c : Bool} (s : B.Stroke k n a c)
    (hK : IsCompact K) {r : ℝ × P → ℝ}
    (hr : Along K a (ContDiffAt ℝ k r)) :
    ∃ t f i, B.Plays k K (fun q => r q • s.v q.1) {(c, s.tag)} t f i a := by
  have cont : ContinuousOn (fun p => |r (a, p)|) K := fun p hp =>
    (((hr p hp).self_of_nhds.continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).abs).continuousWithinAt
  obtain ⟨C, hC⟩ := hK.bddAbove_image cont
  let D := Real.sqrt (max (C+1) 1)
  have posD : 0 < D := Real.sqrt_pos.mpr (zero_lt_one.trans_le (le_max_right ..))
  have ne : D^2 ≠ 0 := pow_ne_zero _ posD.ne'
  let φ (q : ℝ × P) := (q.1, r q / D^2)
  refine ⟨(fun q => D^2 • s.t (φ q)), (fun q => D • s.f (φ q)), (fun b => D^2 • s.i b),
    s.iso.mono (fun _ h => h.smul contDiffAt_const), fun p hp => ?_⟩
  have bound : |r (a, p)| < D^2 := by
    rw [show D = _ by rfl, Real.sq_sqrt (zero_le_one.trans (le_max_right ..))]
    exact (hC (mem_image_of_mem _ hp)).trans_lt ((lt_add_one _).trans_le (le_max_left ..))
  filter_upwards [continuous_fst.continuousAt.eventually s.play, hr p hp,
    (hr p hp).self_of_nhds.continuousAt.abs.eventually (gt_mem_nhds bound)]
    with q hq hr hlt
  have hφ : ContDiffAt ℝ k φ q := contDiffAt_fst.prodMk (hr.div contDiffAt_const ne)
  have hx : |r q / D^2| < 1 := by
    rwa [abs_div, abs_of_pos (sq_pos_of_pos posD), div_lt_one (sq_pos_of_pos posD)]
  have pl := ((hq _ hx).comp (m := φ) (q := q) hφ).scale (contDiffAt_const (c := D))
  rwa [smul_add, smul_smul, mul_div_cancel₀ _ ne] at pl

private lemma ISpan.source (h : B.ISpan k n) (hK : IsCompact K)
    (hT : Along K a fun q => T q ∈ good n ∧
      ∀ g, ContDiffAt ℝ k (fun w => T w g) q)
    (c : Bool) :
    ∃ t f i, B.Plays k K T (band c) t f i a := by
  obtain ⟨m, u, fit, inj, hf⟩ := exists_fit (good n) (J := B.Stroke k n a c)
    Stroke.tag Stroke.v Stroke.mem Stroke.cd
    (fun N M hm hs => h a c N M hm hs)
  let r (b : Fin m) (q : ℝ × P) := fit q.1 (T q) b
  have hr (b) : Along K a (ContDiffAt ℝ k (r b)) := by
    intro p hp
    filter_upwards [continuous_fst.continuousAt.eventually hf, hT p hp] with q hq ht
    exact contDiffAt_pi.mp (hq.smooth rfl contDiffAt_fst ht.2) b
  choose t f i play using fun b => (u b).realize hK (hr b)
  refine ⟨fun q => ∑ b, t b q, fun q => ∑ b, f b q, fun x => ∑ b, i b x, ?_,
    fun p hp => ?_⟩
  · exact (eventually_all.mpr fun b => (play b).1).mono fun _ h => Iso.sum h _
  filter_upwards [continuous_fst.continuousAt.eventually hf, hT p hp,
    eventually_all.mpr fun b => (play b).2 p hp] with q hq ht ps
  have eq : ∑ b, r b q • (u b).v q.1 = T q := hq.exact_fit ht.1
  have inj' : Function.Injective (fun b => (c, (u b).tag)) :=
    fun _ _ e => inj (congrArg Prod.snd e)
  have g := Play.sum inj' ps Finset.univ
  rw [Finset.sum_add_distrib, eq] at g
  exact g.mono (by rintro _ ⟨_, _, rfl⟩; rfl)

variable {S : Set Slot} {t u v : ℝ × P → Seed} {f g h : ℝ × P → Launch}
  {i j₀ o : ℝ → Datum}

lemma Plays.eventually (hp : B.Plays k K T S t f i a) (hK : IsCompact K) :
    ∀ᶠ b in 𝓝 a, B.Plays k K T S t f i b :=
  hp.1.eventually_nhds.and (hp.2.eventually hK)

private lemma Plays.mix
    (ht : B.Plays k K T (band false) t f i a)
    (hu : B.Plays k K T (band true) u g j₀ a)
    {c d : ℝ → ℝ} (hc : ContDiff ℝ k c) (hd : ContDiff ℝ k d)
    (hs : ∀ b, c b ^ 2 + d b ^ 2 = 1)
    (he : ∀ᶠ b in 𝓝 a, o b = c b ^ 2 • i b + d b ^ 2 • j₀ b ∧
      (∀ p, v (b, p) = c b ^ 2 • t (b, p) + d b ^ 2 • u (b, p)) ∧
      ∀ p, h (b, p) = c b • f (b, p) + d b • g (b, p)) :
    B.Plays k K T univ v h o a := by
  constructor
  · filter_upwards [ht.1, hu.1, he.eventually_nhds] with b hi hj he
    exact ((hi.smul (hc.contDiffAt.pow 2)).add (hj.smul (hd.contDiffAt.pow 2))).congr
      (he.mono fun _ e => e.1)
  · intro p hp
    filter_upwards [ht.2 p hp, hu.2 p hp,
      continuous_fst.continuousAt.eventually he.eventually_nhds] with q ht hu he
    have disj : Disjoint (band false) (band true) :=
      disjoint_left.mpr fun _ x y => by cases x.symm.trans y
    have pl := (ht.scale ((hc.comp contDiff_fst).contDiffAt)).add
      (hu.scale ((hd.comp contDiff_fst).contDiffAt)) disj
    simp only [Function.comp_apply] at pl
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hs, one_smul,
      ← he.self_of_nhds.1] at pl
    have ev := (continuous_fst.continuousAt (x := q)).eventually he
    exact (pl.mono (subset_univ _)).congr (ev.mono fun _ e => e.2.1 _)
      (ev.mono fun _ e => e.2.2 _)

lemma ISpan.play (hs : B.ISpan k n) (hK : IsCompact K)
    (hT : ∀ a, Along K a fun q => T q ∈ good n ∧
      ∀ g, ContDiffAt ℝ k (fun w => T w g) q) :
    ∃ t f i, ∀ a, B.Plays k K T univ t f i a := by
  have src (c : Bool) (a : ℝ) :
      ∃ r : (ℝ × P → Seed) × (ℝ × P → Launch) × (ℝ → Datum), ∀ᶠ b in 𝓝 a,
        B.Plays k K T (band c) r.1 r.2.1 r.2.2 b := by
    obtain ⟨t, f, i, h⟩ := hs.source hK (hT a) c
    exact ⟨(t, f, i), h.eventually hK⟩
  let c (z : ℝ) := (1-z^2)/(1+z^2)
  let d (z : ℝ) := (2*z)/(1+z^2)
  obtain ⟨r, hr⟩ := glue_real (src false) (src true) (fun u v _ z =>
    (c z ^ 2 • u.1 + d z ^ 2 • v.1,
      c z • u.2.1 + d z • v.2.1, c z ^ 2 • u.2.2 + d z ^ 2 • v.2.2))
    (by intros; simp [d]) (by intros; simp [c])
  have cc : ContDiff ℝ k c := (contDiff_const.sub (contDiff_id.pow _)).div
    (contDiff_const.add (contDiff_id.pow _)) (fun z => by change 1 + z^2 ≠ 0; positivity)
  have cd : ContDiff ℝ k d := (contDiff_const.mul contDiff_id).div
    (contDiff_const.add (contDiff_id.pow _)) (fun z => by change 1 + z^2 ≠ 0; positivity)
  have e (z) : c z ^ 2 + d z ^ 2 = 1 := by
    dsimp [c, d]
    field_simp
    ring
  refine ⟨fun q => (r q.1).1 q, fun q => (r q.1).2.1 q, fun a => (r a).2.2 a, fun a => ?_⟩
  obtain ⟨u, v, χ, hu, hv, hχ, -, he⟩ := hr a
  have hx : ContDiff ℝ k χ := hχ.of_le (by exact_mod_cast (le_top : (k:ℕ∞) ≤ ⊤))
  refine hu.mix hv (cc.comp hx) (cd.comp hx) (fun _ => e _) ?_
  filter_upwards [he] with b eq
  rw [eq]
  exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩

/-! ## Generator criterion -/

/-- Cancel an unwanted E reading in an I generator. -/
lemma ESpan.cancel (hs : B.ESpan k)
    (u : SpanData k n a) {d : ℝ → Launch} (e : ℝ → Datum)
    (h : ∀ᶠ b in 𝓝 a, B.ticket b (u.t b) (d b) (u.v b) (e b) ∧ e b ∈ good n)
    (cd : ∀ g, ContDiffAt ℝ k (fun b => e b g) a) :
    ∃ t, SeedAt 1 k t a ∧ ∀ᶠ b in 𝓝 a, B.ticket b (t b) (d b) (u.v b) 0 := by
  obtain ⟨s, hsolve⟩ := hs.exists_synth a n
  refine ⟨fun b => u.t b + -s b (e b),
    u.smooth.add (hsolve.self_of_nhds.smooth rfl contDiffAt_id cd).neg, ?_⟩
  filter_upwards [h, hsolve] with b hb hs
  simpa using B.add hb.1 (B.neg (hs.ticket hb.2))

/-- I generator, still possibly with a reading at E. `d` is the signed
launch density. -/
structure Gen (B : Booth) (k n : ℕ) (a : ℝ) (d : ℝ → Launch) extends SpanData k n a where
  canceled_by : ∃ e : ℝ → Datum,
    (∀ᶠ b in 𝓝 a, B.ticket b (t b) (d b) (v b) (e b) ∧ e b ∈ good n) ∧
    ∀ g, ContDiffAt ℝ k (fun b => e b g) a

lemma Gen.cancel (hs : B.ESpan k) {d : ℝ → Launch} (u : B.Gen k n a d) :
    ∃ t, SeedAt 1 k t a ∧
      ∀ᶠ b in 𝓝 a, B.ticket b (t b) (d b) (u.v b) 0 := by
  obtain ⟨e, h, cd⟩ := u.canceled_by
  exact hs.cancel u.toSpanData e h cd

lemma SpanData.iso (u : SpanData k 0 a) : ∀ᶠ b in 𝓝 a, Iso k u.v b := by
  filter_upwards [u.mem.eventually_nhds, (u.cd 1).eventually (by simp)] with b hb hd
  refine ⟨hb.self_of_nhds, fun g => hd.congr_of_eventuallyEq (hb.mono fun z h => ?_)⟩
  exact (good_zero_order h g).trans (good_zero_order h 1).symm

lemma ESpan.stroke (hs : B.ESpan k) {d r : ℝ → Launch}
    (u : B.Gen k 0 a d) (v : B.Gen k n a r)
    (ψ : ℝ × ℝ → Launch) {c : Bool} {tag : ℕ}
    (hp : ∀ᶠ b in 𝓝 a, ∀ x : ℝ, |x| < 1 →
      PhaseAt 1 k ψ (b, x) ∧ ψ (b, x)^2 = d b + x • r b ∧
      ∀ y z, ψ (b, x) y z ≠ 0 → B.label b y z = some (c, tag)) :
    ∃ s : B.Stroke k n a c, s.v = v.v ∧ s.tag = tag := by
  obtain ⟨t, ht, hu⟩ := u.cancel hs
  obtain ⟨w, hw, hv⟩ := v.cancel hs
  refine ⟨⟨v.v, v.cd, v.mem, u.v, u.toSpanData.iso, tag,
    fun z => t z.1 + z.2 • w z.1, ψ, ?_⟩, rfl, rfl⟩
  filter_upwards [hu, hv, hp, ht.eventually one_ne_zero, hw.eventually one_ne_zero]
    with b hu hv hp ht hw
  intro x hx
  obtain ⟨hf, eq, l⟩ := hp x hx
  refine ⟨(ht.comp (q := (b, x)) contDiffAt_fst).add
    ((hw.comp (q := (b, x)) contDiffAt_fst).smul contDiffAt_snd), hf, ?_,
    fun _ _ e => ⟨_, rfl, l _ _ e⟩⟩
  rw [eq]
  simpa using B.add hu (B.smul x hv)

/-! ## GDesign Ω for the I tangent -/

def word (σ : ℝ × ℝ) (p : Knob Ω) : V 3 → Trip :=
  (Secondary.blend p.2.1)^2 • ((fun _ => (σ.1, σ.2, (0:V 3))) + Pole.reading (Pole.request p))

lemma word_tangent (σ) (p : Knob Ω) (θ) : θ ⬝ᵥ (word σ p θ).2.2 = 0 := by
  change θ ⬝ᵥ _ • ((0 : V 3) + (Pole.reading _ _).2.2) = 0
  rw [zero_add, dotProduct_smul, Pole.reading_tan, smul_zero]

structure IResult (B : Booth) (k : ℕ) (t : Knob Ω → Seed) (f : Knob Ω → Launch)
    (σ : ℝ → ℝ × ℝ) (p : Knob Ω) : Prop where
  play : B.Play k p.1 t f (framed (word (σ p.1) p)) univ p
  zero : Secondary.blend p.2.1 = 0 → t p = 0 ∧ f p = 0

lemma ISpan.design (hs : B.ISpan k 4) :
    ∃ t f σ, ContDiff ℝ k σ ∧ ∀ a, ∀ w ∈ rack Ω,
      ∀ᶠ p in 𝓝 (a, w, 0), B.IResult k t f σ p := by
  let K := rack Ω ×ˢ ({0} : Set Pole.Mark)
  have hK : IsCompact K := (Secondary.compact (Ω := Ω)).prod isCompact_singleton
  let R (p : Knob Ω) := framed (Pole.reading (Pole.request p))
  have hR (a) : Along K a fun q => R q ∈ good 4 ∧
      ∀ g, ContDiffAt ℝ k (fun w => R w g) q := by
    refine fun _ _ => .of_forall fun q => ⟨Pole.good_reading _, fun g => ?_⟩
    have h := Pole.reading_cd (Pole.request_cd q k) (contDiffAt_const (c := g.ang))
    exact h.fst.prodMk (h.snd.fst.prodMk (contDiffAt_const.matrix_mulVec h.snd.snd))
  obtain ⟨t, f, i, h⟩ := hs.play hK hR
  have hi (a) : Iso k i a := (h a).1.self_of_nhds
  let σ (a) := ((i a 1).1, (i a 1).2.1)
  let s (p : Knob Ω) := Secondary.blend p.2.1
  refine ⟨fun p => s p ^ 2 • t p, fun p => s p • f p, σ,
    contDiff_iff_contDiffAt.mpr (fun a =>
      ((hi a).cd 1).fst.prodMk ((hi a).cd 1).snd.fst), fun a w hw => ?_⟩
  filter_upwards [(h a).2 (w, 0) ⟨hw, rfl⟩] with p hp
  have cs : ContDiffAt ℝ k s p := blend_cd.comp_contDiffAt _ contDiffAt_snd.fst
  constructor
  · have e : framed (fun _ => ((σ p.1).1, (σ p.1).2, 0)) = i p.1 := by
      funext g
      refine Eq.trans ?_ (good_zero_order (hi p.1).mem g).symm
      simp [framed, σ]
    rw [word, framed_smul, framed_add, e]
    exact hp.scale cs
  · intro h
    simp [s, h]

end Booth
end

/-!
# Construction of the raw family and steering assembly

Combines the two-correction lemma and the span capacities.
-/

open Secondary
variable {Ω : Type} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [Secondary Ω]

open Set Filter
open scoped Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Cyl Render
open Geometry Geometry.Sheet

variable {δ ε : ℝ} {n k l m : ℕ} (W : Stage.Show δ ε n)

def engine : System :=
  ⟨fun a => (W.stage a 0).seed, cut 0.206, equation⟩

theorem solves (y : Seed) :
    (engine W).Solves y ↔ ExactSeed (cut 0.206) y := by
  unfold ExactSeed stressOp; rfl

def atI (S : Stage) (y : Seed) := (meterI S).read (gi y.1)
def atE (S : Stage) (y : Seed) := (meterE S).read (ge y.1)

structure Accurate (B : Booth) : Prop where
  admits {a t d i e} : B.ticket a t d i e →
    (engine W).Admits ((engine W).base a) t d
  slots {a t d i e x v} : B.ticket a t d i e → B.label a x v ≠ none →
    ((engine W).base a).2 x v = 0 ∧ t.2 x v = 0
  i {a t d i e} : B.ticket a t d (framed i) e →
    (∀ θ, rad θ = 1 → θ ⬝ᵥ (i θ).2.2 = 0) →
    ∀ θ, rad θ = 1 → atI (W.stage a 0) t θ = i θ
  e {a t d i e} : B.ticket a t d i (framed e) →
    (∀ θ, rad θ = 1 → θ ⬝ᵥ (e θ).2.2 = 0) →
    ∀ θ, rad θ = 1 → atE (W.stage a 0) t θ = e θ

structure Tools (B : Booth) (k l m : ℕ) : Prop extends Accurate W B where
  first : (engine W).Step l m
  second : (engine W).Step (k+6) l
  high : m+2 ≤ n
  eHigh : B.ESpan m
  eLow : B.ESpan l
  iHigh : B.ISpan m 4

namespace Build

open Steer.System

variable {D : GDesign Ω} {η : ℝ → ℝ} {B : Booth}

def dial (p : Raw Ω) : Setting Ω := (p.1.1, p.1.2.1)
def blank (q : Setting Ω) : Raw Ω := ((q.1, q.2, 0), 0)

def mark0 (a : ℝ) (w : Ω) : Raw Ω := blank (a, w)

def germ (J : Raw Ω → Prop) : Prop :=
  ∀ a, ∀ w ∈ rack Ω, ∀ᶠ p in 𝓝 (mark0 a w), J p

lemma germ.mono {F G : Raw Ω → Prop} (h : germ F) (le : ∀ p, F p → G p) : germ G :=
  fun a w hw => (h a w hw).mono le

omit [Secondary Ω] in
lemma dial_cd {j : ℕ∞ω} {p : Raw Ω} : ContDiffAt ℝ j dial p :=
  contDiffAt_fst.fst.prodMk contDiffAt_fst.snd.fst

omit [Secondary Ω] in
lemma blank_cd {j : ℕ∞ω} {q : Setting Ω} : ContDiffAt ℝ j blank q :=
  (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const)).prodMk contDiffAt_const

lemma germ_dial {F : Setting Ω → Prop} (h : ∀ a, Along (rack Ω) a F) :
    germ (fun p => F (dial p)) :=
  fun a w hw => (dial_cd (j := 0)).continuousAt.eventually (h a w hw)

abbrev zeroStage (p : Raw Ω) := W.stage p.1.1 0

def origin (p : Raw Ω) := (zeroStage W p).seed

def endcap (p : Raw Ω) := (W.stage p.1.1 (-(p.2^4))).seed

omit [Secondary Ω] in
theorem origin_reg (p : Raw Ω) : SeedAt 1 n (origin W) p :=
  (W.seedAt (W.allowed p.1.1)).comp
    (q := p) (m := fun z => (z.1.1, 0)) (contDiffAt_fst.fst.prodMk contDiffAt_const)

/-- Combined tangent and readings. -/
structure Intro (k m : ℕ) (D : GDesign Ω) (η : ℝ → ℝ) (t : Raw Ω → Seed) (f : Raw Ω → Launch)
    (σ : ℝ → ℝ × ℝ) (F : Entry Ω) : Prop where
  iso : ContDiff ℝ m σ
  reg : ∀ a, ∀ w ∈ rack Ω, SeedAt 1 m t (mark0 a w) ∧ PhaseAt 1 m f (mark0 a w)
  probe : germ (fun p => (engine W).ProbeOk (origin W p) (t p) (f p))
  stop : germ (fun p => Secondary.blend p.1.2.1 = 0 → t p = 0 ∧ f p = 0)
  at_i : germ (fun p => ∀ θ, rad θ = 1 →
    atI (zeroStage W p) (t p) θ = Booth.word (σ p.1.1) p.1 θ)
  at_e : germ (fun p => ∀ θ, rad θ = 1 →
    atE (zeroStage W p) (t p) θ = F (dial p) θ)
  hit : ∀ a, Along (rack Ω) a fun p => Hit k (stageOne D) F (η p.1) p

variable {W} (A : Tools W B k l m)

include A in
theorem intro_exists (H : Excellent W) (D₀ : Spec m D)
    (he : Continuous η) (hp : ∀ a, 0 < η a) :
    ∃ t f σ F, Intro W k m D η t f σ F := by
  have le := A.first.le
  have le' := A.second.le
  obtain ⟨y, F, hE⟩ := A.eHigh.approx D₀.aim_one (j := k) (by omega) he hp
  obtain ⟨z, f, σ, hσ, hI⟩ := A.iHigh.design (Ω := Ω)
  let t p := z p.1 + y (dial p)
  have h : germ (fun p => B.IResult m z f σ p.1 ∧
      B.EResult m k (stageOne D) η y F (dial p)) :=
    fun a w hw => ((continuous_fst.tendsto (mark0 a w)).eventually (hI a w hw)).and
      (germ_dial hE a w hw)
  have ticket {p : Raw Ω} (hz : B.IResult m z f σ p.1)
      (hy : B.EResult m k (stageOne D) η y F (dial p)) :
      B.ticket p.1.1 (t p) (f p.1 ^ 2) (framed (Booth.word (σ p.1.1) p.1))
        (framed (F (dial p))) := by
    simpa only [t, add_zero, zero_add] using B.add hz.play.ticket hy.ticket
  refine ⟨t, fun p => f p.1, σ, F, hσ, ?_, h.mono ?_, h.mono ?_, h.mono ?_, h.mono ?_,
    fun a w hw => (hE a w hw).mono fun _ hy => hy.hit⟩
  · intro a w hw
    obtain ⟨hz, hy⟩ := (h a w hw).self_of_nhds
    exact ⟨(hz.play.t_sm.comp contDiffAt_fst).add (hy.smooth.comp dial_cd),
      hz.play.f_sm.comp contDiffAt_fst⟩
  · rintro p ⟨hz, hy⟩
    have zero (x v) (hne : f p.1 x v ≠ 0) :
        (origin W p).2 x v = 0 ∧ (t p).2 x v = 0 := by
      obtain ⟨s, -, hs⟩ := hz.play.supp x v hne
      exact A.slots (ticket hz hy) (by rw [hs]; simp)
    refine ⟨(solves W _).2 (H.exact p.1.1).self_of_nhds, ?_, ?_, A.admits (ticket hz hy)⟩
    · funext x v
      simp only [Pi.mul_apply, Pi.zero_apply]
      by_cases he : f p.1 x v = 0
      · rw [he, mul_zero]
      · rw [(zero _ _ he).1, zero_mul]
    · funext x v
      simp only [Pi.mul_apply, Pi.zero_apply]
      by_cases he : f p.1 x v = 0
      · rw [he, mul_zero]
      · rw [(zero _ _ he).2, zero_mul]
  · rintro p ⟨hz, hy⟩ hp
    exact ⟨show t p = 0 by simp [t, (hz.zero hp).1, hy.zero hp], (hz.zero hp).2⟩
  · rintro p ⟨hz, hy⟩
    exact A.i (ticket hz hy) (fun _ _ => Booth.word_tangent ..)
  · rintro p ⟨hz, hy⟩
    exact A.e (ticket hz hy) hy.tan

variable {t : Raw Ω → Seed} {f : Raw Ω → Launch} {σ : ℝ → ℝ × ℝ} {F : Entry Ω}
  (I : Intro W k m D η t f σ F)

variable (W)
def showSeed (t : Raw Ω → Seed) (f : Raw Ω → Launch) (r : Raw Ω → Seed) :=
  first (origin W) t f r

omit [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [Secondary Ω] in
theorem show_zero (t f r) {p : Raw Ω} (hp : p.2 = 0) :
    showSeed W t f r p = origin W p := by simp [showSeed, first, pulse, hp]

structure Pass (l : ℕ) (t : Raw Ω → Seed) (f : Raw Ω → Launch) (r : Raw Ω → Seed) : Prop where
  reg : ∀ a, ∀ w ∈ rack Ω, SeedAt 1 l r (mark0 a w)
  exact : germ (fun p => ExactSeed (cut 0.206) (showSeed W t f r p))
  stop : germ (fun p => Secondary.blend p.1.2.1 = 0 → showSeed W t f r p = endcap W p)

omit [Secondary Ω] in
private theorem to_end {j : ℕ∞ω} {p : Raw Ω} :
    ContDiffAt ℝ j (fun p : Raw Ω => (p.1.1, -(p.2^4))) p :=
  contDiffAt_fst.fst.prodMk (contDiffAt_snd.pow 4).neg

variable {W}

include A I in
theorem pass_one [FiniteDimensional ℝ Ω] (H : Excellent W) : ∃ r, Pass W l t f r := by
  let s (z : ℝ × ℝ) := (W.stage z.1 z.2).seed
  let d (p : Raw Ω) := (-1:ℝ) • divSeed s (p.1.1, -(p.2^4))
  have hstop : germ (fun p => Secondary.blend p.1.2.1 = 0 → showSeed W t f d p = endcap W p) := by
    refine I.stop.mono ?_
    intro p h hp
    simp only [showSeed, first, pulse, (h hp).1, (h hp).2,
      show ((0, 0) : Seed) = 0 from rfl, smul_zero, add_zero]
    have e := smul_divSeed s (p.1.1, -(p.2^4))
    dsimp only [d]
    rw [smul_smul, mul_neg_one, e]
    exact add_sub_cancel ..
  have hz : germ (Ω := Ω) (fun p => (engine W).Solves (endcap W p)) := by
    intro a w hw
    have e : Tendsto (fun p : Raw Ω => (p.1.1, -(p.2^4))) (𝓝 (mark0 a w)) (𝓝 (a, 0)) := by
      simpa [mark0, blank] using (to_end (j := 0) (p := mark0 a w)).continuousAt.tendsto
    exact (e.eventually (H.exact a)).mono fun _ h => (solves W _).2 h
  obtain ⟨r, hr⟩ := A.first.correct_first (fun p : Raw Ω => p.1.1) (origin W) t f d
  have hi := A.high
  have hd (a w) : SeedAt 1 m d (mark0 a w) := by
    have h : SeedAt 1 (m+1) s (a, -((0:ℝ)^4)) := by
      simpa using (W.seedAt (W.allowed a)).of_le (j := m+1) (by omega)
    have dv : SeedAt 1 m (divSeed s) (a, -((0:ℝ)^4)) := by
      rw [zero_pow (by decide : 4 ≠ 0), neg_zero] at *
      exact h.divSeed
    exact (dv.comp (q := mark0 a w) to_end).smul contDiffAt_const
  have out := fun a w hw => hr (a, w, 0) contDiffAt_fst.fst
    ((origin_reg W _).of_le (by omega)) (I.reg a w hw).1 (I.reg a w hw).2 (hd a w) rfl
    (I.probe a w hw)
  refine ⟨r, fun a w hw => (out a w hw).1,
    fun a w hw => (out a w hw).2.mono fun _ e => (solves W _).1 e.1, fun a w hw => ?_⟩
  filter_upwards [(out a w hw).2, hstop a w hw, hz a w hw] with p he hs hz hp
  have e := hs hp
  rw [← e] at hz
  exact (he.2 hz).trans e

variable {j : ℕ} {r : Raw Ω → Seed}

def preload (W : Stage.Show δ ε n) (r : Raw Ω → Seed) (p : Setting Ω) (x : V 3) : ℝ :=
  (atE (W.stage p.1 0) (r (blank p)) x).1

def eMeter (W : Stage.Show δ ε n) (p : Raw Ω) := meterE (zeroStage W p)

omit [Secondary Ω] in
theorem ready (W : Stage.Show δ ε n) (p : Raw Ω) (le : j ≤ n) : Meter.Ready j (eMeter W) p :=
  ((readyE (W.smooth_zero _).toSoftAt (W.valid_zero _).toDry).comp
    (b := p) (a := fun z => z.1.1) contDiffAt_fst.fst).of_le (by omega)

omit [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [Secondary Ω] in
theorem read_base (W : Stage.Show δ ε n) (p : Raw Ω) {x : V 3} (hx : rad x = 1) :
    atE (zeroStage W p) (origin W p) x = 0 := by
  have e := readE (W.valid_zero p.1.1) hx
  rw [W.m_eq] at e
  exact e

private theorem chamber {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : P} {t : P → Seed} (h : SeedAt 1 j t p) :
    ChamberAt j (fun z => ge (t z).1) p :=
  chamberAt_back (fun _ hx => h.fst.smooth hx) .e

omit [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [Secondary Ω] in
theorem metric (p : Raw Ω) :
    (showSeed W t f r p).1 =
      (origin W p).1 + p.2^2 • (t p).1 + p.2^4 • (r p).1 := by
  simp only [showSeed, first, pulse, Prod.fst_add, Prod.smul_fst, smul_zero, add_zero]

include I in
private theorem preload_stop (pr : Pass W l t f r) :
    ∀ a, Along (rack Ω) a fun q => Secondary.blend q.2 = 0 → ∀ x, rad x = 1 → preload W r q x = -1 := by
  intro a w hw
  have hb := (blank_cd (j := 0) (q := (a, w))).continuousAt
  filter_upwards [hb.eventually ((pr.reg a w hw).eventually one_ne_zero),
    hb.eventually ((pr.stop a w hw).and (I.stop a w hw)).eventually_nhds]
    with q hreg hs stop x hx
  let p (z : ℝ) : Raw Ω := ((q.1, q.2, 0), z)
  have hnear : Tendsto p (𝓝 0) (𝓝 (blank q)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  let S := W.stage q.1 0
  have hS := W.valid_zero q.1
  have hp : 0 < S.bE 0 := hS.bE_pos (edgeE hS.toDry)
  let F (z : ℝ) := (meterE S).value (ge (r (p z)).1) x 0
  let u (z : ℝ) := -(z^4)
  let G (z : ℝ) := - ((W.stage q.1 (u z)).bE 0 / S.bE 0)
  have eu : u 0 = 0 := by simp [u]
  have hu : Tendsto u (𝓝 0) (𝓝 0) := by
    have h : Tendsto u _ (𝓝 (u 0)) := (continuous_id.pow 4).neg.tendsto 0
    simpa only [eu] using h
  have hc : F =ᶠ[𝓝[≠] 0] G := by
    filter_upwards [(hnear.eventually hs).filter_mono nhdsWithin_le_nhds,
      ((tendsto_const_nhds.prodMk_nhds hu).eventually
        (W.eventually_allowed (W.allowed q.1))).filter_mono
        nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hm hn
    let L := W.stage q.1 (u z)
    have e : L.g = S.g + z^4 • (r (p z)).1 := by
      change (endcap W (p z)).1 = _
      rw [← hz.1 stop, metric, (hz.2 stop).1, Prod.fst_zero, smul_zero, add_zero]
      rfl
    have ef := fixed_valueE (U := S) (W.valid _ _ hm) hx
    have e₀ : (meterE S).value (ge S.g) x 0 = 0 :=
      congrArg Prod.fst (read_base W (p z) hx)
    have ev : 0 + z^4 * F z = u z * ((W.stage q.1 (u z)).bE 0 / S.bE 0) := by
      rw [W.m_eq] at ef
      rw [← ef, e, ge, back_add, back_smul, Meter.value_add, Meter.value_smul,
        Pi.add_apply]
      rw [ge] at e₀
      rw [e₀]
      rfl
    apply mul_left_cancel₀ (pow_ne_zero 4 (show z ≠ 0 from hn))
    rw [zero_add] at ev
    rw [ev]
    simp only [G, u, neg_mul, mul_neg]
  have limG : Tendsto G (𝓝 0) (𝓝 (-1)) := by
    have hb := (W.smooth _ _ (W.allowed q.1)).bE hS.toDry (edgeE hS.toDry)
    have h : Tendsto (fun z => (W.stage q.1 (u z)).bE 0) (𝓝 0) (𝓝 (S.bE 0)) :=
      (hb.continuousAt.tendsto.comp (f := fun z => ((q.1, u z), (0:ℝ)))
        ((tendsto_const_nhds.prodMk_nhds hu).prodMk_nhds tendsto_const_nhds) :)
    have e : Tendsto G (𝓝 0) (𝓝 (- (S.bE 0 / S.bE 0))) := (h.div_const _).neg
    rw [div_self hp.ne'] at e
    exact e
  have limF : ContinuousAt F 0 := by
    have hr := hreg.comp (q := (0 : ℝ)) (m := p)
      (contDiffAt_const.prodMk contDiffAt_id)
    have rd : Meter.Ready 0 (fun _ : ℝ => meterE S) 0 :=
      (readyE hS.soft hS.toDry).of_le (Nat.zero_le _)
    exact (rd.value (chamber (hr.of_le (Nat.zero_le _))) contDiffAt_const rd.x0).continuousAt
  exact tendsto_nhds_unique (limF.tendsto.mono_left nhdsWithin_le_nhds)
    ((limG.mono_left nhdsWithin_le_nhds).congr' hc.symm)

include A I in
theorem two_aim (pr : Pass W l t f r) (D₀ : Spec l D) :
    Aim l (stageTwo D (preload W r)) := by
  have le := A.first.le.trans (le_trans (Nat.le_add_right _ _) A.high)
  refine D₀.aim_two (fun a w hw => ?_)
  filter_upwards [preload_stop I pr a w hw, (blank_cd (j := 0)).continuousAt.eventually
    ((pr.reg a w hw).eventually one_ne_zero)] with q hz hr x hx
  refine ⟨?_, fun e => hz e x hx⟩
  have h : ContDiffAt ℝ l (fun z : Setting Ω × V 3 => blank z.1) (q, x) :=
    blank_cd.comp _ contDiffAt_fst
  have rd := (ready W _ le).comp h
  exact rd.value ((chamber hr).comp (a := fun z => blank z.1) (b := (q, x)) h) contDiffAt_snd rd.x0

include I in
theorem show_reg (pr : Pass W l t f r) (hl : l ≤ n) (hm : l ≤ m) {w} (hw : w ∈ rack Ω) (a) :
    SeedAt 1 l (showSeed W t f r) (mark0 a w) :=
  first_reg ((origin_reg W _).of_le hl) ((I.reg a w hw).1.of_le hm)
    ((I.reg a w hw).2.of_le hm) (pr.reg a w hw)

include A I in
theorem pass_two [FiniteDimensional ℝ Ω] (pr : Pass W l t f r) (D₀ : Spec l D)
    (he : Continuous η) (hp : ∀ a, 0 < η a) :
    ∃ r' G, Pass W (k+6) t f r' ∧ ∀ a, Along (rack Ω) a fun q =>
      Hit k (stageTwo D (preload W r)) G (η q.1) q ∧ ∀ x, rad x = 1 →
      preload W r' q x = preload W r q x + (G q x).1 := by
  have le := A.second.le
  obtain ⟨y, G, hy⟩ := A.eLow.approx (two_aim A I pr D₀) (j := k) (by omega) he hp
  let x := showSeed W t f r
  obtain ⟨u, h⟩ := A.second.correct_second (fun p : Raw Ω => p.1.1) x (fun p => y (dial p))
  let r' (p : Raw Ω) := r p + y (dial p) + p.2 • u p
  have eq : showSeed W t f r' = second x (fun p => y (dial p)) u := by
    funext p
    rw [second]
    dsimp only [x, r', showSeed, first]
    rw [smul_add, smul_add, smul_smul, ← pow_succ]
    simp only [add_assoc]
  have hm := A.first.le
  have hi := A.high
  have yd (a w) (hw : w ∈ rack Ω) :
      SeedAt 1 l (fun p => y (dial p)) (mark0 a w) :=
    (hy a w hw).self_of_nhds.smooth.comp (q := mark0 a w) (m := dial) dial_cd
  have yt (a w) (hw : w ∈ rack Ω) : ∀ᶠ q in 𝓝 (a, w, 0),
      (engine W).Admits (x (q, 0)) (y (dial (q, 0))) 0 := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
      (germ_dial hy a w hw)] with q hq
    dsimp only [x]
    rw [show_zero W _ _ _ rfl]
    exact A.admits hq.ticket
  have out := fun a w hw => h (a, w, 0) contDiffAt_fst.fst
    (show_reg I pr (by omega) hm hw a) (yd a w hw)
    (show_zero W _ _ _ rfl)
    ((pr.exact a w hw).mono fun _ => (solves W _).2) (yt a w hw)
  rw [← eq] at out
  refine ⟨r', G, ⟨fun a w hw =>
    ((((pr.reg a w hw).add (yd a w hw)).of_le le).add
      ((out a w hw).1.smul contDiffAt_snd)),
    fun a w hw => (out a w hw).2.mono fun _ h => (solves W _).1 h.1,
    fun a w hw => ?_⟩, fun a w hw => ?_⟩
  · filter_upwards [(out a w hw).2, pr.stop a w hw, germ_dial hy a w hw] with p h e hz stop
    exact (h.2 (hz.zero stop)).trans (e stop)
  · filter_upwards [hy a w hw] with q hq
    refine ⟨hq.hit, fun x hx => ?_⟩
    have val := congrArg Prod.fst (A.e hq.ticket hq.tan x hx)
    have e : r' (blank q) = r (blank q) + y q := by
      simp [r', blank, dial]
    rw [preload, e, ← val, atE, Prod.fst_add, ge, back_add]
    simp only [Meter.read, Meter.value_add, Pi.add_apply]
    rfl

/-! ## Calibrating the E readings -/

variable (W t r)

/-- Raw Ω readings, prior to tuning. -/
def readout (p : Raw Ω) (x : V 3) : Trip :=
  let y := atE (zeroStage W p) (t p) x
  let z := atE (zeroStage W p) (r p) x
  (z.1, y.2 + p.2^2 • z.2)

/-- Total metric variation coefficient. -/
def field (p : Raw Ω) := (t p).1 + p.2^2 • (r p).1

variable {W t r}

omit [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [Secondary Ω] in
theorem chamber_eq :
    Sky.chamber W (field t r) = fun p => gi (showSeed W t f r p).1 := by
  funext p
  rw [Sky.chamber_back, field, metric, smul_add, smul_smul, ← pow_add, ← add_assoc]
  rfl

include I in
private theorem readout_exact (pr : Pass W (k+6) t f r) (hn : k+6 ≤ n) (hm : k+6 ≤ m) :
    germ (fun p => ∀ x, rad x = 1 → atE (zeroStage W p) (showSeed W t f r p) x =
      scale p.2 (readout W t r p x)) := by
  intro a w hw
  filter_upwards [(pr.reg a w hw).eventually one_ne_zero,
    ((I.reg a w hw).1.of_le hm).eventually one_ne_zero, I.at_e a w hw,
    germ_dial I.hit a w hw] with p hr ht he hit x hx
  let M := eMeter W p
  have hv : (M.read (ge (t p).1) x).1 = 0 :=
    (congrArg Prod.fst (he x hx)).trans (hit.value (fun _ _ => rfl) x hx)
  have rd := ready W p hn
  have l : 1 ≤ k+6 := by omega
  have lt : M.Readable (ge (t p).1) := rd.readable (chamber ht) l
  have lr : M.Readable (ge (r p).1) := rd.readable (chamber hr) l
  have lo : M.Readable (ge (origin W p).1) :=
    rd.readable (chamber ((origin_reg W _).of_le hn)) l
  have ho : M.read (ge (origin W p).1) x = 0 := read_base W p hx
  let y := M.read (ge (t p).1) x
  let z := M.read (ge (r p).1) x
  change M.read (ge _) x = scale _ (z.1, y.2 + p.2^2 • z.2)
  rw [metric, ge, back_add, back_add, back_smul, back_smul,
    M.read_add (lo.add (lt.smul _)) (lr.smul _),
    M.read_add lo (lt.smul _), ho, zero_add, Meter.read_smul, Meter.read_smul]
  change p.2^2 • y + p.2^4 • z = _
  have y0 : y.1 = 0 := hv
  simp only [scale, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [y0]
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_add, smul_smul]
    rw [← pow_add]

omit [Secondary Ω] in
private theorem readout_cd (hn : k+6 ≤ n) {p : Raw Ω} (ht : SeedAt 1 (k+6) t p)
    (hr : SeedAt 1 (k+6) r p) (x : V 3) :
    ContDiffAt ℝ k (Function.uncurry (readout W t r)) (p, x) := by
  have rd := (ready W p hn).comp (b := (p, x)) contDiffAt_fst
  have le : k+1 ≤ k+6 := by omega
  have y := rd.read ((chamber ht).comp (b := (p, x)) contDiffAt_fst) contDiffAt_snd le
  have z := rd.read ((chamber hr).comp (b := (p, x)) contDiffAt_fst) contDiffAt_snd le
  exact z.fst.prodMk (y.snd.add ((contDiffAt_fst.snd.pow 2).smul z.snd))

include I in
theorem readingOK (pr : Pass W (k+6) t f r) (hn : k+6 ≤ n) (hm : k+6 ≤ m)
    {P : Setting Ω → V 3 → ℝ} {G : Entry Ω}
    (hf : ∀ a, Along (rack Ω) a fun q =>
      Hit k (stageTwo D P) G (η q.1) q ∧ ∀ x, rad x = 1 →
        preload W r q x = P q x + (G q x).1)
    {v : GPar Ω → Pole.Mark} (T : Sky.Tuned W (k+1) σ (field t r) v) :
    ReadingOK k (fun a => meterE (W.stage a 0))
      (fun p => ge (showSeed W t f r (take v p)).1) D η
      (fun z => readout W t r (take v z.1) z.2) := by
  have base (a w) (hw : w ∈ rack Ω) : take v (a, w, 0) = mark0 a w := by
    rw [take, (T.zero a w hw).self_of_nhds rfl]
    rfl
  constructor
  · intro a w hw θ _
    have hc := readout_cd (W := W) hn ((I.reg a w hw).1.of_le hm) (pr.reg a w hw) θ
    rw [← base _ _ hw] at hc
    exact cdFamily (p := take v) (f := Function.uncurry (readout W t r))
      (take_cd ((T.smooth _ _ hw).of_le (by exact_mod_cast Nat.le_succ k))) hc
  · intro a w hw
    have he := readout_exact I pr hn hm a w hw
    rw [← base _ _ hw] at he
    exact (take_cd (T.smooth _ _ hw)).continuousAt.eventually he
  · intro a w hw
    refine error_readout (D := D) (P := P) (R := fun z => readout W t r (take v z.1) z.2)
      (I.hit a w hw).self_of_nhds (hf a w hw).self_of_nhds.1 ?_
    have h : Tendsto (fun z : Setting Ω => (z.1, z.2, (0:ℝ))) (𝓝 (a, w)) (𝓝 (a, w, 0)) :=
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).tendsto _
    filter_upwards [h.eventually (T.zero a w hw), hf a w hw,
      (blank_cd (j := 0)).continuousAt.eventually (I.at_e a w hw)] with q hv hq ht x hx
    have he : take v (q.1, q.2, 0) = blank q := by
      rw [take, hv rfl]
      rfl
    rw [he, readout]
    simp only [ht x hx, show (blank q).2 = 0 from rfl, zero_pow (by decide : (2:ℕ) ≠ 0),
      zero_smul, add_zero]
    exact Prod.ext (hq.2 x hx) rfl

include I in
private theorem prepared (H : Excellent W)
    (pr : Pass W (k+6) t f r) (hn : k+6 ≤ n) (hm : k+6 ≤ m) :
    Sky.Prepared W (k+1) σ (field t r) := by
  have le : ((k+1:ℕ) : ℕ∞ω) ≤ m := Nat.cast_le.mpr (by omega)
  refine ⟨hn, H, I.iso.of_le le, fun a w hw => ?_, fun a w hw => ?_⟩
  · exact ((I.reg a w hw).1.of_le hm).fst.add ((pr.reg a w hw).fst.smul (contDiffAt_snd.pow 2))
  · filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually (I.at_i a w hw)]
      with q hq hi x hx
    have e := hq _ hx
    rw [field]
    simp only [Booth.word, id_eq, hi, one_pow, one_smul] at e
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0), zero_smul, add_zero]
    exact e

variable [ParameterAPI] [RayAPI] [CSSAPI]

include A in
theorem steer [FiniteDimensional ℝ Ω] (H : Excellent W) (D₀ : Spec (n-2) D)
    (he : Continuous η) (hp : ∀ a, 0 < η a) :
    ∃ F, Steered k W D η F := by
  have hi := A.high
  have le := A.first.le
  have hm := A.second.le.trans le
  have hn : k+6 ≤ n := by omega
  obtain ⟨t, f, σ, F, I⟩ := intro_exists A H (D₀.of_le (by omega)) he hp
  obtain ⟨_, pr⟩ := pass_one A I H
  obtain ⟨r, _, pr, hf⟩ := pass_two A I pr (D₀.of_le (by omega)) he hp
  have P := prepared I H pr hn hm
  obtain ⟨v, T⟩ := P.tune (by omega)
  let Y : GFamily Ω :=
    ⟨fun p => showSeed W t f r (take v p),
      fun p => Sky.sky (gi (showSeed W t f r (take v p)).1),
      Sky.drift W σ, fun z => readout W t r (take v z.1) z.2⟩
  have kl : (k : ℕ∞ω) ≤ (k+1 : ℕ) := Nat.cast_le.mpr (by omega)
  refine ⟨Y, P.smooth_drift.of_le kl, readingOK I pr hn hm hf T, fun a w hw => ?_⟩
  have hz : take v (a, w, 0) = mark0 a w := by
    rw [take, (T.zero a w hw).self_of_nhds rfl]
    rfl
  have hv := (take_cd (T.smooth a w hw)).of_le kl
  have hs : SeedAt 1 k Y.station (a, w, 0) := by
    have e := (show_reg I pr hn hm hw a).of_le (j := k) (by omega)
    rw [← hz] at e
    exact e.comp (m := take v) hv
  have ht := hv.continuousAt.tendsto
  rw [hz] at ht
  have hr := ((T.horizon a w hw).of_le (k := k) (by omega)).horizon
  have hs' := T.star a w hw
  rw [chamber_eq (f := f)] at hr hs'
  filter_upwards [hs.eventually one_ne_zero, hr, hs',
    ht.eventually (pr.exact a w hw), ht.eventually (pr.stop a w hw)]
    with p hstat hr star ex stop
  have base (hl : p.2.2 = 0) : Y.station p = (W.stage p.1 0).seed :=
    show_zero W t f r (p := take v p) hl
  refine ⟨hstat, hr.2, ex, hr.1, base, fun hl => ?_, stop, star⟩
  change Sky.sky (gi (Y.station p).1) = _
  rw [base hl]
  exact Sky.sky_round (H.css _)

end Build

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer
