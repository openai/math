module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ChronologicalExpansion.Baffle
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ChronologicalExpansion.Warrant
public import OAI.Analysis.AsymptoticField.Entropy.Basic
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscCol
import OAI.Analysis.AsymptoticField.Entropy.JetEntropy
import OAI.Analysis.AsymptoticField.Length

/-!
# Expanding chronological words

The sharp Picard approximation is a discrete time-ordered expansion.
We collect the differential terms as in §CA.2c, here without multi-index
bookkeeping: a scalar component at a spatial point is a **finite standard
sum** of

* a jetted coefficient (common function on the box and cell domain,
  can depend on the auxiliary grid index),
* times a cached function (e.g. a derivative of an initial packet for
  this passenger, at that spatial point).

This file shows the factorization persists through the spatial
differential operations, multiplication by common material fields,
and sharp sums over time. Upon evaluating at the endpoint even the
coefficients can be cached by spatial entropy.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Entropy
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.ChronologicalExpansion.Press
open Analysis.AsymptoticField Set Function
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

/-! ## Caching

* A family of functions is **cached** on a domain if simultaneous
  evaluation is cheap at rapid precision: memberwise NI,
  with one low-entropy pool of representatives covering the family.
* Scalar functions of roster and cell point are called **satin** if
  regular on that domain with a bounded jet price (at the Silk radius).
  A whole family of satin functions is cached on slightly smaller
  domains. Uses smooth lifting and finite-dimensional box entropy.
-/

open Metric
open scoped Topology

@[expose] public section

section
variable {Ω : Type} {A X : Type} {A₀ X₀ : RepresentativeSequence Type} [Model A A₀] [Model X X₀]

/-- One pool, working for all experiments in Ω. -/
def Cached (b : ℝ) (f : Ω → A → X) (S : Set A) : Prop :=
  Decodes b (fun o g => RepOn g (f o) S) univ

namespace Cached
variable {b : ℝ} {f : Ω → A → X} {S : Set A}

lemma ni (h : Cached b f S) (o) : NearlyInternalOn (f o) S := by
  obtain ⟨_, _, h⟩ := h
  obtain ⟨g, _, hg⟩ := h o trivial
  exact ⟨g, hg⟩

lemma congr {g} (h : Cached b f S) (he : ∀ o : Ω, EqOn (g o) (f o) S) :
    Cached b g S := by
  refine h.map (fun _ => id) fun o _ => ⟨o, trivial, fun _ hg x a ha hx => ?_⟩
  rw [he o ha]; exact hg ha hx

lemma mono (h : Cached b f S) {T} (ht : T ⊆ S) : Cached b f T :=
  h.map (fun _ => id) fun o _ => ⟨o, trivial, fun _ hg _ _ ha => hg (ht ha)⟩

variable {Y : Type} {Y₀ : RepresentativeSequence Type} [Model Y Y₀]

lemma pull (h : Cached b f S) {k : Y → A} {T} (hk : NearlyInternalOn k T) (ht : MapsTo k T S) :
    Cached b (fun o y => f o (k y)) T := by
  obtain ⟨p, hp⟩ := hk
  exact h.map (fun i F y => F (p i y)) fun o _ =>
    ⟨o, trivial, fun _ hg _ _ ha hy => hg (ht ha) (hp ha hy)⟩

lemma post (h : Cached b f S) {k : X → Y} (hk : NearlyInternal k) :
    Cached b (fun o a => k (f o a)) S := by
  obtain ⟨p, hp⟩ := hk
  exact h.map (fun i F a => p i (F a)) fun o _ =>
    ⟨o, trivial, fun _ hg _ _ ha hy => hp trivial (hg ha hy)⟩

lemma pair (h : Cached b f S) {g : Ω → A → Y} (k : Cached b g S) :
    Cached b (fun o a => (f o a, g o a)) S :=
  (h.prod k).map (fun _ p a => (p.1 a, p.2 a)) fun o _ =>
    ⟨(o, o), ⟨trivial, trivial⟩, fun _ hp _ _ ha hx => (hp.1 ha hx).prod (hp.2 ha hx)⟩

lemma of_lowBits {T : Set Y} {p : Ω → Y} {g : Y → A → X}
    (h : LowBits b T) (hp : ∀ o, p o ∈ T) (hg : NearlyInternalOn (uncurry g) (T ×ˢ S)) :
    Cached b (fun o => g (p o)) S := by
  obtain ⟨d, hd⟩ := hg
  exact h.decodes.map (fun i c x => d i (c, x)) fun o _ =>
    ⟨p o, hp o, fun _ hc _ _ ha hx => hd ⟨hp o, ha⟩ (hc.prod hx)⟩

variable {l r : Ω → A → 𝓡}

lemma add (h : Cached b l S) (k : Cached b r S) :
    Cached b (fun o a => l o a + r o a) S :=
  (h.pair k).post (NearlyInternalOn.id.fst.add NearlyInternalOn.id.snd)

lemma mul (h : Cached b l S) (k : Cached b r S) :
    Cached b (fun o a => l o a * r o a) S :=
  (h.pair k).post (NearlyInternalOn.id.fst.mul NearlyInternalOn.id.snd)

lemma vec {g : Ω → A → AsymptoticVector3} (h : ∀ i, Cached b (fun o a => g o a i) S) :
    Cached b g S := by
  have hn : NearlyInternal (fun v : 𝓡 × 𝓡 × 𝓡 => ![v.1, v.2.1, v.2.2]) := by
    refine NearlyInternalOn.pi fun i => ?_
    fin_cases i
    · exact NearlyInternalOn.id.fst
    · exact NearlyInternalOn.id.snd.fst
    · exact NearlyInternalOn.id.snd.snd
  refine (((h 0).pair ((h 1).pair (h 2))).post hn).congr fun o a _ => ?_
  funext i
  fin_cases i <;> rfl

end Cached
end

/-! ### Satin scalar functions -/

abbrev Page := AsymptoticVector3 × AsymptoticVector3
abbrev window : Set AsymptoticVector3 := Icc 0 1

variable [p : Params]

abbrev rim : Set AsymptoticVector3 := ball 0 (wickRadius 0.27)
abbrev sheet : Set Page := window ×ˢ rim
abbrev Satin (g : Page → 𝓡) : Prop := JReg silkDom gauge g

omit [Scale] in
lemma rim_gap : wickRadius 0.25 < wickRadius 0.27 :=
  wickRadius_mono (by norm_num)

lemma tight_rim : tight ⊆ rim :=
  fun _ h => mem_ball_zero_iff.mpr (lt_of_le_of_lt h rim_gap)

lemma rim_sub : rim ⊆ buffer :=
  fun _ h => (mem_ball_zero_iff.mp h).trans (wickRadius_mono (by norm_num))

omit p in
private lemma window_abs {v} (hv : v ∈ window) : cmag v ≤ 1 :=
  cmag_le_iff_of_nonempty.mpr fun i => by
    rw [abs_of_nonneg (hv.1 i)]
    exact hv.2 i

omit p in
lemma window_sub : window ⊆ closedBall 0 1 := by
  intro v hv
  rw [mem_closedBall_zero_iff, ← norm_cmag]
  exact (norm_mono (cmag_nonneg _) (window_abs hv)).trans_eq (norm_one)

end

/-! JetEntropy wants an open-representable neighborhood. Use a label buffer
in *ordered* scale; a small enlargement of the norm ball wouldn't fit. -/

variable [p : Params]

namespace Lot
abbrev V := Fin 3 → ℝ
abbrev Page₀ := V × V

def frame : Set Page := (cmag ⁻¹' Iio (fixed (3 : ℝ))) ×ˢ buffer

abbrev cut := 0.27 * p.S 146

def box (i : ℕ) : Set Page₀ := closedBall 0 2 ×ˢ closedBall 0 (scalePower cut i)

lemma frame_open : OpenRep frame := by
  apply ((OpenRep.Iio _).preimage ni_cmag).prod
  rw [buffer_eq_ball]
  exact OpenRep.ball _ _

lemma frame_sub : frame ⊆ silkDom := by
  intro z hz
  refine ⟨?_, hz.2⟩
  rw [mem_closedBall_zero_iff, ← norm_cmag]
  have h : cmag z.1 < fixed 3 := hz.1
  exact (norm_mono (cmag_nonneg _) h.le).trans_eq (norm_fixed (by norm_num))

omit [Scale] in
lemma cut_le : cut ≤ fee / 2 := by
  have hs : p.S 146 ≤ 1 := inv_le_one_of_one_le₀ (Budget.one_le_B 146)
  unfold cut fee; linarith [Budget.one_le_B 998.6]

lemma box_rad : Ev i, ∀ z ∈ box i, ‖z‖ ≤ scalePower (fee / 2) i := by
  have h := holds_le_scalePower (half_pos (p.B_pos 998.6)) 2
  refine h.mono fun i hi z hz => max_le ?_ ?_
  · exact (mem_closedBall_zero_iff.mp hz.1).trans hi
  · exact (mem_closedBall_zero_iff.mp hz.2).trans (scalePower_mono cut_le i)

lemma inside : shadow box ⊆ frame := by
  rintro z ⟨x, h, hz⟩
  constructor
  · have h1 : cmag z.1 ≤ fixed 2 :=
      hz.fst.cmag.le (represents_fixed _) (h.mono fun _ hi => mem_closedBall_zero_iff.mp hi.1)
    exact h1.trans_lt (fixed_lt.mpr (by norm_num : (2 : ℝ) < 3))
  · have h2 : ‖z.2‖ ≤ wickRadius 0.27 := hz.snd.norm_le_exp_iff.mpr
      (Growth.of_le_scalePower (h.mono fun _ hi => mem_closedBall_zero_iff.mp hi.2))
    exact h2.trans_lt (wickRadius_mono (by norm_num))

lemma fits : sheet ⊆ shadow box := by
  intro z hz
  obtain ⟨x, hx⟩ := exists_represents z
  refine ⟨x, ?_, hx⟩
  have h1 : cmag z.1 < fixed 2 := (window_abs hz.1).trans_lt (by
    rw [← fixed_one, fixed_lt]; norm_num)
  have h2 := mem_ball_zero_iff.mp hz.2
  filter_upwards [hx.fst.cmag.lt (represents_fixed _) h1, hx.snd.eventually_lt h2] with i hi hi'
  exact ⟨mem_closedBall_zero_iff.mpr hi.le, mem_closedBall_zero_iff.mpr hi'.le⟩

omit [Scale] in
lemma cost : 2 * fee * Module.finrank ℝ Page₀ ≤ 100 * fee := by
  simp [Page₀, V]
  linarith [show 0 < fee from p.B_pos _]

end Lot

open Lot in
/-- Satin functions cache by spatial entropy. -/
public lemma cached_satin {Ω : Type} {g : Ω → Page → 𝓡}
    (h : ∀ o, Satin (g o)) {b} (hb : 100 * fee ≤ b) :
    Cached b g sheet := by
  have hc : Ev i, Convex ℝ (box i) :=
    holds_of_all fun _ => (convex_closedBall ..).prod (convex_closedBall ..)
  apply (JetEntropy.shadows (X := Page) (Y := 𝓡) (p.B_pos _) (cost.trans hb) hc box_rad).map
    (fun _ => id)
  intro o _
  obtain ⟨r, C, hc⟩ := h o
  exact ⟨g o,
    ⟨frame, C, inside, frame_open, r.mono frame_sub,
      fun z hz => (hc z (frame_sub (inside hz))).mono_set
        (fun _ hv => mem_closedBall_zero_iff.mpr hv)⟩,
    fun _ hr _ _ hz => hr (fits hz)⟩

/-! ## Expanding words -/

@[expose] public section

open StepCount
variable {Ω R : Type} {R₀ : RepresentativeSequence Type} [Model R R₀] {K : StepCount}

omit p in
private lemma init_sub {t} (ht : t ∈ K.times) : irange 0 (t - 1) ⊆ K.times :=
  (K.init' ht).trans K.sub

/-- A parameterized satin coefficient (within one experiment).
Must be NI jointly with node. No temporal smoothness. -/
structure Thread (K : StepCount) (g : 𝓡 → Page → 𝓡) : Prop where
  ni : NearlyInternalOn (uncurry g) (K.times ×ˢ silkDom)
  reg : ∀ t ∈ K.times, RegularOn (g t) silkDom
  bound : ∃ C, ∀ t ∈ K.times, ∀ z ∈ silkDom, JetBound gauge (g t) z C

namespace Thread
variable {f g : 𝓡 → Page → 𝓡}

lemma at_time (h : Thread K f) {t} (ht : t ∈ K.times) : Satin (f t) :=
  ⟨h.reg t ht, h.bound.imp fun _ hb => hb t ht⟩

lemma const (c : 𝓡) : Thread K (fun _ _ => c) :=
  ⟨NearlyInternalOn.const _, fun _ _ => RegularOn.const _, _, fun _ _ _ _ => JetBound.const c⟩

lemma mul (h : Thread K f) (k : Thread K g) :
    Thread K (fun t z => f t z * g t z) where
  ni := h.ni.mul k.ni
  reg t ht := (h.reg t ht).mul (k.reg t ht)
  bound := by
    obtain ⟨_, hb⟩ := h.bound
    obtain ⟨_, kb⟩ := k.bound
    exact ⟨_, fun t ht z hz => (hb t ht z hz).mul (kb t ht z hz)⟩

end Thread

private lemma gauge_mem : gauge ∈ 𝓝 0 :=
  closedBall_mem_nhds _ (Real.exp_pos _)

private lemma thick : JetThick silkDom gauge := by
  unfold silkDom
  rw [buffer_eq_ball]
  intro x hx v hv t ht
  have hv' : ‖v‖ ≤ 1 :=
    (mem_closedBall_zero_iff.mp hv).trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (p.B_pos _).le))
  have hr : 1 < wickRadius 0.30 :=
    Real.one_lt_exp_iff.mpr (mul_pos (by norm_num) (p.S_pos _))
  exact ((JetThick.closedBall _ _).prod (JetThick.ball _ _)) x hx v
    ⟨(le_max_left ..).trans hv', ((le_max_right ..).trans hv').trans hr.le⟩ t ht

lemma silk_open : IsOpen silkDom := thick.isOpen gauge_mem

namespace Thread
variable {f : 𝓡 → Page → 𝓡}

lemma diff (h : Thread K f) (v : Page) :
    Thread K (fun t => dirDerivWithin univ v (f t)) := by
  obtain ⟨_, hb⟩ := h.bound
  exact ⟨h.ni.cds_cjet_right h.reg gauge_mem thick hb [v],
    fun t ht => (h.reg t ht).cds_univ silk_open [v],
    _, fun t ht z hz => (hb t ht z hz).dirDerivWithin_ball (Real.exp_pos _) v⟩

lemma total (h : Thread K f) :
    Thread K (fun t z => total (fun j => f j z) t) := by
  obtain ⟨b, hb⟩ := h.bound
  have rows t (ht : t ∈ K.times) := regularOn_cjet_isum (P := gauge) (U := silkDom)
    (a := 0) (b := t - 1) (f := fun z j => f j z)
    ⟨gauge_mem, fun _ _ hx hv _ ht' => thick _ hx _ hv _ ht'⟩
    (h.ni.comp (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst)
      fun _ ha => ⟨init_sub ht ha.2, ha.1⟩)
    (fun _ hj => h.reg _ (init_sub ht hj))
    (fun _ hj => hb _ (init_sub ht hj))
  refine ⟨?_, fun t ht => (rows t ht).1, ‖K.n‖ * b, fun t ht z hz => ?_⟩
  · exact K.ni_total (S := K.times ×ˢ silkDom) (f := fun p j => f j p.2)
      (h.ni.comp (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst.snd)
        fun _ ha => ⟨K.sub ha.2, ha.1.2⟩)
      NearlyInternalOn.id.fst (fun _ ha => ha.1)
  · refine ((rows t ht).2 z hz).mono (mul_le_mul_of_nonneg_right ?_ (hb t ht z hz).nonneg)
    rw [isize_zero ht.1 ht.2.1]
    exact norm_mono ht.2.1 ht.2.2

end Thread

/-- Passenger roster (may repeat points, no size constraint). -/
structure Roll (R : Type) {R₀ : RepresentativeSequence Type} [Model R R₀] where
  loc : R → AsymptoticVector3
  window : ∀ i, loc i ∈ Press.window
  ni : NearlyInternal loc
  cost : ℝ
  paid : 100 * fee ≤ cost

variable {r : Roll R}

lemma Roll.in_dom (r : Roll R) (i : R) {u} (hu : u ∈ buffer) :
    (r.loc i, u) ∈ silkDom := ⟨window_sub (r.window i), hu⟩

lemma Thread.ni_slice {a} (h : Thread K a) {z} (hz : z ∈ silkDom) :
    NearlyInternalOn (fun t => a t z) K.times :=
  h.ni.comp (NearlyInternalOn.id.prod (NearlyInternalOn.const z)) fun _ ht => ⟨ht, hz⟩

lemma Thread.slice {a} (h : Thread K a) (r : Roll R) {t} (ht : t ∈ K.times) (i) :
    RegularOn (fun x => a t (r.loc i, x)) buffer :=
  (h.reg t ht).comp ((RegularOn.const _).prod RegularOn.id) fun _ hx => r.in_dom i hx

/-- A cached leaf, e.g. one derivative of one component of the departure wick. -/
structure Leaf (r : Roll R) (f : Ω → R → AsymptoticVector3 → 𝓡) : Prop where
  reg : ∀ o i, Regular (f o i)
  cached (vs : List AsymptoticVector3) : Cached r.cost
    (fun o (w : R × AsymptoticVector3) => cds univ vs (f o w.1) w.2) univ

lemma Leaf.diff {f} (h : Leaf (Ω := Ω) r f) (v : AsymptoticVector3) :
    Leaf r (fun o i => dirDerivWithin univ v (f o i)) where
  reg o i := (h.reg o i).cd uniqueDiffOn_univ _
  cached vs := (h.cached (vs ++ [v])).congr fun _ _ _ => by
    dsimp only; rw [cds_append]; rfl

/-- Indexed by experiment, grid node, passenger, spatial point. -/
abbrev Script (Ω R : Type) := Ω → 𝓡 → R → AsymptoticVector3 → 𝓡

/-- A common jetted factor. -/
def Common (r : Roll R) (K : StepCount) (f : Script Ω R) :=
  ∃ a : Ω → 𝓡 → Page → 𝓡, (∀ o, Thread K (a o)) ∧ ∀ o t, t ∈ K.times → ∀ i x, x ∈ buffer →
    f o t i x = a o t (r.loc i, x)

lemma Common.const (c : Ω → 𝓡) : Common r K (fun o _ _ _ => c o) :=
  ⟨_, fun o => Thread.const (c o), fun _ _ _ _ _ _ => rfl⟩

/-- A standard finite sum, on nodes and spatial buffer,
of cached leaves times common jetted factors. -/
inductive Shade (r : Roll R) (K : StepCount) : Script Ω R → Prop
  | atom {f} {a : Ω → 𝓡 → Page → 𝓡} (hf : Leaf r f) (ha : ∀ o, Thread K (a o)) :
      Shade r K (fun o t i x => f o i x * a o t (r.loc i, x))
  | add {f g} (h : Shade r K f) (k : Shade r K g) :
      Shade r K (fun o t i x => f o t i x + g o t i x)
  | congr {f g} (h : Shade r K f)
      (e : ∀ o t, t ∈ K.times → ∀ i, EqOn (g o t i) (f o t i) buffer) :
      Shade r K g

namespace Shade
variable {f g : Script Ω R}

lemma cached (h : Shade r K f) {t} (ht : t ∈ K.times) :
    Cached r.cost (fun o => uncurry (f o t)) (univ ×ˢ rim) := by
  induction h with
  | atom hf ha =>
    refine ((hf.cached []).mono (subset_univ _)).mul ?_
    exact (cached_satin (fun o => (ha o).at_time ht) r.paid).pull
      ((r.ni.comp NearlyInternalOn.id.fst (mapsTo_univ ..)).prod NearlyInternalOn.id.snd)
      fun _ hx => ⟨r.window _, hx.2⟩
  | add _ _ h k => exact h.add k
  | congr _ e h => exact h.congr fun o _ hx => e o t ht _ (rim_sub hx.2)

lemma leaf {k : Ω → R → AsymptoticVector3 → 𝓡} (h : Leaf r k) :
    Shade r K (fun o _ => k o) :=
  (atom h (fun _ => Thread.const 1)).congr fun _ _ _ _ _ _ => (mul_one _).symm

lemma mul (h : Shade r K f) (hg : Common r K g) :
    Shade r K (fun o t i x => f o t i x * g o t i x) := by
  induction h with
  | atom hf ha =>
    obtain ⟨b, hb, e⟩ := hg
    refine (atom hf (fun o => (ha o).mul (hb o))).congr fun o t ht i x hx => ?_
    dsimp only
    rw [e o t ht i x hx, mul_assoc]
  | add _ _ h k => exact (h.add k).congr fun _ _ _ _ _ _ => add_mul ..
  | congr _ e h =>
    exact h.congr fun o t ht i x hx => congrArg (· * _) (e o t ht i hx)

lemma mul_left (h : Shade r K f) (hg : Common r K g) :
    Shade r K (fun o t i x => g o t i x * f o t i x) :=
  (h.mul hg).congr fun _ _ _ _ _ _ => mul_comm ..

lemma neg (h : Shade r K f) :
    Shade r K (fun o t i x => -f o t i x) :=
  (h.mul_left (Common.const fun _ => -1)).congr fun _ _ _ _ _ _ => (neg_one_mul _).symm

lemma sub (h : Shade r K f) (k : Shade r K g) :
    Shade r K (fun o t i x => f o t i x - g o t i x) :=
  (h.add k.neg).congr fun _ _ _ _ _ _ => sub_eq_add_neg ..

lemma reg (h : Shade r K f) (o t) (ht : t ∈ K.times) (i) :
    RegularOn (f o t i) buffer := by
  induction h with
  | atom hf ha => exact ((hf.reg o i).mono (subset_univ _)).mul ((ha o).slice r ht i)
  | add _ _ h k => exact h.add k
  | congr _ e h => exact h.congr (e o t ht i)

lemma diff (h : Shade r K f) (v) :
    Shade r K (fun o t i => dirDerivWithin univ v (f o t i)) := by
  induction h with
  | atom hf ha =>
    refine ((atom (hf.diff v) ha).add (atom hf (fun o => (ha o).diff (0, v)))).congr
      fun o t ht i x hx => ?_
    dsimp only
    rw [((hf.reg o i).regAt Filter.univ_mem).cdr.dirDerivWithin_mul
      (((ha o).slice r ht i).regAt (buffer_open.mem_nhds hx)).cdr,
      (((ha o).reg t ht).regAt (silk_open.mem_nhds (r.in_dom i hx))).dirDerivWithin_right]
  | add ha hb h k =>
    exact (h.add k).congr fun o t ht i x hx =>
      ((ha.reg o t ht i).regAt (buffer_open.mem_nhds hx)).cdr.dirDerivWithin_add
        ((hb.reg o t ht i).regAt (buffer_open.mem_nhds hx)).cdr v
  | congr _ e h =>
    exact h.congr fun o t ht i _ hx =>
      dirDerivWithin_congr_near ((e o t ht i).eventuallyEq_of_mem (buffer_open.mem_nhds hx)) v

lemma ni (h : Shade r K f) (o i) {x} (hx : x ∈ buffer) :
    NearlyInternalOn (fun t => f o t i x) K.times := by
  induction h with
  | atom _ ha => exact (NearlyInternalOn.const _).mul ((ha o).ni_slice (r.in_dom i hx))
  | add _ _ h k => exact h.add k
  | congr _ e h => exact h.congr fun t ht => e o t ht i hx

/-- A grid sum is not a priori an allowed finite sum in Shade!
Pull out each cached leaf, summing common factors via jet calculus. -/
lemma total (h : Shade r K f) :
    Shade r K (fun o t i x => total (fun j => f o j i x) t) := by
  induction h with
  | atom hf ha =>
    exact (atom hf (fun o => (ha o).total)).congr fun o t ht i x hx =>
      isum_smul (((ha o).ni_slice (r.in_dom i hx)).mono (init_sub ht)) _
  | add ha hb h k =>
    exact (h.add k).congr fun o t ht i x hx =>
      isum_add ((ha.ni o i hx).mono (init_sub ht)) ((hb.ni o i hx).mono (init_sub ht))
  | congr _ e h =>
    exact h.congr fun _ _ ht _ _ hx => isum_congr fun _ hj => e _ _ (init_sub ht hj) _ hx

end Shade

/-! ### Vector and dual calculus -/

def Tone (r : Roll R) (K : StepCount) (z : Ω → 𝓡 → R → Plume) :=
  ∀ j, Shade r K (fun o t i x => z o t i x j)

namespace Tone
variable {y z v : Ω → 𝓡 → R → Plume}

lemma add (h : Tone r K y) (k : Tone r K z) :
    Tone r K (fun o t i => y o t i + z o t i) :=
  fun j => (h j).add (k j)

lemma sub (h : Tone r K y) (k : Tone r K z) :
    Tone r K (fun o t i => y o t i - z o t i) :=
  fun j => (h j).sub (k j)

lemma smul (h : Tone r K z) {a : Ω → 𝓡 → R → 𝓡}
    (ha : Common r K (fun o t i _ => a o t i)) :
    Tone r K (fun o t i => a o t i • z o t i) :=
  fun j => (h j).mul_left ha

lemma reg (h : Tone r K z) (o t) (ht : t ∈ K.times) (i) :
    RegularOn (z o t i) buffer :=
  RegularOn.pi fun j => (h j).reg o t ht i

lemma diff (h : Tone r K z) (v) :
    Tone r K (fun o t i => dirDerivWithin univ v (z o t i)) :=
  fun j => ((h j).diff v).congr fun o t ht i _ hx =>
    (((h.reg o t ht i).regAt (buffer_open.mem_nhds hx)).cdr.dirDerivWithin_apply j v).symm

lemma cross (h : Tone r K z) (hv : ∀ j, Common r K (fun o t i x => v o t i x j)) :
    Tone r K (fun o t i x => z o t i x ⨯₃ v o t i x) := by
  intro j
  refine (((h (j + 1)).mul (hv (j + 2))).sub ((h (j + 2)).mul (hv (j + 1)))).congr ?_
  intro _ _ _ _ _ _
  fin_cases j <;> rfl

lemma curl (h : Tone r K z) :
    Tone r K (fun o t i => ccurl univ (z o t i)) :=
  fun j => ((h.diff (asymptoticUnitVec (j + 1)) (j + 2)).sub
    (h.diff (asymptoticUnitVec (j + 2)) (j + 1))).congr
    fun _ _ _ _ _ _ => ccurl_apply ..

lemma lie (h : Tone r K z) (hv : ∀ j, Common r K (fun o t i x => v o t i x j)) :
    Tone r K (fun o t i => ChronologicalExpansion.lie (v o t i) (z o t i)) :=
  (h.cross hv).curl

lemma sum {w : Fin 3 → Ω → 𝓡 → R → Plume} (h : ∀ j, Tone r K (w j)) :
    Tone r K (fun o t i => ∑ j, w j o t i) := by
  simp only [Fin.sum_univ_three]; exact ((h _).add (h _)).add (h _)

lemma diffuse (h : Tone r K z) {A : Ω → 𝓡 → R → AsymptoticMatrix3}
    (ha : ∀ j k, Common r K (fun o t i _ => A o t i j k)) :
    Tone r K (fun o t i => ChronologicalExpansion.diffuse (A o t i) (z o t i)) :=
  sum fun _ => sum fun _ => ((h.diff _).diff _).smul (ha _ _)

lemma cached (h : Tone r K z) {t} (ht : t ∈ K.times) :
    Cached r.cost (fun o => uncurry (z o t)) (univ ×ˢ rim) :=
  Cached.vec fun j => (h j).cached ht

lemma ni (h : Tone r K z) (o i) {x} (hx : x ∈ buffer) :
    NearlyInternalOn (fun t => z o t i x) K.times :=
  NearlyInternalOn.pi fun j => (h j).ni o i hx

end Tone

/-- The invariant in the iteration: both primal and tangent carry shade. -/
structure Ink (r : Roll R) (K : StepCount) (z : Ω → 𝓡 → R → Flame) : Prop where
  base : Tone r K (fun o t i => stem (z o t i))
  tangent : Tone r K (fun o t i => tip (z o t i))

namespace Ink

variable {y z v : Ω → 𝓡 → R → Flame}

lemma cached (h : Ink r K z) {t} (ht : t ∈ K.times) :
    Cached r.cost (fun o => uncurry (z o t)) (univ ×ˢ rim) :=
  (h.base.cached ht).pair (h.tangent.cached ht)

lemma add (h : Ink r K y) (k : Ink r K z) :
    Ink r K (fun o t i => y o t i + z o t i) :=
  ⟨h.base.add k.base, h.tangent.add k.tangent⟩

lemma kindle (h : Ink r K z) (a : Ω → 𝓡 × 𝓡) :
    Ink r K (fun o t i => ChronologicalExpansion.kindle (a o) (z o t i)) :=
  ⟨fun j => (h.base.smul (Common.const fun o => (a o).1) j).congr
      (fun _ _ _ _ _ _ => by dsimp only [stem]; rw [kindle_apply]; rfl),
    (h.tangent.smul (Common.const fun o => (a o).1)).add
      (h.base.smul (Common.const fun o => (a o).2))⟩

lemma sear (h : Ink r K z) {A : Ω → 𝓡 → R → AsymptoticMatrix3 × AsymptoticMatrix3}
    (hv : ∀ j, Common r K (fun o t i x => (v o t i x).1 j))
    (hv' : ∀ j, Common r K (fun o t i x => (v o t i x).2 j))
    (ha : ∀ j k, Common r K (fun o t i _ => (A o t i).1 j k))
    (ha' : ∀ j k, Common r K (fun o t i _ => (A o t i).2 j k)) :
    Ink r K (fun o t i => ChronologicalExpansion.sear (v o t i) (A o t i) (z o t i)) :=
  ⟨(h.base.diffuse ha).sub (h.base.lie hv),
   ((h.tangent.diffuse ha).add (h.base.diffuse ha')).sub
     ((h.tangent.lie hv).add (h.base.lie hv'))⟩

lemma scan (h : Ink r K z) :
    Ink r K (fun o t i => scan (fun j => z o j i) t) := by
  have hn (o t) (ht : t ∈ K.times) (i x) (hx : x ∈ buffer) :
      NearlyInternalOn (fun j => z o j i x) (irange 0 (t - 1)) :=
    ((h.base.ni o i hx).prod (h.tangent.ni o i hx)).mono (init_sub ht)
  constructor
  · exact fun k => (h.base k).total.congr fun o t ht i x hx =>
      (isum_map (hn o t ht i x hx) (NearlyInternalOn.id.fst.apply k) (fun _ _ => rfl)).symm
  · exact fun k => (h.tangent k).total.congr fun o t ht i x hx =>
      (isum_map (hn o t ht i x hx) (NearlyInternalOn.id.snd.apply k) (fun _ _ => rfl)).symm

end Ink
end

end StableCascade.ChronologicalExpansion.Press

end

end OAI.MathematicalPhysics.NavierStokes
