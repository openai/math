module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Cell.Amplification.Picard
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Sharp.Arena
public import OAI.Analysis.AsymptoticField.DifferentiatedBounds


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Cell

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol Estimates Costs

open Amplification

variable [Scale]

/-! ## The frozen channel, its perturbation and evolution -/
namespace Family

variable {A M : ℝ}

/-- Temporal charge through a slit. -/
structure Toll {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
    [NormedSpace 𝓡 E] (f : Cloth E) (M : ℝ) : Prop where
  wrap : Wrap slit f
  fare (y) : Fare (fun t => f t y) M

namespace Toll

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  {f g : Cloth E}

lemma mono (hf : Toll f A) (h : A ≤ M) : Toll f M :=
  ⟨hf.wrap, fun y => (hf.fare y).mono h⟩

lemma nonneg (hf : Toll f M) : 0 ≤ M := (hf.fare 0).nonneg

lemma congr (hf : Toll f M) (h : EqOn g f slit) : Toll g M :=
  ⟨hf.wrap.congr h, fun y => (hf.fare y).congr fun _ ht => congrFun (h ht) y⟩

lemma bound (hf : Toll f M) : Within slit f M := fun _ ht y => (hf.fare y).bound ht

lemma time {g : 𝓡 → E} (hg : Fare g M) : Toll (fun t _ => g t) M :=
  ⟨.liftT hg.ni, fun _ => hg⟩

lemma lift {g : 𝓡 → E} (hg : Loop g) (h : ∀ y, ‖g y‖ ≤ M) : Toll (fun _ => g) M :=
  ⟨.liftY hg, fun y => (LineExtensionBound.const _ _).mono (h y)⟩

lemma const (x : E) : Toll (fun _ _ => x) ‖x‖ := lift (.const x) (fun _ => le_rfl)

variable [ModelVectorSpace E E₀]

lemma add (hf : Toll f A) (hg : Toll g M) : Toll (fun t y => f t y + g t y) (max A M) :=
  ⟨hf.wrap.add hg.wrap, fun y => (hf.fare y).add (hg.fare y)⟩

lemma sub (hf : Toll f A) (hg : Toll g M) : Toll (fun t y => f t y - g t y) (max A M) :=
  ⟨hf.wrap.sub hg.wrap, fun y => (hf.fare y).sub (hg.fare y)⟩

lemma smul {p : Cloth 𝓡} (hp : Toll p A) (hf : Toll f M) :
    Toll (fun t y => p t y • f t y) (A * M) :=
  ⟨hp.wrap.smul hf.wrap, fun y => (hp.fare y).smul (hf.fare y)⟩

lemma mul {𝕜 : Type} [RCLike 𝕜] {p q : Cloth (Col 𝕜)} (hp : Toll p A) (hq : Toll q M) :
    Toll (fun t y => p t y * q t y) (A * M) :=
  ⟨hp.wrap.mul hq.wrap, fun y => (hp.fare y).mul (hq.fare y)⟩

lemma ofReal {p : Cloth 𝓡} (hp : Toll p M) : Toll (fun t y => (p t y : 𝓒)) M :=
  by simpa [Algebra.smul_def] using hp.smul (const (1 : 𝓒))

variable [FiniteDimensional 𝓡 E]

lemma prim (hf : Toll f M) : Toll (fun t y => intervalIntegral 0 t (fun u => f u y)) M :=
  ⟨hf.wrap.prim zero_mem_slit ordConnected_slit, fun y => (hf.fare y).fare_primitive⟩

open Filter Topology in
lemma lim {r : ℕ → ℝ} (hf : Wrap slit f) (hr : Tendsto r atTop (𝓝 0))
    (h : ∀ i, ∃ g : Cloth E, Toll g M ∧ Within slit (f - g) (r i)) : Toll f M := by
  refine ⟨hf, fun y => LineExtensionBound.of_approx fun ε hε => ?_⟩
  obtain ⟨i, hi⟩ := (hr.eventually (gt_mem_nhds hε)).exists
  obtain ⟨_, hg, e⟩ := h i
  exact ⟨_, (hg.fare y).mono (le_add_of_nonneg_right hε.le), fun t ht => (e t ht y).trans hi.le⟩

end Toll

/-! ### Frozen resolvent -/

open Laplace
variable {σ : 𝓡} {f : Cloth 𝓒}

/-- Same gain as in the real case: integrate extensions and use decay. -/
lemma fare_laplace {k t} (h : Free σ k t) (hf : Toll f M) (y) :
    Fare (fun z => laplace σ k t (f z) y) (M / max 1 ‖k‖ / ‖den σ k t‖) := by
  have hM := hf.nonneg
  let g z x := seed σ k t x * f z (y - σ * x)
  have ng : NearlyInternalOn (fun p => g p.1 p.2) (slit ×ˢ uIcc 0 1) :=
    h.ni_seed.liftRight.mul (hf.wrap.pull NearlyInternalOn.id.fst
      ((NearlyInternalOn.const _).sub ((NearlyInternalOn.const _).mul NearlyInternalOn.id.snd))
        (fun _ hz => hz.1))
  have m x : Fare (fun z => g z x) (‖seed σ k t x‖ * M) :=
    (LineExtensionBound.const _ _).mul (hf.fare _)
  have b x (hx : x ∈ uIcc (0 : 𝓡) 1) : Fare (fun z => g z x) M := by
    rw [uIcc_of_le zero_le_one] at hx
    exact (m x).mono (mul_le_of_le_one_left hM (wilt_le (mul_nonneg h.damping hx.1)))
  have a : Fare (fun z => intervalIntegral 0 1 (g z)) (M / max 1 ‖k‖) := by
    refine (arc_intervalIntegral ng b).fare fun z hz => ?_
    apply ((niOn_arc' ng b).holdLeft hz).hasCI.bound_center 0
    intro x hx
    rw [sub_zero]
    trop [(m x).norm_arc hz, h.seed_bound hx, hM]
  change Fare (fun z => intervalIntegral 0 1 (g z) / den σ k t) _
  simpa [div_eq_mul_inv] using a.mul (.const _ (den σ k t)⁻¹)

variable {q : Pitch}

lemma frozen {b : Bed} {s} (h : Ready b s q) (hσ : sign σ) (hf : Toll f M) :
    Toll (fun t => R b s q σ (f t)) (M / ‖q.k s‖) := by
  have d := duct h.bed h.pos h.pitch hσ
  refine ⟨hf.wrap.pipe (c := ⟨b, fun _ => s⟩) ⟨h.bed, .const _, fun _ _ => h.pos⟩ h.pitch hσ,
    fun y => ?_⟩
  have l : Loop (fun y => wave (-q.chirp b s y)) :=
    ⟨d.chirp.ni.neg.wave, fun y => by rw [d.chirp.periodic y]⟩
  have g := fare_laplace d.free ((Toll.lift l (fun _ => (norm_wave _).le)).mul hf) y
  apply ((LineExtensionBound.const _ (wave (q.chirp b s y))).mul g).mono
  trop [den_bound σ h.k_pos.le (q.carrier s), h.k, hf.nonneg, norm_wave (q.chirp b s y)]

/-! ### Melting by a Neumann series -/

/-- Phase perturbation ($\nu$ times slope drift). -/
def shift (c : Channel) (q : Pitch) (t y : 𝓡) :=
  q.ν * (c.slope (c.s t) y - c.slope (c.s 0) y)

/-- Multiplier accounting for the change in drift from the frozen port. -/
def melt (c : Channel) (q : Pitch) (σ t y : 𝓡) : 𝓒 :=
  (σ • cI) * shift c q t y - (q.k (c.s t) - q.k (c.s 0) : 𝓡)

/-- Small perturbation through a slit. -/
structure Gentle (c : Channel) (q : Pitch) (r : ℝ) : Prop extends Line c q slit where
  rate : r ∈ Ioo 0 1
  gap : Fare (fun t => q.k (c.s t) - q.k (c.s 0)) (r * ‖q.k (c.s 0)‖)
  shift : Toll (shift c q) (r * ‖q.k (c.s 0)‖)
  axis : Fare (fun t => (c.s t).D) ‖(c.s 0).D‖

variable {c : Channel} {r : ℝ} {t : 𝓡}

lemma sign_norm (h : sign σ) : ‖σ‖ = 1 := by rcases h with rfl | rfl <;> simp

namespace Gentle
variable (h : Gentle c q r)
include h

lemma k_pos : 0 < ‖q.k (c.s 0)‖ := (h.at_time zero_mem_slit).k

lemma fare_k : Fare (fun t => q.k (c.s t)) ‖q.k (c.s 0)‖ := by
  simpa using (h.gap.add (.const _ (q.k (c.s 0)))).mono
    (max_le (mul_le_of_le_one_left (norm_nonneg _) h.rate.2.le) le_rfl)

lemma eq_k (ht : t ∈ slit) : ‖q.k (c.s t)‖ = ‖q.k (c.s 0)‖ := by
  trop [h.gap.bound ht, h.k_pos, h.rate.2]

lemma fare_melt (hσ : sign σ) : Toll (melt c q σ) (r * ‖q.k (c.s 0)‖) :=
  (((Toll.const (σ • cI)).mul h.shift.ofReal).sub (Toll.time h.gap).ofReal).mono
    (by trop [sign_norm hσ, h.rate.1])

/-- Resolvent identity. -/
lemma refreeze (ht : t ∈ slit) (hσ : sign σ) {g} (hg : Loop g) :
    let u := R c.toBed (c.s t) q σ g
    u = R c.toBed (c.s 0) q σ (fun y => g y + melt c q σ t y * u y) := by
  intro u
  have p := (h.at_time ht).port hσ
  have lu : Loop u := p.loop hg
  apply ((h.at_time zero_mem_slit).port hσ).unique
    (hg.add (((h.fare_melt hσ).wrap.loop ht).mul lu)) lu
  intro y
  refine (p.solves hg y).congr_deriv ?_
  dsimp [u]
  rcases hσ with rfl | rfl <;>
    simp only [melt, Family.shift, Pitch.drift, Algebra.smul_def,
      map_one, map_neg, map_sub, map_mul] <;> ring

open Filter Topology in
/-- Even the unfrozen port preserves Toll, by Neumann iteration.
Error estimated on real values; uniform convergence there closes Toll. -/
lemma pipe (hσ : sign σ) (hf : Toll f M) :
    Toll (c.pipe q σ f) (M / ‖q.k (c.s 0)‖) := by
  let K := ‖q.k (c.s 0)‖
  have ku : 0 < K := h.k_pos
  have hM := hf.nonneg
  have lo : 0 < r := h.rate.1
  let u := c.pipe q σ f
  have wu : Wrap slit u := hf.wrap.pipe h.toLine.toOK h.pitch hσ
  have ht : Tendsto (fun i : ℕ => r ^ i * (M / K)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one lo.le h.rate.2).mul_const (M / K)
  refine .lim wu ht fun i => ?_
  induction i with
  | zero =>
    refine ⟨fun _ _ => 0, (Toll.const 0).mono (by trop [hM]), fun t ht y => ?_⟩
    simpa [K, u, Channel.pipe, h.eq_k ht] using
      ((h.at_time ht).port hσ).bound (hf.wrap.loop ht) (hf.bound t ht) y
  | succ i ih =>
    obtain ⟨g, hg, e⟩ := ih
    let m := melt c q σ
    have hm : Toll m (r * K) := h.fare_melt hσ
    let v := fun t y => f t y + m t y * g t y
    have hv : Toll v M := (hf.add (hm.mul hg)).mono (by trop [ku, hM, lo, h.rate.2])
    refine ⟨_, frozen (h.at_time zero_mem_slit) hσ hv, fun t ht y => ?_⟩
    -- Error after one step is the frozen resolvent applied to m times the old error.
    let P := R c.toBed (c.s 0) q σ
    have p := (h.at_time zero_mem_slit).port hσ
    let d := fun y => m t y * (u - g) t y
    have ld : Loop d := (hm.wrap.loop ht).mul ((wu.sub hg.wrap).loop ht)
    have step : u t = P (d + v t) := (h.refreeze ht hσ (hf.wrap.loop ht)).trans
      (congrArg P (funext fun y => by
        change f t y + m t y * u t y = m t y * (u t y - g t y) + (f t y + m t y * g t y)
        ring))
    change ‖(u t - P (v t)) y‖ ≤ _
    rw [step]
    dsimp only [P]
    rw [p.add ld (hv.wrap.loop ht), add_sub_cancel_right, pow_succ]
    have rp := pow_pos lo i
    have b y : ‖d y‖ ≤ r * K * (r ^ i * (M / K)) := by
      unfold d
      trop [hm.bound t ht y, e t ht y, ku, hM, lo, rp]
    trop [p.bound ld b y, ku, hM, lo, rp]

end Gentle

/-! ### Contour equation on the slit -/

def port (c : Channel) (q : Pitch) (f : Cloth 𝓒) (σ : 𝓡) :=
  c.pipe q σ (fun t => c.charge (f t))

/-- Propagation invariant: bound Toll (not on the scalar wave `f`
itself here, but on the two ports of its charge). -/
def Ports (c : Channel) (q : Pitch) (f : Cloth 𝓒) (M : ℝ) :=
  ∀ σ, sign σ → Toll (port c q f σ) M

lemma Toll.half (h : Toll f M) : Toll (fun t y => f t y / 2) M := by
  simp only [div_eq_mul_inv]
  exact (h.mul (.const _)).mono (by trop [h.nonneg])

namespace Gentle

variable (h : Gentle c q r)
include h

lemma ports_add {g} (wf : Wrap slit f) (wg : Wrap slit g)
    (pf : Ports c q f M) (pg : Ports c q g M) : Ports c q (f + g) M := by
  intro σ hσ
  refine (((pf σ hσ).add (pg σ hσ)).mono (max_le le_rfl le_rfl)).congr fun t ht => ?_
  refine Eq.trans ?_ (((h.at_time ht).port hσ).add (loop_charge h.bed (wf.loop ht))
    (loop_charge h.bed (wg.loop ht)))
  exact congrArg (R _ _ _ _) (funext fun y => smul_add ..)

lemma drive (pf : Ports c q f M) : Toll (c.drive q f) (‖(c.s 0).D‖ * M) :=
  ((Toll.const (-cI)).mul ((Toll.time h.axis).smul
    ((pf _ sign_pos).add (pf _ sign_neg)).half)).mono (by trop [(pf _ sign_pos).nonneg])

lemma covariant (wf : Wrap slit f) (pf : Ports c q f M) :
    Toll (fun t => nabla c.toBed (c.s 0) q (c.drive q f t)) (‖q.k (c.s 0)‖ * ‖(c.s 0).D‖ * M) := by
  have dk := (Toll.time h.axis).ofReal.mul (Toll.time h.fare_k).ofReal
  have d := ((Toll.const (-cI)).mul dk).mul ((pf _ sign_neg).sub (pf _ sign_pos)).half
  have gauge := ((Toll.const cI).mul h.shift.ofReal).mul (h.drive pf)
  refine ((d.add gauge).mono (by trop [h.rate.1, h.rate.2, (pf _ sign_pos).nonneg])).congr
    (fun t ht => funext fun y => ?_)
  change nabla _ _ _ (K c.toBed (c.s t) q (f t)) _ = _
  rw [change_nabla _ (c.s t), (h.at_time ht).nabla_K (wf.loop ht)]
  rfl

lemma advance (pf : Ports c q f M) (w : 𝓡) :
    Toll (L c q w 0 f) (‖w‖ * (‖(c.s 0).D‖ * M)) :=
  (Toll.const w).smul (h.drive pf).prim

/-- Covariant derivative through the time integral: frozen covariant
bound plus the cost of changing gauge; still pays the `k` factor. -/
lemma derivative (wf : Wrap slit f) (pf : Ports c q f M) (w) :
    Toll (fun t => nabla c.toBed (c.s t) q (L c q w 0 f t))
      (‖q.k (c.s 0)‖ * (‖w‖ * (‖(c.s 0).D‖ * M))) := by
  have frozen := (Toll.const w).smul (h.covariant wf pf).prim
  have gauge := ((Toll.const cI).mul h.shift.ofReal).mul (h.advance pf w)
  refine ((frozen.sub gauge).mono (by trop [h.rate.1, h.rate.2, (pf _ sign_pos).nonneg])).congr
    (fun t ht => funext fun y => ?_)
  dsimp only
  rw [← h.nabla_l zero_mem_slit wf w ht, change_nabla _ (c.s t) (c.s 0)]
  exact (add_sub_cancel_right ..).symm

/-- The Picard operator preserves charges on ports. -/
lemma invariant {w : 𝓡} {W} (hw : ∀ y, ‖c.W y‖ ≤ W)
    (small : ‖w‖ * ‖(c.s 0).D‖ * W ≤ 1)
    (wf : Wrap slit f) (pf : Ports c q f M) :
    Ports c q (L c q w 0 f) M := by
  intro σ hσ
  have rate := h.advance pf w
  have low := (Toll.lift h.loopW hw).smul ((h.derivative wf pf w).add
    (((Toll.const σ).mul (Toll.time h.fare_k)).smul rate))
  have high := ((Toll.const σ).mul (Toll.lift h.loopW hw)).smul rate
  refine ((high.sub (h.pipe hσ low)).mono ?_).congr fun t ht => ?_
  · trop [small, (pf σ hσ).nonneg, h.k_pos, hw 0, sign_norm hσ]
  · exact (h.at_time ht).port_charge hσ (h.dab_l zero_mem_slit wf w ht)

lemma exchange {u t} (hu : u ∈ slit) (ht : t ∈ slit) :
    Exchange c.toBed (c.s u) (c.s t) 1 := by
  have nu : 0 < ‖q.ν‖ := norm_pos_iff.mpr h.pitch.ne'
  have k z : ‖q.k (c.s z)‖ = ‖q.ν‖ * ‖(c.s z).r‖ := norm_mul ..
  refine ⟨le_rfl, by trop [k t, k u, h.eq_k ht, h.eq_k hu, nu], fun y => ?_⟩
  have x := h.shift.bound _ hu y
  have z := h.shift.bound _ ht y
  unfold Family.shift at x z
  rw [← sub_sub_sub_cancel_right (c.slope (c.s u) y) (c.slope (c.s t) y) (c.slope (c.s 0) y)]
  trop [nu, x, z, h.rate.1, h.rate.2, k t, h.eq_k ht]

open Filter Topology in
/-- From bounds of a real solution and Toll for the source, deduce Toll. -/
lemma solve {g : Cloth 𝓒} {w : 𝓡} {W E}
    (hw : ∀ y, ‖c.W y‖ ≤ W) (he : ∀ y, ‖c.edge y‖ ≤ E)
    (small : ‖w‖ * ‖(c.s 0).D‖ * W ≤ r)
    (hg : Toll g M) (wf : Wrap slit f) (bf : Within slit f M)
    (eqn : EqOn f (g + L c q w 0 f) slit) :
    Toll f (max M (‖w‖ * (‖(c.s 0).D‖ * (E * M / ‖q.k (c.s 0)‖)))) := by
  let A := ‖w‖ * ‖(c.s 0).D‖ * E / ‖q.k (c.s 0)‖
  have s : Short c q slit w 0 (fun _ => 1) 1 A r E W := by
    refine ⟨h.toLine, zero_mem_slit, fun _ _ => ⟨le_rfl, le_rfl⟩, by unfold A; trop [he 0],
      h.rate, he, hw, fun t ht u hu => ?_⟩
    have ui := ordConnected_slit.uIcc_subset zero_mem_slit ht hu
    refine ⟨1, h.exchange ui ht, ?_, ?_⟩
    · unfold A
      rw [sub_zero, h.eq_k ui]
      trop [norm_le_of_slit ui, he 0, h.axis.bound ui]
    · rw [sub_zero]
      trop [norm_le_of_slit ui, hw 0, h.axis.bound ui, small]
  -- Picard iterates maintain this invariant port price. We pay
  -- for it once on the source with the crude edge bound.
  let P := E * M / ‖q.k (c.s 0)‖
  let u : ℕ → Cloth 𝓒 := Nat.rec g (fun _ v => g + L c q w 0 v)
  have pg : Ports c q g P := fun _ hσ =>
    h.pipe hσ ((Toll.lift h.loopEdge he).smul hg)
  have good n : Toll (u n) (max M (‖w‖ * (‖(c.s 0).D‖ * P))) ∧ Ports c q (u n) P := by
    induction n with
    | zero => exact ⟨hg.mono (le_max_left _ _), pg⟩
    | succ n ih =>
      have e := h.advance ih.2 w
      exact ⟨hg.add e, h.ports_add hg.wrap e.wrap pg
        (h.invariant hw (small.trans h.rate.2.le) ih.1.wrap ih.2)⟩
  -- Approximation in real values suffices again; `Short` gives convergence.
  have lim : Tendsto (fun n : ℕ => 1 * A * r ^ n * M) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one h.rate.1.le h.rate.2).const_mul
      (1 * A)).mul_const M
  refine .lim wf lim fun i => ⟨_, (good (i + 1)).1,
    s.powers (fun n => f - u n) (wf.sub hg.wrap) ?_ ?_ i⟩
  · intro t ht y
    change ‖f t y - g t y‖ ≤ M
    trop [bf t ht y, hg.bound t ht y]
  · intro n t ht
    rw [h.l_sub zero_mem_slit wf (good n).1.wrap w ht, Pi.sub_apply, eqn ht]
    exact add_sub_add_left_eq_sub ..

end Gentle

end Family

/-!
## Input prices and sharp arc estimates

Available sharp steps suffice even though the scalar channel can
have very high operator norm in the naive coordinates. Using
`Gentle`, we freeze on the step in good coordinates.
-/

variable [p : Params]

variable {n : ℕ}

lemma pitch_pos (hn : 1 ≤ n) : 0 < (harmonic n).ν :=
  mul_pos (Nat.cast_pos.mpr hn) mu_pos

lemma pitch_norm (hn : 1 ≤ n) : ‖(harmonic n).ν‖ = ‖mu‖ := by
  simp [harmonic, norm_natCast_col (Nat.ne_zero_of_lt hn)]

namespace Run

variable {w : Span} {f : Focus} {s : Path} (r : Run w (full f) s) {t : 𝓡}
include r

lemma whole (hn : 1 ≤ n) : Line (channel f s) (harmonic n) w.I :=
  ⟨⟨(full f).bed_ok, r.path, r.pos⟩, pitch_pos hn, r.span.ord⟩

lemma qr_price (ht : t ∈ w.I) :
    0 < ‖(s t).Q‖ ∧ 0 < ‖(s t).D‖ ∧
    ‖(s t).r‖ = ‖(s t).Q‖ / ‖(s t).D‖ ∧
    ‖(((((s t).Q, (s t).η), (s t).D), (s t).T), (s t).Q⁻¹, (s t).D⁻¹)‖ ≤ cap 811.66 :=
  ⟨norm_pos_iff.mpr (r.pos t ht).1.ne', norm_pos_iff.mpr (r.pos t ht).2.ne',
    norm_div .., r.bounds t ht⟩

variable [Separated p]

lemma k_fee (hn : 1 ≤ n) (ht : t ∈ w.I) :
    (cap 811.8)⁻¹ ≤ ‖(harmonic n).k (s t)‖ := by
  unfold Pitch.k
  trop [pitch_norm hn, r.qr_price ht]

lemma D_fee (ht : t ∈ w.I) : ‖(s t).D‖ ≤ ‖sp 0.003‖ := by
  by_cases h : w.gate ≤ t
  · exact (r.focus.late t ⟨ht, h⟩).D_bound
  rcases r.early with e | ⟨v, e⟩
  · exact (h (e ht).2).elim
  trop [e.low t ⟨ht, (le_of_not_ge h)⟩]

end Run

namespace Family

/-- A shot along a sharp time arc (base `t`, step `d`). -/
structure Beats (w : Span) (f : Focus) (s : Path) (t d : 𝓡) : Prop
    extends Run w (full f) s, Sharp.Arcing s t d where
  at_time : t ∈ w.I
  small : ‖d‖ ≤ ‖sp (-1.084)‖
  stays : ∀ z ∈ slit, t + z * d ∈ w.I

def bend (f : Focus) (s : Path) (t d : 𝓡) :=
  channel f (fun z => s (t + z * d))

lemma bend_zero (f s t d) : (bend f s t d).s 0 = s t := by simp [bend, channel]

omit [Params] in
lemma unsplit {g : 𝓡 → 𝓡} {x : 𝓡} {A : ℝ} (h : Fare (fun z => g z - x) A) :
    Fare g (max A ‖x‖) := by simpa using h.add (LineExtensionBound.const _ x)

namespace Beats

variable [Separated p] {w : Span} {f : Focus} {s : Path} {t d : 𝓡}
variable (h : Beats w f s t d)
include h

lemma contraction :
    ‖d‖ * ‖(s t).D‖ * ‖J (full f).f‖ ≤ ‖sp (-0.01)‖ := by
  trop [h.D_fee h.at_time, h.small, h.pulse.cost]

lemma gentle (hn : 1 ≤ n) : Gentle (bend f s t d) (harmonic n) ‖sp (-0.01)‖ where
  bed := (full f).bed_ok
  ni := h.path.comp ((NearlyInternalOn.const _).add (NearlyInternalOn.id.mul (.const _)))
    (fun z => h.stays z)
  pos z hz := h.pos _ (h.stays z hz)
  pitch := pitch_pos hn
  ord := ordConnected_slit
  rate := ⟨by trop [], by trop []⟩
  axis := by
    rw [bend_zero]
    exact (unsplit h.D).mono (by trop [])
  gap := by
    rw [bend_zero]
    simp only [Pitch.k, ← mul_sub]
    exact ((LineExtensionBound.const _ _).mul h.r).mono (by trop [])
  shift := by
    unfold shift Pitch.k
    rw [bend_zero]
    refine (((Toll.const (harmonic n).ν).mul ((Toll.time h.eta).add
      ((Toll.time h.T).mul (.lift (full f).bed_ok.loopW h.pulse.norm_W)))).mono ?_).congr ?_
    · trop [h.contraction, h.qr_price h.at_time]
    · intro z _
      funext y
      simp only [bend, channel, Bed.slope]
      ring

lemma packed : Fare (fun z => Sharp.Packed (s (t + z * d))) (cap 811.8) := by
  have r := h.qr_price h.at_time
  have snap := (((unsplit h.Q).prod (unsplit h.eta)).prod (unsplit h.D)).prod (unsplit h.T)
  have q := h.Q.fare_inv_const (by trop [r])
  have d := h.D.fare_inv_const (by trop [r])
  exact (snap.prod (q.prod d)).mono (by trop [r, h.small])

variable {g v : Cloth 𝓒} {M : ℝ}

omit [Separated p] in
lemma wraps (hg : Wrap w.I g) : Wrap slit (fun z => g (t + z * d)) :=
  ⟨hg.pull ((NearlyInternalOn.const _).add
    (NearlyInternalOn.id.fst.mul (.const _))) NearlyInternalOn.id.snd
    (fun _ hz => h.stays _ hz.1), fun z hz => hg.periodic _ (h.stays z hz)⟩

lemma pipe (hn : 1 ≤ n) {σ} (hs : sign σ) (hg : Toll (fun z => g (t + z * d)) M) :
    Toll (fun z => (channel f s).pipe (harmonic n) σ g (t + z * d)) (cap 811.8 * M) :=
  ((h.gentle hn).pipe hs hg).mono (by rw [bend_zero]; trop [hg.nonneg, h.k_fee hn h.at_time])

/-- From Toll on the source to Toll on the solution along the slit.
Apply the local result from the real value at the base time. -/
lemma solves (hn : 1 ≤ n)
    (hv : Amplification.Ray (channel f s) (harmonic n) 0 w.I g v)
    (bv : Within w.I v M)
    (hg : Toll (fun z => g (t + z * d)) M) :
    Toll (fun z => v (t + z * d)) (cap 812 * M) := by
  have src := ((Toll.lift (hv.wrap.loop h.at_time) (bv t h.at_time)).add
    ((Toll.const d).smul hg.prim)).mono (M := M) (by trop [hg.nonneg, h.small])
  refine ((h.gentle hn).solve (w := d) h.pulse.norm_W h.pulse.norm_edge
    (by rw [bend_zero]; exact h.contraction) src (h.wraps hv.wrap)
      (fun z hz => bv _ (h.stays z hz)) ?_).mono ?_
  · intro z hz
    funext y
    have zt := h.stays z hz
    have seg := h.span.ord.uIcc_subset h.at_time zt
    have i := (((h.whole hn).drive hv.wrap).time y).mono seg
    have j := (hv.source.time y).mono seg
    dsimp only
    rw [hv.fixed h.span.ord h.at_time zt, step,
      intervalIntegral_add i j, ← intervalIntegral_affine_zero i,
      ← intervalIntegral_affine_zero j, ← add_assoc, add_right_comm]
    rfl
  · rw [bend_zero]
    trop [h.k_fee hn h.at_time, hg.nonneg, h.small, h.D_fee h.at_time]

end Beats

variable [Separated p]

lemma clip_fare (i) (x t : 𝓡) {d : 𝓡} (hd : ‖d‖ ≤ ‖sp (-1.084)‖) :
    Fare (fun z => clip x i (t + z * d)) 1 := by
  let v := if i then d else -d
  let b := if i then t - x else x - t
  have k : ‖v‖ = ‖d‖ := by cases i <;> simp [v]
  refine (fare_of_cjet regular_cstep isOpen_univ (x := sp 1.01 * b) (v := sp 1.01 * v)
    (fun _ _ => trivial) (fun _ _ => cjet_cstep _) (c := sp 0.01) (by trop []) ?_).congr ?_
  · change ‖_‖ ≤ 1
    trop [k, hd]
  · intro z _
    unfold clip
    exact congrArg cstep (by rw [smul_eq_mul]; cases i <;> simp [b, v] <;> ring)

lemma clip_left (i) {x t : 𝓡} (ht : t ≤ x - 4 * Terminal.window) :
    clip x i t = if i then 0 else 1 := by
  have h : 0 < Terminal.window := sp_pos _
  have lt : t < x := by tiny_linarith
  cases i
  · have hw := mul_le_mul_of_nonneg_right (by norm_num : (0.5 : 𝓡) ≤ 4) h.le
    exact (clip_plateau (show listens x false t from lt) (by tiny_linarith [neg_le_abs (t - x)])).1
  · change clip _ _ _ = 0
    exact not_ne_iff.mp fun hc => lt.asymm (clip_support hc)

end Family

end PressureFeedback.ShearAmplifier.Cell

end

end OAI.MathematicalPhysics.NavierStokes
