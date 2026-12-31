module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cov.Pickup
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBdRewrite
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymCutoff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstHalfPacketAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave

/-!
# Short flights

We want reads on offsets as large as $N^{0.46}$ wavelengths, in a
noise frame frozen at the central event. We derive this from the local
stamp readout in a *moving* frame.

Commuting the change of frame with each frequency
coordinate costs ≲ flight time (masked cylinder time displacement
in absolute value, ≲ stride). Indeed:

* Commutator with generator costs ≲ 1 by Schur for base, size for
  perturbation.
* Frame change is (relative) evolution, up to diagonal phases.

Hence when we take offset derivatives of the read in the frozen
frame we find an approximate diagonal ODE. Short flight argument:
for offset b this error integrates along the segment to cost
`≲ tick (1+‖b‖)^2`, giving the desired read.

Leading frequency profile and local stamp estimate: here hypotheses
(`Schedule`), verified in `View`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cov

set_option autoImplicit false

open scoped Dominance
open Torus Beam Gauge Propagator Stat
open scoped ComplexConjugate Accelerate
attribute [local instance] Run.curr slot_nonempty

/-! ## Mean value theorem in rows -/

section
variable {K : Type} [RCLike K]

lemma rss_mvt {I : Type} [Fintype I] {s t C : ℝ} {f d : ℝ → I → K}
    (hf : ∀ x ∈ Set.uIcc s t, HasDerivAt f (d x) x)
    (hd : ∀ x ∈ Set.uIcc s t, rss (d x) ≤ C) :
    rss (f t - f s) ≤ C * |t-s| := by
  let L : (I → K) →L[ℝ] EuclideanSpace K I :=
    (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap
  have he v : rss v = ‖L v‖ := (EuclideanSpace.norm_eq _).symm
  rw [he, map_sub]
  exact (convex_uIcc ..).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := L ∘ f) (f' := L ∘ d)
    (fun x hx => (L.hasFDerivAt.comp_hasDerivAt x (hf x hx)).hasDerivWithinAt)
    (fun x hx => he (d x) ▸ hd x hx) Set.left_mem_uIcc Set.right_mem_uIcc

/-- Asymptotic row MVT on a segment. -/
lemma Row.mvt [Run] {I : ℋ Type} [∀ [Cur], Fintype I]
    {s t C : ℋ ℝ} {f d : ℋ (ℝ → I → K)}
    (hf : Ev (∀ x ∈ Set.uIcc s t, HasDerivAt f (d x) x))
    (hd : ∀ x : ℋ ℝ, Ev (x ∈ Set.uIcc s t) → Row (d x) C) :
    Row (f t - f s) (C * (t-s)) := by
  obtain ⟨c, hc, hu⟩ := Dom.uniform (x := fun x => rss (d x)) (a := fun _ => C)
    (p := fun x => x ∈ Set.uIcc s t) hd
  refine hc.apply ?_
  evt [hf, hu] with hf hu
  rw [abs_mul, ← mul_assoc, Real.norm_of_nonneg (rss_nonneg _)]
  exact rss_mvt hf (fun x hx => (le_abs_self _).trans (hu.2 x hx))

end

/-! ## Frequency commutation for the evolution -/

section
variable {I : Type} [Fintype I]

/-- Left action; opposite to `act` since we're on the synthesis side. -/
def left : (I → I → ℂ) →ₗ[ℂ] (I → ℂ) →ₗ[ℂ] (I → ℂ) :=
  Matrix.mulVecBilin ℂ ℂ

lemma left_apply (m : I → I → ℂ) (u : I → ℂ) (i : I) :
    left m u i = ∑ j, m i j * u j := rfl

lemma left_then (m n : I → I → ℂ) (u : I → ℂ) :
    left (thenM m n) u = left m (left n u) :=
  (Matrix.mulVec_mulVec u m n).symm

lemma deriv_left {x : ℝ} {m : ℝ → I → I → ℂ} {m' : I → I → ℂ}
    (hm : HasDerivAt m m' x)
    {u : ℝ → I → ℂ} {u' : I → ℂ} (hu : HasDerivAt u u' x) :
    HasDerivAt (fun y => left (m y) (u y))
      (left m' (u x) + left (m x) u') x := by
  refine hasDerivAt_pi.mpr fun i => ?_
  simp only [left_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ =>
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hm i) j).mul (hasDerivAt_pi.mp hu j)

lemma left_refl (g : ℝ → I → I → ℂ) (s : ℝ) (u : I → ℂ) :
    left (evolve g s s) u = u := by
  classical
  funext i
  simp [left_apply, Propagator.refl]

/-- Sweep a diagonal frequency factor through an evolution. -/
lemma sweep {g : ℝ → I → I → ℂ} (h : Continuous g) (s t a : ℝ) (r u : I → ℂ) :
    HasDerivAt (fun z => left (evolve g s z) (r * left (evolve g z t) u))
      (left (evolve g s a) (left (g a) (r * left (evolve g a t) u) -
        r * left (g a) (left (evolve g a t) u))) a := by
  have hb := deriv_left (backward h a t) (hasDerivAt_const a u)
  rw [map_zero, add_zero, map_neg, LinearMap.neg_apply, left_then] at hb
  have hf := deriv_left (Propagator.deriv h s a) (hb.const_mul r)
  rw [left_then, mul_neg, map_neg, ← sub_eq_add_neg, ← map_sub] at hf
  exact hf

end

lemma Row.matrix [Run] {I : ℋ Type} [∀ [Cur], Fintype I] {v : ℋ (I → ℂ)} {c : ℋ ℝ}
    (h : Row v c) {m : ℋ (I → I → ℂ)} (hm : N.g.Dom (op m) 1) :
    Row (Cov.left m v) c := by
  simpa only [one_mul] using! h.left hm

section
variable [Run]

/-- Bounded and essentially Lipschitz in scaled lattice frequency. -/
structure Taut (r : ℋ (Port → ℂ)) : Prop where
  bd (i : ℋ Port) : N.g.Dom (r i) 1
  lip (i j : ℋ Port) : N.g.Dom (r j - r i) (wt (k j - k i) * tick)

lemma taut {r : ℋ (X 3 → ℂ)} (h : ∀ ξ : ℋ (X 3), N.g.Sym ⊤ r ξ 1 1) :
    Taut (fun i => r (η tick i)) where
  bd _ := (h _).val
  lip i j := by
    have he : N.g.Dom (η tick j - η tick i) (wt (k j - k i) * tick) := by
      simp only [η, ← smul_sub, ← lat_sub]
      exact (Dom.refl.smul (.of_le (Ev.all ((norm_le_br _).trans (le_abs_self _))))).congr_right
        (Ev.all (mul_comm _ _))
    exact he.one_segment fun z _ => (h z).drift.lower le_top

lemma Row.diag {I : ℋ Type} [∀ [Cur], Fintype I] [∀ [Cur], Nonempty I]
    {r v : ℋ (I → ℂ)} {b : ℋ ℝ} (h : Row v b)
    (hr : ∀ i : ℋ I, N.g.Dom (r i) 1) : Row (r * v) b :=
  row (h.play.mono fun i hi => by simpa using (hr i.i).mul hi)

/-- Commuting any taut factor with `drive` costs ≲ 1 on ℓ². -/
def Sweeps (D : ℋ Spool) : Prop :=
  ∀ {r : ℋ (Port → ℂ)}, Taut r → ∀ (t : ℋ ℝ) (v : ℋ (Port → ℂ)), Row v 1 →
    Row (left (drive D t) (r * v) - r * left (drive D t) v) 1

lemma listen_decay {l : ℝ} {b : ℋ (Port → X 4 → Audio)} (h : Voiced N b l)
    (t : ℋ ℝ) (i j : ℋ Port) (n : ℕ) :
    N.g.Dom (listen seats (b i) t j) (N.val ^ l * (wt (k j - k i) ^ n)⁻¹) := by
  refine (h.decay seats t i j n).congr ?_
  evt [h.cper] with hp
  rw [listen_apply _ (hp i)]
  rfl

lemma drive_decay {D : ℋ Spool} {l : ℝ} (h : Voiced N (cog D) l)
    (t : ℋ ℝ) (i j : ℋ Port) (n : ℕ) :
    N.g.Dom (drive D t i j) (N.val ^ l * (wt (k j - k i) ^ n)⁻¹) := by
  have a := listen_decay h t i j n
  have b : N.g.Dom (listen seats (cog D j) t i) (N.val ^ l * (wt (k j - k i) ^ n)⁻¹) :=
    (listen_decay h t j i n).congr_right (Ev.all (by intro; rw [wt_flip]))
  change N.g.Dom ((listen seats (cog D i) t j - conj (listen seats (cog D j) t i))/2) _
  simp only [div_eq_mul_inv]
  dominance only [a, b]

lemma sweeps_base {D : ℋ Spool} (h : Voiced N (cog D) 1) : Sweeps D := by
  intro r hr t v hv
  have hm : N.g.Dom (op (fun i j => drive D t i j * (r j - r i))) 1 := by
    refine schur_decay (ι := Polar) (M := seats) (T := seats) fun i j => ?_
    change N.g.Dom _ (1 * (wt (k j - k i) ^ 4)⁻¹)
    dominance only [drive_decay h t i j 5, hr.lip i j, tick_mag]
  refine (hv.matrix hm).cong (Ev.all ?_)
  intro
  funext i
  simp only [left_apply, Pi.sub_apply, Pi.mul_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Sweep estimate for the actual comparator generators. -/
lemma Ticket.sweeps [Cut] {τ : ℝ} {s : ℋ (Studio τ)} {x : ℋ Input} (h : Ticket s x)
    (i : ℋ ℤ) : Sweeps (whole s x i) := by
  intro r hr t v hv
  have hb := sweeps_base (h.ready.clear i).cog_voice hr t v hv
  have hm : N.g.Dom (op (drive (adjust s i x) t)) 1 := by
    dominance only [((h.party.cheap i).active ()).bd t,
      show liftFee < -1 by norm_num [liftFee]]
  refine (hb.add (((hv.diag hr.bd).matrix hm).sub ((hv.matrix hm).diag hr.bd))).cong
    (Ev.all ?_)
  intro
  simp only [whole, map_add, Pi.add_apply, LinearMap.add_apply, mul_add, add_sub_add_comm]

end

section
variable [Run] {D : ℋ Spool} (hc : Ev (Continuous (drive D)))
include hc

lemma left_cost {v : ℋ (Port → ℂ)} {c : ℋ ℝ} (h : Row v c) (s t : ℋ ℝ) :
    Row (left (evolve (drive D) s t) v) c := by
  refine h.matrix (Dom.of_le ?_)
  evt [hc] with hc
  rw [Real.norm_of_nonneg (op_nonneg _), abs_one]
  exact op_le_one hc (drive_skew D) s t

/-- Integrated sweep: commuting a taut factor with the evolution costs
≲ time displacement. MVT, using isometry too. -/
lemma sweep_cost (hD : Sweeps D) {r : ℋ (Port → ℂ)} (hr : Taut r)
    (s t : ℋ ℝ) {v : ℋ (Port → ℂ)} (h : Row v 1) :
    Row (left (evolve (drive D) s t) (r * v) - r * left (evolve (drive D) s t) v) (t-s) := by
  have he := Row.mvt (s := s) (t := t) (C := 1)
    (hc.mono fun h => fun a _ => sweep h s t a r v)
    (fun a _ => left_cost hc (hD hr a _ (left_cost hc h a t)) s a)
  simpa only [left_refl, one_mul] using he

end

/-! ## Change of frame -/

section
variable [Trial]

/-- Restrict a row to one patch class. -/
def banked (c : ClassId) (v : Wire → ℂ) : Port → ℂ := fun i => v (c, i)

/-- Patch phase, part of `drum`. -/
def aura (x y : X 4) (c : ClassId) : Port → ℂ := fun j => carrier x y (c, j)

lemma cancel_aura (x y : X 4) (c : ClassId) :
    aura x y c * star (aura x y c) = 1 :=
  funext fun _ => phase_mul_conj ..

/-- Change of frame in a class: from y frame to x frame.
x dictates both patch selections. -/
def shuttle (D : ℤ → Spool) (x y : X 4) (c : ClassId) (v : Port → ℂ) : Port → ℂ :=
  star (aura x x c) *
    left (evolve (drive (D (pick x c))) (runtime (spot x x c)) (runtime (spot x y c))) (aura x y c * v)

/-- Change of frame on the whole row. -/
def reframe (D : ℤ → Spool) (x y : X 4) (f : Wire → ℂ) (i : Wire) : ℂ :=
  shuttle D x y i.1 (banked i.1 f) i.2

lemma shuttle_center (D : ℤ → Spool) (x : X 4) (c : ClassId) (v : Port → ℂ) :
    shuttle D x x c v = v := by
  rw [shuttle, left_refl, ← mul_assoc, mul_comm (star (aura x x c)), cancel_aura, one_mul]

lemma drumout (D : ℤ → Spool) (x y : X 4) (f : Wire → ℂ)
    (c : ClassId) (i : Port) (l : Bool) :
    send (drum D x y) f ((c, i), l) =
      2 * ((Real.sqrt 2 / 2 : ℝ) • (turn l *
        left (evolve (drive (D (pick x c))) 0 (runtime (spot x y c)))
          (aura x y c * banked c f) i)).re := by
  change 2 * (∑ j, drum D x y ((c, i), l) j * f j).re = _
  rw [Fintype.sum_prod_type, Finset.sum_eq_single c]
  · simp only [drum, amplify, dial, ite_true, left_apply, Pi.mul_apply,
      Finset.mul_sum, Finset.smul_sum, smul_mul_assoc, mul_assoc]
    rfl
  · exact fun d _ hd => by simp [drum, amplify, dial, Ne.symm hd]
  · simp

/-- The change of frame preserves sent readings. -/
lemma reframe_send {D : ℤ → Spool} (h : ∀ i, Continuous (drive (D i)))
    (x y : X 4) (f : Wire → ℂ) :
    send (drum D x x) (reframe D x y f) = send (drum D x y) f := by
  funext ⟨⟨c, i⟩, l⟩
  rw [drumout, drumout]
  have hs : banked c (reframe D x y f) = shuttle D x y c (banked c f) := rfl
  rw [hs, shuttle, ← mul_assoc, cancel_aura, one_mul, ← left_then, Propagator.trans]
  exact h _

end

section
variable [Run]

lemma aura_dom (x y : ℋ (X 4)) (c : ℋ ClassId) (i : ℋ Port) :
    N.g.Dom (aura x y c i) 1 ∧ N.g.Dom (star (aura x y c) i) 1 := by
  constructor <;> apply Dom.of_le <;>
    exact Ev.all (by simp [aura, carrier, phase_one])

variable {D : ℋ (ℤ → Spool)} (h : Ev (∀ i, Continuous (drive (D i))))
  (x y : ℋ (X 4)) (c : ℋ ClassId)
include h

lemma shuttle_sub {v u : ℋ (Port → ℂ)} {b : ℋ ℝ}
    (he : Row (v - u) b) : Row (shuttle D x y c v - shuttle D x y c u) b := by
  simp only [shuttle, ← mul_sub, ← map_sub]
  exact (left_cost (h.mono fun h => h (pick x c))
    (he.diag fun i => (aura_dom x y c i).1) _ _).diag fun i => (aura_dom x x c i).2

/-- Commuting with a taut factor. -/
lemma intertwine (hD : Sweeps (D (pick x c))) {r : ℋ (Port → ℂ)} (hr : Taut r)
    {v : ℋ (Port → ℂ)} (hv : Row v 1) {b : ℋ ℝ}
    (hb : N.g.Dom (runtime (spot x y c) - runtime (spot x x c)) b) :
    Row (shuttle D x y c (r*v) - r * shuttle D x y c v) b := by
  refine (((sweep_cost (h.mono fun h => h _) hD hr (runtime (spot x x c)) (runtime (spot x y c))
    (hv.diag fun i => (aura_dom x y c i).1)).up hb).diag
      (fun i => (aura_dom x x c i).2)).cong (Ev.all ?_)
  intro
  unfold shuttle
  rw [mul_left_comm r, mul_sub, mul_left_comm (star (aura x x c)) r]

end

/-! ## Geometry of the offset -/

/-- Event at given offset. -/
def hop [Trial] (x b : X 4) := x + (len x / freq) • b

/-- Precision we expect for slow data over that displacement. -/
def stride [Trial] (b : X 4) := tick * (1 + ‖b‖)

section
variable [Run]

lemma len_change {x y : ℋ (X 4)} {s : ℋ ℝ} (h : N.g.Dom (x-y) s) :
    N.g.Dom (len x - len y) s :=
  h.len.mono_left (Ev.all ((abs_len_sub_len_le _ _).trans (le_abs_self _)))

lemma ratio_change {x y : ℋ (X 4)} {s : ℋ ℝ} (hy : Ev (0 < len y))
    (h : N.g.Dom (x-y) (s * len y)) (hs : N.g.Dom s 1) (n : ℕ) :
    N.g.Dom ((len x / len y)^n - 1) s := by
  have hd : N.g.Dom ((len x - len y) / len y) s := by dominance only [hy, len_change h]
  have hd' : N.g.Dom (len x / len y - 1) s := hd.congr (hy.mono fun hy => by
    rw [sub_div, div_self hy.ne'])
  have hb : N.g.Dom (len x / len y) 1 := by dominance only [hd', hs]
  simpa only [one_pow, one_mul] using (Delta.pow_of_dom hd' hb .refl n).dom

/-- Offset for short plane test. -/
structure Near (x b : ℋ (X 4)) : Prop where
  ne : Ev (x ≠ 0)
  bd : N.Bd 0.46 b

namespace Near
variable {x b : ℋ (X 4)} (h : Near x b)
include h

omit h in
lemma center (hx : Ev (x ≠ 0)) : Near x 0 := ⟨hx, .zero⟩

omit h in
lemma span_unit {a : ℋ ℝ} (ha : Ev (a ∈ Set.uIcc (0 : ℝ) 1)) : N.g.Dom a 1 :=
  Dom.of_le (ha.mono fun h => by
    rw [Set.uIcc_of_le zero_le_one] at h
    rw [Real.norm_of_nonneg h.1, abs_one]
    exact h.2)

lemma span {a : ℋ ℝ} (ha : Ev (a ∈ Set.uIcc (0 : ℝ) 1)) : Near x (a • b) :=
  ⟨h.ne, by dominance only [h.bd, span_unit ha]⟩

omit h in
lemma stride_span {a : ℋ ℝ} (ha : Ev (a ∈ Set.uIcc (0 : ℝ) 1)) :
    N.g.Dom (stride (a • b)) (stride b) := by
  unfold stride
  dominance only [span_unit ha]

lemma pace : N.Bd (-0.54) (stride b) := by
  unfold stride
  dominance only [tick_mag, h.bd]

omit h in
lemma move : N.g.Dom (hop x b - x) (stride b * len x) := by
  simp only [hop, add_sub_cancel_left, stride]
  dominance only [tick_mag, nfreq]

lemma positive : Ev (0 < len x) := h.ne.mono fun hx => len_pos.mpr hx

lemma radius : Ev (len (hop x b) ∈ Set.Ioo (len x / 10) (len x * 10)) := by
  have ha : Ev (|len (hop x b) - len x| < len x / 2) := by
    dominance only [len_change (move (x := x) (b := b)), h.pace, h.positive]
  evt [ha] with ha
  rw [abs_lt] at ha
  constructor <;> linarith

lemma positive_end : Ev (0 < len (hop x b)) := by
  evt [h.radius, h.positive] with hr hp
  linarith [hr.1]

lemma target : Ev (hop x b ≠ 0) := h.positive_end.mono fun hp => len_pos.mp hp

lemma ratio : N.g.Dom (len x / len (hop x b)) 1 := by
  dominance only [len_change (move (x := x) (b := b)), h.pace, h.positive]

lemma beats (n : ℕ) : N.g.Dom ((len x / len (hop x b))^n - 1) (stride b) := by
  refine ratio_change h.positive_end ?_ (by dominance only [h.pace]) n
  simp only [← fun [Cur] => neg_sub (hop x b) x]
  dominance only [move (x := x) (b := b), h.ratio, h.positive_end]

end Near

/-! ### Slow quantities from a cylinder -/

open Roll
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Globally defined slow field in punctured coordinates (estimate even
at zero here, convenient for these fields supported away from zero). -/
def Aloft (f : ℋ (X 4 → E)) : Prop :=
  ∀ y : ℋ (X 4), N.g.Sym ⊤ f y (fun _ => (len y)⁻¹) 1

lemma aloft_patch {f : ℋ (X 4 → E)} {i : ℋ ℤ}
    (hs : Ev (∀ z ∈ tsupport f, Large z))
    (hf : ∀ y : ℋ (X 4), Ev (Large (atPatch i y)) →
      N.g.Sym ⊤ (f ∘ atPatch i) y (fun _ => (len y)⁻¹) 1) :
    Aloft (f ∘ atPatch i) := by
  refine fun y => Sym.of_tsupport fun hy => hf _ ?_
  evt [hy, hs] with hy hs
  have hc : Continuous (atPatch i) :=
    back_contDiff.continuous.comp (continuous_id.const_smul ((2 : ℝ)^(-i)))
  exact hs _ (tsupport_comp_subset_preimage f hc hy)

lemma Aloft.drift {f : ℋ (X 4 → E)} (hf : Aloft f)
    {x b : ℋ (X 4)} (hb : Near x b) :
    N.g.Dom (f (hop x b) - f x) (stride b) := by
  have hm := Near.move (x := x) (b := b)
  refine (dom_segment (s := (len x)⁻¹) fun z hz =>
    ⟨(hf z).uc.diff le_top, fun i => ?_⟩).trans ?_
  · have h := len_change (hm.segment_left hz)
    refine ((hf z).pd i (l := 0) le_top).val.trans ?_
    dominance only [hb.positive, h, hb.pace]
  · dominance only [hb.positive, hm]

/-- Masked cylinder time agrees up to stride. -/
lemma Near.elapsed {x b : ℋ (X 4)} (hb : Near x b) (c : ℋ ClassId) :
    N.g.Dom (runtime (spot x (hop x b) c) - runtime (spot x x c)) (stride b) := by
  refine Aloft.drift (aloft_patch (f := runtime) ?_ ?_) hb
  · exact frame_ok.mono fun h _ hz => h.outer _ (tsupport_mul_subset_left hz)
  · intro y hy
    have ha := atPatch_sym hy
    exact mulUnit (thenSym ha.drift.fits_one (zone_sym _ _)) (ha.apply 0)

lemma Near.smooth {I : ℋ Type} [∀ [Cur], Nonempty I] {x b : ℋ (X 4)} (hb : Near x b)
    {a : ℋ (I → Met)} (ha : ∀ j : ℋ I, Packet 1 1 (a j)) (n : ℕ) :
    Ev (∀ j, CAt n (a j) (hop x b)) := by
  refine Ev.forall_dep.mpr fun j => ?_
  evt [(ha j).reg.cAt n, hb.target] with h hr
  simpa using h _ hr

end

/-! ## Reads in the frozen decoder -/

def advance (a : Fin 4) (p : JetProbe) : JetProbe := { p with w := a :: p.w }

section
variable [Trial]

/-- What the stamp sends in the frame at the offset, before tone adjustment
by the radius ratio. -/
def midair (D : ℤ → Spool) (x y : X 4) (p : JetProbe) (i : Wire) :=
  Tay.sym (message D p.w x y i) p.i p.j

/-- Adjusted stamp (wavelength units of x). -/
def wing (D : ℤ → Spool) (x y : X 4) (p : JetProbe) :=
  (len x / len y) ^ p.w.length • midair D x y p

/-- Actual reads decoded in the fixed frame, both channels. -/
def manifest (D : ℤ → Spool) (x : X 4) (p : JetProbe) (b : X 4) :=
  act (decoder (drum D x x))
    (fun j => (p.read freq (music D j) x b : ℂ))

/-- Positive channel. -/
def soar (D : ℤ → Spool) (x : X 4) (p : JetProbe) (b : X 4) :=
  fun i => manifest D x p b (i, false)

lemma note_ratio (p : JetProbe) (f : Met) (x b : X 4) (hy : 0 < len (hop x b)) :
    p.read freq f x b =
      (len x / len (hop x b)) ^ p.w.length • note p.w f (hop x b) p.i p.j := by
  simp only [note, Pi.smul_apply, smul_smul, ← mul_pow]
  have he : len x / len (hop x b) * (tick * len (hop x b)) = len x / freq := by
    unfold tick
    rw [mul_comm _ (len (hop x b)), ← mul_assoc, div_mul_cancel₀ _ hy.ne', div_eq_mul_inv]
  rw [he]
  rfl

lemma read_deriv {x : X 4} (p : JetProbe) {f : Met} {w : ℝ → X 4} {t : ℝ}
    {b : X 4} (h : HasDerivAt w b t) (hf : CAt (p.w.length+1) f (hop x (w t))) :
    HasDerivAt (fun r => p.read freq f x (w r))
      (∑ a : Fin 4, b a * (advance a p).read freq f x (w t)) t := by
  have hd := ((hf.pds p.w (l := 1) (by rw [add_comm])).diff le_rfl).hasFDerivAt
  have hx := hd.comp_hasDerivAt t ((h.const_smul (len x / freq)).const_add x)
  rw [map_smul, fderiv_eq_sum] at hx
  have hq := (hasDerivAt_pi.mp (hasDerivAt_pi.mp hx p.i) p.j).const_mul
    ((len x / freq)^p.w.length)
  convert! hq using 1
  simp only [advance, JetProbe.read, pds_cons, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul, List.length_cons, pow_succ, Finset.mul_sum, hop]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show Axes.coord i b = b i from rfl]
  ring

lemma soar_deriv (D : ℤ → Spool) (x : X 4) (p : JetProbe) (b : X 4) (t : ℝ)
    (h : ∀ j, CAt (p.w.length+1) (music D j) (hop x (t • b))) (i : Wire) :
    HasDerivAt (fun r : ℝ => soar D x p (r • b) i)
      (∑ a : Fin 4, (b a : ℂ) * soar D x (advance a p) (t • b) i) t := by
  have hd : HasDerivAt (fun r : ℝ => r • b) b t := by simpa using (hasDerivAt_id' t).smul_const b
  have hj (j : Channel) := ((read_deriv p hd (h j)).ofReal_comp).mul_const
    (decoder (drum D x x) j (i, false))
  convert! HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hj j) using 1
  simp only [soar, manifest, act, Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

end

namespace Airplay

variable [Run] {D : ℋ (ℤ → Spool)} (h : Airplay D)
include h

lemma drives : Ev (∀ i, Continuous (drive (D i))) :=
  (h.pads 0).mono fun h i => (h i).gen.continuous

variable {x b : ℋ (X 4)}

/-- Here are the reads in the fixed frame. -/
lemma manifest_eq (p : JetProbe) (hb : Near x b) :
    Ev (manifest D x p b =
      doublet (reframe D x (hop x b) (wing D x (hop x b) p))) := by
  evt [hb.positive_end, hb.radius, h.playing p.w, h.drives, h.stereo] with hp hr he hc hs
  rw [manifest, ← (hs x x).decode, reframe_send hc]
  apply congrArg
  funext j
  simp only [Function.comp_apply, note_ratio _ _ _ _ hp, he x _ hr j, wing,
    map_smul, Pi.smul_apply]
  rfl

lemma soar_eq (p : JetProbe) (hb : Near x b) :
    Ev (soar D x p b = reframe D x (hop x b) (wing D x (hop x b) p)) := by
  evt [h.manifest_eq p hb] with he
  funext i
  rw [soar, he]
  rfl

lemma manifest_double (p : JetProbe) (hb : Near x b) :
    Ev (manifest D x p b = doublet (soar D x p b)) := by
  evt [h.manifest_eq p hb, h.soar_eq p hb] with he hs
  rw [he, hs]

end Airplay

/-! ## Frozen-frame estimate from local profile -/

section
variable [Trial]

/-- Derivative factor, at frequency assigned to slot. -/
def whim (k : Port → X 4) (a : Fin 4) : Port → ℂ :=
  fun i => Complex.I * (k i a : ℂ)

/-- Full phase over offset. -/
def vapour (k : Port → X 4) (b : X 4) : Port → ℂ :=
  fun i => wave (k i) b

end

variable [Run]

/-- A flight plan for a single class of the assembly at x: a leading
profile on slots and assigned frequencies. -/
structure Schedule (D : ℋ (ℤ → Spool)) (x : ℋ (X 4)) (c : ℋ ClassId)
    (k : ℋ (Port → X 4)) (g : ℋ (JetProbe → Port → ℂ)) : Prop where
  air : Airplay D
  uniform (p : JetProbe) : Row (g p) 1
  step (p : JetProbe) (a : Fin 4) : Ev (g (advance a p) = whim k a * g p)
  localRead (p : JetProbe) {b : ℋ (X 4)} : Near x b →
    Row (banked c (midair D x (hop x b) p) - g p) (stride b)
  taut (a : Fin 4) : Taut (whim k a)
  sweeps : Sweeps (D (pick x c))

namespace Schedule

variable {D : ℋ (ℤ → Spool)} {x : ℋ (X 4)} {c : ℋ ClassId}
  {k : ℋ (Port → X 4)} {g : ℋ (JetProbe → Port → ℂ)}
  (h : Schedule D x c k g)
include h

/-- Moving-frame comparison after adjustment for local wavelengths. -/
lemma loading (p : JetProbe) {b : ℋ (X 4)} (hb : Near x b) :
    Row (banked c (wing D x (hop x b) p) - g p) (stride b) := by
  have hs : N.g.Dom ((len x / len (hop x b)) ^ p.w.length) 1 := by dominance only [hb.ratio]
  have ha := (h.localRead p hb).mul hs
  have hz := (h.uniform p).mul (hb.beats p.w.length)
  simp only [one_mul] at ha
  simp only [mul_one] at hz
  refine (ha.add hz).cong (Ev.all ?_)
  intro
  rw [smul_sub, sub_smul, one_smul, sub_add_sub_cancel]
  rfl

/-- Transfer to central frame. -/
lemma carried (p : JetProbe) {b : ℋ (X 4)} (hb : Near x b) :
    Row (banked c (soar D x p b) - shuttle D x (hop x b) c (g p)) (stride b) := by
  refine (shuttle_sub h.air.drives x (hop x b) c (h.loading p hb)).cong ?_
  evt [h.air.soar_eq p hb] with he
  rw [he]
  rfl

lemma start (p : JetProbe) (hx : Ev (x ≠ 0)) :
    Row (banked c (soar D x p 0) - g p) tick := by
  simpa only [stride, norm_zero, add_zero, mul_one, hop, smul_zero, shuttle_center] using
    h.carried p (Near.center hx)

/-- Defect in the would-be diagonal ODE for reads:
carry the exact step identity through the change of frame. -/
lemma motion (p : JetProbe) (a : Fin 4) {b : ℋ (X 4)} (hb : Near x b) :
    Row (banked c (soar D x (advance a p) b) - whim k a * banked c (soar D x p b))
      (stride b) := by
  have hr := (h.carried p hb).diag (h.taut a).bd
  have ht := intertwine h.air.drives x (hop x b) c h.sweeps (h.taut a)
    (h.uniform p) (hb.elapsed c)
  refine (((h.carried (advance a p) hb).add ht).sub hr).cong ?_
  evt [h.step p a] with he
  rw [he, mul_sub, sub_add_sub_cancel, sub_sub_sub_cancel_right]

end Schedule

/-! ### Integration -/

section
omit [Run]
variable [Trial]

lemma vapour_deriv (k : Port → X 4) (b : X 4) (i : Port) (t : ℝ) :
    HasDerivAt (fun r : ℝ => vapour k ((1-r) • b) i)
      (vapour k ((1-t) • b) i * (-(∑ a, (b a : ℂ) * whim k a i))) t := by
  simp only [vapour, wave, dotProduct_smul, smul_eq_mul]
  have hd := ((hasDerivAt_id' t).const_sub 1).mul_const (k i ⬝ᵥ b)
  convert! (hd.ofReal_comp.const_mul Complex.I).cexp using 2
  rw [neg_mul, one_mul, Complex.ofReal_neg, mul_neg, neg_inj,
    dotProduct, Complex.ofReal_sum, Finset.mul_sum]
  simp only [whim, Complex.ofReal_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Diagonal integrating factor: apply phase forward over the remaining flight. -/
lemma flight_deriv (D : ℤ → Spool) (x : X 4) (c : ClassId) (k : Port → X 4)
    (p : JetProbe) (b : X 4) (t : ℝ)
    (h : ∀ j, CAt (p.w.length+1) (music D j) (hop x (t • b))) :
    HasDerivAt
      (fun r : ℝ => vapour k ((1-r) • b) * banked c (soar D x p (r • b)))
      (vapour k ((1-t) • b) *
        ∑ a, b a • (banked c (soar D x (advance a p) (t • b)) -
          whim k a * banked c (soar D x p (t • b)))) t := by
  refine hasDerivAt_pi.mpr fun i => ?_
  convert! (vapour_deriv k b i t).mul (soar_deriv D x p b t h (c, i)) using 1
  simp only [banked, Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Complex.real_smul]
  simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
  ring

lemma vapour_zero (k : Port → X 4) : vapour k 0 = 1 :=
  funext fun _ => wave_zero _

end

lemma vapour_bd (k : ℋ (Port → X 4)) (b : ℋ (X 4)) (i : ℋ Port) :
    N.g.Dom (vapour k b i) 1 :=
  Dom.of_le (Ev.all (by simp [vapour]))

/-- Frozen reading over a short flight. The integrating-factor solution
picks up one length factor more in the error. -/
theorem Schedule.fly {D : ℋ (ℤ → Spool)} {x : ℋ (X 4)} {c : ℋ ClassId}
    {k : ℋ (Port → X 4)} {g : ℋ (JetProbe → Port → ℂ)}
    (h : Schedule D x c k g) (p : JetProbe) {b : ℋ (X 4)} (hb : Near x b) :
    Row (banked c (soar D x p b) - vapour k b * g p) (N.val⁻¹ * (1+‖b‖)^2) := by
  let f : ℋ (ℝ → Port → ℂ) :=
    fun t => vapour k ((1-t) • b) * banked c (soar D x p (t • b))
  let d : ℋ (ℝ → Port → ℂ) :=
    fun t => vapour k ((1-t) • b) *
      ∑ a, b a • (banked c (soar D x (advance a p) (t • b)) -
        whim k a * banked c (soar D x p (t • b)))
  have hd : Ev (∀ t ∈ Set.uIcc 0 1, HasDerivAt f (d t) t) :=
    Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun ht =>
      ((hb.span ht).smooth (fun j => h.air.loud.packet () j ()) (p.w.length+1)).mono
        fun hh => flight_deriv D x c k p b t hh
  have he (t : ℋ ℝ) (ht : Ev (t ∈ Set.uIcc 0 1)) : Row (d t) ((1+‖b‖)*stride b) := by
    refine (row_sum fun a => Row.mul
      ((h.motion p a (hb.span ht)).up (Near.stride_span ht)) ?_).diag (vapour_bd _ _)
    exact (Dom.self_norm.entry a).trans (by dominance only)
  have hf := Row.mvt hd he
  simp only [f, sub_zero, sub_self, zero_smul, one_smul, vapour_zero, one_mul] at hf
  have hz := (h.start p hb.ne).diag (vapour_bd k b)
  refine ((hf.up ?_).add (hz.up ?_)).cong ?_
  · unfold stride
    dominance only [tick_mag]
  · dominance only [tick_mag]
  · evt []
    rw [mul_sub, sub_add_sub_cancel]

/-! ## Plugging into the plane test -/

/-- Positive channel of a plane-list row. -/
def look {I : Type} (s : Spectrum) (x : X 4) (q : PlaneList I) (p : JetProbe)
    (b : X 4) (i : I) :=
  q.amp i * s.mode x (q.xi i) (q.pol i) p b

omit [Run] in
lemma look_row {I : Type} (s : Spectrum) (x : X 4) (q : PlaneList I) (p : JetProbe) (b : X 4) :
    q.row s x p b = doublet (look s x q p b) := by
  funext ⟨i, l⟩
  cases l <;> simp [PlaneList.row, doublet, look]

omit [Run] in
lemma rss_doublet {I : Type} [Fintype I] (f g : I → ℂ) :
    rss (doublet f - doublet g) = Real.sqrt 2 * rss (f - g) := by
  apply (sq_eq_sq₀ (rss_nonneg _) (mul_nonneg (by positivity) (rss_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), rss_sq, rss_sq, Fintype.sum_prod_type]
  simp [doublet, ← map_sub, two_mul, Finset.sum_add_distrib]

/-- Criterion for the `read` of a plane test. -/
theorem Airplay.plane_read
    {D : ℋ (ℤ → Spool)} {s : ℋ Spectrum} {x : ℋ (X 4)} {q : ℋ (PlaneList Wire)}
    (h : Airplay D) (p : JetProbe) {b : ℋ (X 4)} (hb : Near x b)
    (hs : ∀ c : ℋ ClassId, ∃ (k : ℋ (Port → X 4)) (g : ℋ (JetProbe → Port → ℂ)),
      Schedule D x c k g ∧
      Ev (banked c (look s x q p b) = vapour k b * g p)) :
    N.g.Dom (rss ((fun j => ∑ i, decoder (drum D x x) i j *
        (p.read N.val (music D i) x b : ℂ)) - q.row s x p b)) (N.val⁻¹ * (1+‖b‖)^2) := by
  have hf : Row (soar D x p b - look s x q p b) (N.val⁻¹ * (1+‖b‖)^2) := by
    refine class_row fun c => ?_
    obtain ⟨k, g, hg, he⟩ := hs c
    refine (hg.fly p hb).cong ?_
    evt [he] with he
    rw [← he]
    rfl
  refine (Dom.const_mul hf (Real.sqrt 2)).congr ?_
  evt [h.manifest_double p hb, nfreq] with he hn
  rw [← rss_doublet, ← he, look_row, ← hn]
  apply congrArg rss
  funext j
  simp only [manifest, Pi.sub_apply, act, mul_comm]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cov
