module

import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Tone.Central
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Cell.Amplification.SolvingContourEquation
import Mathlib.Analysis.Calculus.Deriv.Star


open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.Tropical OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Cell.Amplification

open Analysis.AsymptoticField Set
open scoped FastCol Estimates Costs

variable [Scale]

section Scalar

variable {b : Bed} {f g k : Row}

/-- Integrand for the scalar pairing. -/
def density (b : Bed) (f g : Row) (y : 𝓡) := star (b.charge f y) * g y

lemma has_pair (hb : b.OK) (hf : Loop f) (hg : Loop g) :
    HasCI 0 1 (density b f g) (b.pair f g) :=
  hasCI _ _ ((loop_charge hb hf).ni.star.mul hg.ni)

lemma pair_add (hb : b.OK) (hf : Loop f) (hg : Loop g) (hk : Loop k) :
    b.pair f (g + k) = b.pair f g + b.pair f k :=
  (((has_pair hb hf hg).add (has_pair hb hf hk)).congr (g := density b f (g + k))
    fun _ _ => (mul_add ..).symm).eq

lemma pair_smul (hb : b.OK) (hf : Loop f) (hg : Loop g) (z : 𝓒) :
    b.pair f (z • g) = z * b.pair f g :=
  (((has_pair hb hf hg).const_mul z).congr (g := density b f (z • g))
    fun _ _ => mul_left_comm ..).eq

lemma pair_zero (b : Bed) (f) : b.pair f 0 = 0 := by simp [Bed.pair]

lemma pair_le (hb : b.OK) (hf : Loop f) (hg : Loop g) {E F G}
    (he : ∀ y, ‖b.edge y‖ ≤ E)
    (pf : ∀ y, ‖f y‖ ≤ F) (pg : ∀ y, ‖g y‖ ≤ G) :
    ‖b.pair f g‖ ≤ E * F * G := by
  have h := (has_pair hb hf hg).bound (B := E * F * G) fun y _ => by
    unfold density Bed.charge
    trop [he y, pf y, pg y]
  simpa using h

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {U : Set X} {f g : X → Row}

lemma ni_density {b : X → Bed} (he : NearlyInternalOn (fun p => (b p.1).edge p.2) (U ×ˢ univ))
    (hf : RowNI U f) (hg : RowNI U g) :
    NearlyInternalOn (fun p => density (b p.1) (f p.1) (g p.1) p.2) (U ×ˢ uIcc 0 1) :=
  ((he.smul hf).star.mul hg).mono (prod_mono Subset.rfl (subset_univ _))

lemma ni_pair_of_edge {b : X → Bed} (he : NearlyInternalOn (fun p => (b p.1).edge p.2) (U ×ˢ univ))
    (hf : RowNI U f) (hg : RowNI U g) :
    NearlyInternalOn (fun i => (b i).pair (f i) (g i)) U :=
  NearlyInternalOn.intervalIntegral_const
    (F := fun i => density (b i) (f i) (g i)) (ni_density he hf hg)

lemma ni_pair [Params] {d : X → Pulse} (h : Sent d U)
    (hf : RowNI U f) (hg : RowNI U g) :
    NearlyInternalOn (fun i => (d i).bed.pair (f i) (g i)) U :=
  ni_pair_of_edge ((send h fst).edge NearlyInternalOn.id.snd) hf hg
end

variable {s : State} {q : Pitch}

lemma Ready.cross (h : Ready b s q) (hf : Loop f) (hg : Loop g)
    {σ} (hs : sign σ) :
    HasCI 0 1 (fun y => star (R b s q σ f y) * g y -
      star (f y) * R b s q (-σ) g y) 0 := by
  have l := hasCI 0 1 (((h.port hs).loop hf).ni.star.mul hg.ni)
  have r := hasCI 0 1 (hf.ni.star.mul ((h.port hs.neg).loop hg).ni)
  have a := l.sub r
  rw [show intervalIntegral 0 1 (fun x => star (R b s q σ f x) * g x) =
    intervalIntegral 0 1 (fun x => star (f x) * R b s q (-σ) g x) from
      (h.port hs).adj hf hg, sub_self] at a
  exact a

/-- Skew symmetry. -/
lemma Ready.cancel (h : Ready b s q) (hf : Loop f) (hg : Loop g) :
    HasCI 0 1 (fun y => density b (K b s q f) g y + density b f (K b s q g) y) 0 := by
  have c {σ} := h.cross (loop_charge h.bed hf) (loop_charge h.bed hg) (σ := σ)
  have e := ((c sign_pos).add (c sign_neg)).const_mul (cI * s.D / 2)
  rw [neg_neg, add_zero, mul_zero] at e
  refine e.congr fun y _ => ?_
  simp only [density, K, Bed.charge, Pi.smul_apply, smul_eq_mul, H]
  simp only [Algebra.smul_def, star_mul', star_ofReal, star_neg, star_cI, star_div₀,
    star_add, star_ofNat]
  ring

namespace Line
variable {I : Set 𝓡} {c : Channel} (h : Line c q I) {u v g : Cloth 𝓒} {t : 𝓡}
include h

lemma pair_ni (hu : Wrap I u) (hv : Wrap I v) :
    NearlyInternalOn (fun t => c.pair (u t) (v t)) I :=
  ni_pair_of_edge (b := fun _ => c.toBed) h.loopEdge.ni.liftRight hu.ni hv.ni

lemma density_ni (hu : Wrap I u) (hv : Wrap I v) :
    NearlyInternalOn (Function.uncurry (fun t => density c.toBed (u t) (v t))) (I ×ˢ uIcc 0 1) :=
  ni_density (b := fun _ => c.toBed) h.loopEdge.ni.liftRight hu.ni hv.ni

variable (hu : Ray c q 0 I 0 u) (hv : Ray c q 0 I g v)
include hu hv

lemma deriv_pair (ht : t ∈ I) :
    HasDerivWithinAt (fun s => c.pair (u s) (v s)) (c.pair (u t) (g t)) I t := by
  let k s y := density c.toBed (c.drive q u s) (v s) y + density c.toBed (u s) (c.drive q v s) y +
    density c.toBed (u s) (g s) y
  have price : intervalIntegral 0 1 (k t) = c.pair (u t) (g t) := by
    have f := hu.wrap.loop ht
    have s := ((h.at_time ht).cancel f (hv.wrap.loop ht)).add
      (has_pair h.bed f (hv.source.loop ht))
    exact s.eq.trans (zero_add _)
  rw [← price]
  refine derive_intervalIntegral h.ord (g := k) (h.density_ni hu.wrap hv.wrap)
    (((h.density_ni (h.drive hu.wrap) hv.wrap).add (h.density_ni hu.wrap (h.drive hv.wrap))).add
      (h.density_ni hu.wrap hv.source)) (fun s hs y _ => ?_) ht
  have du := hu.plain hs y
  simp only [Pi.zero_apply, add_zero] at du
  refine ((du.const_smul (c.edge y)).star.mul (hv.plain hs y)).congr_deriv ?_
  rw [mul_add, ← add_assoc]
  rfl

lemma balance {a} (ha : a ∈ I) (ht : t ∈ I) :
    c.pair (u t) (v t) =
      c.pair (u a) (v a) + intervalIntegral a t (fun s => c.pair (u s) (g s)) := by
  have sub := h.ord.uIcc_subset ha ht
  rw [intervalIntegral_eq_sub ((h.pair_ni hu.wrap hv.wrap).mono sub)
    (fun _ hs => (h.deriv_pair hu hv (sub hs)).mono sub), add_sub_cancel]

omit hv in
lemma conserved (hv : Ray c q 0 I 0 v) {a} (ha : a ∈ I) (ht : t ∈ I) :
    c.pair (u t) (v t) = c.pair (u a) (v a) := by
  rw [h.balance hu hv ha ht]
  simp [pair_zero]

end Line

end Scalar

/-! ## Edge pairing

Frame algebra for the projections of the modes.
-/

open Tone (pairing)

lemma pairing_scale (x y : Edge) (a : 𝓡) :
    pairing (a • x) (a • y) = a * a * pairing x y := by
  simp only [pairing, Prod.smul_fst, Prod.smul_snd]
  simp only [Algebra.smul_def, star_mul', star_ofReal]
  ring

/-- Two modes of almost-null self-pairings, with full cross-pairing. -/
structure Frame (z : Bool → Edge) (w : Bool → ℝ) : Prop where
  bound (i) : ‖z i‖ ≤ w i
  self (i) : ‖pairing (z i) (z i)‖ < w i ^ 2
  cross : ‖pairing (z false) (z true)‖ = w false * w true

namespace Frame

variable {z : Bool → Edge} {w : Bool → ℝ} (h : Frame z w)
include h

lemma pos (i) : 0 < w i := by trop [h.self i, h.bound i]

lemma size (i) : ‖z i‖ = w i := by
  cases i <;> trop [h.pos true, h.pos false, h.cross, h.bound true, h.bound false]

lemma sides (i) (s : Side) : ‖s.proj (z i)‖ = w i := by
  have tiny := h.self i
  unfold pairing at tiny
  have norm := h.size i
  rw [Prod.norm_def] at norm
  cases s
  · show ‖(z i).1‖ = _
    trop [tiny, norm]
  · show ‖(z i).2‖ = _
    trop [tiny, norm]

omit h in
private lemma wedge (x y v : Edge) :
    ‖pairing x y • v - pairing x v • y‖ = ‖y.1 * v.2 - v.1 * y.2‖ * ‖x‖ := by
  have e : pairing x y • v - pairing x v • y =
      (y.1 * v.2 - v.1 * y.2) • (star x.2, star x.1) := by
    apply Prod.ext <;>
      simp only [pairing, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
        Prod.snd_sub, smul_eq_mul] <;> ring
  rw [e, norm_smul, Prod.norm_def, Prod.norm_def, norm_star, norm_star, max_comm]

/-- Coordinates detected by pairing against the two vectors.
Indeed if this failed, the wedge with the second vector would be
both large (via the cross pairing) and small (via the self pairing). -/
lemma test {v : Edge} {M : ℝ} (nn : 0 ≤ M)
    (hv : ∀ i, ‖pairing (z i) v‖ ≤ w i * M) : ‖v‖ ≤ M := by
  trop [wedge (z false) (z true) v, wedge (z true) (z true) v,
    h.cross, h.self true, h.size false, h.size true,
    h.pos false, h.pos true, hv false, hv true, nn]

end Frame

/-! ## The two modes -/

variable [p : Params]

lemma spread_real (d : Pulse) (v : Edge) (a : 𝓡) :
    d.spread (a • v) = a • d.spread v := by
  have proj (i : Side) : i.proj (a • v) = a • i.proj v := by cases i <;> rfl
  funext y
  rw [Pulse.spread, Pi.smul_apply, Pulse.spread,
    proj, proj]
  simp only [Algebra.smul_def]
  ring

/-- Inputs for amplification at a full pulse. -/
structure Input where
  x : Focus
  s : Path

namespace Input
variable (r : Input)

def d := full r.x
def probe (n) := probeAt r.x r.s n
abbrev b := r.probe 1
def c := channel r.x r.s
def cut (i) := Cell.cut i r.x.time
def W := weight r.x.time

/- The `true` (`false`) mode is designed to grow forwards (backwards)
through the window; `W` gives the intended size. Launch at respective
cuts to match the 2D center designs (`signal`), scaled down in
anticipation of the gain. -/

def signal (i) := gain⁻¹ • launch i r.b.T r.s
def packet (i) := r.d.spread (r.signal i)
def mode (i) := solve r.b (r.cut i) (r.packet i) 0
def z (i) (t) := r.b.Z (r.mode i t)

lemma carrier : r.b.T.m = 1 := Nat.cast_one
lemma clear (n) : Clear (r.probe n) := probe_clear ..
lemma mark : r.d.shot = J r.x := one_mul _

lemma loop (i) : Loop (r.packet i) := r.d.spread_loop _

lemma plus (t) : r.W true t = ‖rise r.x.time t‖ / ‖gain‖ := rfl
lemma minus (t) : r.W false t = ‖rise r.x.time t‖⁻¹ := rfl

lemma range (i t) :
    Trop.Trigger (r.W i t) (0 < r.W i t ∧ r.W i t ≤ 1) := by
  cases i
  · constructor <;> rw [r.minus] <;> trop []
  · constructor <;> rw [r.plus] <;> trop []

lemma product (t) : r.W false t * r.W true t = ‖gain‖⁻¹ := by
  rw [r.minus, r.plus]; trop []

lemma boost (t) : r.b.T.boost t = ‖rise r.x.time t‖ := by
  rw [Tone.boost, ite_eq_left r.carrier]; rfl

lemma pre {t} (h : t ≤ r.cut true) : rise r.x.time t = 1 := rise_pre h
lemma post {t} (h : r.cut false ≤ t) : rise r.x.time t = gain := rise_post h

lemma weight_cost (i t) : r.W i t = ‖gain‖⁻¹ * r.b.T.cost (r.cut i) t := by
  cases i
  · rw [minus]
    rcases le_total t (r.cut false) with h | h
    · rw [Tone.cost_comm, Tone.cost_le _ h, boost, boost, r.post le_rfl]
      trop []
    rw [Tone.cost_le _ h, boost, boost, r.post le_rfl, r.post h]; trop []
  · rw [plus]
    rcases le_total (r.cut true) t with h | h
    · rw [Tone.cost_le _ h, boost, boost, r.pre le_rfl]; trop []
    rw [Tone.cost_comm, Tone.cost_le _ h, boost, boost, r.pre le_rfl, r.pre h]; trop []

lemma norm_signal (i) : ‖r.signal i‖ = ‖gain‖⁻¹ := by
  cases i <;> simp only [signal, launch, Bool.false_eq_true, ↓reduceIte] <;> trop []

lemma null (i) : pairing (r.signal i) (r.signal i) = 0 := by
  rw [signal, pairing_scale]
  cases i <;> simp [launch, Tone.pairing_launchPlus, Tone.pairing_launchMinus]

lemma price [Separated p] (i y) :
    ‖r.packet i y‖ ≤ cap 701 * ‖gain‖⁻¹ :=
  (r.d.spread_norm _ y).trans_eq (congrArg _ (r.norm_signal i))

end Input

namespace InputCosts
attribute [scoped trop_rule] Input.range
end InputCosts
open scoped InputCosts

structure FullRun (w : Span) (r : Input) : Prop extends Run w r.d r.s

variable [Separated p] {w : Span} {r : Input}

namespace FullRun
variable (h : FullRun w r)
include h

omit [Separated p] in
lemma gate : w.gate ∈ w.late := gate_late h.span.gate

lemma valid {n} (hn : 1 ≤ n) : Valid w (r.probe n) := valid_probe h.toRun hn

lemma main : Valid w r.b := h.valid le_rfl

lemma cut (i) : r.cut i ∈ w.late := by
  cases i
  · exact h.span.cuts_late.2
  · exact h.span.cuts_late.1

lemma cost : ‖J r.x‖ ∈ Icc (cap 742)⁻¹ (cap 742) := by
  have ok : r.x.OK := h.pulse.focus
  constructor <;> trop [ok.norm]

lemma jpos : 0 < ‖J r.x‖ := by trop [h.cost.1]

variable (i : Bool) {t : 𝓡}

lemma solution : Ray r.c (harmonic 1) 0 w.I 0 (r.mode i) ∧
    r.mode i (r.cut i) = r.packet i :=
  h.main.solution (r.clear _) (h.cut i).1 (r.loop i) wrap_zero
    ⟨0, by simp [Within]⟩

lemma ray : Ray r.c (harmonic 1) 0 w.I 0 (r.mode i) := (h.solution i).1
lemma late_ray : Ray r.c (harmonic 1) 0 w.late 0 (r.mode i) :=
  (h.ray i).mono inter_subset_left

lemma hit : r.z i (r.cut i) = r.signal i := by
  rw [Input.z, (h.solution i).2]
  exact h.pulse.Z_spread _

lemma seed_cost (y) : ‖r.mode i (r.cut i) y‖ ≤ cap 701 * ‖gain‖⁻¹ := by
  rw [(h.solution i).2]
  exact r.price i y

lemma global (ht : t ∈ w.I) (y) : ‖r.mode i t y‖ ≤ cap 811.7 * r.W i t := by
  refine (h.main.plain_price (r.clear _) h.span.ord .rfl (h.cut i).1 (h.ray i)
    (fun _ _ _ => by simp only [Pi.zero_apply, norm_zero]; trop []) (h.seed_cost i) t ht y).trans ?_
  rw [r.weight_cost]; trop []

lemma crude (ht : t ∈ w.late) (y) : ‖r.mode i t y‖ ≤ cap 811.7 :=
  (h.global i ht.1 y).trans (by trop [])

lemma price :
    Price r.b w.late (r.cut i) (r.mode i) (cap 705 * (cap 701 * ‖gain‖⁻¹)) :=
  h.main.late_all.bound (r.clear _).fog (h.cut i) (fun _ _ => .inr rfl)
    (h.late_ray i)
    (fun _ _ _ => by simp only [Pi.zero_apply, norm_zero]; trop [])
    (h.seed_cost i) ⟨_, fun _ ht => h.crude i ht⟩

lemma late (ht : t ∈ w.late) (y) : ‖r.mode i t y‖ ≤ cap 706 * r.W i t := by
  rw [r.weight_cost]
  exact (h.price i t ht y).trans (by trop [])

/-- Mode stays projected near the center solution. We use
the sharper late bound to absorb projection errors. -/
lemma track (ht : t ∈ w.late) :
    ‖r.z i t - cflow (r.b.T.gen r.s 0) (r.cut i) t (r.signal i)‖ ≤
      (cap 719)⁻¹ * r.W i t := by
  rw [← h.hit i, r.weight_cost, Input.z,
    h.main.late_all.prediction (r.clear _).fog (h.cut i) (h.late_ray i) ht (.inr rfl)]
  exact (h.main.late_all.center_error (r.clear _).fog (h.cut i) ht (.inr rfl)
    wrap_zero (h.late_ray i).wrap (G := 0) (by simp [Price]) (h.price i) _).trans (by trop [])

lemma stable (ht : t ∈ w.late) :
    LinStable (r.b.T.gen r.s 0) (r.cut i) t (r.b.T.cost (r.cut i) t) :=
  h.main.late_all.stable (r.clear _).fog (h.cut i) ht (.inr rfl)

lemma z_bound (ht : t ∈ w.late) : ‖r.z i t‖ ≤ r.W i t := by
  trop [r.norm_signal i, (h.stable i ht).cflow_bound (r.signal i),
    h.track i ht, r.weight_cost i t]

lemma transport {a} (ha : a ∈ w.I) (ht : t ∈ w.I) (y) :
    HasCI a t (fun u => r.c.drive (harmonic 1) (r.mode i) u y)
      (r.mode i t y - r.mode i a y) := by
  have yr := h.ray i
  refine ⟨((h.main.line.drive yr.wrap).time y).mono (h.span.ord.uIcc_subset ha ht), ?_⟩
  apply Eq.symm; rw [sub_eq_iff_eq_add']
  simpa using yr.seg h.span.ord a ha t ht y

lemma sent (ht : t ∈ w.late) (y) :
    HasCI (r.cut i) t (fun u => r.c.drive (harmonic 1) (r.mode i) u y)
      (r.mode i t y - r.packet i y) :=
  (h.solution i).2 ▸ h.transport i (h.cut i).1 ht.1 y

lemma length (ht : t ∈ w.late) : ‖t - r.cut i‖ ≤ 1 :=
  short_norm (h.span.short _ (h.cut i).1 t ht.1)

/-- In the far region the mode stays zero (bootstrap there). -/
lemma silent (ht : t ∈ w.late) : Silent (r.mode i t) := by
  intro y hy
  apply norm_eq_zero.mp
  refine le_antisymm ?_ (norm_nonneg _)
  have test : AbsorptionTest (fun B => ∀ u ∈ w.late, ∀ x ∈ outer, ‖r.mode i u x‖ ≤ B) :=
    .all fun _ => .all fun _ => .boundsOn _ _
  refine test.absorb_zero ratio_ok.2 ⟨_, fun _ hu x _ => h.crude i hu x⟩ ?_ t ht y hy
  intro B pos hb u hu x hx
  have s := h.sent i hu x
  have off : r.packet i x = 0 := h.pulse.spread_silent _ x hx
  rw [off, sub_zero] at s
  rw [← s.eq]
  refine norm_intervalIntegral_le_short s.ni (h.length i hu) (fun v hv => ?_)
  have l := h.main.late_all.ord.uIcc_subset (h.cut i) hu hv
  rw [Channel.drive, norm_mul, norm_neg, norm_cI, one_mul]
  exact ((h.main.late_all.collapse l).far
    ((h.late_ray i).wrap.loop l) pos.le (hb v l) x hx).trans (by unfold ratio; trop [pos])

variable {j : Side} {x y : 𝓡}

/-- On either edge the mode stays almost flat. -/
lemma slab (ht : t ∈ w.late) (hx : x ∈ r.d.slab j) (hy : y ∈ r.d.slab j) :
    ‖j.root * r.mode i t x - j.root * r.mode i t y‖ ≤
      (cap 719)⁻¹ * r.W i t := by
  have e := ((h.sent i ht x).const_mul j.root).sub ((h.sent i ht y).const_mul j.root)
  rw [mul_sub, mul_sub, Input.packet, h.pulse.spread_exact _ j x hx,
    h.pulse.spread_exact _ j y hy, sub_sub_sub_cancel_right] at e
  rw [← e.eq]
  refine norm_intervalIntegral_le_short e.ni (h.length i ht) (fun u hu => ?_)
  have l := h.main.late_all.ord.uIcc_subset (h.cut i) ht hu
  rw [Channel.drive, Channel.drive, mul_left_comm _ (-cI), mul_left_comm _ (-cI),
    ← mul_sub, norm_mul, norm_neg, norm_cI, one_mul]
  have c : Collapse r.d (r.s u) (harmonic 1) r.b.m := h.main.late_all.collapse l
  have s := c.slab ((h.late_ray i).wrap.loop l) (h.late i l) j
  simp only [show (harmonic 1).ρ = 0 from rfl, tip_zero] at s
  refine (um_trans' (s x hx) (s y hy)).trans ?_
  trop [r.weight_cost i t, r.weight_cost i u, r.b.T.cost_comp hu]

lemma site_error (ht : t ∈ w.late) (hx : x ∈ r.d.slab j) :
    ‖j.root * r.mode i t x - j.proj (r.z i t)‖ ≤ (cap 719)⁻¹ * r.W i t :=
  ((h.pulse.reads j (j.root * r.mode i t x)).sub
    (r.d.Z_spec ((h.late_ray i).wrap.loop ht).ni 0 j)).bound fun y hy => by
      rw [tip_zero]; exact h.slab i ht hx hy

lemma pairing_packet {g : Row} (hg : Loop g) :
    r.c.pair (r.packet i) g = J r.x * pairing (r.signal i) (r.b.Z g) := by
  have k := h.pulse.pair_compare (r.loop i) hg (h.pulse.spread_silent _) (r.signal i)
    (C := 0) (fun j x hx => by
      rw [Input.packet, h.pulse.spread_exact _ j x hx, sub_self, norm_zero, zero_mul])
  rw [r.mark, mul_zero] at k
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm k (norm_nonneg _)))

lemma reciprocity (j : Bool) (ht : t ∈ w.I) :
    r.c.pair (r.mode i t) (r.mode j t) =
      J r.x * pairing (r.signal i) (r.z j (r.cut i)) := by
  have e : Line r.c (harmonic 1) w.I := h.main.line
  rw [e.conserved (h.ray i) (h.ray j) (h.cut i).1 ht, (h.solution i).2]
  exact h.pairing_packet i ((h.ray j).wrap.loop (h.cut i).1)

lemma null (ht : t ∈ w.I) : r.c.pair (r.mode i t) (r.mode i t) = 0 := by
  rw [h.reciprocity i i ht, h.hit, r.null, mul_zero]

/-- The key cross-pairing, for the 2D model. -/
lemma transfer :
    ‖pairing (r.signal false)
      (cflow (r.b.T.gen r.s 0) (r.cut true) (r.cut false) (r.signal true))‖ = ‖gain‖⁻¹ := by
  rw [Input.signal, Input.signal,
    (h.stable true (h.cut false)).cflow_smul, pairing_scale, norm_mul]
  have k : ‖pairing (launch false r.b.T r.s)
      (cflow (r.b.T.gen r.s 0) (r.cut true) (r.cut false)
        (launch true r.b.T r.s))‖ = cap 900 :=
    Tone.Ready.gain (h.main.late_all.ready (r.clear _).fog (h.cut true)
      (h.cut false) (.inr rfl)) r.carrier rfl
  rw [k]
  trop []

lemma couple : ‖pairing (r.signal false) (r.z true (r.cut false))‖ = ‖gain‖⁻¹ := by
  have k := norm_pairing (r.signal false) (r.z true (r.cut false) -
    cflow (r.b.T.gen r.s 0) (r.cut true) (r.cut false) (r.signal true))
  rw [pairing_sub] at k
  trop [k, h.transfer, r.norm_signal false, h.track true (h.cut false)]

lemma cross (ht : t ∈ w.I) :
    ‖r.c.pair (r.mode false t) (r.mode true t)‖ = ‖J r.x‖ * ‖gain‖⁻¹ := by
  rw [h.reciprocity _ _ ht, norm_mul, h.couple]
  trop []

/-- Pairing against mode nearly factors through the projection. -/
lemma compare {g : Row} (ht : t ∈ w.late) (hg : Loop g) {B} (pg : ∀ y, ‖g y‖ ≤ B) :
    ‖r.c.pair (r.mode i t) g - J r.x * pairing (r.z i t) (r.b.Z g)‖ ≤
      ‖J r.x‖ * ((cap 719)⁻¹ * r.W i t * B) := by
  rw [← r.mark]
  exact h.pulse.pair_compare ((h.late_ray i).wrap.loop ht) hg (h.silent i ht) _
    (fun j x hx => by trop [h.site_error i ht hx, pg x])

/-- Late mode projections have exact sizes and are transverse.
Pull the pairing estimates to the plane. -/
lemma frame (ht : t ∈ w.late) : Frame (fun i => r.z i t) (fun i => r.W i t) := by
  have e i j : ‖r.c.pair (r.mode i t) (r.mode j t) -
        J r.x * pairing (r.z i t) (r.z j t)‖ <
      ‖J r.x‖ * (r.W i t * r.W j t) :=
    (h.compare i ht ((h.late_ray j).wrap.loop ht) (h.late j ht)).trans_lt (by trop [h.jpos])
  refine ⟨fun i => h.z_bound i ht, fun i => ?_, ?_⟩
  · trop [e i i, congrArg norm (h.null i ht.1)]
  · trop [e false true, h.cross ht.1, r.product t]

/-- Late modes hence light up the edges. -/
lemma bright (ht : t ∈ w.late) :
    Bright r.d (r.mode i t) (r.W i t) := by
  refine ⟨fun j => ?_, fun j y hy => ?_, fun y => (h.late i ht y).trans (by trop []), h.silent i ht⟩
  · trop [h.site_error i ht (r.d.site_mem j), (h.frame ht).sides i j]
  · have k := h.slab i ht hy (r.d.site_mem j)
    rw [← mul_sub] at k
    trop [k]

end FullRun

/-! ## Dependence -/

omit [Separated p] in
-- In particular only the state at the cut is read.
lemma signal_eq (r : Input) (i : Bool) :
    r.signal i = gain⁻¹ •
      ((1 : 𝓒), wave (r.b.T.phase (r.s (r.cut i))) * (if i then -cI else cI)) := by
  cases i <;> rfl

/-- Change path, keeping the same focus. -/
def Input.edit (r : Input) (s : Path) : Input := ⟨r.x, s⟩

omit [Separated p] in
lemma restore {g v q} {s : Path} (e : EqOn r.s s w.I)
    (hv : Ray (r.edit s).c q 0 w.I g v) : Ray r.c q 0 w.I g v := by
  refine ⟨hv.source, hv.wrap, fun t ht y => ?_⟩
  have p : r.c.s t = (r.edit s).c.s t := e ht
  rw [Line.drive_eq, p]
  exact hv.deriv t ht y

lemma FullRun.same
    (h : FullRun w r) {s} (k : FullRun w (r.edit s)) (e : EqOn r.s s w.I) (i) :
    EqOn (r.mode i) ((r.edit s).mode i) w.I := by
  refine h.main.eq_solve (r.clear _) (h.cut i).1 (restore e (k.ray i))
    ((k.solution i).2.trans ?_)
  rw [Input.packet, Input.packet, signal_eq, signal_eq, e (h.cut i).1]
  rfl

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {U : Set X} {x : X → Focus} {s : X → Path}

def inputs (x : X → Focus) (s : X → Path) (a : X) : Input := ⟨x a, s a⟩

namespace FullFamily
variable (h : FullFamily U w x s)
include h

omit [Separated p] in
lemma full_run (a) (ha : a ∈ U) : FullRun w (inputs x s a) := ⟨h.run a ha⟩

lemma cut (i) : Var U w.late (fun a => (inputs x s a).cut i) :=
  ⟨by cases i <;> exact h.focus.fst.fst.add (.const _), fun a ha => (h.full_run a ha).cut i⟩

lemma signal (i) : NearlyInternalOn (fun a => (inputs x s a).signal i) U := by
  have k := h.ready (le_refl 1)
  have a := h.cut i
  have n := Tone.ni_phase k.tone
    (k.state var_id ⟨a.ni, fun _ ha => (a.mem ha).1⟩)
    (fun a ha => (k.valid a ha).tone)
  simp only [signal_eq]
  exact (NearlyInternalOn.const gain⁻¹).smul ((NearlyInternalOn.const _).prod (n.wave.mul (.const _)))

omit [Separated p] in
lemma sent : Sent (fun a => (inputs x s a).d) U :=
  ⟨h.focus.prod (.const _), fun a ha => (h.run a ha).pulse⟩

lemma mode (i) :
    Joint U w.I (fun a => (inputs x s a).mode i) :=
  (h.ready le_rfl).solve_ni (f := fun a => (inputs x s a).packet i) (g := fun _ => 0)
    (.inr (h.cut i))
    ⟨ni_spread (send (x := Prod.fst) h.sent fst) (h.signal i).liftLeft NearlyInternalOn.id.snd,
      fun a _ => (inputs x s a).loop i, _, fun a _ => (inputs x s a).price i⟩
    ⟨NearlyInternalOn.const 0, fun _ _ => wrap_zero, 0, by simp [Within]⟩

end FullFamily

end PressureFeedback.ShearAmplifier.Cell.Amplification

end

end OAI.MathematicalPhysics.NavierStokes
