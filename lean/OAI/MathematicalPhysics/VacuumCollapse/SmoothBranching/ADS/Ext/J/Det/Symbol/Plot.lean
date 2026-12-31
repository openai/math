module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Symbol.Libretto
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore

/-!
# Integrating near the events

Stationary phase module for one assignment of branches.

The analysis is in a two-dimensional screen (rescaled normal and
circuit time); we also prepare the passage from the original section
average to volume on this screen.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Symbol

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open ZoomCalc

variable [Zoom]

abbrev Floor := Fin 2 → K

/-- Normalization. -/
def ante (N : ℝ) : K := mon (-N) / (2 * K.pi)

theorem dim : Nat.card (Cart.Index Floor) = 2 := by
  change Nat.card ((_:Fin 2) × Unit) = 2
  simp [Nat.card_eq_fintype_card]

theorem ante_price (N : ℝ) : Price (-N) (ante N) := by unfold ante; zprice []

theorem ante_eq (N : ℝ) :
    ante N = fourierScale Floor / |mon (N/2)| ^ Nat.card (Cart.Index Floor) := by
  rw [ante, fourierScale,dim,inv_pow,K.sq_sqrt, abs_of_pos (mon_pos _),
    sq, ← mon_add, add_halves, mon_neg]
  · ring
  · exact mul_nonneg (by norm_num) K.pi_pos.le

/-- Phase and its two derivatives. -/
structure Tune where
  φ : Floor → K
  k : Floor → Floor
  hess : Floor → Floor →ₗ[K] Floor

variable {N : ℝ} {D : Set Floor} {x y : Floor}

namespace Tune
variable (T : Tune)

/-- C² information via the arc calculus. -/
structure Sweet (D : Set Floor) (N : ℝ) : Prop where
  pos : 0 < N
  stays (x : Floor) (hx : x ∈ D) : disc (N*0.02) x ⊆ D
  hol (x : Floor) (hx : x ∈ D) : Hol T.φ (disc (N*0.02) x)
  price (x : Floor) (hx : x ∈ D) : Price 0 (T.φ x)
  dif (x : Floor) (hx : x ∈ D) (v) : HasDifZ T.φ x v (pairZ (T.k x) v)
  dd (x : Floor) (hx : x ∈ D) (v) : HasDifZ T.k x v (T.hess x v)
  bound (x : Floor) (hx : x ∈ D) (p v) : Price p v → Price p (T.hess x v)

def wave (N : ℝ) (x : Floor) : KC := KC.phase (mon (-N) * T.φ x)

theorem wave_price (N : ℝ) (x) : Price 0 (T.wave N x) := by unfold wave; zprice []

namespace Sweet

variable {T}

theorem width (h : T.Sweet D N) : N*0.02 < N/2 := by linarith only [h.pos]

variable [ArcTheory]

/-- Quadratic approximation at stationary-phase scale. -/
theorem approx (h : T.Sweet D N) (hx : x ∈ D) (hy : Price (N/2) (y-x)) :
    Price (N + N*0.2) (T.φ y - T.φ x - pairZ (T.k x) (y-x) - quadZ (T.hess x) (y-x)) := by
  have d2 (v : Floor) :
      difZ (fun z => difZ T.φ z v) x v = pairZ (T.hess x v) v := by
    refine HasDifZ.difZ (((h.dd x hx v).linear (pairZLinear.flip v)).congr ?_)
    exact Filter.eventually_of_mem (NearZ.disc (N*0.02) x)
      fun z hz => (h.dif z (h.stays x hx hz) v).difZ.symm
  have a := (h.hol x hx).price_sub_difZ2_disc
    (fun z hz => h.price z (h.stays x hx hz)) (hy.high h.width) hy
  rw [d2,(h.dif x hx _).difZ,smul_eq_mul,mul_comm (2:K)⁻¹,← div_eq_mul_inv] at a
  exact a.mono (by linarith only [h.pos])

theorem residual (h : T.Sweet D N) (hx : x ∈ D) (hy : Price (N/2) (y-x)) :
    Price N (T.φ y - T.φ x - pairZ (T.k x) (y-x)) := by
  have q : Price N (quadZ (T.hess x) (y-x)) := by
    unfold quadZ
    have a := (h.bound x hx _ _ hy).pairZ hy
    zprice [a]
  simpa only [sub_add_cancel] using
    ((h.approx hx hy).mono (by linarith only [h.pos])).add q

theorem peak (h : T.Sweet D N) (hx : x ∈ D) (hy : Price (N/2) (y-x))
    (hc : T.k x = 0) :
    Price (N*0.2) (T.wave N y -
      KC.phase (quadZ (T.hess x) ((mon (N/2))⁻¹ • (y-x))) * T.wave N x) := by
  have a := h.approx hx hy
  rw [hc, pairZ_zero_left, sub_zero] at a
  have b := (Price.mon (-N)).mul a
  rw [neg_add_cancel_left, mul_sub, mul_sub] at b
  rw [wave,wave,← KC.phase_add,quadZ_smul,inv_pow,sq,← mon_add,add_halves,← mon_neg]
  rw [add_comm (_ * quadZ ..)]
  exact Price.phase_sub (by rw [← sub_sub]; exact b)

theorem nonstationary [ElemTheory] (h : T.Sweet D N) (hx : x ∈ D)
    (hk : ¬Price (N/2) (T.k x)) : NonstationaryZ (N/2) (T.wave N) x := by
  let k := mon (-N) • T.k x
  let c := mon (-N) * T.φ x - pairZ k x
  let g y := mon (-N) * (T.φ y - T.φ x - pairZ (T.k x) (y-x))
  have hg : Hol g (disc (N/2) x) :=
    (Hol.const _).mul ((((h.hol x hx).mono (disc_anti h.width.le)).sub (.const _)).sub
      ((Hol.id.sub (.const _)).linear (pairZLinear (T.k x))))
  have he : Hol (fun y => KC.phase (g y)) (disc (N/2) x) := by
    refine (hol_phase (g x)).comp hg (hg.mapsTo_disc (fun y hy => ?_))
    simpa only [neg_add_cancel] using (Price.mon (-N)).mul (h.residual hx (mem_disc.mp hy).price)
  refine .of_demod (ξ := k) ?_ ((he.mul (Hol.const (KC.phase c))).congr (fun y _ => ?_))
  · intro e; apply hk
    have a := (Price.mon N).smul e
    unfold k at a
    rw [mon_neg,smul_inv_smul₀ (mon_pos _).ne'] at a
    exact a.mono (by linarith only)
  · dsimp only
    rw [wave,smul_eq_mul, ← KC.phase_add, ← KC.phase_add]
    unfold g c k
    rw [pairZ_sub_right,pairZ_smul_left,pairZ_smul_left]
    congr 1; ring

end Sweet
end Tune

/-! ### Localize and sum -/

variable {ι : Type}

structure Show (N : ℝ) (T : Tune) (D : Set Floor)
    (S : Finset ι) (z : ι → Floor) (u : Floor → KC) (a : ι → KC) : Prop where
  sweet : T.Sweet D N
  lifts : Lifts (fun y => u y * T.wave N y)
  bound : BoundSupportZ u
  supp (y : Floor) : u y ≠ 0 → y ∈ D
  hol (y : Floor) (hy : y ∈ D) : Hol u (disc (N*0.02) y)
  price (y : Floor) (hy : y ∈ D) : Price 0 (u y)
  hit (i) (hi : i ∈ S) : z i ∈ D
  critical (i) (hi : i ∈ S) : T.k (z i) = 0
  morse (i) (hi : i ∈ S) : MorseZ (T.hess (z i))
  apart (i) (hi : i ∈ S) (j) (hj : j ∈ S) : z i ∈ disc 0 (z j) → i = j
  close (i) (hi : i ∈ S) : Price (N*0.2) (u (z i) - a i)
  capture (y : Floor) (hy : u y ≠ 0) (hk : Price (N/2) (T.k y)) :
    ∃ i ∈ S, Price (N/2) (y - z i)

namespace Show

variable {T : Tune} {S : Finset ι} {z : ι → Floor} {u : Floor → KC} {a : ι → KC} {i j : ι}

def cut (N : ℝ) (x y : Floor) := radialCutZ (N*0.02) (y-x)

theorem lifts_cut (N : ℝ) (x : Floor) : Lifts (cut N x) :=
  (lifts_radialCutZ _).comp (LiftsOn.id.sub (.const _)) (fun _ _ => trivial)

variable (h : Show N T D S z u a)
include h

theorem cut_one (hy : Price (N/2) (y-x)) : cut N x y = 1 :=
  radialCutZ_one (hy.high h.sweet.width)

theorem separated (hi : i ∈ S) (hj : j ∈ S)
    (c : cut N (z i) y ≠ 0) (hp : Price (N/2) (y - z j)) : i = j := by
  apply h.apart i hi j hj
  exact ((radialCutZ_support c).sub_symm.sub_trans (hp.mono h.sweet.width.le)).high
    (by linarith only [h.sweet.pos])

theorem support (w : Floor → K) :
    BoundSupportZ (fun y => w y • (u y * T.wave N y)) := by
  obtain ⟨s,b⟩ := h.bound
  exact ⟨s,fun y hy => b y (fun e => hy (by dsimp only; rw [e, zero_mul, smul_zero]))⟩

variable [ArcTheory]

theorem core (hi : i ∈ S) (hp : Price (N/2) (y-z i)) :
    Price (N*0.2) (cut N (z i) y • (u y * T.wave N y) -
      KC.phase (quadZ (T.hess (z i)) ((mon (N/2))⁻¹ • (y-z i))) •
        (a i * T.wave N (z i))) := by
  have hx := h.hit i hi
  have hy := h.sweet.stays _ hx (hp.high h.sweet.width)
  have e := (h.hol _ hx).price_sub_disc
    (fun v hv => h.price v (h.sweet.stays _ hx hv)) (hp.high h.sweet.width) mem_disc_self hp
  have amp := (e.mono (by linarith only [h.sweet.pos])).sub_trans (h.close i hi)
  rw [h.cut_one hp,one_smul,smul_eq_mul,mul_left_comm]
  exact Pit.prod_gap amp (h.sweet.peak hx hp (h.critical i hi)) (h.price y hy)
    (by zprice [T.wave_price N (z i)])

variable [ElemTheory]

theorem hol_cut (x y : Floor) : Hol (cut N x) (disc (N/2) y) := by
  apply (hol_radialCutZ _ (y-x)).comp (Hol.id.sub (.const _))
  intro t ht
  rw [mem_disc, sub_sub_sub_cancel_right]
  exact disc_anti h.sweet.width.le ht

theorem off_peak (hu : u y ≠ 0) (far : ∀ i ∈ S, ¬Price (N/2) (y-z i)) :
    NonstationaryZ (N/2) (fun t => u t * T.wave N t) y := by
  have hy := h.supp y hu
  refine (h.sweet.nonstationary hy ?_).csmul ((h.hol y hy).mono (disc_anti h.sweet.width.le))
  intro k; obtain ⟨i,hi,e⟩ := h.capture y hu k
  exact far i hi e

variable [OscTheory]

theorem at_center (hi : i ∈ S) :
    Price (N*0.2)
      (ante N • (∫ᶻ t, cut N (z i) t • (u t * T.wave N t)) -
        fresnelZ (T.hess (z i)) * (a i * T.wave N (z i))) := by
  rw [ante_eq]
  refine stationaryZ ((lifts_cut _ _).smul h.lifts) (h.support _) (h.morse _ hi)
    (.mon _) (fun _ => h.core hi) ?_
  intro t hn far
  have hu : u t ≠ 0 := fun e => hn (by rw [e,zero_mul,smul_zero])
  have hc : cut N (z i) t ≠ 0 := fun e => hn (by rw [e,zero_smul])
  refine (h.off_peak hu ?_).smul (h.hol_cut _ _)
  intro j hj hp
  rw [h.separated hi hj hc hp] at far
  exact far hp

theorem split :
    (∫ᶻ t, u t * T.wave N t) =
      ∑ i ∈ S, (∫ᶻ t, cut N (z i) t • (u t * T.wave N t)) := by
  rw [← integralZ_sum, ← sub_eq_zero, ← integralZ_sub]
  simp_rw [← Finset.sum_smul]
  have e (b : K) (p : KC) : p - b • p = (1 - b) • p := by rw [sub_smul, one_smul]
  simp_rw [e]
  refine volumeZ_eq_zero_of_nonstationary
    (((LiftsOn.const _).sub (.sum fun _ _ => lifts_cut _ _)).smul h.lifts)
    (h.support _) ?_
  intro t hn
  have hu : u t ≠ 0 := fun g => hn (by rw [g,zero_mul,smul_zero])
  refine ⟨_, (h.off_peak hu ?_).smul ((Hol.const _).sub (.sum fun _ _ => h.hol_cut _ _))⟩
  intro j hj hp; apply hn
  rw [Finset.sum_eq_single_of_mem j hj,h.cut_one hp,sub_self,zero_smul]
  intro i hi ne; exact not_ne_iff.mp fun hc => ne (h.separated hi hj hc hp)

/-- One assignment's contribution. -/
theorem evaluate :
    Price (N*0.2)
      (ante N • (∫ᶻ t, u t * T.wave N t) -
        ∑ i ∈ S, fresnelZ (T.hess (z i)) * (a i * T.wave N (z i))) := by
  rw [h.split, Finset.smul_sum, ← Finset.sum_sub_distrib]
  exact .sum fun _ hi => h.at_center hi

end Show

/-! ### Circuit average -/

def circuit : K := 2*K.pi

theorem circuit_pos : 0 < circuit := mul_pos (by norm_num) K.pi_pos

def fade (w : ℝ) (c t : K) : K :=
  K.smoothTransition (mon (-w) * (t-c))

/-- Window for one period, transition after the cut. -/
def window (w : ℝ) (c t : K) : K :=
  fade w c t - fade w c (t-circuit)

variable {c t : K} {w : ℝ}

theorem fade_low (h : t ≤ c) : fade w c t = 0 :=
  K.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (mon_pos _).le (sub_nonpos.mpr h))

theorem fade_high (h : c + mon w ≤ t) : fade w c t = 1 := by
  apply K.smoothTransition.one_of_one_le
  rw [mon_neg,le_inv_mul_iff₀ (mon_pos w),mul_one,le_sub_iff_add_le']
  exact h

theorem window_one (h : t ∈ Set.Icc (c+mon w) (c+circuit)) :
    window w c t = 1 := by
  rw [window,fade_high h.1,fade_low (sub_le_iff_le_add.mpr h.2), sub_zero]

theorem window_support (h : window w c t ≠ 0) :
    t ∈ Set.Icc c (c+mon w+circuit) := by
  constructor
  · by_contra! e
    apply h; rw [window,fade_low e.le,fade_low (by linarith only [circuit_pos,e]),sub_self]
  · by_contra! e
    apply h; rw [window,fade_high (by linarith only [e,circuit_pos]),
      fade_high (by linarith only [e]),sub_self]

theorem lifts_fade (w : ℝ) (c : K) : Lifts (fade w c) :=
  ((LiftsOn.const _).mul (LiftsOn.id.sub (.const _))).smoothTransition

theorem lifts_window (w : ℝ) (c : K) : Lifts (window w c) :=
  (lifts_fade w c).sub ((lifts_fade w c).comp (LiftsOn.id.sub (.const _)) (fun _ _ => trivial))

theorem hol_fade [ElemTheory] (w : ℝ) (c t : K) : Hol (fade w c) (disc w t) := by
  apply (hol_smoothTransition (mon (-w) * (t-c))).comp ((Hol.const _).mul (Hol.id.sub (.const _)))
  intro y hy; rw [mem_disc, ← mul_sub, sub_sub_sub_cancel_right]
  simpa only [neg_add_cancel] using (Price.mon (-w)).mul_high (mem_disc.mp hy)

theorem hol_window [ElemTheory] (w : ℝ) (c t : K) : Hol (window w c) (disc w t) := by
  refine (hol_fade w c t).sub ((hol_fade w c (t-circuit)).comp (Hol.id.sub (.const _)) ?_)
  intro y hy; rw [mem_disc, sub_sub_sub_cancel_right]; exact hy

theorem window_price (w : ℝ) (c t : K) : Price 0 (window w c t) :=
  (Price.smoothTransition _).sub (.smoothTransition _)

section
variable [IntegrationTheory] {f : K → KC}

theorem over_cycle (hf : Lifts f) (p : ∀ t, f (t+circuit) = f t) (r : K) :
    integralZ (boxZ r (r+circuit)) f =
      circuit • ∫ᶻ t, f (circuit * t) ∂unitZ := by
  have e : integralZ (boxZ 0 r) f = integralZ (boxZ circuit (r+circuit)) f := by
    simpa only [p,zero_add] using
      boxZ_translate (a := 0) (b := r) (t := circuit) (hf.restrict _)
  have d : Nat.card (Cart.Index K) = 1 := by change Nat.card Unit = 1; simp
  have b := boxZ_scale (a := 0) (b := 1) (c := circuit) (hf.restrict _)
  simp only [d,pow_one,smul_eq_mul,mul_one,mul_zero] at b
  change _ = circuit • ∫ᶻ t in 0..1, f (circuit * t)
  rw [b]
  apply add_left_cancel (a := integralZ (boxZ 0 r) f)
  rw [boxZ_add_k (hf.restrict _),e,add_comm (integralZ _ _), boxZ_add_k (hf.restrict _)]

theorem window_integral (hf : Lifts f) (p : ∀ t, f (t+circuit) = f t) (w : ℝ) (c : K) :
    (∫ᶻ t, window w c t • f t) =
      circuit • ∫ᶻ t, f (circuit * t) ∂unitZ := by
  let r := c+mon w
  let g t := fade w c t • f t
  have hg : Lifts g := (lifts_fade w c).smul hf
  have cr : c ≤ r+circuit := by unfold r; linarith only [mon_pos w,circuit_pos]
  rw [volumeZ_eq_boxZ ((lifts_window w c).smul hf)
    (show Cart.LE c (r+circuit) from fun _ => cr) (by
      intro t ht; rw [boxZ_set_k,Set.uIcc_of_le cr]
      exact window_support (fun e => ht (by rw [e,zero_smul]))) ]
  have eq t : window w c t • f t = g t - g (t + -circuit) := by
    unfold g
    rw [window, sub_smul, ← p (t + -circuit), neg_add_cancel_right, sub_eq_add_neg t]
  have l : integralZ (boxZ (c + -circuit) c) g = 0 := by
    rw [← integralZ_zero (boxZ (c + -circuit) c)]
    apply integralZ_congr; intro t ht
    rw [boxZ_set_k,Set.uIcc_of_le (by linarith only [circuit_pos])] at ht
    simp only [g,fade_low ht.2,zero_smul]
  have u : integralZ (boxZ r (r+circuit)) g = integralZ (boxZ r (r+circuit)) f := by
    apply integralZ_congr; intro t ht
    rw [boxZ_set_k,Set.uIcc_of_le (by linarith only [circuit_pos])] at ht
    simp only [g,fade_high (show c+mon w ≤ t from ht.1),one_smul]
  simp_rw [eq]
  rw [integralZ_sub, boxZ_translate (hg.restrict _), add_neg_cancel_right,
    ← boxZ_add_k (b := r) (hg.restrict _), ← boxZ_add_k (a := c + -circuit) (b := c) (hg.restrict _),
    l, zero_add, add_sub_cancel_left, u, over_cycle hf p]

end

/-- Field to integrate on the cylinder. -/
structure Bill (f : X4 → KC) : Prop where
  lifts : Lifts f
  period (x s) : f (section4 x (s+circuit)) = f (section4 x s)
  short (X) : f X ≠ 0 → Price 0 (X 2)

namespace Bill

variable {f : X4 → KC}

/-- The section. -/
theorem section_lifts {A R : Type} [Reps A R] {E : Set A} {x s : A → K}
    (hx : LiftsOn x E) (hs : LiftsOn s E) :
    LiftsOn (fun y => section4 (x y) (s y)) E := by
  apply LiftsOn.pi; intro i; fin_cases i
  · exact LiftsOn.const 0
  · exact LiftsOn.const 0
  · exact hx
  · exact hs

theorem period_of_still (h : Still f) (x s : K) :
    f (section4 x (s+circuit)) = f (section4 x s) := by
  have e : section4 x (s+circuit) = section4 x s + shift4 0 0 1 := by
    ext i; fin_cases i <;> simp [section4,shift4,circuit]
  rw [e,h _ _ _ _ IntK.one]

theorem reindex : Cart.Reindex (fun x : Floor => (x 1, x 0)) := by
  let b : (Unit ⊕ Unit) ≃ ((_:Fin 2) × Unit) :=
    { toFun := Sum.elim (fun _ => ⟨1,()⟩) (fun _ => ⟨0,()⟩)
      invFun := fun i => if i.1 = 1 then .inl () else .inr ()
      left_inv := by rintro (_|_) <;> rfl
      right_inv := by rintro ⟨i,_⟩; fin_cases i <;> rfl }
  exact ⟨b, by rintro _ (_|_) <;> rfl⟩

theorem lifts_slice (h : Bill f) (s : K) : Lifts (fun y => f (section4 y s)) :=
  h.lifts.comp (section_lifts .id (.const _)) (fun _ _ => trivial)

variable [IntegrationTheory]

theorem lifts_mean (h : Bill f) : Lifts (fun s : K => ∫ᶻ y, f (section4 y s)) := by
  let p := mon (-1)
  have e s : (∫ᶻ y, f (section4 y s)) = ∫ᶻ y in -p..p, f (section4 y s) := by
    have pos : 0 < p := mon_pos _
    have le : -p ≤ p := by linarith only [pos]
    refine volumeZ_eq_boxZ (h.lifts_slice s) (fun _ => le) ?_
    intro y hy
    have yp : Price 0 y := h.short _ hy
    rw [boxZ_set_k,Set.uIcc_of_le le]
    exact abs_le.mp ((yp.high (by norm_num : (-1:ℝ) < 0)).abs_lt_mon.le)
  simp_rw [e]
  refine liftsOn_boxZ (f := fun s y => f (section4 y s)) (.const _) (.const _) ?_
  exact h.lifts.comp (section_lifts LiftsOn.id.snd LiftsOn.id.fst) (fun _ _ => trivial)

theorem circuit_integral (h : Bill f) (w : ℝ) (c : K) :
    (∫ᶻ s, window w c s • ∫ᶻ y, f (section4 y s)) = circuit • pave f :=
  window_integral h.lifts_mean (fun s => by simp only [h.period]) w c

end Bill

/-- Change of variables in normal coordinate. -/
structure Ramp (w : ℝ) (c : K) (ρ : K → K) : Prop where
  rate : 0 ≤ w
  cut : Price 0 c
  lifts : Lifts ρ
  pos (s) : 0 < ρ s
  exact (s) : ExactPrice 0 (ρ s)

def point (ρ : K → K) (z : Floor) := section4 (ρ (z 1) * z 0) (z 1)
def weight (ρ : K → K) (w : ℝ) (c s : K) := window w c s * ρ s

def pay (ρ : K → K) (w : ℝ) (c : K) (f : X4 → KC) (z : Floor) :=
  ↑(weight ρ w c (z 1)) * f (point ρ z)

namespace Ramp

variable {ρ : K → K} {f : X4 → KC}

theorem lifts_point (r : Ramp w c ρ) : Lifts (point ρ) :=
  Bill.section_lifts ((r.lifts.comp (LiftsOn.id.apply 1) (fun _ _ => trivial)).mul
    (LiftsOn.id.apply 0)) (LiftsOn.id.apply 1)

theorem lifts_weight (r : Ramp w c ρ) : Lifts (weight ρ w c) :=
  (lifts_window w c).mul r.lifts

theorem lifts_pay (r : Ramp w c ρ) (hf : Lifts f) : Lifts (pay ρ w c f) :=
  (r.lifts_weight.comp (LiftsOn.id.apply 1) (fun _ _ => trivial)).ofK.mul
    (hf.comp r.lifts_point (fun _ _ => trivial))

theorem weight_price (r : Ramp w c ρ) (s : K) : Price 0 (weight ρ w c s) := by
  simpa only [weight, add_zero] using (window_price w c s).mul (r.exact s).price

theorem weight_support (r : Ramp w c ρ) {s} (h : weight ρ w c s ≠ 0) : Price 0 s := by
  have hs := window_support (left_ne_zero_of_mul h)
  have hp : Price 0 (c+mon w+circuit) := by
    unfold circuit; zprice [r.rate,r.cut]
  rcases le_total 0 s with p|n
  · exact hp.of_le p hs.2
  simpa using (r.cut.neg.of_le (neg_nonneg.mpr n) (neg_le_neg hs.1)).neg

theorem price_point_inv (r : Ramp w c ρ) {z : Floor} (hw : weight ρ w c (z 1) ≠ 0)
    (hp : Price 0 (point ρ z 2)) : Price 0 z := by
  change Price 0 (ρ (z 1) * z 0) at hp
  intro i; fin_cases i
  · change Price 0 (z 0)
    simpa only [inv_mul_cancel_left₀ (r.pos _).ne',neg_zero,add_zero] using
      (r.exact (z 1)).low.inv.mul hp
  · exact r.weight_support hw

theorem pay_support (r : Ramp w c ρ) (hf : Bill f) {z}
    (h : pay ρ w c f z ≠ 0) : Price 0 z :=
  r.price_point_inv (fun e => h (by rw [pay,e,KC.ofK_zero,zero_mul]))
    (hf.short _ (right_ne_zero_of_mul h))

variable [IntegrationTheory]

theorem slice_eq (r : Ramp w c ρ) (hf : Bill f) (s : K) :
    (∫ᶻ x, pay ρ w c f ![x,s]) = window w c s • ∫ᶻ y, f (section4 y s) := by
  have e (x : K) : pay ρ w c f ![x,s] =
      (window w c s * ρ s) • f (section4 (ρ s • x) s) := by
    change (↑(window w c s * ρ s) : KC) * _ = _
    rw [KC.smul_def]
    rfl
  have hi := integrableZ_volumeZ.mpr ⟨hf.lifts_slice s, 0, fun y hy => hf.short _ hy⟩
  have d : Nat.card (Cart.Index K) = 1 := by change Nat.card Unit = 1; simp
  have k := volumeZ_scale hi (r.pos s).ne'
  rw [d,pow_one,abs_of_pos (r.pos s)] at k
  simp_rw [e]
  rw [integralZ_smul,mul_smul,k]

theorem pay_eq (r : Ramp w c ρ) (hf : Bill f) :
    (∫ᶻ z, pay ρ w c f z) = circuit • pave f := by
  have lift : Lifts (fun y : K × K => ![y.2,y.1]) := by
    apply LiftsOn.pi; intro i; fin_cases i
    · exact LiftsOn.id.snd
    · exact LiftsOn.id.fst
  have hi : IntegrableZ (fun y : K × K => pay ρ w c f ![y.2,y.1]) volumeZ := by
    refine integrableZ_volumeZ.mpr
      ⟨(r.lifts_pay hf.lifts).comp lift (fun _ _ => trivial), 0, fun y hy => ?_⟩
    have p := r.pay_support hf hy
    exact ⟨p.apply 1,p.apply 0⟩
  have e (z : Floor) : ![z 0,z 1] = z := by ext i; fin_cases i <;> rfl
  have k := volumeZ_reindex Bill.reindex hi
  rw [volumeZ_prod hi] at k
  simpa only [e,r.slice_eq hf,hf.circuit_integral] using k

end Ramp

/-! ### Assemble the average -/

/-- Screen data for evaluating an expansion at finitely many events.
`veil` is a cylinder cutoff, `U` a regular region on screen. -/
structure Hall (ι E : Type) where
  c : K
  ρ : K → K
  veil : X4 → KC
  U : Set Floor
  tune : Cast ι → Tune
  S : Finset E
  part : E → Cast ι
  atEvent : E → Floor

namespace Hall

variable {E : Type} (H : Hall ι E)

def cost (w : ℝ) (y : Floor) : KC :=
  ↑(weight H.ρ w H.c (y 1)) * H.veil (point H.ρ y)

/-- Leading amplitudes on the screen. -/
def payAmp (u : Cast ι → X4 → KC) (i : E) : KC :=
  ↑(H.ρ (H.atEvent i 1)) * u (H.part i) (point H.ρ (H.atEvent i))

/-- Event sum. -/
def applause (N : ℝ) (u : Cast ι → X4 → KC) : KC :=
  ∑ i ∈ H.S,
    fresnelZ ((H.tune (H.part i)).hess (H.atEvent i)) *
    (H.payAmp u i * (H.tune (H.part i)).wave N (H.atEvent i))

variable [Fintype ι]

/-- Geometric hypotheses. -/
structure Open (P : Pit ι) : Prop where
  ramp : Ramp P.w H.c H.ρ
  zone {y : Floor} : y ∈ H.U → point H.ρ y ∈ P.D
  small {y : Floor} : y ∈ H.U → Price 0 y
  chart {y : Floor} : y ∈ H.U → Hol (point H.ρ) (disc (P.N*0.02) y)
  chartMap {y : Floor} : y ∈ H.U →
    Set.MapsTo (point H.ρ) (disc (P.N*0.02) y) (disc P.w (point H.ρ y))
  lifts : Lifts (H.cost P.w)
  hol {y : Floor} : y ∈ H.U → Hol (H.cost P.w) (disc (P.N*0.02) y)
  price {y : Floor} : y ∈ H.U → Price 0 (H.cost P.w y)
  supp {y : Floor} : H.cost P.w y ≠ 0 → y ∈ H.U
  sweet (τ) : (H.tune τ).Sweet H.U P.N
  liftPhase (τ) : LiftsOn (H.tune τ).φ H.U
  strip (τ) (y : Floor) : y ∈ H.U → Price (P.a+P.a)
    (P.carry Finset.univ τ (point H.ρ y) - (H.tune τ).wave P.N y)
  event (i) (hi : i ∈ H.S) : H.atEvent i ∈ H.U
  fee (i) (hi : i ∈ H.S) : H.cost P.w (H.atEvent i) = ↑(H.ρ (H.atEvent i 1))
  critical (i) (hi : i ∈ H.S) : (H.tune (H.part i)).k (H.atEvent i) = 0
  morse (i) (hi : i ∈ H.S) : MorseZ ((H.tune (H.part i)).hess (H.atEvent i))
  apart (i) (hi : i ∈ H.S) (j) (hj : j ∈ H.S) : H.part i = H.part j →
    H.atEvent i ∈ disc 0 (H.atEvent j) → i = j
  capture (τ) (y : Floor) : H.cost P.w y ≠ 0 → Price (P.N/2) ((H.tune τ).k y) →
    ∃ i ∈ H.S, H.part i = τ ∧ Price (P.N/2) (y - H.atEvent i)

variable [DecidableEq ι]
variable {H} {P : Pit ι} {f : X4 → KC} {u m : Cast ι → X4 → KC}

omit [DecidableEq ι] in
theorem Open.run (h : H.Open P)
    (hm : P.Good Finset.univ m)
    (close : ∀ τ X, X ∈ P.D → Price P.a (m τ X - u τ X)) (τ) :
    Show P.N (H.tune τ) H.U (H.S.filter (fun i => H.part i = τ)) H.atEvent
      (fun y => H.cost P.w y * m τ (point H.ρ y))
      (H.payAmp u) where
  sweet := h.sweet _
  lifts := by
    simp only [mul_assoc]
    have w : LiftsOn ((H.tune τ).wave P.N) H.U :=
      ((LiftsOn.const _).mul (h.liftPhase τ)).phase
    refine lifts_supported h.lifts ((((hm.fit τ).lifts.comp
      (h.ramp.lifts_point.restrict _) (fun _ => h.zone))).mul w)
      (fun y hy => ((hm.fit τ).price _ (h.zone hy)).mul ((H.tune τ).wave_price ..)) (fun _ => h.supp)
  bound := ⟨0,fun _ hy => h.small (h.supp (left_ne_zero_of_mul hy))⟩
  supp _ hy := h.supp (left_ne_zero_of_mul hy)
  hol y hy :=
    (h.hol hy).mul (((hm.fit τ).hol _ (h.zone hy)).comp (h.chart hy) (h.chartMap hy))
  price y hy := by simpa only [add_zero] using (h.price hy).mul ((hm.fit τ).price _ (h.zone hy))
  hit i hi := h.event i (Finset.mem_filter.mp hi).1
  critical i hf := by obtain ⟨hi,rfl⟩ := Finset.mem_filter.mp hf; exact h.critical i hi
  morse i hf := by obtain ⟨hi,rfl⟩ := Finset.mem_filter.mp hf; exact h.morse i hi
  apart i hf j hj := by
    obtain ⟨hi,rfl⟩ := Finset.mem_filter.mp hf
    obtain ⟨hj,e⟩ := Finset.mem_filter.mp hj
    exact h.apart i hi j hj e.symm
  close i hf := by
    obtain ⟨hi,rfl⟩ := Finset.mem_filter.mp hf
    rw [payAmp, ← h.fee i hi, ← mul_sub]
    have e := h.event i hi
    exact ((h.price e).mul (close _ _ (h.zone e))).mono (by unfold Pit.a; linarith only [P.pos])
  capture y hy k := by
    obtain ⟨i,hi,e,b⟩ := h.capture τ y (left_ne_zero_of_mul hy) k
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,e⟩,b⟩

def lines (H : Hall ι E) (P : Pit ι) (m : Cast ι → X4 → KC) (y) :=
  ∑ τ, H.cost P.w y * m τ (point H.ρ y) * (H.tune τ).wave P.N y

variable [ArcTheory] [ElemTheory] [OscTheory]

theorem Open.total (h : H.Open P)
    (hm : P.Good Finset.univ m)
    (close : ∀ τ X, X ∈ P.D → Price P.a (m τ X - u τ X)) :
    Lifts (H.lines P m) ∧
      Price (P.N*0.2) (ante P.N • (∫ᶻ y, H.lines P m y) - H.applause P.N u) := by
  refine ⟨.sum (fun τ _ => (h.run hm close τ).lifts), ?_⟩
  unfold lines
  rw [integralZ_sum, Finset.smul_sum, applause, ← Finset.sum_fiberwise H.S H.part,
    ← Finset.sum_sub_distrib]
  refine Price.sum (fun τ _ => ?_)
  convert (h.run hm close τ).evaluate using 1
  exact congrArg (_ - ·) (Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2])

variable [IntegrationTheory]

/-- Evaluate, after a cutoff to the regular region known not
to change the integral. -/
theorem Open.evaluate (h : H.Open P) (act : P.Acts Finset.univ f u)
    (bill : Bill (fun X => H.veil X * f X))
    (cut : pave (fun X => H.veil X * f X) = pave f) :
    Price (P.N*0.2) (mon (-P.N) • pave f - H.applause P.N u) := by
  obtain ⟨m,hm,e,close⟩ := act.approx
  obtain ⟨lift,sound⟩ := h.total hm close
  let g := fun X => H.veil X * f X
  have gap y : Price (P.a+P.a) (pay H.ρ P.w H.c g y - H.lines P m y) ∧
      (pay H.ρ P.w H.c g y - H.lines P m y ≠ 0 → Price 0 y) := by
    let Y := point H.ρ y
    have eq : pay H.ρ P.w H.c g y = H.cost P.w y * f Y := (mul_assoc ..).symm
    rw [eq, lines]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [← mul_sub]
    by_cases b : H.cost P.w y = 0
    · rw [b,zero_mul]; exact ⟨.zero,fun t => False.elim (t rfl)⟩
    have hy := h.supp b
    refine ⟨?_,fun _ => h.small hy⟩
    rw [← zero_add (P.a + P.a)]
    refine (h.price hy).mul ((e Y (h.zone hy)).sub_trans ?_)
    rw [Pit.trace, Pit.pool_univ, ← Finset.sum_sub_distrib]
    refine Price.sum fun τ _ => ?_
    dsimp only [Y]
    rw [← mul_sub, ← zero_add (P.a+P.a)]
    exact ((hm.fit τ).price _ (h.zone hy)).mul (h.strip τ y hy)
  have err := (ante_price P.N).smul
    (price_volumeZ ((h.ramp.lifts_pay bill.lifts).sub lift)
      (fun y => (gap y).1) (fun y => (gap y).2))
  have ante_mul : ante P.N * circuit = mon (-P.N) := div_mul_cancel₀ _ circuit_pos.ne'
  rw [integralZ_sub, smul_sub, h.ramp.pay_eq bill, cut, ← mul_smul, ante_mul] at err
  exact (err.mono (by unfold Pit.a; linarith only [P.pos])).sub_trans sound

end Hall
end

/-!
# Propagation through a squarefree word

Wavefront proof of *exact* support (in the zoom calculation) of all
the interactions, by exclusion of characteristic grabs in the composite
slots. Combine with the local WKB calculation, where this wavefront
conclusion plays the role of a boundary condition.
-/

open ZoomCalc

variable [Zoom]

open Code WF

/-- Normal tube, unrestricted circuit and transverse coordinates. -/
def Yard (X : X4) : Prop := Price 0 (X 2)

theorem yard_stays : Stays {X | Yard X} 0 := by
  intro X hx Y hy
  change Price 0 (X 2) at hx
  have b := (mem_disc.mp hy).price.apply 2
  rw [Pi.sub_apply] at b
  change Price 0 (Y 2); simpa only [sub_add_cancel] using b.add hx

/-- Leaf wavefront relation and frequency scale. -/
structure View (ι : Type) where
  leaf : X4 → ι → X4 → Prop
  N : ℝ

variable {ι : Type} {X k l : X4} {r : ℝ}

namespace View

variable (V : View ι) {A B : Finset ι}

def Span (A : Finset ι) (X k : X4) : Prop :=
  ∃ l : ι → X4, (∀ i ∈ A, V.leaf X i (l i)) ∧ High 0 (k - ∑ i ∈ A, l i)

/-- Regularity and wavefront support at one point. -/
structure At (X : X4) (A : Finset ι) (f : X4 → KC) : Prop where
  screen : Screen V.N f X
  drag (k : X4) (p) : Grab V.N f X k p → V.Span A X k

def AtM (X : X4) (A : Finset ι) (u : MF) : Prop :=
  ∀ i j, V.At X A (fun y => u y i j)

variable {V} {f g : X4 → KC}

theorem Span.empty (h : High 0 k) : V.Span ∅ X k :=
  ⟨0,by simp,by simpa⟩

theorem Span.single {i} (h : V.leaf X i k) : V.Span {i} X k :=
  ⟨fun _ => k,by simpa,by rw [Finset.sum_singleton,sub_self]; exact .zero⟩

theorem Span.add [DecidableEq ι] (ha : V.Span A X k) (hb : V.Span B X l)
    (hd : Disjoint A B) : V.Span (A ∪ B) X (k+l) := by
  obtain ⟨m,a,p⟩ := ha
  obtain ⟨n,b,q⟩ := hb
  let t i := if i ∈ A then m i else n i
  have left i (hi : i ∈ A) : t i = m i := ite_eq_left hi
  have right i (hi : i ∈ B) : t i = n i :=
    ite_eq_right (fun e => Finset.disjoint_left.mp hd e hi)
  refine ⟨t,fun i hi => ?_, ?_⟩
  · rcases Finset.mem_union.mp hi with h|h
    · rw [left i h]; exact a i h
    · rw [right i h]; exact b i h
  · rw [Finset.sum_union hd, Finset.sum_congr rfl left, Finset.sum_congr rfl right,
      add_sub_add_comm]
    exact p.add q

namespace At
variable [PacketTheory]

theorem slow (hf : Screen r f X) (hr : r < V.N) :
    V.At X ∅ f :=
  ⟨hf.mono hr.le,fun _ _ g => .empty (g.slow hf hr)⟩

theorem const (c : KC) : V.At X ∅ (fun _ => c) :=
  slow (.const (V.N-1) _ _) (by linarith only)

theorem zero : V.At X A (fun _ => 0) :=
  ⟨.const ..,fun _ _ g => g.zero.elim⟩

theorem add (hf : V.At X A f) (hg : V.At X A g) :
    V.At X A (fun y => f y + g y) :=
  ⟨hf.screen.add hg.screen,fun _ _ h => h.add.elim (hf.drag _ _) (hg.drag _ _)⟩

theorem mul [DecidableEq ι] (hf : V.At X A f) (hg : V.At X B g)
    (hd : Disjoint A B) :
    V.At X (A ∪ B) (fun y => f y * g y) := by
  refine ⟨hf.screen.mul hg.screen,fun _ _ h => ?_⟩
  obtain ⟨_,_,_,_,rfl,_,a,b⟩ := h.mul hf.screen hg.screen
  exact (hf.drag _ _ a).add (hg.drag _ _ b) hd

theorem mul_slow (hf : V.At X ∅ f) (hg : V.At X A g) :
    V.At X A (fun y => f y * g y) := by
  classical
  simpa only [Finset.empty_union] using hf.mul hg (Finset.disjoint_empty_left _)

theorem neg (hf : V.At X A f) : V.At X A (fun y => -f y) := by
  simpa only [neg_one_mul] using (const (-1)).mul_slow hf

theorem der (hf : V.At X A f) (h : 0 ≤ V.N) (j) : V.At X A (Cal.D j f) :=
  ⟨hf.screen.der h _,fun _ _ q =>
    hf.drag _ _ (Grab.der (v := Pi.single j 1) q hf.screen (Pit.price_single j))⟩

end At

theorem AtM.drag {u : MF} (h : V.AtM X A u) (q : GrabM V.N u X k r) :
    V.Span A X k := by
  obtain ⟨i,j,q⟩ := q
  exact (h i j).drag _ _ q

variable [Fintype ι] {I : Code ι}

theorem recipe [PacketTheory] {m : X4 → Invoice.File (Option ι) KC}
    {d c : ℕ} {z : Invoice.File (Option ι) KC → KC}
    (hz : Invoice.Recipe I d c z) (hi : I ≤ bout)
    (h : ∀ J : Code ι, J ≤ I → ∀ a, V.At X J.leaves (fun y => m y a J)) :
    V.At X I.leaves (fun y => z (m y)) := by
  classical
  induction hz with
  | atom => exact h _ le_rfl _
  | zero => exact .zero
  | one => rw [leaves_zero]; exact .const _
  | half => rw [leaves_zero]; exact .const _
  | mono _ _ ih => exact ih hi h
  | neg _ ih => exact (ih hi h).neg
  | add _ _ i j => exact (i hi h).add (j hi h)
  | mul _ _ i j =>
    rw [leaves_add]
    exact (i (le_self_add.trans hi) (fun _ k => h _ (k.trans le_self_add))).mul
      (j (le_add_self.trans hi) (fun _ k => h _ (k.trans le_add_self))) (leaves_disjoint hi)

end View

/-- Geometric data for the interaction. -/
structure Plot (ι E : Type) where
  pit : Pit ι
  hall : Hall ι E
  leaf : X4 → ι → X4 → Prop
  good : X4 → X4 → Prop
  minor : Set (Finset ι)
  overture : Cast ι → X4 → Overture ι

namespace Plot

variable {E : Type} [Fintype ι] (S : Plot ι E)

def view : View ι := ⟨S.leaf,S.pit.N⟩
def lib (τ) (X) := (S.overture τ X).plan

/-- Recursive slot. -/
def Deep (I : Code ι) : Prop := 2 ≤ I.leaves.card ∧ I.leaves ∈ S.minor

/-- Prediction to be read at each event. -/
def poem (I : Code ι) (τ) (X) := (S.lib τ X).action I

/-- Total prediction. -/
def response (I : Code ι) := S.hall.applause S.pit.N (S.poem I)

/-- Geometry of the interaction. -/
structure Proper : Prop where
  yard {X : X4} : X ∈ S.pit.D → Yard X
  open_hall : S.hall.Open S.pit
  curtain : Still S.hall.veil
  slow : UniformZ S.pit.w S.hall.veil
  covers (X : X4) : Yard X → S.view.Span Finset.univ X 0 → S.hall.veil X = 1
  ready (τ) (X : X4) : X ∈ S.pit.D → (S.overture τ X).Ready
  lower (τ) (X : X4) (B : Bundle ι) :
    B ∈ (S.overture τ X).D ↔ B.eraseNone ∈ S.minor
  branch (X : X4) (hx : X ∈ S.pit.D) (i b) :
    S.leaf X i (S.pit.momentum i b X)
  elliptic (A) : 2 ≤ A.card → A ∈ S.minor → ∀ X, Yard X →
    ∀ k, S.view.Span A X k → S.good X k
  solo (I : Code ι) : I ≤ bout → S.Deep I →
    S.pit.Solo I.leaves (Pit.pitchOp S.lib I)

/-- Cylinder detection of zero momentum. -/
def Hears (N : ℝ) : Prop :=
  ∀ f : X4 → KC, Still f → Reg f → Short f → pave f ≠ 0 → ∃ X p, Grab N f X 0 p

variable [DecidableEq ι]

/-- Requirements on an actual interaction for evaluating the top slot.
Single-leaf assumptions include the marked version if evaluating a
response. The `transfer` alternative permits nonlocal propagation for
bad directions. -/
structure Run (G : Rest) (lam : Series (Option ι) KC) (g : Duel ι)
    (top : Code ι) : Prop where
  valid : G.Valid
  square : top ≤ bout
  full : top.leaves = Finset.univ
  still : Still (G.paper lam g top)
  reg : Reg (G.paper lam g top)
  short : ∀ X, G.paper lam g top X ≠ 0 → Yard X
  measured : S.pit.Backing G lam S.lib
  vol (X : X4) (hx : Yard X) : Screen S.pit.w G.mu X
  di (X : X4) (hx : Yard X) : Screen S.pit.w (fun y => (G.gc y).det⁻¹) X
  rate (I : Code ι) : I ≤ top → lam I ≠ 0 → I.leaves = ∅
  field (I : Code ι) : I ≤ top → RatedM {X | Yard X} S.pit.N (g I)
  baseSlow (I : Code ι) : I ≤ top → I.leaves = ∅ → ∀ X, Yard X →
    ∀ i j, Screen S.pit.w (fun y => g I y i j) X
  simple (I : Code ι) : I ≤ top → I.leaves.card ≤ 1 →
    S.pit.ActsM I.leaves (g I) (fun τ X => (S.lib τ X).cell I)
  singleton (I : Code ι) : I ≤ top → ∀ i, I.leaves = {i} →
    ∀ X, Yard X → ∀ k r, GrabM S.pit.N (g I) X k r → S.leaf X i k
  high (I : Code ι) : I ≤ top → 2 ≤ I.leaves.card → I.leaves ∉ S.minor → g I = 0
  light (I : Code ι) : I ≤ top → S.Deep I → Light (g I)
  trial (I : Code ι) : I ≤ top → S.Deep I → ∀ v X, Yard X → HolAt v X →
    off (G.scrap lam (Pit.tryAt g I v) I X) = off (G.L (v - g I) X)
  transfer (I : Code ι) : I ≤ top → S.Deep I → ∀ X, Yard X →
    ∀ k r, GrabM S.pit.N (g I) X k r →
      (∃ p, GrabM S.pit.N (keepOff 1 (G.L (g I))) X k p) ∨
      (∃ Y l p, Yard Y ∧ ¬S.good Y l ∧ GrabM S.pit.N (keepOff 1 (G.L (g I))) Y l p)
  sharp (v : MF) : RatedM S.pit.D S.pit.N v → Light v → ∀ X ∈ S.pit.D,
    ∀ k, S.good X k → ∀ r, GrabM S.pit.N v X k r →
      GrabM S.pit.N (keepOff 1 (G.L v)) X k (r - 2*S.pit.N)

variable {S} {G : Rest} {lam : Series (Option ι) KC} {g : Duel ι} {top I : Code ι}

namespace Run

variable [PacketTheory]

omit [PacketTheory] [DecidableEq ι] [Fintype ι] in
theorem slower (S : Plot ι E) : S.pit.w < S.pit.N := by
  unfold Pit.w; linarith only [S.pit.pos]

theorem post (h : S.Run G lam g top) {v : Duel ι}
    (hx : Yard X) (hi : I ≤ top)
    (m : S.view.AtM X I.leaves (v I)) (a : Invoice.Port) :
    S.view.At X I.leaves (fun y => G.post lam v y a I) := by
  have hp : 0 ≤ S.view.N := S.pit.pos.le
  cases a with
  | metric z =>
    cases z with
    | v i j => exact m i j
    | d l i j => exact (m i j).der hp l
    | dd l t i j => exact ((m i j).der hp t).der hp l
  | aux => exact .zero
  | vol =>
    simp only [Rest.post]
    by_cases e : I = 0
    · simp only [e, leaves_zero, Series.C_zero]
      exact .slow (h.vol X hx) (slower S)
    · simp only [Series.C_ne _ e]
      exact .zero
  | di =>
    simp only [Rest.post]
    by_cases e : I = 0
    · simp only [e, leaves_zero, Series.C_zero]
      exact .slow (h.di X hx) (slower S)
    · simp only [Series.C_ne _ e]
      exact .zero
  | lam =>
    simp only [Rest.post]
    by_cases e : lam I = 0
    · rw [e]; exact .zero
    · rw [h.rate I hi e]; exact .const _

variable [Cal.ZoomTheory]

theorem source (h : S.Run G lam g top) (hx : Yard X) (hi : I ≤ top)
    (hd : S.Deep I) (m : ∀ J : Code ι, J < I → S.view.AtM X J.leaves (g J))
    (hg : GrabM S.pit.N (keepOff 1 (G.L (g I))) X k r) :
    S.view.Span I.leaves X k := by
  let v := Pit.tryAt g I 0
  have eq Y (hy : Yard Y) :
      keepOff 1 (G.L (g I)) Y = -off (G.scrap lam v I Y) := by
    change off (G.L (g I) Y) = _
    have l : EE.Spot.LocalLinear G.L := EE.Spot.linDensity_linear ..
    have c : G.L ((-1 : KC) • g I) Y = (-1 : KC) • G.L (g I) Y :=
      l.smul _ (Cal.niceM_zoom.mpr ((h.field I hi).holAt hy))
    rw [neg_one_smul,neg_one_smul] at c
    rw [h.trial I hi hd 0 Y hy (show HolAt (0 : MF) Y from ⟨0,.const _⟩),zero_sub,
      c,map_neg,neg_neg]
  have mv J (hj : J ≤ I) : S.view.AtM X J.leaves (v J) := by
    rcases hj.eq_or_lt with rfl|lt
    · rw [Pit.try_same]; exact fun _ _ => .zero
    · rw [Pit.try_diff _ lt.ne]; exact m J lt
  obtain ⟨i,j,hg⟩ := hg
  have a : S.view.At X I.leaves (fun Y => off (G.scrap lam v I Y) i j) := by
    simp only [off,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply]
    by_cases e : i = 1 ∨ j = 1
    · simp only [ite_eq_left e]; exact .zero
    · simp only [ite_eq_right e]
      exact View.recipe (Invoice.density I i j) (hi.trans h.square)
        (fun J hj => h.post hx (hj.trans hi) (mv J hj))
  exact a.neg.drag _ _ (hg.congr (by intro Y hy; dsimp only; rw [eq Y (yard_stays X hx hy)]; rfl))

/-- Support induction through all the slots. -/
theorem at_field (h : S.Run G lam g top) (s : S.Proper) (hi : I ≤ top)
    (hx : Yard X) :
    S.view.AtM X I.leaves (g I) := by
  induction I using WellFoundedLT.induction generalizing X with
  | ind I ih =>
    rcases lt_or_ge I.leaves.card 1 with hz|min
    · have z : I.leaves = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [z]; exact fun i j => .slow (h.baseSlow I hi z X hx i j) (slower S)
    intro i j
    refine ⟨(h.field I hi i j).screen (yard_stays X hx), ?_⟩
    intro k r a
    have grab : GrabM S.pit.N (g I) X k r := ⟨i,j,a⟩
    rcases min.eq_or_lt with e|big
    · obtain ⟨t,ht⟩ := Finset.card_eq_one.mp e.symm
      rw [ht]
      exact .single (h.singleton I hi t ht X hx k r grab)
    by_cases lo : I.leaves ∈ S.minor
    · have d : S.Deep I := ⟨big,lo⟩
      have src Y (hy : Yard Y) {l p} :=
        h.source (k := l) (r := p) hy hi d (fun J lt => ih J lt (lt.le.trans hi) hy)
      rcases h.transfer I hi d X hx k r grab with ⟨_,q⟩|⟨Y,l,_,hy,bad,q⟩
      · exact src X hx q
      · exact False.elim (bad (s.elliptic _ big lo Y hy l (src Y hy q)))
    · rw [h.high I hi big lo] at a
      exact a.zero.elim

theorem at_top (h : S.Run G lam g top) (s : S.Proper) (hx : Yard X) :
    S.view.At X Finset.univ (G.paper lam g top) := by
  rw [← h.full]
  exact View.recipe (Invoice.lagr top) h.square
    (fun J hj => h.post hx hj (h.at_field s hj hx))

theorem lit (h : S.Run G lam g top) (s : S.Proper) (hi : I ≤ top) (d : S.Deep I) :
    S.pit.Lit I.leaves G (fun X l => ∃ Y ∈ disc 0 X, S.good Y l) (g I) where
  elliptic v hr hl X hx k e r a := by
    obtain ⟨Y,hy,gk⟩ := e
    obtain ⟨i,j,f⟩ := a
    obtain ⟨t,u,b⟩ := h.sharp v hr hl Y (S.pit.stays X hx hy) k gk r ⟨i,j,f.rebase hy⟩
    exact ⟨t,u,b.rebase ((disc_eq hy).symm ▸ mem_disc_self)⟩
  actual X hx k r a := by
    have y := s.yard hx
    exact ⟨X,mem_disc_self,s.elliptic _ d.1 d.2 X y k ((h.at_field s hi y).drag a)⟩
  branch X hx Y hy k τ near := by
    have y := S.pit.stays X hx hy
    refine ⟨Y,hy,s.elliptic _ d.1 d.2 Y (s.yard y) k ?_⟩
    exact ⟨fun i => S.pit.momentum i (τ i) Y, fun i _ => s.branch Y y i _,
      (mem_disc.mp near).sub_symm⟩

end Run

omit [DecidableEq ι] in
theorem Proper.empty (s : S.Proper) (hi : I ≤ bout)
    (big : 2 ≤ I.leaves.card) (hi' : I.leaves ∉ S.minor) (τ X) :
    (S.lib τ X).cell I = 0 := by
  unfold lib
  let O := S.overture τ X
  have aux (J : Code ι) (hj : J ≤ war) (e : J.leaves = I.leaves) :
      O.plan.cell J = 0 := by
    rw [O.cell_unmarked hj]
    have eq : bundle J = I.leaves.map Function.Embedding.some := by
      rw [← e, ← bundle_code, code_leaves hj]
    apply O.build_zero
    · simpa only [eq,Finset.card_map]
    · exact (s.lower τ X (bundle J)).not.mpr (by rwa [erase_bundle,e])
  rcases cases_bout hi with q|⟨J,hj,rfl⟩
  · exact aux I q rfl
  · rw [O.cell_append hj,aux J hj (leaves_add_mark J).symm,smul_zero]

namespace Run

variable [PacketTheory] [Cal.ZoomTheory]
variable [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory] [OscTheory] [Tree.Theory]

/-- Local WKB prediction through all the slots. -/
theorem acts (h : S.Run G lam g top) (s : S.Proper) (hi : I ≤ top) :
    S.pit.ActsM I.leaves (g I) (fun τ X => (S.lib τ X).cell I) := by
  induction I using WellFoundedLT.induction with
  | ind I ih =>
    rcases le_or_gt I.leaves.card 1 with little|big
    · exact h.simple I hi little
    have q := hi.trans h.square
    by_cases lo : I.leaves ∈ S.minor
    · have d : S.Deep I := ⟨big,lo⟩
      have nz : I ≠ 0 := by rintro rfl; simp at big
      have hr : RatedM S.pit.D S.pit.N (g I) := .mk
        ((h.field I hi).lifts.mono (fun _ => s.yard))
        (fun _ hx => (h.field I hi).hol (s.yard hx))
      have hl := h.light I hi d
      have scene := h.measured.scene q nz (fun J lt => ih J lt (lt.le.trans hi))
        h.valid hr hl (fun v X hx => h.trial I hi d v X (s.yard hx)) (s.solo I q d)
        (fun τ X hx => (s.ready τ X hx).thin q nz)
        (fun τ X hx => (s.ready τ X hx).current_zero q ((s.lower τ X _).mpr (by rwa [erase_bundle])))
      exact scene.perform (h.lit s hi d) hr hl
    · rw [h.high I hi big lo]
      simp only [s.empty q big lo]
      exact fun _ _ => .zero

end Run

omit [DecidableEq ι] in
theorem Proper.curtain_call [PacketTheory]
    (s : S.Proper) (hears : Hears S.pit.N)
    {f : X4 → KC} (reg : Reg f) (still : Still f)
    (sup : ∀ X, f X ≠ 0 → Yard X)
    (track : ∀ X, Yard X → S.view.At X Finset.univ f) :
    Bill (fun X => S.hall.veil X * f X) ∧
      pave (fun X => S.hall.veil X * f X) = pave f := by
  constructor
  · exact ⟨s.slow.lifts.mul reg.lifts,
      fun x y => congrArg₂ (· * ·) (Bill.period_of_still s.curtain x y) (Bill.period_of_still still x y),
      fun X h => sup X (right_ne_zero_of_mul h)⟩
  let edge X := (S.hall.veil X - 1) * f X
  suffices e : pave edge = 0 from sub_eq_zero.mp (by
    simpa only [edge,pave,sub_mul,one_mul,integralZ_sub] using e)
  have flip : UniformZ S.pit.w (fun X => S.hall.veil X - 1) :=
    ⟨s.slow.lifts.sub (.const _), fun X => (s.slow.hol X).sub (.const _)⟩
  have er : Reg edge := by
    obtain ⟨r,h⟩ := reg
    exact ⟨max S.pit.w r, flip.lifts.mul h.lifts,
      fun X => ((flip.hol X).mono (disc_anti (le_max_left ..))).mul
        ((h.hol X).mono (disc_anti (le_max_right ..)))⟩
  have es : Still edge := by
    intro X i j k e; unfold edge; rw [s.curtain _ _ _ _ e,still _ _ _ _ e]
  have eb X (h : edge X ≠ 0) : Yard X := sup X (right_ne_zero_of_mul h)
  by_contra bad
  obtain ⟨X,p,q⟩ := hears edge es er ⟨0,eb⟩ bad
  have hx : Yard X := by
    by_contra out
    refine (q.congr (g := fun _ => 0) ?_).zero
    intro Y hy
    by_contra nz
    exact out (yard_stays Y (eb Y nz) (by rw [disc_eq hy]; exact mem_disc_self))
  refine (q.congr (g := fun _ => 0) ?_).zero
  intro Y hy
  have y := yard_stays X hx hy
  have slow : S.view.At Y ∅ (fun z => S.hall.veil z - 1) :=
    .slow ⟨flip.lifts.restrict _,fun Z _ => flip.hol Z⟩ (Run.slower S)
  have k := (slow.mul_slow (track Y y)).drag 0 p (q.rebase hy)
  simp [edge,s.covers Y y k]

theorem pave_mul (c : KC) (f : X4 → KC) : pave (fun X => c * f X) = c * pave f := by
  let m := LinearMap.mul K KC c
  change pave (fun X => m (f X)) = m (pave f)
  simp only [pave,map_integralZ]

/-- Read the response by evaluating all the events. -/
theorem Run.result
    [PacketTheory] [Cal.ZoomTheory] [ArcTheory] [TransferTheory] [FilterTheory]
    [ElemTheory] [OscTheory] [Tree.Theory] [IntegrationTheory]
    (h : S.Run G lam g top) (s : S.Proper) (hear : Hears S.pit.N) :
    Price (S.pit.N*0.2)
      (↑(mon S.pit.N) * pave (G.paper lam g top) - S.response top) := by
  let f X := S.pit.norm * G.paper lam g top X
  have reg : Reg f := by
    obtain ⟨r,u⟩ := h.reg
    exact ⟨r,(LiftsOn.const _).mul u.lifts,fun X => (Hol.const _).mul (u.hol X)⟩
  have still : Still f := fun X i j k e =>
    congrArg (S.pit.norm * ·) (h.still X i j k e)
  obtain ⟨bill,cut⟩ := s.curtain_call hear reg still
    (fun X e => h.short X (right_ne_zero_of_mul e))
    (fun X hx => (View.At.const _).mul_slow (h.at_top s hx))
  have act := h.measured.paper h.square (fun _ => h.acts s)
  rw [h.full] at act
  have read := s.open_hall.evaluate act bill cut
  have ne : (↑(mon S.pit.N) : KC) ≠ 0 := by simp [(mon_pos _).ne']
  rw [KC.smul_def,pave_mul, ← mul_assoc,Pit.norm,pow_two,mon_neg,KC.ofK_inv,
    inv_mul_cancel_left₀ ne] at read
  exact read

end Plot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Symbol
