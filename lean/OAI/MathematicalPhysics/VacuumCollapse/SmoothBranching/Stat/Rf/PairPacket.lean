module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.VertexAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairNaturalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Ticket
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.EnergyOpenAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatRfBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.WtPower
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.MGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTensor

/-!
# Sharp stresses from pairs (Rf7)

`PairPacketAPI`: tracking the pair stresses, both with and without
insertion, under feedback. This includes a comparison estimate in
operator norm. For context see the contract in PacketAPI.

Transport of pair errors:

* Duhamel for Lyapunov evolution on pairs, with prices for rapid
  Hilbert–Schmidt and operator estimates.
* Exponential discount in feedback accounting: a factor of the discount
  rate is allowed in a velocity price or an evolution source, but does not
  surtax the propagated error. This comes from tracking the exponential
  price with a clock in the mean value bound.
* Accounting for covariance minus natural covariance
  (`WaveRuns.comparison`) and likewise with insertion
  (`InsertRuns.repair`). We control these errors via `RapidError`
  with value and evolution prices.
* The insertion forcing from low z gains a power on rapid pairs;
  this allows using it on a simple covariance target, up to an
  acceptable remainder.

Stress estimate (`PairRule`):

We will need the positive-regularity response of a pair stress, obtained
via normal form. This file prepares dyadic bounds on the pair on which
the quadratic vertex acts. We work with either full output or low output;
for low output we can use data with rapid decay in only the first input.
We also need raw estimates for the stress, so we will postpone an output
dyadic decomposition when seeking those (except for negligible pieces).

* `Play` is a bound for a pair on chosen input tiles.
* `PairHalf` is rapid decay in the first input.
* `pulse` is the pair stress.
* `cover_packet`: decomposition into stresses from pairs with these
  bounds plus a remainder, using the transport estimates.
* `pressure_response`: recovering regularity by applying a ticket at
  each dyadic spot.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped FilterAll MGrow

section

open Micro Ultra Set

/-! ## Pair transport -/

variable {I : Type} {X : Indices}

namespace PairPath

theorem resid_add (w y : PairPath I) (L : FOp 3 I I) (t : ℝ) :
    (w + y).resid L t = w.resid L t + y.resid L t := by
  simp only [resid, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, add_sub_add_comm]

theorem resid_sub (w y : PairPath I) (L : FOp 3 I I) (t : ℝ) :
    (w - y).resid L t = w.resid L t - y.resid L t := by
  simp only [resid, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, map_sub]
  exact sub_sub_sub_comm ..

end PairPath

namespace PairCOne
variable {n : ℝ} {D : Set ℝ} {w : PairPath I} {t : ℝ}

theorem resid_cap (h : PairCOne n D w) {L : FOp 3 I I} (hL : OutSupp (Rf.cap n) L)
    (ht : t ∈ D) : PairCapped n (w.resid L t) := by
  rw [PairPath.resid, lyap_apply]
  have hc := h.cap _ ht
  exact (h.cap' _ ht).sub ((hc.onFst hL).add (hc.onSnd hL))

end PairCOne

/-- Transport pairs from a given time s to t. -/
def pairU (A : ℝ → Op I I) (t s : ℝ) : Op (I × I) (I × I) :=
  crossOp (prop A t s) (prop A t s)

theorem pairU_self (A : ℝ → Op I I) (t : ℝ) : pairU A t t = LinearMap.id := by
  rw [pairU, prop_self, crossOp_eq, onFst_id, onSnd_id]
  rfl

section Transport
variable {D : Set ℝ} {S : Set I} {A : ℝ → Op I I} (h : FGenOn D S A)
  {t : ℝ} (ht : t ∈ D)
include h ht

theorem supported_pairU {s : ℝ} (hs : s ∈ D) {x : Arr (I × I)}
    (hx : Supported (S ×ˢ S) x) :
    Supported (S ×ˢ S) (pairU A t s x) := by
  rw [pairU, crossOp_eq, LinearMap.comp_apply]
  have ho := h.prop_sub_writes hs ht
  have hy : Supported (S ×ˢ S) (onSnd I (prop A t s) x) := by
    simpa only [map_sub, onSnd_id, LinearMap.sub_apply, LinearMap.id_apply,
        sub_add_cancel] using (hx.onSnd ho).add hx
  simpa only [map_sub, onFst_id, LinearMap.sub_apply, LinearMap.id_apply,
      sub_add_cancel] using (hy.onFst ho).add hy

theorem fst_deriv {x x' : Traj (I × I)} (hx : PathDerivOn D x x') :
    PathDerivOn D (fun s => onFst I (prop A t s) (x s))
      (fun s => onFst I (prop A t s) (x' s - onFst I (A s) (x s))) :=
  fun (i, j) => h.transport_deriv ht
    (y := fun s i => x s (i, j)) (z := fun s i => x' s (i, j)) (fun a => hx (a, j)) i

theorem snd_deriv {x x' : Traj (I × I)} (hx : PathDerivOn D x x') :
    PathDerivOn D (fun s => onSnd I (prop A t s) (x s))
      (fun s => onSnd I (prop A t s) (x' s - onSnd I (A s) (x s))) :=
  fun (i, j) => h.transport_deriv ht
    (y := fun s j => x s (i, j)) (z := fun s j => x' s (i, j)) (fun a => hx (i, a)) j

theorem pairU_deriv {x x' : Traj (I × I)} (hx : PathDerivOn D x x') :
    PathDerivOn D (fun s => pairU A t s (x s))
      (fun s => pairU A t s (x' s - lyap (A s) (x s))) := by
  simp only [pairU, crossOp_eq, LinearMap.comp_apply]
  refine (fst_deriv h ht (snd_deriv h ht hx)).congr_deriv fun s hs => ?_
  beta_reduce
  rw [← LinearMap.comp_apply (onFst I (A s)), onFst_onSnd_left (h.box hs).inp h.finite,
    LinearMap.comp_apply, ← map_sub, sub_sub, lyap_apply, add_comm]

end Transport

section
variable {n : ℝ} {D : Set ℝ} {w : PairPath I}
  {A : ℝ → FOp 3 I I} {t : ℝ}

theorem PairCOne.transport (h : PairCOne n D w)
    (ha : FGenOn D (Rf.cap n) A) (ht : t ∈ D) :
    PathDerivOn D (fun s => pairU A t s (w.1 s))
      (fun s => pairU A t s (w.resid (A s) s)) :=
  pairU_deriv ha ht h.deriv

theorem PairCOne.transportOp (h : PairCOne n D w)
    (ha : FGenOn D (Rf.cap n) A) (ht : t ∈ D) :
    OpDerivOn D (fun s => asOp (pairU A t s (w.1 s)))
      (fun s => asOp (pairU A t s (w.resid (A s) s))) := by
  refine .of_entry ?_ ha.finite ?_ ?_
  · intro i j
    simp only [mat_asOp]
    exact h.transport ha ht (i, j)
  · exact fun s hs => (box_asOp (supported_pairU ha ht hs (h.cap _ hs))).inp
  · exact fun s hs => (box_asOp (supported_pairU ha ht hs
      (h.resid_cap (ha.box hs).out hs))).inp

end

/-! ## Duhamel bounds for pairs -/

open Freq (N)

section
variable [Freq]

/-- System with a remainder history. -/
structure PairSetup [Engine] [Fintype I] (s : Hy (Sys I X)) (T : Hy ℝ)
    (r r' : Hy (ℝ → FSeq 3 I)) : Prop where
  good : Good s
  hist : Ev (StrongHist N T r r')

namespace PairSetup

variable [Engine] [Fintype I] {s : Hy (Sys I X)} {T : Hy ℝ} {r r' : Hy (ℝ → FSeq 3 I)}
  (h : PairSetup s T r r')
include h

theorem adm : Ev (Admissible N (radius N) T r) :=
  h.hist.mono (·.toAdmissible)

theorem time : Ev (T ∈ Icc 0 1) :=
  h.adm.mono (·.time)

theorem unit {t : Hy ℝ} (ht : Ev (t ∈ Icc 0 T)) : Ev (t ∈ Icc (0 : ℝ) 1) :=
  filter_all _i => mem_Icc.mpr ⟨(¡ht).1, (¡ht).2.trans (¡(h.time)).2⟩

theorem init : Ev ((0 : ℝ) ∈ Icc 0 T) :=
  h.time.mono fun g => ⟨le_rfl, g.1⟩

variable [GalAPI]

theorem base : Ev (GenBase N s) :=
  filter_all _i => (¡(h.good.galData)).genBase (¡Freq.huge.one_lt).le

theorem hard : Ev (FGenOn (Icc 0 T) (cap N) (s.gen N .hard r)) :=
  filter_all _i => (¡(h.base)).admissible_fgen (¡Freq.huge.one_lt).le _ ¡(h.adm)

end PairSetup

/-- Evolution price P' affordable for value price P:
value price never smaller than initially, and there is a clock
with speed P' and elapsed ticks bounded by P. -/
structure Affordable (T : Hy ℝ) (P P' : Hy (ℝ → ℝ)) : Prop where
  start {t : Hy ℝ} : Ev (t ∈ Icc 0 T) → P 0 ≲[sharp] P t
  elapsed : ∃ u : Hy (ℝ → ℝ), Ev (Tick (Icc 0 T) u P') ∧
    ∀ t : Hy ℝ, Ev (t ∈ Icc 0 T) → |u t - u 0| ≲[sharp] P t

omit [Freq] in
theorem Affordable.const {T c : Hy ℝ} (hT : Ev (T ∈ Icc 0 1))
    (hc : Ev (0 ≤ c)) : Affordable T (fun _ => c) (fun _ => c) := by
  refine ⟨fun _ => .rfl, fun t => t*c, ?_, fun t ht => ?_⟩
  · filter_upwards [hc] with _ hi
    refine ⟨fun t _ => ?_, fun _ _ => hi⟩
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const c).hasDerivWithinAt
  · have h : t ≲[sharp] 1 := .of_le (ht.mono (·.1)) (filter_all _i => (¡ht).2.trans (¡hT).2)
    simp only [zero_mul, sub_zero]
    exact (h.mul_left .rfl).abs

section
variable [PairBoundsAPI] {A : Hy (ℝ → FOp 3 I I)} {t a : Hy ℝ}
  {x : Hy (FPair I I)} {c : Hy ℝ}

theorem PairBall.u (hx : PairCost sharp x c) (ha : PropBounds (prop A t a)) :
    PairCost sharp (pairU A t a x) c := by
  have hu (d : ℝ) : OBd sharp (vsob (d + 0)) (vsob d) (prop A t a) 1 := by
    simp only [add_zero]
    exact ha.sob d
  simpa only [pairU, crossOp_eq, LinearMap.comp_apply, Real.rpow_zero, one_mul] using
    (hx.rightHS hu).leftHS hu

theorem PairBd.u [Later] (hx : PairLittle x) (ha : PropBounds (prop A t a)) :
    PairLittle (pairU A t a x) := by
  have hu (d : ℝ) : OBd subpow (vsob (d + 0)) (vsob d) (prop A t a) 1 := by
    simp only [add_zero]
    exact (ha.sob d).mono sharp_le
  simpa only [pairU, crossOp_eq, LinearMap.comp_apply, Real.rpow_zero, one_mul] using
    (hx.rightOp hu).leftOp hu

end

namespace PairSetup

variable [Engine] [GalAPI] [EnergyAPI] [PairBoundsAPI] [Later]
  [Fintype I] {s : Hy (Sys I X)} {T : Hy ℝ} {r r' : Hy (ℝ → FSeq 3 I)}
  (h : PairSetup s T r r') {w : Hy (PairPath I)}
include h

/-- Duhamel, rapid Hilbert–Schmidt cost. -/
theorem pair_duhamel {P P' : Hy (ℝ → ℝ)}
    (hw : Ev (PairCOne N (Icc 0 T) w)) (hp : Affordable T P P')
    (h₀ : PairCost sharp (w.1 0) (P 0))
    (hs : ∀ a : Hy ℝ, Ev (a ∈ Icc 0 T) →
      PairCost sharp (w.resid (s.gen N .hard r a) a) (P' a))
    {t : Hy ℝ} (ht : Ev (t ∈ Icc 0 T)) :
    PairCost sharp (w.1 t) (P t) := by
  obtain ⟨u, hu, he⟩ := hp.elapsed
  let A : Hy (ℝ → FOp 3 I I) := s.gen N .hard r
  let y : Hy (ℝ → FPair I I) := fun a => pairU A t a (w.1 a)
  let z : Hy (ℝ → FPair I I) := fun a => pairU A t a (w.resid (A a) a)
  have hD : Ev (PathDerivOn (Icc 0 t) y z) :=
    filter_all _i => ((¡hw).transport ¡(h.hard) ¡ht).mono (Icc_subset_Icc_right (¡ht).2)
  have hut : Ev (Tick (Icc 0 t) u P') := by
    filter_upwards [ht, hu] with _ hi hu'
    have hh : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right hi.2
    exact ⟨fun a ha => (hu'.deriv _ (hh ha)).mono hh, fun a ha => hu'.nonneg _ (hh ha)⟩
  have hb (a : Hy ℝ) (ha : Ev (a ∈ Icc 0 t)) : PropBounds (prop A t a) :=
    EnergyAPI.prop_gen h.good .hard h.adm ht ha
  have hi : Ev ((0 : ℝ) ∈ Icc 0 t) := ht.mono fun g => ⟨le_rfl, g.1⟩
  have hz (a : Hy ℝ) (ha : Ev (a ∈ Icc 0 t)) : PairCost sharp (z a) (P' a) :=
    (hs a (filter_all _i => Icc_subset_Icc_right (¡ht).2 ¡ha)).u (hb a ha)
  have hdiff : PairCost sharp (y t - y 0) |u t - u 0| := by
    intro d e
    exact RBall.meanClock hD (.of_forall isPreconnected_Icc) hi
      (ht.mono fun g => ⟨g.1, le_rfl⟩) hut (fun a ha => hz a ha d e)
  have hy : PairCost sharp (y 0) (P t) :=
    (h₀.u (hb _ hi)).trans (hp.start ht)
  simpa only [sub_add_cancel, y, pairU_self, LinearMap.id_apply] using
    (hdiff.trans (he _ ht)).add hy

/-- Duhamel, operator comparison. -/
theorem pair_op_duhamel
    (hw : Ev (PairCOne N (Icc 0 T) w))
    (h₀ : PairLittle (w.1 0))
    (hs : ∀ a : Hy ℝ, Ev (a ∈ Icc 0 T) → PairLittle (w.resid (s.gen N .hard r a) a))
    {t : Hy ℝ} (ht : Ev (t ∈ Icc 0 T)) :
    PairLittle (w.1 t) := by
  let A : Hy (ℝ → FOp 3 I I) := s.gen N .hard r
  let y : Hy (ℝ → FPair I I) := fun a => pairU A t a (w.1 a)
  let z : Hy (ℝ → FPair I I) := fun a => pairU A t a (w.resid (A a) a)
  have hD : Ev (OpDerivOn (Icc 0 t) (fun a => asOp (y a)) (fun a => asOp (z a))) :=
    filter_all _i => ((¡hw).transportOp ¡(h.hard) ¡ht).mono (Icc_subset_Icc_right (¡ht).2)
  have hb (a : Hy ℝ) (ha : Ev (a ∈ Icc 0 t)) : PropBounds (prop A t a) :=
    EnergyAPI.prop_gen h.good .hard h.adm ht ha
  have hi : Ev ((0 : ℝ) ∈ Icc 0 t) := ht.mono fun g => ⟨le_rfl, g.1⟩
  have hz (a : Hy ℝ) (ha : Ev (a ∈ Icc 0 t)) : PairLittle (z a) :=
    (hs a (filter_all _i => Icc_subset_Icc_right (¡ht).2 ¡ha)).u (hb a ha)
  have hdiff : PairLittle (y t - y 0) := by
    intro d e
    simp only [map_sub]
    refine (RBd.mean hD (.of_forall isPreconnected_Icc) hi
      (ht.mono fun g => ⟨g.1, le_rfl⟩) (fun a ha => hz a ha d e)).trans ?_
    have hc : t ≲ₛ 1 := .of_le (ht.mono (·.1)) ((h.unit ht).mono (·.2))
    simpa only [sub_zero] using
      (Budget.Bound.refl (N ^ (d + e) * 1)).mul_right hc.abs
  have hy : PairLittle (y 0) := h₀.u (hb _ hi)
  simpa only [sub_add_cancel, y, pairU_self, LinearMap.id_apply] using hdiff.add hy

end PairSetup

/-! ## Discount envelopes -/

structure PairDiscount (T : Hy ℝ) (r r' : Hy (ℝ → FSeq 3 I)) (P P' : Hy (ℝ → ℝ)) : Prop
    extends Affordable T P P' where
  shape {t : Hy ℝ} : Ev (t ∈ Icc 0 T) → shapeCost N (r t) ≲[sharp] P t
  evo {t : Hy ℝ} : Ev (t ∈ Icc 0 T) → evoCost N (r t) (r' t) ≲[sharp] P' t

theorem inv_shapeCost (u : Hy (FSeq 3 I)) : N⁻¹ ≲[sharp] shapeCost N u :=
  .of_le (Freq.huge.pos.mono fun g => (inv_pos.mpr g).le)
    (.of_forall (le_add_of_nonneg_right (wnorm_nonneg ..)))

namespace PairDiscount

variable {T : Hy ℝ} {r r' : Hy (ℝ → FSeq 3 I)}

theorem inv {P P' : Hy (ℝ → ℝ)} (h : PairDiscount T r r' P P')
    {t : Hy ℝ} (ht : Ev (t ∈ Icc 0 T)) : N⁻¹ ≲[sharp] P t :=
  (inv_shapeCost _).trans (h.shape ht)

/-- Convert the assumptions of a discounted raw bill. -/
theorem exp {k B : Hy ℝ} (hk : Ev (1 ≤ k)) (hB : Ev (1 ≤ B))
    (hr : Ev (∀ t ∈ Icc 0 T, N * wnorm 1 (r t) ≤ B * Real.exp (k*t)))
    (hr' : Ev (∀ t ∈ Icc 0 T, N * wnorm (vsob (-1)) (r' t) ≤ k * (B * Real.exp (k*t)))) :
    PairDiscount T r r'
      (fun t => B * Real.exp (k*t) / N) (fun t => k * (B * Real.exp (k*t) / N)) := by
  let P : Hy (ℝ → ℝ) := fun t => B * Real.exp (k*t) / N
  have hk' : Ev (0 ≤ k) := hk.mono (zero_le_one.trans ·)
  have hB' : Ev (0 ≤ B) := hB.mono (zero_le_one.trans ·)
  have pos (t : Hy ℝ) : Ev (0 ≤ P t) :=
    filter_all _i => div_nonneg (mul_nonneg ¡hB' (Real.exp_pos _).le) (¡Freq.huge.pos).le
  have pm {t : Hy ℝ} (ht : Ev (t ∈ Icc 0 T)) : P 0 ≲[sharp] P t :=
    .of_le (pos 0) (filter_all _i => div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (¡ht).1 ¡hk')) ¡hB') (¡Freq.huge.pos).le)
  have h0 : N⁻¹ ≲[sharp] P 0 := by
    simp only [P, mul_zero, Real.exp_zero, mul_one, div_eq_mul_inv]
    exact .of_le (Freq.huge.pos.mono fun g => (inv_pos.mpr g).le)
      (filter_all _i => le_mul_of_one_le_left (inv_pos.mpr ¡Freq.huge.pos).le ¡hB)
  have sh {t : Hy ℝ} (ht : Ev (t ∈ Icc 0 T)) : shapeCost N (r t) ≲[sharp] P t :=
    (h0.trans (pm ht)).add (.of_le (.of_forall (wnorm_nonneg ..))
      (filter_all _i => (le_div_iff₀' ¡Freq.huge.pos).mpr ((¡hr) _ ¡ht)))
  refine ⟨⟨pm, P, ?_, fun _ ht => (Budget.Bound.rfl.sub (pm ht)).abs⟩, sh, ?_⟩
  · filter_upwards [hk', hB', Freq.huge.pos] with _ hi hb hn
    refine ⟨fun t _ => ?_, fun _ _ => by positivity⟩
    rw [← mul_div_assoc, ← mul_assoc, mul_comm k, mul_assoc, mul_comm k]
    simpa only [mul_one] using
      ((((hasDerivAt_id' t).const_mul k).exp.const_mul B).div_const N).hasDerivWithinAt
  · intro t ht
    have hkP : P t ≲[sharp] k * P t :=
      .of_le (pos _) (filter_all _i => le_mul_of_one_le_left ¡(pos t) ¡hk)
    refine ((sh ht).trans hkP).add (.of_le (.of_forall (wnorm_nonneg ..)) ?_)
    simp only [P, ← mul_div_assoc]
    exact filter_all _i => (le_div_iff₀' ¡Freq.huge.pos).mpr ((¡hr') _ ¡ht)

theorem const {C : Hy ℝ} (hT : Ev (T ∈ Icc 0 1))
    (hn : Ev (0 ≤ C)) (hC : N⁻¹ ≲[sharp] C)
    (hr : ∀ t : Hy ℝ, Ev (t ∈ Icc 0 T) → OBall sharp 1 (r t) C)
    (hr' : ∀ t : Hy ℝ, Ev (t ∈ Icc 0 T) → OBall sharp (vsob (-1)) (r' t) C) :
    PairDiscount T r r' (fun _ => C) (fun _ => C) :=
  ⟨.const hT hn, fun ht => hC.add (hr _ ht).norm,
    fun ht => (hC.add (hr _ ht).norm).add (hr' _ ht).norm⟩

end PairDiscount

/-- Constant tight discount. -/
abbrev TightBill (T : Hy ℝ) (r r' : Hy (ℝ → FSeq 3 I)) :=
  PairDiscount T r r' (fun _ => N⁻¹) (fun _ => N⁻¹)

theorem PairSetup.fallback [Engine] [Later] [Fintype I]
    {s : Hy (Sys I X)} {T : Hy ℝ} {r r' : Hy (ℝ → FSeq 3 I)}
    (h : PairSetup s T r r') :
    PairDiscount T r r' (fun _ => radius N^2 / N) (fun _ => radius N^2 / N) := by
  apply PairDiscount.const h.time
  · exact Freq.huge.pos.mono fun g => by positivity
  · fgrow [radius_huge.one_lt]
  · intro t ht
    have hb : OBall sharp (vsob 0.505) (r t) (radius N / N) := insInput_of h.adm ht
    rw [← vsob_zero]
    exact (hb.vsob_weak (by norm_num)).trans (by fgrow [radius_huge.one_lt])
  · intro t ht
    have hb : OBall sharp (vsob (-0.495)) (r' t) (radius N^2 / N) :=
      .of_ball (filter_all _i => (¡(h.hist)).bound' ¡ht)
    exact hb.vsob_weak (by norm_num)

end

/-! ## Pairing paths -/

section Pairs
variable {K : Type}

structure ColCOne (n T : ℝ) (A A' : ColPath I K) : Prop where
  deriv (k : K) : PathDerivOn (Icc 0 T) (fun t => A t k) (fun t => A' t k)
  cap (t : ℝ) : t ∈ Icc 0 T → ∀ k, Capped n (A t k)
  deriv_good : ColPath.Good n T A'

variable {A A' B B' : ColPath I K} {n T : ℝ}

theorem ColCOne.good (h : ColCOne n T A A') : ColPath.Good n T A :=
  ⟨fun k => (h.deriv k).continuousOn, h.cap⟩

variable [Fintype K]

theorem ColPath.Good.cont_pairing (ha : ColPath.Good n T A) (hb : ColPath.Good n T B) :
    ContinuousOn (fun t => pairing n (A t) (B t)) (Icc 0 T) := by
  simp only [pairing_def]
  apply ContinuousOn.const_smul (g := fun t => ∑ k, outer (A t k) (B t k)) _ ((n^3 : ℝ) : ℂ)
  apply continuousOn_finsetSum
  exact fun k _ => continuousOn_pi.mpr fun (i, j) =>
    (continuousOn_pi.mp (ha.cont k) i).mul (continuousOn_pi.mp (hb.cont k) j)

/-- Pairing path. -/
def paired (n : ℝ) (A A' B B' : ColPath I K) : PairPath I :=
  ⟨fun t => pairing n (A t) (B t),
    fun t => pairing n (A' t) (B t) + pairing n (A t) (B' t)⟩

theorem ColCOne.pairedPath (ha : ColCOne n T A A') (hb : ColCOne n T B B') :
    PairCOne n (Icc 0 T) (paired n A A' B B') where
  deriv := by
    intro i t ht
    simp only [paired, pairing_def, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
      outer_apply, smul_eq_mul, ← mul_add, ← Finset.sum_add_distrib]
    exact (HasDerivWithinAt.fun_sum (fun k _ =>
      (ha.deriv k _ _ ht).fun_mul (hb.deriv k _ _ ht))).const_mul _
  cont' := (ha.deriv_good.cont_pairing hb.good).add (ha.good.cont_pairing hb.deriv_good)
  cap t ht := supported_pairing n (ha.cap t ht) (hb.cap t ht)
  cap' t ht := (supported_pairing n (ha.deriv_good.cap t ht) (hb.cap t ht)).add
    (supported_pairing n (ha.cap t ht) (hb.deriv_good.cap t ht))

theorem resid_paired (n : ℝ) (A A' B B' : ColPath I K) (L : FOp 3 I I) (t : ℝ) :
    (paired n A A' B B').resid L t =
      pairing n (A' t - fun k => L (A t k)) (B t) +
      pairing n (A t) (B' t - fun k => L (B t k)) := by
  simp only [PairPath.resid, paired, lyap_apply, onFst_pairing, onSnd_pairing,
    map_sub, LinearMap.sub_apply]
  exact add_sub_add_comm ..

end Pairs

/-! ## Column pairs in the packet -/

namespace Sys

variable {K : Type} (s : Sys I X) (n : ℝ) (r : ℝ → FSeq 3 I)

/-- Wave derivative. -/
def colA (A : ColPath I K) : ColPath I K :=
  fun t k => s.gen n .hard r t (A t k)

/-- Insertion column derivative. -/
def colB (A : ColPath I K) (z : ℝ → FSeq 3 I) (B h : ColPath I K) : ColPath I K :=
  fun t k => s.gen n .hard r t (B t k) +
    ((2 : ℂ) • s.q n t (A t k) (z t) + h t k)

/-- Long column derivative. -/
def colY (Y g : ColPath I K) : ColPath I K :=
  fun t k => s.gen n .soft r t (Y t k) + g t k

variable [Fintype K]

/-- Covariance pair path. -/
def wavePair (A : ColPath I K) : PairPath I :=
  paired n A (s.colA n r A) A (s.colA n r A)

/-- Insertion cross covariance pair path. -/
def insertPair (A : ColPath I K) (z : ℝ → FSeq 3 I) (B h : ColPath I K) : PairPath I :=
  paired n A (s.colA n r A) B (s.colB n r A z B h) +
  paired n B (s.colB n r A z B h) A (s.colA n r A)

/-- Pair with long column. -/
def longPair (A Y g : ColPath I K) : PairPath I :=
  paired n A (s.colA n r A) Y (s.colY n r Y g)

theorem wavePair_val (A : ColPath I K) (t : ℝ) :
    (s.wavePair n r A).1 t = cov n (A t) := rfl

theorem insertPair_val (A : ColPath I K) (z : ℝ → FSeq 3 I) (B h : ColPath I K) (t : ℝ) :
    (s.insertPair n r A z B h).1 t = crossCov n (A t) (B t) := rfl

theorem longPair_val (A Y g : ColPath I K) (t : ℝ) :
    (s.longPair n r A Y g).1 t = pairing n (A t) (Y t) := rfl

theorem wavePair_resid (A : ColPath I K) (t : ℝ) :
    (s.wavePair n r A).resid (s.gen n .hard r t) t = 0 := by
  rw [wavePair, resid_paired]
  unfold colA
  rw [sub_self, map_zero, map_zero, LinearMap.zero_apply, add_zero]

theorem insertPair_resid (A : ColPath I K) (z : ℝ → FSeq 3 I) (B h : ColPath I K) (t : ℝ) :
    (s.insertPair n r A z B h).resid (s.gen n .hard r t) t =
      lyap ((2 : ℂ) • s.q n t (z t)) (cov n (A t)) + crossCov n (A t) (h t) := by
  have eq : s.colB n r A z B h t - (fun k => s.gen n .hard r t (B t k)) =
      (fun k => ((2 : ℂ) • s.q n t (z t)) (A t k)) + h t := by
    funext k
    rw [Pi.sub_apply, colB, add_sub_cancel_left, q_comm]
    rfl
  rw [insertPair, PairPath.resid_add, resid_paired, resid_paired, eq]
  unfold colA
  simp only [sub_self, map_zero, LinearMap.zero_apply, zero_add, add_zero, map_add,
    LinearMap.add_apply, lyap_apply, cov, crossCov, onFst_pairing, onSnd_pairing]
  rw [add_add_add_comm, add_comm (pairing n (A t) _)]

theorem longPair_resid (A Y g : ColPath I K) (t : ℝ) :
    (s.longPair n r A Y g).resid (s.lin n t) t =
      onFst (Port I) (s.ins n .hard t (r t)) (pairing n (A t) (Y t)) +
      (onSnd (Port I) (s.ins n .soft t (r t)) (pairing n (A t) (Y t)) +
        pairing n (A t) (g t)) := by
  have ha : s.colA n r A t - (fun k => s.lin n t (A t k)) =
      (fun k => s.ins n .hard t (r t) (A t k)) := by
    funext k
    rw [Pi.sub_apply, colA, gen_apply, add_sub_cancel_left]
  have hy : s.colY n r Y g t - (fun k => s.lin n t (Y t k)) =
      (fun k => s.ins n .soft t (r t) (Y t k)) + g t := by
    funext k
    rw [Pi.sub_apply, colY, gen_apply, add_assoc, add_sub_cancel_left]
    rfl
  rw [longPair, resid_paired, ha, hy, map_add, onFst_pairing, onSnd_pairing]

end Sys

variable [Freq]

section
variable {K : Hy Type} {s : Hy (Sys I X)}
  {T : Hy ℝ} {r r' : Hy (ℝ → FSeq 3 I)} {A : Family (ColPath I K)}

section
variable [Engine] [Fintype I] [GalAPI] (hp : PairSetup s T r r')
  {z z' : Hy (ℝ → FSeq 3 I)} {B h Y g V₁ : Family (ColPath I K)}
include hp

theorem WaveRuns.cols (ha : WaveRuns s T r A) :
    Ev (ColCOne N T A (s.colA N r A)) := by
  filter_upwards [Freq.huge.one_lt, hp.base, hp.adm, ha.deriv, ha.cap] with _ hn hs hr hd hc
  exact ⟨hd, hc, fun k => hs.gen_on _ hr.continuousOn (hd k).continuousOn,
    fun _ _ _ => s.capped_gen hn.le _ _ _ _⟩

theorem InsertRuns.cols (hb : InsertRuns s T r A z B h)
    (ha : WaveRuns s T r A) (hz : InsertLow T z z') :
    Ev (ColCOne N T B (s.colB N r A z B h)) := by
  filter_upwards [Freq.huge.one_lt, hp.base, hp.adm, hb.deriv, hb.cap,
    hb.force, ha.deriv, hz.deriv] with _ hn hs hr hd hc hf ha' hz'
  refine ⟨hd, hc, fun k => (hs.gen_on _ hr.continuousOn (hd k).continuousOn).add
    (((hs.q_on continuousOn_id (ha' k).continuousOn hz'.continuousOn).const_smul (2 : ℂ)).add
      (hf.cont k)), fun t ht k => ?_⟩
  exact (s.capped_gen hn.le _ _ _ _).add (((s.capped_q hn.le _ _ _).smul _).add (hf.cap _ ht k))

theorem LongRuns.cols (hv : LongRuns s T r V₁ Y g) :
    Ev (ColCOne N T Y (s.colY N r Y g)) := by
  filter_upwards [Freq.huge.one_lt, hp.base, hp.adm, hv.deriv, hv.cap, hv.force]
    with _ hn hs hr hd hc hf
  exact ⟨hd, hc, fun k => (hs.gen_on _ hr.continuousOn (hd k).continuousOn).add (hf.cont k),
    fun t ht k => (s.capped_gen hn.le _ _ _ _).add (hf.cap _ ht k)⟩

variable [∀ [UIdx], Fintype K]

theorem WaveRuns.pairPath (ha : WaveRuns s T r A) :
    Ev (PairCOne N (Icc 0 T) (s.wavePair N r A)) :=
  (ha.cols hp).mono fun g => g.pairedPath g

theorem InsertRuns.pairPath (hb : InsertRuns s T r A z B h)
    (ha : WaveRuns s T r A) (hz : InsertLow T z z') :
    Ev (PairCOne N (Icc 0 T) (s.insertPair N r A z B h)) :=
  ((ha.cols hp).and (hb.cols hp ha hz)).mono fun ⟨h₁, h₂⟩ =>
    (h₁.pairedPath h₂).add (h₂.pairedPath h₁)

theorem LongRuns.pairPath (hv : LongRuns s T r V₁ Y g) (ha : WaveRuns s T r A) :
    Ev (PairCOne N (Icc 0 T) (s.longPair N r A Y g)) :=
  ((ha.cols hp).and (hv.cols hp)).mono fun ⟨h₁, h₂⟩ => h₁.pairedPath h₂

end

attribute [irreducible] Sys.wavePair Sys.insertPair Sys.longPair

/-! ## Covariance error -/

/-- A rapid pair error transported within its price. Also records
a linear transport bound if feedback is tight. -/
structure RapidError (s : Hy (Sys I X)) (T : Hy ℝ)
    (r r' : Hy (ℝ → FSeq 3 I)) (x : Hy (PairPath I)) : Prop where
  path : Ev (PairCOne N (Icc 0 T) x)
  raw {P P' : Hy (ℝ → ℝ)} : PairDiscount T r r' P P' →
    ∀ t : Hy ℝ, Ev (t ∈ Icc 0 T) → PairCost sharp (x.1 t) (P t)
  resp : TightBill T r r' → ∀ t : Hy ℝ, Ev (t ∈ Icc 0 T) →
    PairCost sharp (x.resid (s.lin N t) t) (radius N / N)

variable [Engine] [Fintype I] [Later] [GalAPI] [EnergyAPI] [PairBoundsAPI]

theorem PairSetup.rapid_error (hp : PairSetup s T r r')
    {x : Hy (PairPath I)} (hx : Ev (PairCOne N (Icc 0 T) x))
    (hi : PairCost sharp (x.1 0) (shapeCost N (r 0)))
    (hs : ∀ t : Hy ℝ, Ev (t ∈ Icc 0 T) →
      PairCost sharp (x.resid (s.gen N .hard r t) t) (evoCost N (r t) (r' t))) :
    RapidError s T r r' x := by
  have raw {P P' : Hy (ℝ → ℝ)} (hd : PairDiscount T r r' P P')
      (t : Hy ℝ) (ht : Ev (t ∈ Icc 0 T)) : PairCost sharp (x.1 t) (P t) :=
    hp.pair_duhamel hx hd.toAffordable (hi.trans (hd.shape hp.init))
      (fun t ht => (hs t ht).trans (hd.evo ht)) ht
  refine ⟨hx, raw, fun hd t ht => ?_⟩
  have he := ((hs _ ht).trans (hd.evo ht)).trans (D := radius N / N) (by fgrow [radius_huge.one_lt])
  have hc : PairCost sharp (x.1 t) N⁻¹ := raw hd t ht
  have hi := EnergyAPI.ins_sob hp.good .hard t (insInput_of hp.adm ht)
  have hm : PairCost sharp (lyap (s.ins N .hard t (r t)) (x.1 t)) (radius N / N) := by
    simp only [lyap_apply]
    exact ((hc.leftHS hi).add (hc.rightHS hi)).trans (by fgrow [Freq.huge.pos])
  simpa only [PairPath.resid, Sys.gen, map_add, LinearMap.add_apply,
    ← sub_sub, sub_add_cancel] using he.add hm

variable [∀ [UIdx], Fintype K]

/-- Information to retain about the wave covariance.

In stress estimates we can replace the covariance by x, at the cost
of an explicit error at positive regularity (including the background
source). Here x is transported within price. We retain also the
comparison with target for use with insertion sources, cubic estimates,
and later output.
-/
structure WaveComparison (s : Hy (Sys I X)) (q : Hy (Spectrum I)) (T : Hy ℝ)
    (r r' : Hy (ℝ → FSeq 3 I)) (A : Family (ColPath I K))
    (x : Hy (PairPath I)) : Prop extends RapidError s T r r' x where
  stress {t : Hy ℝ} : Ev (t ∈ Icc 0 T) →
    OBall sharp (vsob 0.9)
      (s.src N t + imprint N (s.q N t) (cov N (A t) - x.1 t)) (shapeCost N (r t))
  close {t : Hy ℝ} : Ev (t ∈ Icc 0 T) → CloseCov (qsum q t) (A t)
  soft {t : Hy ℝ} : Ev (t ∈ Icc 0 T) →
    PairCost subpow (cov N (A t) - target N (qsum q t)) N⁻¹

theorem WaveRuns.comparison [Spectral] [NaturalAPI] [TargetStressAPI] {q : Hy (Spectrum I)}
    (ha : WaveRuns s T r A) (hp : PairSetup s T r r') (hq : Model s q)
    (hi : Match (qsum q 0) (A 0)) :
    ∃ x : Hy (PairPath I), WaveComparison s q T r r' A x := by
  obtain ⟨c, hc, hnat⟩ := NaturalAPI.covariance hp.good hq hp.hist
  let x : Hy (PairPath I) := s.wavePair N r A - c
  have hx : Ev (PairCOne N (Icc 0 T) x) :=
    filter_all _i => (¡(ha.pairPath hp)).sub ¡hc
  have hv (t : Hy ℝ) :
      Ev (x.1 t + (c.1 t - target N (qsum q t)) = cov N (A t) - target N (qsum q t)) :=
    .of_forall (by intro; simp only [x, Prod.fst_sub, Pi.sub_apply, Sys.wavePair_val,
      ← add_sub_assoc, sub_add_cancel])
  have hv₀ := (hv 0).mono fun g => (eq_sub_of_add_eq g).symm
  have hr (t : Hy ℝ) : Ev (-c.resid (s.gen N .hard r t) t = x.resid (s.gen N .hard r t) t) :=
    .of_forall (by intro; simp only [x, PairPath.resid_sub, Sys.wavePair_resid, zero_sub])
  have h₀ := hnat 0 hp.init
  have he := hp.rapid_error hx (((hi.cost.trans (inv_shapeCost _)).sub h₀.close).congr hv₀)
    (fun t ht => (hnat _ ht).evo.neg.congr (hr t))
  refine ⟨x, he, ?_, ?_, ?_⟩
  · intro t ht
    have h := TargetStressAPI.estimate hp.good hq (hp.unit ht)
    refine (((h.vsob_weak (by norm_num)).trans (inv_shapeCost _)).add
      (hnat t ht).stress).congr (.of_forall ?_)
    intro
    simp only [x, Prod.fst_sub, Pi.sub_apply, Sys.wavePair_val, sub_sub_cancel,
      add_assoc, ← map_add, add_sub_cancel]
  · intro t ht
    have hm := hp.pair_op_duhamel hx ((hi.close.sub h₀.little).congr hv₀)
      (fun t ht => (hnat _ ht).evoLittle.neg.congr (hr t)) ht
    exact (hm.add (hnat t ht).little).congr (hv t)
  · intro t ht
    have hd := hp.fallback
    have hdiff := ((he.raw hd _ ht).add ((hnat t ht).close.trans (hd.shape ht))).congr (hv t)
    exact (hdiff.mono sharp_le).trans (by fgrow [radius_soft])

end

/-! ## Force from an insertion field

Action on rapid pairs by `q` with a single insertion into one input
gains a fixed power. For this gain the insertion field z is low, so
the action preserves high frequency localization, and costs by **peak**
bounds on each piece of z. -/

/-- Away from the wave scale, powers of the weight buy any tame factor. -/
theorem Dyad.wpow_far {p C : Hy ℝ} (hp : Dyad p) (hf : ¬ p ≐ₛ N) (hC : Tame C) :
    ∃ d : ℝ, wt N p ^ d ≺ₛ C := by
  by_contra h
  have ht : Tiny C := by
    apply wt_tiny Freq.huge.pos hp.pos (fun e => hf ⟨e.2, e.1⟩) (A := 1) .rfl
    intro d
    simp only [one_mul]
    exact not_not.mp fun g => h ⟨d, g⟩
  exact ht.rel hC .rfl

theorem Dyad.choice_far {p C : Hy ℝ} (hp : Dyad p) (hf : ¬ p ≐ₛ N) (hC : Tame C) :
    ∃ d : ℝ, N ^ d * p ^ (-d) ≺ₛ C := by
  obtain ⟨d, hd⟩ := hp.wpow_far hf hC
  obtain ⟨s, hs⟩ := hp.choice (-d)
  simp only [neg_neg] at hs
  exact ⟨s, fun g => hd (g.trans (subpow.of_bound hs.1))⟩

/-- One input low and one at the wave scale force output at the wave scale. -/
theorem Triangle.high_out [Later] {i p o : Hy ℝ} (h : Triangle i p o)
    (hl : i ≺ₛ N) (hg : p ≐ₛ N) :
    o ≐ₛ N := by
  have hp' : 1 ≺ₛ p := by fgrow [hg, Freq.large]
  have hn := (h.snd hp').mono sharp_le
  have hlo : N ≲ₛ o := by mgrow [hg, hn, hl]
  have ho' : 1 ≺ₛ o := by fgrow [hlo, Freq.large]
  exact ⟨by mgrow [(h.out ho').mono sharp_le, hl, hg], hlo⟩

theorem modArr_of_poly {Y : Type} {u : Hy (Arr Y)} (h : OBall poly 1 u 1) :
    ModArr u := by
  intro k
  simpa only [Wt.one_apply, one_mul] using h.coord k

theorem Dyad.rpow_tame {p : Hy ℝ} (hp : Dyad p) (a : ℝ) : Tame (p ^ a) :=
  hp.tame.rpow_posBase hp.pos _

theorem n_rpow_tame (a : ℝ) : Tame (N ^ a) :=
  Freq.tame.rpow_posBase Freq.huge.pos _

namespace InsertLow

variable {i p t : Hy ℝ}

theorem ztame (hi : Dyad i) : Tame (Piece.z.size N i) :=
  (hi.rpow_tame _).mul (n_rpow_tame _)

theorem zgain (hi : Dyad i) (hl : i ≺ₛ N) (hp : Dyad p) (hg : p ≐ₛ N) :
    qCost i p * Piece.z.size N i ≲ₛ N ^ (-0.5 : ℝ) := by
  simp only [qCost, Piece.size]
  mgrow [hi.one_le, hl, hp.pos, hg, Freq.huge.pos]

variable [Fintype I] [Later]
  {s : Hy (Sys I X)} {v : Hy (FSeq 3 I)}

/-- Input at wave scale. -/
theorem aligned [VertexAPI] (hs : Raw s) (t : Hy ℝ)
    (hi : Dyad i) (hl : i ≺ₛ N) (hv : Peak subpow v (Piece.z.size N i))
    (hp : Dyad p) (hg : p ≐ₛ N) (d : ℝ) :
    OBd subpow 1 (vsob d) (s.q N t (buf 3 i v) ∘ₗ lpBand p)
      (N ^ d * N ^ (-0.5 : ℝ)) := by
  refine .of_ap_one fun u hu => ?_
  simp only [LinearMap.comp_apply]
  refine .of_dyads_soft (Freq.huge.one_lt.mono fun g => s.capped_q g.le _ _ _) ?_
  intro o ho
  have hi' := Band.buf16 (I := I) hi.one_le
  have hp' := Band.lp (I := I) hp.one_le
  by_cases hf : Triangle i p o
  · have hb := hs.q_peak t hi' hp' sharp_le hv hu
    simp only [mul_one] at hb
    refine ((hb.via_lpBand _).lpBand_up ho.one_le d).trans ?_
    exact .mul (rpow_same (hf.high_out hl hg) ho.pos Freq.huge.pos d).1 (zgain hi hl hp hg)
  · have hm := modArr_of_poly (((hv.ball).mono subpow_le_poly).trans (ztame hi).1)
    have h := hs.q_tiny t hi' hp' (Band.lp ho.one_le) hf hm
      (modArr_of_poly (hu.mono subpow_le_poly))
    exact (h.dust_vsob (.band ho _) d).tiny_big ((n_rpow_tame _).mul (n_rpow_tame _))

/-- For arbitrary input scale there is some Sobolev exponent on the input
that pays at wave prices. -/
theorem band_d [VertexAPI] (hs : Raw s) (t : Hy ℝ)
    (hi : Dyad i) (hl : i ≺ₛ N) (hv : Peak subpow v (Piece.z.size N i))
    (hp : Dyad p) (d : ℝ) :
    ∃ d' : ℝ, OBd subpow (vsob d') (vsob d) (s.q N t (buf 3 i v) ∘ₗ lpBand p)
      (N ^ d * N ^ (-0.5 : ℝ) / N ^ d') := by
  by_cases hg : p ≐ₛ N
  · exact ⟨0, by simpa only [vsob_zero, Real.rpow_zero, div_one]
      using aligned hs t hi hl hv hp hg d⟩
  let L : Hy ℝ := (3*N^2) ^ max (d - 0) 0
  have hL : Tame L :=
    Tame.rpow_posBase (by fgrow [Freq.tame]) (Freq.huge.pos.mono fun g => by positivity) _
  have hc : Tame (qCost i p) := by
    unfold qCost
    mgrow [hi.tame, hp.tame]
  have hC := ((n_rpow_tame d).mul (n_rpow_tame (-0.5))).div (hL.mul (hc.mul (ztame hi)))
  obtain ⟨d', hd⟩ := hp.choice_far hg hC
  refine ⟨d', .of_ap_one fun u hu => ?_⟩
  have hb := hs.q_peak t (Band.buf16 hi.one_le) (Band.buf16 hp.one_le) sharp_le hv
    (hu.lpBand_down hp.one_le)
  simp only [mul_one, ← vsob_zero] at hb
  have hb' := hb.fball_shift_max
    (Freq.huge.one_lt.mono fun g => s.capped_q g.le _ _ _) d
  simp only [LinearMap.comp_apply]
  refine (hb'.congr ?_).trans ?_
  · exact hp.one_le.mono fun g => congrArg _ (buf_eq (by norm_num) g (supported_lpBand g _))
  · dsimp [L] at hd
    fgrow [hd, (n_rpow_tame d').nz]

omit [Freq] [Fintype I] [Later] in
theorem lp_sum_eqOn {n : ℝ} (hn : 1 ≤ n) (u : FSeq 3 I) :
    EqOn (∑ p ∈ dyads n, lpBand p u) u (cap n) := by
  intro i hi
  have h := congrFun (sum_dyads_lpBand hn (supported_projOp _ u)) i
  simpa only [Finset.sum_apply, lpBand_apply, projOp_eqOn hi] using h

omit [Freq] [Fintype I] [Later] in
theorem lp_sum_q {n : ℝ} (hn : 1 ≤ n) (s : Sys I X) (t : ℝ) (v : FSeq 3 I) :
    (∑ p ∈ dyads n, s.q n t v ∘ₗ lpBand p) = s.q n t v := by
  refine LinearMap.ext fun u => ?_
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, ← map_sum]
  exact (s.inSupp_q hn _ _).read (lp_sum_eqOn hn u)

omit [Freq] [Fintype I] [Later] in
theorem q_lp_sum {n : ℝ} (hn : 1 ≤ n) (s : Sys I X) (t : ℝ) (v : FSeq 3 I) :
    (∑ i ∈ dyads n, s.q n t (lpBand i v)) = s.q n t v := by
  rw [← map_sum]
  refine LinearMap.ext fun u => ?_
  rw [Sys.q_comm, Sys.q_comm _ _ _ v]
  exact (s.inSupp_q hn _ _).read (lp_sum_eqOn hn v)

variable [VertexAPI] {C : Hy ℝ} {y : Hy (FPair I I)}

theorem wave_pay (hs : Raw s) (t : Hy ℝ)
    (hi : Dyad i) (hl : i ≺ₛ N) (hv : Peak subpow v (Piece.z.size N i))
    (hy : PairCost subpow y C) :
    PairCost subpow (onFst (Port I) (s.q N t (buf 3 i v)) y)
      (N ^ (-0.5 : ℝ) * C) := by
  intro d e
  refine (RBall.sum_dyads_soft
    (f := fun p => onFst (Port I) (s.q N t (buf 3 i v) ∘ₗ lpBand p) y) ?_).congr ?_
  · intro p hp
    obtain ⟨d', hd'⟩ := band_d hs t hi hl hv hp d
    refine ((hd'.onFst (vsob e)).ap (hy d' e)).trans ?_
    exact .of_ev_eq (Freq.huge.pos.mono fun g => by
      rw [Real.rpow_add g, Real.rpow_add g]
      field_simp)
  · exact Freq.huge.one_lt.mono fun g => by
      rw [← LinearMap.sum_apply, ← map_sum, lp_sum_q g.le]

variable {T : Hy ℝ} {z z' : Hy (ℝ → FSeq 3 I)}

omit [Fintype I] [Later] [VertexAPI] in
theorem high_zero (h : InsertLow T z z') (ht : Ev (t ∈ Icc 0 T)) (hi : Dyad i)
    (hh : N ≲ₛ i) :
    Ev (lpBand i (z t) = 0) := by
  have hcut : Ev (3 * N ^ (0.97 : ℝ) < i / 3) := by
    fgrow [Freq.large, Freq.huge.pos, hi.pos, hh]
  filter_upwards [ht, hi.one_le, h.supp, hcut] with _ ht' hi' hs hc
  have e : EqOn (z t) 0 (ann 3 i) :=
    fun k hk => hs _ ht' k fun g => (hc.trans_le hk.1).not_ge g
  rw [(inSupp_lpBand hi').read e, map_zero]

theorem q_left (h : InsertLow T z z') (hs : Raw s) (ht : Ev (t ∈ Icc 0 T))
    (hy : PairCost subpow y C) :
    PairCost subpow (onFst (Port I) (s.q N t (z t)) y) (N ^ (-0.5 : ℝ) * C) := by
  intro d e
  refine (RBall.sum_dyads_soft
    (f := fun i => onFst (Port I) (s.q N t (lpBand i (z t))) y) ?_).congr ?_
  · intro i hi
    by_cases hh : N ≲ₛ i
    · exact RBall.zero.congr ((h.high_zero ht hi hh).mono fun g => by
        rw [g, map_zero, map_zero, LinearMap.zero_apply])
    · exact (wave_pay hs t hi hh (h.peak ht hi) hy d e).congr
        (hi.one_le.mono fun g => by rw [buf_eq (by norm_num) g (supported_lpBand g _)])
  · exact Freq.huge.one_lt.mono fun g => by
      rw [← LinearMap.sum_apply, ← map_sum, q_lp_sum g.le]

/-- Application to pair transport. -/
theorem q_sharp [PairBoundsAPI] (h : InsertLow T z z') (hs : Raw s)
    (ht : Ev (t ∈ Icc 0 T)) (hy : PairCost subpow y N⁻¹) :
    PairCost sharp (lyap ((2 : ℂ) • s.q N t (z t)) y) N⁻¹ := by
  have hr : PairCost subpow (onSnd (Port I) (s.q N t (z t)) y) (N ^ (-0.5 : ℝ) * N⁻¹) :=
    (h.q_left hs ht hy.swapHS).swapHS
  have hv := (h.q_left hs ht hy).add hr
  simp only [two_smul, map_add, LinearMap.add_apply]
  suffices hs' : PairCost sharp (lyap (s.q N t (z t)) y) N⁻¹ from hs'.add hs'
  intro d e
  simp only [lyap_apply]
  obtain ⟨r, hb, hc⟩ := hv d e
  exact ⟨r, hb, by fgrow [hc, Freq.large, Freq.huge.pos]⟩

end InsertLow

/-! ## Insertion error -/

theorem inv_evoCost (u v : Hy (FSeq 3 I)) : N⁻¹ ≲[sharp] evoCost N u v := by
  apply Budget.Bound.of_le (Freq.huge.pos.mono fun g => (inv_pos.mpr g).le)
  exact .of_forall ((le_add_of_nonneg_right (wnorm_nonneg ..)).trans
    (le_add_of_nonneg_right (wnorm_nonneg ..)))

variable [Engine] [Spectral] [Fintype I] [Later] [GalAPI] [EnergyAPI] [PairBoundsAPI] [NaturalAPI]
  [VertexAPI] [RawAPI] [PairingAPI]
  {K : Hy Type} [∀ [UIdx], Fintype K] [Testable K]
  {s : Hy (Sys I X)} {T : Hy ℝ} {r r' : Hy (ℝ → FSeq 3 I)}
  {q : Hy (Spectrum I)} {z z' : Hy (ℝ → FSeq 3 I)} {A B h : Family (ColPath I K)}

/-- Insertion analogue: stress replacement, with a transported error pair. -/
theorem InsertRuns.repair (hb : InsertRuns s T r A z B h)
    (hp : PairSetup s T r r') (hq : Model s q)
    (ha : WaveRuns s T r A) (hz : InsertLow T z z')
    (hi : InsertOK (A 0) (B 0))
    {x₀ : Hy (PairPath I)} (hw : WaveComparison s q T r r' A x₀) :
    ∃ x : Hy (PairPath I), RapidError s T r r' x ∧
      ∀ t : Hy ℝ, Ev (t ∈ Icc 0 T) →
        OBall sharp (vsob 0.9) (imprint N (s.q N t) (crossCov N (A t) (B t) - x.1 t)) N⁻¹ := by
  obtain ⟨w, hw', hn⟩ := NaturalAPI.insert hp.good hq hp.hist hz
  refine ⟨s.insertPair N r A z B h - w, hp.rapid_error ?_ ?_ ?_, ?_⟩
  · exact filter_all _i => (¡(hb.pairPath hp ha hz)).sub ¡hw'
  · simp only [Prod.fst_sub, Pi.sub_apply, Sys.insertPair_val]
    exact (hi.sub (hn 0 hp.init).size).trans (inv_shapeCost _)
  · intro t ht
    have hf := hz.q_sharp hp.good.raw ht (hw.soft ht)
    have herr := (ha.op ht).crossHS (hb.hs ht)
    simp only [one_mul] at herr
    have hsrc := ((hf.sub (hn t ht).evo).add herr).trans (inv_evoCost (r t) (r' t))
    refine hsrc.congr (.of_forall ?_)
    intro
    rw [PairPath.resid_sub, Sys.insertPair_resid, map_sub, sub_sub_sub_cancel_right,
      sub_add_eq_add_sub]
  · intro t ht
    simpa only [Prod.fst_sub, Pi.sub_apply, Sys.insertPair_val, sub_sub_cancel]
      using (hn t ht).stress

end

section
namespace PairRule

open Micro Ultra Set

variable {I : Type} {X : Indices}

/-! ## The play bound -/

/-- Tariff accommodates both raw masks and masks from division:
one qCost from the raw vertex and one to account for the division gain
having to be measured in output frequency. -/
def fare (p q : ℝ) : ℝ := qCost p q ^ 2 * bern (min p q)

open Freq (N)

section
variable [Freq]

/-- Eligible input tiles. With low output we allow excluding tiles
where the first input frequency is on the wave scale but the second
is incomparable to the first. -/
def Eligible (lo : Bool) (p q : Hy ℝ) : Prop :=
  lo = true → p ≐ₛ N → p ≐[sharp] q

/-- Dyadic play bound: test by vertices supported on eligible input
frequencies. Output of such a vertex retains the pair normalization,
so we pay with the volume N³. -/
def Play (lo : Bool) (x : Hy (FPair I I)) (C : Hy ℝ) : Prop :=
  ∀ ⦃p q : Hy ℝ⦄, Dyad p → Dyad q → Eligible lo p q →
  ∀ ⦃M : ℝ⦄, 1 ≤ M →
  ∀ ⦃V : Hy (FVertex I I I)⦄, Ev (InSupp (ann M p ×ˢ ann M q) V) →
  ∀ ⦃A : Hy ℝ⦄, OBd sharp 1 1 V (A * fare p q) →
  ∀ d e : ℝ, OBall sharp 1 (V x)
    (A * (wt N q ^ e * (wt N p ^ d * (N^3 * C))))

/-- Rapid cost on first side only; second has a fixed exponent. -/
def PairHalf (a : ℝ) (x : Hy (FPair I I)) (C : Hy ℝ) : Prop :=
  ∀ d : ℝ, OBall sharp (pairSob d a) x (bern N * N ^ (d + a) * C)

namespace Play

variable {lo : Bool} {x y : Hy (FPair I I)} {C D : Hy ℝ}

theorem trans (h : Play lo x C) (ha : C ≲[sharp] D) :
    Play lo x D :=
  fun _ _ hp hq hel _ hm _ hs _ hb d e =>
    (h hp hq hel hm hs hb d e).trans (.mul .rfl (.mul .rfl (.mul .rfl (.mul .rfl ha))))

theorem add (h : Play lo x C) (g : Play lo y C) :
    Play lo (x + y) C := by
  intro _ _ hp hq hel _ hm _ hs _ hb d e
  simp only [map_add]
  exact (h hp hq hel hm hs hb d e).add (g hp hq hel hm hs hb d e)

end Play

/-! ### Paying the tariff -/

variable {p q : Hy ℝ}

theorem fare_weight (hp : Dyad p) (hq : Dyad q) :
    fare p q ≲[sharp] bern N * (wt N p ^ 4 * wt N q ^ 4) := by
  unfold fare qCost bern wt
  mgrow [hp.pos, hq.pos, Freq.huge.pos]

omit [Freq] in
theorem split_power {x : Hy ℝ} (hx : Ev (0 < x)) (a b : ℝ) :
    Ev (x ^ (a+b) = x ^ a * x ^ b) :=
  hx.mono fun g => Real.rpow_add g a b

theorem buy (hp : Dyad p) (d : ℝ) :
    ∃ i : ℝ, N ^ i * p ^ (-i) ≲[sharp] wt N p ^ d := by
  obtain ⟨i, hi⟩ := hp.choice (-d)
  simp only [neg_neg] at hi
  exact ⟨i, sharp.of_bound hi.1⟩

theorem buy_both (hp : Dyad p) (hq : Dyad q)
    (hel : Eligible true p q) (d e j : ℝ) :
    ∃ i : ℝ, (N ^ i * p ^ (-i)) * (N ^ j * q ^ (-j))
      ≲[sharp] wt N p ^ d * wt N q ^ e := by
  by_cases h : p ≐ₛ N
  · have hpq := hel rfl h
    obtain ⟨k, hk⟩ := buy hp (d+e)
    use k-j
    have h' : N ^ ((k-j)+j) * p ^ ((-(k-j))+(-j)) ≲[sharp] wt N p ^ (d+e) := by
      simpa only [← neg_add, sub_add_cancel] using hk
    fgrow [h', split_power Freq.huge.pos (k-j) j, split_power hp.pos (-(k-j)) (-j),
      split_power hp.wpos d e, wt_rpow_same hp.pos hq.pos Freq.huge.pos hpq e,
      rpow_same hpq hp.pos hq.pos (-j)]
  · have ha := (hp.wpow d).mul (hq.wpow e)
    have hb := (n_rpow_tame j).mul (hq.rpow_tame (-j))
    obtain ⟨i, hi⟩ := hp.choice_far h (ha.div hb)
    exact ⟨i, by fgrow [hi]⟩

theorem buffer_bd (hp : Dyad p) {M : ℝ} (hm : 1 ≤ M) (a : ℝ) :
    OBd sharp (vsob a) 1 (buf (I := I) M p) (p ^ (-a)) :=
  .of_ap_one fun _ h => by simpa only [mul_one] using h.buf_down hp.one_le hm

theorem wpow_four (hp : Dyad p) (d : ℝ) :
    Ev (wt N p ^ d = wt N p ^ (d-4) * wt N p ^ 4) := by
  simpa only [sub_add_cancel, Real.rpow_ofNat] using split_power hp.wpos (d-4) 4

variable {x : Hy (FPair I I)} {C : Hy ℝ}

theorem play_of_sob (lo : Bool)
    (h : ∀ (p q : Hy ℝ), Dyad p → Dyad q → Eligible lo p q → ∀ d e : ℝ,
      ∃ i j : ℝ, OBall sharp (pairSob i j) x (bern N * N ^ (i+j) * C)
        ∧ (N ^ i * p ^ (-i)) * (N ^ j * q ^ (-j)) ≲[sharp] wt N p ^ d * wt N q ^ e) :
    Play lo x C := by
  intro p q hp hq hel M hm V hs A ha d e
  obtain ⟨i, j, hb, hprice⟩ := h p q hp hq hel (d-4) (e-4)
  have hbuf := ((buffer_bd hp hm i).crossOp (buffer_bd hq hm j)).ap hb
  simp only [Wt.one_prod_one] at hbuf
  refine ((ha.ap hbuf).congr ?_).trans ?_
  · filter_upwards [hp.one_le, hq.one_le, hs] with _ hp' hq' hs'
    exact read_buf_cross hs' hm hp' hq' _
  · mgrow [hprice, wpow_four hp d, wpow_four hq e, split_power Freq.huge.pos i j,
      fare_weight hp hq, Freq.huge.pos] unfolding [bern]

theorem play_full (lo : Bool) (h : PairCost sharp x C) :
    Play lo x C := by
  refine play_of_sob lo fun _ _ hp hq _ d e => ?_
  obtain ⟨i, hi⟩ := buy hp d
  obtain ⟨j, hj⟩ := buy hq e
  exact ⟨i, j, h i j, hi.mul hj⟩

theorem PairHalf.play {a : ℝ} (h : PairHalf a x C) :
    Play true x C := by
  refine play_of_sob true fun _ _ hp hq hel d e => ?_
  obtain ⟨i, hi⟩ := buy_both hp hq hel d e a
  exact ⟨i, a, h i, hi⟩

theorem PairHalf.mod_zero [Later] (h : PairHalf 0 x C) (hc : Tame C) : ModArr x := by
  have h₀ := h 0
  simp only [pairSob_zero, add_zero, Real.rpow_zero, mul_one] at h₀
  exact modArr_of_poly ((h₀.mono (sharp_le.trans subpow_le_poly)).trans
    ((n_rpow_tame 1.5).mul hc).1)

theorem mod_full [Later] (h : PairCost sharp x C) (hc : Tame C) : ModArr x :=
  PairHalf.mod_zero (fun i => h i _) hc

end

/-! ## Suspended volume scaling and the tiles -/

/-- Output filter. -/
def window (lo : Bool) (n : ℝ) : FOp 3 I I :=
  if lo then lpLow (n ^ (0.60 : ℝ)) else LinearMap.id

section
variable (lo : Bool) (s : Sys I X)

/-- Filtered pair stress. -/
def pulse (n t : ℝ) : FVertex I I I :=
  window lo n ∘ₗ imprint n (s.q n t)

/-- Volume-normalized tile. -/
abbrev tile (n t p q : ℝ) : FVertex I I I :=
  s.vertex n t (lpBand p) (lpBand q) (window lo n)

/-- Output band within the window. -/
abbrev slot (n o : ℝ) : FOp 3 I I :=
  lpBand o ∘ₗ window lo n

/-- Volume-normalized tile, with output localization. -/
abbrev spot (n t p q o : ℝ) : FVertex I I I :=
  s.vertex n t (lpBand p) (lpBand q) (slot lo n o)

/-- Scaling from volume-normalized to actual stresses. -/
abbrev scaleInv (n : ℝ) : ℂ := (((n ^ 3)⁻¹ : ℝ) : ℂ)

theorem spot_apply (n t p q o : ℝ) (x) :
    spot lo s n t p q o x = lpBand o (tile lo s n t p q x) := by
  unfold spot tile Sys.vertex
  rfl

theorem pulse_apply (n t : ℝ) (x) :
    pulse lo s n t x = scaleInv n • window lo n (joint (s.q n t) x) := by
  rw [pulse, imprint_def, LinearMap.comp_apply, LinearMap.smul_apply, map_smul]

theorem capped_window {n : ℝ} {u : FSeq 3 I} (hu : Capped n u) :
    Capped n (window lo n u) := by
  cases lo
  · exact hu
  · exact fun k hk => by rw [window, ite_eq_left rfl, lpLow_apply, hu k hk, mul_zero]

variable {n : ℝ} (hn : 1 ≤ n)
include hn

theorem capped_tile (t p q : ℝ) (x) : Capped n (tile lo s n t p q x) := by
  rw [tile, Sys.vertex]
  exact capped_window _ ((s.box_joint_q hn _).out.write _)

theorem tile_sum (t p q : ℝ) (x) :
    tile lo s n t p q x = ∑ o ∈ dyads n, spot lo s n t p q o x := by
  simp only [spot_apply]
  exact (sum_dyads_lpBand hn (capped_tile lo s hn t p q x)).symm

theorem partition {x : FPair I I} (hx : PairCapped n x) :
    (∑ p ∈ dyads n, ∑ q ∈ dyads n, crossOp (lpBand p) (lpBand q) x) = x := by
  simp only [crossOp_eq, LinearMap.comp_apply, ← map_sum]
  have hs : (∑ q ∈ dyads n, onSnd (Port I) (lpBand q) x) = x := by
    funext ⟨i, j⟩
    simp only [Finset.sum_apply, onSnd_apply]
    rw [← Finset.sum_apply, sum_dyads_lpBand (x := fun k => x (i, k)) hn
      (fun _ hk => hx _ fun h => hk h.2)]
  rw [hs]
  funext ⟨i, j⟩
  simp only [Finset.sum_apply, onFst_apply]
  rw [← Finset.sum_apply, sum_dyads_lpBand (x := fun k => x (k, j)) hn
    (fun _ hk => hx _ fun h => hk h.1)]

theorem pulse_sum (t : ℝ) {x : FPair I I} (hx : PairCapped n x) :
    pulse lo s n t x =
      scaleInv n • (∑ p ∈ dyads n, ∑ q ∈ dyads n, tile lo s n t p q x) := by
  simp only [pulse_apply, tile, Sys.vertex, LinearMap.comp_apply, ← map_sum, partition hn hx]

end

/-! ### Continuity -/

section
variable (lo : Bool)

theorem window_cont (n : ℝ) : Continuous (window (I := I) lo n) := by
  cases lo
  · exact continuous_id
  · exact continuous_pi fun i => continuous_const.mul (continuous_apply i)

variable [Fintype I] {s : Sys I X} {n : ℝ} (hn : 1 ≤ n) (hs : GenBase n s)
  {D : Set ℝ} {x : ℝ → FPair I I}

include hn hs

theorem pulse_cont (hx : ContinuousOn x D) :
    ContinuousOn (fun t => pulse lo s n t (x t)) D := by
  simp only [pulse_apply]
  exact ((window_cont lo n).comp_continuousOn (hs.joint_on hn continuousOn_id hx)).const_smul (scaleInv n)

end

/-! ## Frequency geometry -/

variable [Freq]

/-- Spots of interest. With low output we are only interested
if the output scale is below the wave scale. -/
structure Lit (lo : Bool) (p q o : Hy ℝ) : Prop extends Triangle p q o where
  low : lo = true → o ≺ₛ N

variable {lo : Bool} {p q o : Hy ℝ}

theorem Lit.eligible [Later] (h : Lit lo p q o) : Eligible lo p q := by
  intro hl hg
  have hh : o ≺[sharp] p :=
    fun g => h.low hl (hg.2.trans (g.mono sharp_le))
  have hp : p ≲[sharp] q := by
    mgrow [hh, h.fst (show 1 ≺ₛ p by fgrow [hg, Freq.large])]
  have hq : 1 ≺ₛ q := by fgrow [hg, Freq.large, hp.mono sharp_le]
  mgrow [hp, h.snd hq, hh]

theorem Lit.out_max (h : Lit lo p q o) (hp : Dyad p)
    (hg : p ≐ₛ N) : o ≲[sharp] max p q := by
  by_cases ho : 1 ≺ₛ o
  · exact h.out ho
  · mgrow [ho, Freq.large, hp.pos, hg]

theorem Lit.div_region [Later] (h : Lit lo p q o)
    (hp : Dyad p) (hq : Dyad q) (ho : Dyad o)
    (hg : p ≐ₛ N) (hg' : q ≐ₛ N) :
    DivRegion p q o where
  one_le_p := hp.one_le
  one_le_q := hq.one_le
  one_le_o := ho.one_le
  high_p := by fgrow [hg, Freq.large]
  high_q := by fgrow [hg', Freq.large]
  up_p := hg.1
  up_q := hg'.1
  up_o := by mgrow [(h.out_max hp hg).mono sharp_le, hg, hg']

theorem Lit.div_price (h : Lit lo p q o)
    (hp : Dyad p) (hq : Dyad q) (ho : Dyad o) (hg : p ≐ₛ N) :
    divCost p q o * bern (min p q) ≲[sharp] o⁻¹ * fare p q := by
  mgrow [h.out_max hp hg, hp.pos, hq.pos, ho.pos] unfolding [divCost, fare, qCost]

theorem raw_price (hp : Dyad p) (hq : Dyad q) :
    qCost p q * bern (min p q) ≲[sharp] 1 * fare p q := by
  mgrow [hp.pos, hq.pos] unfolding [fare, qCost]

theorem window_pass (lo : Bool) : Pass (I := I) (window lo N) := by
  cases lo
  · exact .id
  · exact .low (Freq.huge.one_lt.mono fun g => Real.one_le_rpow g.le (by norm_num))

theorem slot_band (lo : Bool) (ho : Dyad o) : Band (I := I) 16 o (slot lo N o) :=
  (Band.lp16 ho.one_le).comp (window_pass lo)

variable {s : Hy (Sys I X)} {x : Hy (FPair I I)} {C : Hy ℝ}

/-- Unlit spots pay as little as desired at any tame scale. -/
theorem spot_dark [Fintype I] (hs : Raw s) (t : Hy ℝ)
    (hp : Dyad p) (hq : Dyad q) (ho : Dyad o)
    (hd : ¬ Lit lo p q o) (hx : ModArr x) {A : Hy ℝ} (hA : Tame A) :
    OBall sharp 1 (spot lo s N t p q o x) A := by
  by_cases ht : Triangle p q o
  · have hlo : lo = true := by_contra fun g => hd ⟨ht, fun e => (g e).elim⟩
    subst lo
    have hhi : N ≲ₛ o := not_not.mp fun g => hd ⟨ht, fun _ => g⟩
    have hcut : Ev (3 * N ^ (0.60 : ℝ) < o / 3) := by
      fgrow [hhi, Freq.large, Freq.huge.pos, ho.pos]
    refine RBall.zero.congr ?_
    filter_upwards [hcut, Freq.huge.one_lt, ho.one_le] with _ hc hn ho'
    have hw : Supported (fball (3 * N ^ (0.60 : ℝ))) (tile true s N t p q x) := by
      rw [tile, Sys.vertex]
      exact supported_lpLow (Real.one_le_rpow hn.le (by norm_num)) _
    have e : EqOn (tile true s N t p q x) 0 (ann 3 o) :=
      fun k hk => hw k fun g => (hc.trans_le hk.1).not_ge g
    rw [spot_apply, (inSupp_lpBand ho').read e, map_zero]
  · have hf : spot lo s N t p q o x ≋ 0 :=
      hs.vertex_tiny t (Band.lp hp.one_le) (Band.lp hq.one_le) (slot_band lo ho) ht hx
    refine (hf.dust_l2 ?_).tiny_big hA
    simp only [spot_apply]
    exact .band ho _

/-- Tile estimate at eligible inputs. The output window can be
narrower; only the input eligibility matters for this lemma. -/
theorem Play.tile_bound (h : Play lo x C) (hs : Raw s) (t : Hy ℝ)
    (hp : Dyad p) (hq : Dyad q) (hel : Eligible lo p q) (lo' : Bool) (d e : ℝ) :
    OBall sharp 1 (tile lo' s N t p q x)
      (wt N q ^ e * (wt N p ^ d * (N^3 * C))) := by
  have hp' := Band.lp (I := I) hp.one_le
  have hq' := Band.lp (I := I) hq.one_le
  have hf := (hs.mask t hp' hq' (.full (window_pass lo'))).fwd.trans (raw_price hp hq)
  have hi : Ev (InSupp (ann 3 p ×ˢ ann 3 q) (tile lo' s N t p q)) :=
    filter_all _i => s.inSupp_vertex N t (¡(hp'.box)).inp (¡(hq'.box)).inp
  simpa only [one_mul] using h hp hq hel (by norm_num) hi hf d e

/-- Even on lit spots we can pay arbitrarily if an input is far
from the wave scale. -/
theorem Play.spot_far [Later] (h : Play lo x C) (hc : Tame C)
    (hs : Raw s) (t : Hy ℝ) (hp : Dyad p) (hq : Dyad q)
    (hl : Lit lo p q o) (hf : ¬ (p ≐ₛ N ∧ q ≐ₛ N))
    {A : Hy ℝ} (hA : Tame A) :
    OBall sharp 1 (spot lo s N t p q o x) A := by
  simp only [spot_apply]
  have hb := h.tile_bound hs t hp hq hl.eligible lo
  have ha := hA.div ((Freq.tame.pow 3).mul hc)
  by_cases he : p ≐ₛ N
  · obtain ⟨e, hg⟩ := hq.wpow_far (fun g => hf ⟨he, g⟩) ha
    exact ((hb 0 e).via_lpBand o).trans (by simp only [Real.rpow_zero]; fgrow [hg])
  · obtain ⟨d, hg⟩ := hp.wpow_far he ha
    exact ((hb d 0).via_lpBand o).trans (by simp only [Real.rpow_zero]; fgrow [hg])

/-! ## Raw rule and summation -/

/-- Weight paid per input tile. -/
def purse (n p q C : ℝ) : ℝ :=
  wt n q ^ (-1 : ℝ) * (wt n p ^ (-1 : ℝ) * (n^3 * C))

theorem tame_purse (hp : Dyad p) (hq : Dyad q) (hc : Tame C) : Tame (purse N p q C) :=
  (hq.wpow _).mul ((hp.wpow _).mul ((Freq.tame.pow _).mul hc))

variable {z : Hy (FSeq 3 I)} {w : Hy (Wt (Port I))}

/-- Sum estimates with output-scale decay. -/
theorem sum_output (f : Hy (ℝ → FSeq 3 I))
    (hs : Ev (z = ∑ o ∈ dyads N, f o))
    (h : ∀ o : Hy ℝ, Dyad o → OBall sharp w (f o) (o ^ (-0.1 : ℝ) * C)) :
    OBall sharp w z C := by
  refine (RBall.sum_dyads_wt (a := -0.1) (.of_forall zero_lt_one) (by norm_num) ?_).congr
    (hs.mono Eq.symm)
  intro o ho
  exact (h o ho).trans (by unfold wt; fgrow [ho.one_le])

theorem sum_input (f : Hy (ℝ → ℝ → FSeq 3 I))
    (hs : Ev (z = scaleInv N • ∑ p ∈ dyads N, ∑ q ∈ dyads N, f p q))
    (h : ∀ p q : Hy ℝ, Dyad p → Dyad q → OBall sharp w (f p q) (purse N p q C)) :
    OBall sharp w z C := by
  have hm : OBall sharp w (∑ p ∈ dyads N, ∑ q ∈ dyads N, f p q) (N^3 * C) :=
    .sum_dyads_wt (a := -1) Freq.huge.pos (by norm_num) fun p hp =>
      .sum_dyads_wt (a := -1) Freq.huge.pos (by norm_num) fun q hq => h p q hp hq
  refine ((hm.smul .rfl).congr (hs.mono Eq.symm)).trans ?_
  simp only [scaleInv, Complex.norm_real, Real.norm_eq_abs]
  fgrow []

theorem pulse_of_tiles (t : Hy ℝ) (hc : Ev (PairCapped N x))
    (h : ∀ p q : Hy ℝ, Dyad p → Dyad q →
      OBall sharp 1 (tile lo s N t p q x) (purse N p q C)) :
    OBall sharp 1 (pulse lo s N t x) C :=
  sum_input (fun p q => tile lo s N t p q x)
    (filter_all _i => pulse_sum lo s (¡Freq.huge.one_lt).le t ¡hc) h

theorem raw_full (lo : Bool) (hs : Raw s) (t : Hy ℝ)
    (hc : Ev (PairCapped N x)) (h : PairCost sharp x C) :
    OBall sharp 1 (pulse lo s N t x) C :=
  pulse_of_tiles t hc fun _ _ hp hq =>
    (play_full false h).tile_bound hs t hp hq (by intro g; cases g) lo _ _

theorem raw_half [Later] [Fintype I] (hs : Raw s) (t : Hy ℝ)
    (hc : Ev (PairCapped N x)) (h : PairHalf 0 x C) (hC : Tame C) :
    OBall sharp 1 (pulse true s N t x) C := by
  refine pulse_of_tiles t hc fun p q hp hq => ?_
  by_cases hel : Eligible true p q
  · exact h.play.tile_bound hs t hp hq hel true _ _
  · apply sum_output (fun o => spot true s N t p q o x)
      (Freq.huge.one_lt.mono fun g => tile_sum true s g.le t p q x)
    exact fun _ ho => spot_dark hs t hp hq ho (fun g => hel g.eligible) (h.mod_zero hC)
      ((ho.rpow_tame _).mul (tame_purse hp hq hC))

/-! ## Pair paths ready for the response estimate -/

/-- Play hypotheses for the response rule at one time (residual against
the *linear* generator). -/
structure ResponseAt (lo : Bool) (s : Hy (Sys I X)) (w : Hy (PairPath I))
    (t C : Hy ℝ) : Prop where
  mod : ModArr (w.1 t)
  value : Play lo (w.1 t) C
  resid : Play lo (w.resid (s.lin N t) t) C

/-- The pair path has paid the raw stress estimate, and is ready for
the response estimate in the case of a tight bill. -/
structure Ready (lo : Bool) (s : Hy (Sys I X)) (T : Hy ℝ)
    (r r' : Hy (ℝ → FSeq 3 I)) (w : Hy (PairPath I)) : Prop where
  path : Ev (PairCOne N (Icc 0 T) w)
  raw {P P' : Hy (ℝ → ℝ)} : PairDiscount T r r' P P' →
    ∀ t : Hy ℝ, Ev (t ∈ Icc 0 T) → OBall sharp 1 (pulse lo s N t (w.1 t)) (P t)
  resp : TightBill T r r' → ∀ t : Hy ℝ, Ev (t ∈ Icc 0 T) →
    ResponseAt lo s w t (radius N / N)

variable {T : Hy ℝ} {r r' : Hy (ℝ → FSeq 3 I)}

theorem inv_radius_price [Later] : N⁻¹ ≲[sharp] radius N / N := by
  fgrow [radius_huge.one_lt]

theorem ready_full [Later] (lo : Bool) (hs : Raw s) {f : Hy (PairPath I)}
    (h : RapidError s T r r' f) : Ready lo s T r r' f where
  path := h.path
  raw hd t ht := raw_full lo hs t (filter_all _i => (¡(h.path)).cap _ ¡ht) (h.raw hd t ht)
  resp hd t ht :=
    have hv := h.raw hd t ht
    ⟨mod_full hv Freq.tame.inv, (play_full lo hv).trans inv_radius_price,
      play_full lo (h.resp hd t ht)⟩

/-! ## Long columns

Half-rapid bounds for the pair with the wave. We'll also handle a
short error, for which we need only raw.
-/

section
variable {K : Hy Type} [∀ [UIdx], Fintype K] [Testable K]
  [PairingAPI]

theorem half_pairing {a b : Family (K → FSeq 3 I)}
    (ha : ColOpCost sharp a 1) (hb : OBall sharp 1 (Function.uncurry b) C) :
    PairHalf 0 (pairing N a b) C := by
  intro d
  refine (PairingAPI.pairingHS_single N (ha d) ?_ (D := C)).trans ?_
  · rw [vsob_zero]
    exact hb
  · simp only [mul_one, add_zero, bern]
    fgrow [Freq.huge.pos]

end

variable [Engine] [Later] [Fintype I]

theorem PairHalf.insert_left [EnergyAPI] (hx : PairHalf 0 x N⁻¹)
    (hs : Good s) (t : Hy ℝ) {v : Hy (FSeq 3 I)} (hv : InsInput v) :
    PairHalf 0 (onFst (Port I) (s.ins N .hard t v) x) (radius N / N) := by
  intro d
  refine (((EnergyAPI.ins_sob hs .hard t hv d).onFst (vsob 0)).ap (hx (d+1))).trans ?_
  simp only [add_zero]
  fgrow [Freq.huge.pos, split_power Freq.huge.pos d 1,
    show Ev (N ^ (1:ℝ) = N) from .of_forall (Real.rpow_one _)]

theorem PairHalf.insert_right [EnergyAPI] (hx : PairHalf 0 x N⁻¹)
    (hs : Good s) (t : Hy ℝ) {v : Hy (FSeq 3 I)} (hv : InsInput v) :
    PairHalf (-1) (onSnd (Port I) (s.ins N .soft t v) x) (radius N / N) := by
  have hi := EnergyAPI.ins_sob hs .soft t hv (-1)
  simp only [neg_add_cancel] at hi
  intro d
  refine ((hi.onSnd (vsob d)).ap (hx d)).trans ?_
  simp only [add_zero]
  fgrow [Freq.huge.pos, split_power Freq.huge.pos d (-1)]

variable [PairingAPI] [RawAPI]
  {K : Hy Type} [∀ [UIdx], Fintype K] [Testable K]
  {A V₁ Y g : Family (ColPath I K)}
  (hp : PairSetup s T r r') (ha : WaveRuns s T r A) (hv : LongRuns s T r V₁ Y g)
include hp ha hv

theorem ready_long [GalAPI] [EnergyAPI] :
    Ready true s T r r' (s.longPair N r A Y g) := by
  have hpath := hv.pairPath hp ha
  refine ⟨hpath, ?_, ?_⟩
  · intro _ _ hd t ht
    have hm := half_pairing (ha.op ht) (hv.long ht)
    have hc : Ev (PairCapped N ((s.longPair N r A Y g).1 t)) :=
      filter_all _i => (¡hpath).cap _ ¡ht
    simp only [Sys.longPair_val] at hc ⊢
    exact (raw_half hp.good.raw t hc hm Freq.tame.inv).trans (hd.inv ht)
  · intro _ t ht
    have hm := half_pairing (ha.op ht) (hv.long ht)
    constructor
    · simp only [Sys.longPair_val]
      exact hm.mod_zero Freq.tame.inv
    · simp only [Sys.longPair_val]
      exact hm.play.trans inv_radius_price
    · simp only [Sys.longPair_resid]
      have hi := insInput_of hp.adm ht
      exact (hm.insert_left hp.good t hi).play.add ((hm.insert_right hp.good t hi).play.add
        ((half_pairing (ha.op ht) (hv.hs ht)).play.trans inv_radius_price))

/-- Short remainder in the long column estimate, positioned at low output. -/
theorem long_short {t : Hy ℝ} (ht : Ev (t ∈ Icc 0 T)) :
    OBall sharp (vsob 0.9) (pulse true s N t (pairing N (A t) (V₁ t - Y t))) N⁻¹ := by
  have hb : OBall sharp 1 (Function.uncurry (V₁ t - Y t)) (N ^ (-1.6 : ℝ)) := by
    obtain ⟨c, hbc, hc⟩ := hv.close ht
    exact ⟨c, hbc, by fgrow [Freq.large, Freq.huge.pos, hc]⟩
  have hm := half_pairing (ha.op ht) hb
  have hc : Ev (PairCapped N (pairing N (A t) (V₁ t - Y t))) :=
    filter_all _i => supported_pairing _ ((¡(ha.cap)) _ ¡ht)
      (fun k => ((¡(hv.good)).cap t ¡ht k).sub ((¡(hv.cap)) _ ¡ht k))
  have h := raw_half hp.good.raw t hc hm (n_rpow_tame _)
  have hs : Ev (Supported (fball (3 * N ^ (0.60 : ℝ)))
      (pulse true s N t (pairing N (A t) (V₁ t - Y t)))) :=
    Freq.huge.one_lt.mono fun g => supported_lpLow (Real.one_le_rpow g.le (by norm_num)) _
  rw [← vsob_zero] at h
  refine (h.fball_shift hs (by norm_num)).trans ?_
  simp only [sub_zero]
  fgrow [Freq.huge.one_lt]

end PairRule
end

section
namespace PairRule

open Micro Ultra Set

variable {I : Type} {X : Indices}

/-! ## Splitting the sharp stress -/

/-- Stress path from a pair path. -/
def pressure (lo : Bool) (s : Sys I X) (n : ℝ) (x : PairPath I) : ℝ → FSeq 3 I :=
  fun t => pulse lo s n t (x.1 t)

/-- After removing three pairs (the last counted twice). -/
def rest (s : Sys I X) (n : ℝ) (m : ℝ → FSeq 3 I)
    (x y w : PairPath I) : ℝ → FSeq 3 I :=
  m - (pressure false s n x + pressure true s n y + (2 : ℂ) • pressure true s n w)

section
variable {K : Type} [Fintype K] (s : Sys I X)

theorem tab_capped {n : ℝ} (hn : 1 ≤ n) (t : ℝ) (r : FSeq 3 I) (A B V₁ : K → FSeq 3 I) :
    Capped n (s.tabMean n t r A B V₁) := by
  rw [Sys.tabMean]
  exact ((s.capped_src hn _).add (supported_sum fun _ _ =>
      (s.capped_q hn _ _ _).add ((s.capped_c hn _ _ _ _).smul _))).add
    (capped_window true (supported_sum fun _ _ => (s.capped_q hn _ _ _).smul _))

theorem tab_cont {n T : ℝ} (hn : 1 ≤ n) (hs : GalData s)
    {r : ℝ → FSeq 3 I} (hr : ContinuousOn r (Icc 0 T))
    {A B V₁ : ColPath I K} (ha : ColPath.Good n T A)
    (hb : ColPath.Good n T B) (hv : ColPath.Good n T V₁) :
    ContinuousOn (fun t => s.tabMean n t (r t) (A t) (B t) (V₁ t)) (Icc 0 T) := by
  have h := hs.genBase hn
  have hi := continuousOn_id (s := Icc 0 T)
  have hl := (continuous_low .hard n).comp_continuousOn hr
  simp only [Sys.tabMean]
  apply ContinuousOn.add
  · apply ContinuousOn.add
    · exact (hs.src _).continuousOn
    apply continuousOn_finsetSum
    exact fun k _ => (h.q_on hi (ha.cont k) (ha.cont k)).add
      ((h.c_on hi hl (ha.cont k) (ha.cont k)).const_smul (3 : ℂ))
  · apply (window_cont true n).comp_continuousOn
    apply continuousOn_finsetSum
    exact fun k _ =>
      (h.q_on hi (ha.cont k) ((hb.cont k).add (hv.cont k))).const_smul (2 : ℂ)

theorem tab_eq {n : ℝ} (hn : n ≠ 0) (t : ℝ) (r : FSeq 3 I)
    {A B V₁ : K → FSeq 3 I}
    (ha : ∀ k, FinSupp (A k)) (hb : ∀ k, FinSupp (B k)) (hv : ∀ k, FinSupp (V₁ k)) :
    s.tabMean n t r A B V₁ =
      s.src n t + (pulse false s n t (cov n A) +
        (3 : ℂ) • imprint n (s.c n t (low .hard n r)) (cov n A)) +
      (pulse true s n t (crossCov n A B) + (2 : ℂ) • pulse true s n t (pairing n A V₁)) := by
  have he : imprint n (s.q n t) (pairing n B A) = ∑ k, s.q n t (A k) (B k) := by
    rw [imprint_pairing hn _ hb ha]
    exact Finset.sum_congr rfl fun _ _ => Sys.q_comm ..
  rw [Sys.tabMean]
  simp only [pulse, LinearMap.comp_apply, cov, crossCov, map_add, he,
    imprint_pairing hn _ ha ha, imprint_pairing hn _ ha hb, imprint_pairing hn _ ha hv,
    smul_add, Finset.sum_add_distrib, ← Finset.smul_sum, two_smul]
  rfl

theorem regroup {G : Type} [AddCommGroup G] [Module ℂ G]
    (a b c d e f g h : G) :
    a + (b + c) + (d + (2 : ℂ) • e) - (f + g + (2 : ℂ) • h)
      = a + (b - f) + c + ((d - g) + (2 : ℂ) • (e - h)) := by
  rw [smul_sub]
  abel

theorem rest_tab [Fintype I] {n : ℝ} (hn : n ≠ 0) (t : ℝ) (r : ℝ → FSeq 3 I)
    {A B V₁ : ColPath I K} (Y g : ColPath I K)
    (ha : ∀ k, Capped n (A t k)) (hb : ∀ k, Capped n (B t k)) (hv : ∀ k, Capped n (V₁ t k))
    (x y : PairPath I) :
    rest s n (fun a => s.tabMean n a (r a) (A a) (B a) (V₁ a)) x y
        (s.longPair n r A Y g) t =
      s.src n t + pulse false s n t (cov n (A t) - x.1 t) +
      (3 : ℂ) • imprint n (s.c n t (low .hard n (r t))) (cov n (A t)) +
      (pulse true s n t (crossCov n (A t) (B t) - y.1 t) +
        (2 : ℂ) • pulse true s n t (pairing n (A t) (V₁ t - Y t))) := by
  simp only [rest, pressure, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Sys.longPair_val, map_sub]
  rw [tab_eq s hn t _ (fun k => (ha k).finSupp (finite_cap _))
    (fun k => (hb k).finSupp (finite_cap _)) (fun k => (hv k).finSupp (finite_cap _))]
  exact regroup ..

end

variable [Freq]
open Freq (N)

/-- Three pairs account for the stress modulo a cheap regular error. -/
structure Covered (s : Hy (Sys I X)) (T : Hy ℝ) (r r' m : Hy (ℝ → FSeq 3 I)) : Prop where
  cont : Ev (ContinuousOn m (Icc 0 T))
  cap : Ev (∀ t ∈ Icc 0 T, Capped N (m t))
  split : ∃ x y w : Hy (PairPath I),
    Ready false s T r r' x ∧ Ready true s T r r' y ∧ Ready true s T r r' w ∧
    ∀ t : Hy ℝ, Ev (t ∈ Icc 0 T) →
      OBall sharp (vsob 0.9) (rest s N m x y w t) (shapeCost N (r t))

omit [Freq] in
theorem ob_smul (a : ℂ) {u : Hy (FSeq 3 I)} {C : Hy ℝ}
    (h : OBall sharp (vsob 0.9) u C) :
    OBall sharp (vsob 0.9) (a • u) C := by
  simpa only [one_mul] using h.smul (a := a) (.const _)

variable [Engine] [Spectral] [Later] [Fintype I]
  [GalAPI] [EnergyAPI] [PairBoundsAPI] [NaturalAPI] [TargetStressAPI]
  [VertexAPI] [RawAPI] [PairingAPI] [CubicPairAPI]
  {K : Hy Type} [∀ [UIdx], Fintype K] [Testable K]
  {s : Hy (Sys I X)} {T : Hy ℝ} {r r' : Hy (ℝ → FSeq 3 I)}
  {q : Hy (Spectrum I)} {z z' : Hy (ℝ → FSeq 3 I)}
  {A B h V₁ Y g : Family (ColPath I K)}

theorem cover_packet (hp : PairSetup s T r r') (hq : Model s q)
    (ha : WaveRuns s T r A)
    (hz : InsertLow T z z')
    (hb : InsertRuns s T r A z B h)
    (hv : LongRuns s T r V₁ Y g)
    (hinit : Match (qsum q 0) (A 0))
    (hi : InsertOK (A 0) (B 0)) :
    Covered s T r r' (fun t => s.tabMean N t (r t) (A t) (B t) (V₁ t)) ∧
    ∀ t : Hy ℝ, Ev (t ∈ Icc 0 T) → CloseCov (qsum q t) (A t) := by
  obtain ⟨x, hx⟩ := ha.comparison hp hq hinit
  obtain ⟨y, hy, hys⟩ := hb.repair hp hq ha hz hi hx
  have hn : Ev (1 ≤ N) := Freq.huge.one_lt.mono (·.le)
  refine ⟨⟨?_, ?_, x, y, _, ready_full _ hp.good.raw hx.toRapidError,
    ready_full _ hp.good.raw hy, ready_long hp ha hv, ?_⟩, fun _ ht => hx.close ht⟩
  · exact filter_all _i => tab_cont s ¡hn ¡(hp.good.galData) (¡(hp.adm)).continuousOn
      (¡(ha.cols hp)).good (¡(hb.cols hp ha hz)).good ¡(hv.good)
  · exact hn.mono fun g t _ => tab_capped s g t _ _ _ _
  · intro t ht
    have hcov : Ev (PairCapped N (cov N (A t))) :=
      filter_all _i => supported_pairing _ ((¡(ha.cap)) _ ¡ht) ((¡(ha.cap)) _ ¡ht)
    have hc := CubicPairAPI.estimate hp.good hq hp.hist ht hcov (hx.soft ht)
    have hy' : OBall sharp (vsob 0.9)
        (pulse true s N t (crossCov N (A t) (B t) - y.1 t)) N⁻¹ := by
      simp only [pulse, LinearMap.comp_apply]
      exact (hys t ht).via_lpLow _
    have hv' := long_short hp ha hv ht
    refine (((hx.stress ht).add (ob_smul 3 hc)).add
      ((hy'.add (ob_smul 2 hv')).trans (inv_shapeCost _))).congr ?_
    exact filter_all _i => (rest_tab s (¡Freq.huge.pos).ne' t r Y g
      ((¡(ha.cap)) _ ¡ht) ((¡(hb.cap)) _ ¡ht) ((¡(hv.good)).cap _ ¡ht) x y).symm

end PairRule
end

section
namespace PairRule

open Micro Ultra Set
open Freq (N)

variable {I : Type} {X : Indices}

/-! ## Paying for the response -/

theorem motion (s : Sys I X) {n T : ℝ} {w : PairPath I}
    (hw : PairCOne n (Icc 0 T) w) :
    PairMotion s n T w.1 (fun a => w.resid (s.lin n a) a) := by
  simpa only [PairMotion, PairPath.resid, lyap_apply, add_sub_cancel] using hw.deriv

variable {lo : Bool} [Freq] {s : Hy (Sys I X)} {T t : Hy ℝ}

section
variable [Engine] [Later] [Fintype I] [GalAPI] [EnergyAPI]
  (hs : Good s) (hT : Ev (T ∈ Icc 0 1)) (ht : Ev (t ∈ Icc 0 T))

include hs hT ht

theorem trivial_response {f : Hy (ℝ → FSeq 3 I)} {A : Hy ℝ}
    (hc : Ev (ContinuousOn f (Icc 0 T)))
    (h : ∀ a : Hy ℝ, Ev (a ∈ Icc 0 T) → OBall sharp (vsob 0.9) (f a) A) :
    OBall sharp (vsob 0.9) (respond (s.lin N) 0 f t) A :=
  (hs.lin_stable hT).response (RespWt.sob _) le_rfl hc ht fun a ha =>
    h a (filter_all _i => Icc_subset_Icc_right (¡ht).2 ¡ha)

variable [RawAPI] [Ticket] {C : Hy ℝ} (hC : Tame C)
  {w : Hy (PairPath I)} (hw : Ev (PairCOne N (Icc 0 T) w))
  (hr : ∀ a : Hy ℝ, Ev (a ∈ Icc 0 T) → ResponseAt lo s w a C)

include hr hC hw

theorem spot_response {p q o : Hy ℝ} (hp : Dyad p) (hq : Dyad q) (ho : Dyad o) :
    OBall sharp (vsob 0.9)
      (respond (s.lin N) 0 (fun a => spot lo s N a p q o (w.1 a)) t)
      (o ^ (0.9 : ℝ) * (o⁻¹ * purse N p q C)) := by
  have hc := ho.tame.inv.mul (tame_purse hp hq hC)
  have hp' := Band.lp16 (I := I) hp.one_le
  have hq' := Band.lp16 (I := I) hq.one_le
  have ho' := slot_band (I := I) lo ho
  by_cases h : Lit lo p q o ∧ p ≐ₛ N ∧ q ≐ₛ N
  · -- The main region. Exchange the old vertex for divided-fee tests.
    obtain ⟨hl, hg, hg'⟩ := h
    refine hs.ticket_response (hl.div_region hp hq ho hg hg') hp' hq' ho' hT
      (hw.mono (motion s)) (fun a ha => (hr a ha).mod) le_rfl hc.2 ?_ ht _
    intro a ha _ hv hf
    have hb := hf.mask.fwd.trans (hl.div_price hp hq ho hg)
    have hi := hv.mono (·.inp)
    exact ⟨(hr a ha).value hp hq hl.eligible (by norm_num) hi hb _ _,
      (hr a ha).resid hp hq hl.eligible (by norm_num) hi hb _ _⟩
  · refine trivial_response hs hT ht ?_ ?_
    · exact filter_all _i => (¡hs.genBase).vertex_on (¡Freq.huge.one_lt).le
        ¡hp'.pass.continuous ¡hq'.pass.continuous ¡ho'.pass.continuous
        continuousOn_id (¡hw).deriv.continuousOn
    · intro a ha
      refine RBall.ann_up ?_ (by norm_num : (0 : ℝ) < 3) ?_ _
      · by_cases hl : Lit lo p q o
        · exact (hr a ha).value.spot_far hC hs.raw a hp hq hl (fun g => h ⟨hl, g⟩) hc
        · exact spot_dark hs.raw a hp hq ho hl (hr a ha).mod hc
      · simp only [spot_apply]
        exact ho.one_le.mono fun h => supported_lpBand h _

/-- Response rule under play hypotheses for a pair path and linear residual. -/
theorem pressure_response :
    OBall sharp (vsob 0.9) (respond (s.lin N) 0 (pressure lo s N w) t) C := by
  refine sum_input (fun p q =>
    respond (s.lin N) 0 (fun a => tile lo s N a p q (w.1 a)) t) ?_ ?_
  · filter_upwards [Freq.huge.one_lt, hw, ht] with _ hn hc ht'
    have he : EqOn (pressure lo s N w)
        (scaleInv N • ∑ p ∈ dyads N, ∑ q ∈ dyads N, fun a => tile lo s N a p q (w.1 a))
        (Icc 0 T) := by
      intro a ha
      simp only [Pi.smul_apply, Finset.sum_apply]
      exact pulse_sum lo s hn.le a (hc.cap a ha)
    rw [respond_source he ht']
    simp only [map_smul, map_sum, Pi.smul_apply, Finset.sum_apply]
  · intro p q hp hq
    apply sum_output (fun o =>
      respond (s.lin N) 0 (fun a => spot lo s N a p q o (w.1 a)) t)
    · filter_upwards [Freq.huge.one_lt] with _ hn
      have he : (fun a => tile lo s N a p q (w.1 a)) =
          ∑ o ∈ dyads N, fun a => spot lo s N a p q o (w.1 a) := by
        funext
        rw [Finset.sum_apply, tile_sum lo s hn.le]
      rw [he, map_sum, Finset.sum_apply]
    · exact fun _ ho => (spot_response hs hT ht hC hw hr hp hq ho).trans (by fgrow [ho.pos])

end

/-! ## Settlement -/

structure Paid (s : Hy (Sys I X)) (T : Hy ℝ) (r r' m : Hy (ℝ → FSeq 3 I)) : Prop where
  cont : Ev (ContinuousOn m (Icc 0 T))
  raw {P P' : Hy (ℝ → ℝ)} : PairDiscount T r r' P P' →
    ∀ t : Hy ℝ, Ev (t ∈ Icc 0 T) → OBall sharp 1 (m t) (P t)
  resp : TightBill T r r' → ∀ t : Hy ℝ, Ev (t ∈ Icc 0 T) →
    OBall sharp (vsob 0.9) (respond (s.lin N) 0 m t) (radius N / N)

variable {r r' m : Hy (ℝ → FSeq 3 I)}

theorem Paid.add {m' : Hy (ℝ → FSeq 3 I)} (h : Paid s T r r' m) (g : Paid s T r r' m') :
    Paid s T r r' (m + m') where
  cont := filter_all _i => (¡h.cont).add ¡g.cont
  raw hd t ht := (h.raw hd t ht).add (g.raw hd t ht)
  resp hd t ht := by
    simp only [map_add, Pi.add_apply]
    exact (h.resp hd t ht).add (g.resp hd t ht)

variable [Engine] [Later] [Fintype I] [GalAPI] [EnergyAPI]
  (hp : PairSetup s T r r')

include hp

/-- We may add a regular error at shape cost. -/
theorem of_rest (hc : Ev (ContinuousOn m (Icc 0 T))) {g : Hy (ℝ → FSeq 3 I)}
    (hg : Paid s T r r' g)
    (h : ∀ t : Hy ℝ, Ev (t ∈ Icc 0 T) →
      OBall sharp (vsob 0.9) ((m - g) t) (shapeCost N (r t))) :
    Paid s T r r' m := by
  have hc' : Ev (ContinuousOn (m - g) (Icc 0 T)) :=
    filter_all _i => (¡hc).sub ¡hg.cont
  suffices ha : Paid s T r r' (m - g) from by simpa only [sub_add_cancel] using ha.add hg
  refine ⟨hc', ?_, ?_⟩
  · intro _ _ hd t ht
    rw [← vsob_zero]
    exact ((h t ht).trans (hd.shape ht)).vsob_weak (by norm_num)
  · intro hd t ht
    exact trivial_response hp.good hp.time ht hc' fun a ha =>
      (h a ha).trans ((hd.shape ha).trans inv_radius_price)

variable [RawAPI] [Ticket]

theorem Ready.paid {w : Hy (PairPath I)} (h : Ready lo s T r r' w) :
    Paid s T r r' (pressure lo s N w) where
  cont := filter_all _i => pulse_cont lo (¡Freq.huge.one_lt).le
    ¡hp.good.genBase (¡h.path).deriv.continuousOn
  raw := h.raw
  resp hd _ ht := pressure_response hp.good hp.time ht
    (Tame.div ⟨radius_soft.1.mono subpow_le_poly, radius_soft.2.mono subpow_le_poly⟩ Freq.tame)
    h.path (h.resp hd)

theorem Covered.bill (h : Covered s T r r' m) : BillSharp s T r r' m := by
  obtain ⟨x, y, w, hx, hy, hw, hb⟩ := h.split
  have hw' : Paid s T r r' ((2 : ℂ) • pressure true s N w) := by
    simp only [two_smul]
    exact (hw.paid hp).add (hw.paid hp)
  have hm := of_rest hp h.cont (((hx.paid hp).add (hy.paid hp)).add hw') hb
  refine ⟨h.cont, h.cap, ?_, ?_⟩
  · exact fun hk hB hr hr' t ht => hm.raw (.exp hk hB hr hr') t ht
  · exact fun hr hr' t ht => hm.resp (PairDiscount.const hp.time
      (Freq.huge.pos.mono fun g => (inv_pos.mpr g).le) .rfl hr hr') t ht

end PairRule
end

public theorem makePairPacket [Engine] [Spectral] [GalAPI] [EnergyAPI] [PairBoundsAPI]
    [NaturalAPI] [TargetStressAPI] [VertexAPI] [RawAPI] [PairingAPI] [CubicPairAPI] [Ticket] :
    PairPacketAPI where
  pay := fun hs => fun hq => fun hr => fun ha hz hb hv hinit hi => by
    obtain ⟨hc, hm⟩ := PairRule.cover_packet ⟨hs, hr⟩ hq ha hz hb hv hinit hi
    exact ⟨hc.bill ⟨hs, hr⟩, hm⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.Rf.makePairPacket

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf
