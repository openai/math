module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.EgDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.SymbolAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearMean
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearDiagonal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltra

/-!
# The packet evolution (V.D1.3)

Statements:

* `EgorovAPI`: covariance (two terms with sharper estimates for smooth
  scalar observables; and to any order with transported supports).
* `DuhamelAPI`: periodic solution of a forced evolution on an interval,
  packet and cost bounds.
* `TravelAPI`: support propagation for such solutions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open Set
open scoped Extensions.Matrix
open Ultra Micro

@[expose] public section

namespace Stat

open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {n : ℕ} {I : Type} [Fintype I]

/-- The shared hypotheses. On the propagation interval the
evolution generator must equal the gated Weyl quantization. -/
structure RingEvolution [Freq] (p : Hy ℝ) (S : Hy (Set (Λ n × I)))
    (F : Hy (ℝ → MSym n I I)) (G : Hy (ℝ → FOp n I I)) : Prop where
  high : High p
  ring (t : Hy ℝ) : Ev (t ∈ propInterval) → RingGen p S F t
  gen : Ev (∀ t ∈ propInterval, G t = boxGen capFreq S (F t))

/-! ## Covariance -/

/-!
Truncated Egorov via a transport parametrix.
`egError` is the difference of the Weyl action (up to order m) and
the transport action; it is local and gains one order.
-/

section

def egSkew (A : Matrix I I ℂ) : Matrix I I ℂ :=
  ((2 : ℝ)⁻¹ • (A - A.transpose).map Complex.re).map Complex.ofReal

/-- Transport action `[skew, b] - X_h b`. -/
def egLead (h : PS n → ℝ) (F b : MSym n I I) (z : PS n) : Matrix I I ℂ :=
  egSkew (F z) * b z - b z * egSkew (F z) - hamApply h b z

def egAction (m : ℕ) (F b : MSym n I I) : MSym n I I :=
  let σ := Mix.comp (1/2) (1/2) (1/2)
  mixTaylor σ m F b + mixTaylor σ m b (fun z => (F z)ᴴ)

def egError (m : ℕ) (h : PS n → ℝ) (F b : MSym n I I) (z : PS n) :
    Matrix I I ℂ :=
  if z.2 = 0 then 0 else egAction m F b z - egLead h F b z

variable [DecidableEq I]

/-- First imaginary correction when the transport solution
is scalar `q`. -/
def echoTerm (h : ℝ → PS n → ℝ) (F : ℝ → MSym n I I)
    (s : ℝ) (q : ℝ → PS n → ℝ) (t : ℝ) (z : PS n) : Matrix I I ℝ :=
  (respond h (fun u w => egSkew (F u w)) s 0
    (fun u => egError 3 (h u) (F u) (fun w => q u w • 1)) t z).map Complex.im

attribute [irreducible] echoTerm

/-- Two-term Egorov conclusions. Interpreted at time `t`,
transporting from time `s`. `q` itself is the transported scalar;
the first correction `r` is given deterministically by `echoTerm`. -/
structure EchoValid [Freq] (p : Hy ℝ) (S : Hy (Set (Λ n × I)))
    (F : Hy (ℝ → MSym n I I)) (G : Hy (ℝ → FOp n I I))
    (h : Hy (ℝ → PS n → ℝ)) (s t : Hy ℝ)
    (q : Hy (ℝ → PS n → ℝ)) (r : Hy (ℝ → PS n → Matrix I I ℝ)) : Prop where
  cov :
    OBd subpow 1 1
      (op capFreq (1/2) (fun z => q t z • 1 + Complex.I • (r t z).map Complex.ofReal) -
        transmit G G t s (op capFreq (1/2) (fun z => q s z • 1))) (p⁻¹ ^ 2)
  compact : TCompactBand p 1 p⁻¹ r t
  support :
    Ev (∀ z, (t, z) ∈ tsupport (Function.uncurry r) →
      z.2 ≠ 0 ∧ ∃ u ∈ uIcc s t, (u, ray h t z u) ∈ tsupport (Function.uncurry q))
  fine {b : Budget} {D : Hy ℝ} {z : Hy (PS n)}
      (hb : b ≤ subpow) (hD : Ev (D ≠ 0)) (hst : D * (t - s) ≲[b] 1)
      (hz : Ev (z.2 ≠ 0))
      (hray : GoodRay b D p h S F s (ray h t z s) t)
      (hq : ∀ u : Hy ℝ, Ev (u ∈ uIcc s t) →
        TGoodAt b D p 1 1 q u (ray h t z u).1 (ray h t z u).2) :
    TGoodAt b D p 1 p⁻¹ r t z.1 z.2

end

class EgorovAPI : Prop where
  /-- High precision, transported supports. -/
  egorov [Freq] {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
      {p s t : Hy ℝ} {S : Hy (Set (Λ n × I))}
      {F : Hy (ℝ → MSym n I I)} {G : Hy (ℝ → FOp n I I)}
      {h : Hy (ℝ → PS n → ℝ)} {a : Hy (MSym n I I)}
      (hr : RingEvolution p S F G) (hh : HamSmooth h)
      (hs : Ev (s ∈ propInterval)) (ht : Ev (t ∈ propInterval))
      (ha : CompactBand p 1 1 a)
      (hray : ∀ z : Hy (PS n), Ev (z ∈ tsupport a) →
        GoodRay subpow 1 p h S F s z t)
      (m : ℕ) :
    ∃ B : Hy (MSym n I I), CompactBand p 1 1 B ∧
      Ev (∀ z ∈ tsupport B, z.2 ≠ 0 ∧ ray h t z s ∈ tsupport a) ∧
      OBd subpow 1 1
        (op capFreq (1/2) B - transmit G G t s (op capFreq (1/2) a)) (p⁻¹ ^ m)

  /-- Scalar version with explicit first correction. -/
  two_term [Freq] {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
      {p s t : Hy ℝ} {S : Hy (Set (Λ n × I))}
      {F : Hy (ℝ → MSym n I I)} {G : Hy (ℝ → FOp n I I)}
      {h q : Hy (ℝ → PS n → ℝ)}
      (hr : RingEvolution p S F G) (hh : HamSmooth h)
      (hs : Ev (s ∈ propInterval)) (ht : Ev (t ∈ propInterval))
      (hq : ∀ u : Hy ℝ, Ev (u ∈ uIcc s t) → TCompactBand p 1 1 q u)
      (transport : Ev (∀ u ∈ uIcc s t, ∀ z,
        hTime q u z + hamApply (h u) (q u) z = 0))
      (hray : ∀ (u : Hy ℝ), Ev (u ∈ uIcc s t) →
        ∀ z : Hy (PS n), Ev ((u, z) ∈ tsupport (Function.uncurry q)) →
          GoodRay subpow 1 p h S F s (ray h u z s) t) :
    EchoValid p S F G h s t q (echoTerm h F s q)

namespace RingEvolution
export EgorovAPI (egorov two_term)
end RingEvolution

/-! ## Periodic Duhamel solver -/

/-- Properties of a solution with initial datum `u` and source `f`. -/
structure RingSolution [Freq] (p : Hy ℝ) (S : Hy (Set (Λ n × I)))
    (G : Hy (ℝ → FOp n I I))
    (u : Hy (V n → I → ℂ)) (f z : Hy (V (n + 1) → I → ℂ)) : Prop where
  packet : Packet p z
  support : Ev (∀ t, Supported S (sliceHat z t))
  initial : Ev (sliceHat z 0 = projOp S (vanalyze u))
  equation : Ev (∀ t ∈ propCap,
    sliceHat (pd 0 z) t = G t (sliceHat z t) + projOp S (sliceHat f t))
  off : Ev (∀ t ∈ Icc (-1/2) (1/2), t ∉ propInterval → ∀ x, z (tx t x) = 0)

class DuhamelAPI [Duhamel] : Prop where
  solution [Freq] {n : ℕ} {I : Type} [Fintype I]
      {p : Hy ℝ} {S : Hy (Set (Λ n × I))}
      {F : Hy (ℝ → MSym n I I)} {G : Hy (ℝ → FOp n I I)}
      {u : Hy (V n → I → ℂ)} {f : Hy (V (n + 1) → I → ℂ)}
      (hr : RingEvolution p S F G)
      (hu : TReg u) (hf : Low p f) :
    RingSolution p S G u f (Duhamel.solve S G (u, f))

  solve_cost [Freq] {n : ℕ} {I : Type} [Fintype I]
      {b : Budget} {X : Hy Type} [Testable X] {τ : Tariff b X}
      {p A : Hy ℝ} {S : Hy (Set (Λ n × I))}
      {F : Hy (ℝ → MSym n I I)} {G : Hy (ℝ → FOp n I I)}
      {u : Family (X → V n → I → ℂ)} {f : Family (X → V (n + 1) → I → ℂ)}
      (hr : RingEvolution p S F G)
      (hu : ∀ i : Family X, TReg (u i)) (hf : ∀ i : Family X, Low p (f i))
      (hA : Tame A) (hu' : τ.FieldCost u A) (hf' : τ.SliceCost f A) :
    τ.SliceCost (fun i => Duhamel.solve S G (u i, f i)) A

  solve_fuzz [Freq] {n : ℕ} {I : Type} [Fintype I]
      {p : Hy ℝ} {S : Hy (Set (Λ n × I))}
      {F F' : Hy (ℝ → MSym n I I)} {G G' : Hy (ℝ → FOp n I I)}
      {u u' : Hy (V n → I → ℂ)} {f f' : Hy (V (n + 1) → I → ℂ)}
      (hr : RingEvolution p S F G) (hr' : RingEvolution p S F' G')
      (hu : TReg u) (hu' : TReg u') (hf : Low p f) (hf' : Low p f')
      (hG : ∀ t : Hy ℝ, Ev (t ∈ propInterval) → DustOp (G t - G' t))
      (huu : u ≋ u') (hff : f ≋ f') :
    Duhamel.solve S G (u, f) ≋ Duhamel.solve S G' (u', f')

namespace RingEvolution
export DuhamelAPI (solution solve_cost solve_fuzz)
end RingEvolution

/-! ## Support propagation -/

section
variable [Freq]

/-- A halo of the product of effective spatial and frequency supports.
The frequency part is symmetric as `Spect` is symmetric. -/
def PhaseHalo (p : Hy ℝ) (u : Hy (V n → I → ℂ)) (z : Hy (PS n)) : Prop :=
  (∃ x : Hy (V n), ¬ Tiny ‖u x‖ ∧ ‖x - z.1‖ ≺ₛ 1) ∧
  (∃ k : Hy (Λ n), Spect u k ∧ ‖freq k - z.2‖ ≺ₛ p)

/-- Possible departure points for propagation up to time `t`:
at zero from initial data, or between zero and t from source. -/
def Departure (p : Hy ℝ) (u : Hy (V n → I → ℂ)) (f : Hy (V (n + 1) → I → ℂ))
    (t s : Hy ℝ) (z : Hy (PS n)) : Prop :=
  (Ev (s = 0) ∧ PhaseHalo p u z) ∨
  (Ev (s ∈ uIcc 0 t) ∧ PhaseHalo p (fun x => f (tx s x)) z)

/-- Travel conclusions at a time. -/
structure Travel (p : Hy ℝ) (h : Hy (ℝ → PS n → ℝ))
    (u : Hy (V n → I → ℂ)) (f : Hy (V (n + 1) → I → ℂ))
    (t : Hy ℝ) (v : Hy (V n → I → ℂ)) : Prop where
  pos ⦃x : Hy (V n)⦄ (hx : ¬ Tiny ‖v x‖) :
    ∃ (s : Hy ℝ) (z : Hy (PS n)),
      Departure p u f t s z ∧ ‖(ray h s z t).1 - x‖ ≺ₛ 1
  spect ⦃k : Hy (Λ n)⦄ (hk : Spect v k) :
    ∃ (s : Hy ℝ) (z : Hy (PS n)),
      Departure p u f t s z ∧
      (‖(ray h s z t).2 - freq k‖ ≺ₛ p ∨ ‖(ray h s z t).2 + freq k‖ ≺ₛ p)

end

class TravelAPI [Duhamel] : Prop where
  travel [Freq] {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
      {p : Hy ℝ} {S : Hy (Set (Λ n × I))}
      {F : Hy (ℝ → MSym n I I)} {G : Hy (ℝ → FOp n I I)}
      {u : Hy (V n → I → ℂ)} {f : Hy (V (n + 1) → I → ℂ)}
      {h : Hy (ℝ → PS n → ℝ)} {t : Hy ℝ}
      (hr : RingEvolution p S F G) (hh : HamSmooth h)
      (hu : TReg u) (hf : Low p f)
      (ht : Ev (t ∈ propInterval))
      (hray : ∀ (s : Hy ℝ) (z : Hy (PS n)), Departure p u f t s z →
        GoodRay subpow 1 p h S F s z t) :
    Travel p h u f t (fun x => Duhamel.solve S G (u, f) (tx t x))

namespace RingEvolution
export TravelAPI (travel)
end RingEvolution

end Stat

end

/-! ## Energy -/

namespace Micro

variable {I : Type} {A : Op I I} {C : ℝ}

private theorem energy_half (h : Bd 1 1 (A + adj A) C) : EnergyLE 1 A (C/2) := by
  intro x hx
  have e := EnergyLE.of_bound h x hx
  rw [LinearMap.add_apply, wpair_one, pair_add_right, hx.pair_adj,
    ← conj_pair x (A x), Complex.add_re, Complex.conj_re] at e
  rw [wpair_one x (A x)]
  linarith only [e]

/-- Energy estimate using a bound on the Hermitian part. -/
public theorem FGenOn.bd_prop_adj {T : Set ℝ} {S : Set I} {G : ℝ → Op I I} {s t : ℝ}
    (h : FGenOn T S G) (hC : 0 ≤ C)
    (he : ∀ u ∈ T, Bd 1 1 (G u + adj (G u)) C)
    (hs : s ∈ T) (ht : t ∈ T) :
    Bd 1 1 (prop G t s) (Real.exp (C/2 * |t-s|)) := by
  refine h.bd_prop (by positivity) (fun u hu => energy_half (he u hu)) ?_ hs ht
  intro u hu
  have hn : adj (-G u) = -adj (G u) := map_neg adjLin _
  apply energy_half
  rw [hn, ← neg_add]
  exact (he u hu).neg

end Micro

namespace Stat

open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {n : ℕ} {I : Type}

section

variable [Fintype I]

public theorem box_boxGen (R : ℝ) (S : Set (Λ n × I)) (a : MSym n I I) :
    Box S S (boxGen R S a) :=
  box_sandwich S S (op R (1/2) a)

public theorem mat_boxGen {S : Set (Λ n × I)}
    {k l : Λ n × I} (hk : k ∈ S) (hl : l ∈ S) (R : ℝ) (a : MSym n I I) :
    mat (boxGen R S a) k l = mat (op R (1/2) a) k l :=
  mat_sandwich _ hk hl

end

public theorem cap_sub : propCap ⊆ propInterval := by
  exact Icc_subset_Icc (by norm_num) (by norm_num)

public theorem zero_mem_propCap : (0 : ℝ) ∈ propCap := ⟨by norm_num, by norm_num⟩

public theorem prop_bound_adj {X : Hy Type} {T : Family (Set X)} {H : Family (ℝ → Op X X)}
    (hg : Ev (FGenOn propInterval T H)) {C : ℝ} (hC : 0 ≤ C)
    (he : Ev (∀ t ∈ propInterval, Bd 1 1 (H t + adj (H t)) C))
    (b : Budget) {s t : Hy ℝ}
    (hs : Ev (s ∈ propInterval)) (ht : Ev (t ∈ propInterval)) :
    OBd b 1 1 (prop H t s) 1 := by
  refine ⟨Real.exp (C/2), ?_, .const _⟩
  filter_upwards [hg, he, hs, ht] with _ hg he hs ht
  have h : |t - s| ≤ 1 := abs_le.mpr
    ⟨(show (-1:ℝ) ≤ -1/8 - 1/8 by norm_num).trans (sub_le_sub ht.1 hs.2),
     (sub_le_sub ht.2 hs.1).trans (by norm_num)⟩
  exact (hg.bd_prop_adj hC he hs ht).mono (Real.exp_le_exp.mpr
    (mul_le_of_le_one_right (by positivity) h))

section

variable [Freq] {p : Hy ℝ} {S : Hy (Set (Λ n × I))}

public theorem RingGate.sub_cap (hs : RingGate p S) (hp : High p) :
    Ev (S ⊆ portBox capFreq) := by
  refine ev_forall.mpr fun k => ev_imp.mpr fun hk => ?_
  have h : ‖freq k.1‖ ≺ₛ capFreq := by fgrow [hs k hk, hp.cap]
  filter_upwards [h.strict.lt, capFreq_pos] with _ h hK
  rw [abs_norm, abs_of_pos hK] at h
  exact h.le

variable [Fintype I]
variable {F : Hy (ℝ → MSym n I I)} {G : Hy (ℝ → FOp n I I)}

public theorem TSymReg.mat_boxGen_cd {q t : Hy ℝ} (ha : TSymReg q F t) (hq : Scale q)
    (S : Hy (Set (Λ n × I))) (d : ℕ) :
    Ev (∀ k l, ContDiffAt ℝ d (fun s => mat (boxGen capFreq S (F s)) k l) t) := by
  filter_upwards [ha.mat_op_cd hq (1/2) d] with _ h k l
  by_cases hk : k ∈ S; swap
  · simp only [(box_boxGen ..).out.mat_eq_zero hk]
    exact contDiffAt_const
  by_cases hl : l ∈ S; swap
  · simp only [(box_boxGen ..).inp.mat_eq_zero _ hl]
    exact contDiffAt_const
  simp only [mat_boxGen hk hl]
  exact h k l

public theorem TSymReg.mat_boxGen_deriv {q t : Hy ℝ} (ha : TSymReg q F t) (hq : Scale q)
    (S : Hy (Set (Λ n × I))) :
    Ev (∀ k l, HasDerivAt (fun s => mat (boxGen capFreq S (F s)) k l)
      (mat (boxGen capFreq S (Micro.hTime F t)) k l) t) := by
  filter_upwards [ha.mat_op_deriv hq (1/2)] with _ h k l
  by_cases hk : k ∈ S; swap
  · simp only [(box_boxGen ..).out.mat_eq_zero hk]
    exact hasDerivAt_const _ _
  by_cases hl : l ∈ S; swap
  · simp only [(box_boxGen ..).inp.mat_eq_zero _ hl]
    exact hasDerivAt_const _ _
  simp only [mat_boxGen hk hl]
  exact h k l

public theorem RingEvolution.gate (hr : RingEvolution p S F G) : RingGate p S :=
  (hr.ring 0 (.of_forall (cap_sub zero_mem_propCap))).gate

public theorem RingEvolution.sub_cap (hr : RingEvolution p S F G) :
    Ev (S ⊆ portBox capFreq) :=
  hr.gate.sub_cap hr.high

public theorem fGenOn_proj_op {q : Hy ℝ} {θ : ℝ}
    (ha : ∀ t : Hy ℝ, Ev (t ∈ propInterval) → TSymReg q F t)
    (hq : Scale q) (hs : Ev S.Finite)
    (hg : Ev (∀ t ∈ propInterval,
      G t = projOp S ∘ₗ op capFreq θ (F t) ∘ₗ projOp S)) :
    Ev (FGenOn propInterval S G) := by
  have h : Ev (∀ t ∈ propInterval, ∀ k l,
      ContinuousAt (fun s => mat (op capFreq θ (F s)) k l) t) :=
    ev_forall.mpr fun t => ev_imp.mpr fun ht =>
      ((ha t ht).mat_op_cd hq θ 0).mono fun h k l => (h k l).continuousAt
  filter_upwards [h, hs, hg] with _ h hs he
  have hb {t} (ht : t ∈ propInterval) : Box S S (G t) := by
    rw [he t ht]
    exact box_sandwich ..
  refine ⟨isPreconnected_Icc, hs, hb, fun k l => ?_⟩
  by_cases hk : k ∈ S; swap
  · exact continuousOn_const.congr fun _ ht => (hb ht).out.mat_eq_zero hk _
  by_cases hl : l ∈ S; swap
  · exact continuousOn_const.congr fun _ ht => (hb ht).inp.mat_eq_zero _ hl
  have hc : ContinuousOn (fun s => mat (op capFreq θ (F s)) k l) propInterval :=
    fun t ht => (h t ht k l).continuousWithinAt
  refine hc.congr fun t ht => ?_
  rw [he t ht]
  exact mat_sandwich _ hk hl

public theorem RingEvolution.fGenOn (hr : RingEvolution p S F G) :
    Ev (FGenOn propInterval S G) :=
  fGenOn_proj_op (θ := 1/2) (fun t ht => (hr.ring t ht).symbol.reg) .one
    (hr.sub_cap.mono fun h => (portBox_finite _).subset h) hr.gen

public theorem RingEvolution.energy (hr : RingEvolution p S F G) :
    Ev (∀ t ∈ propInterval, Bd 1 1 (G t + adj (G t)) 1) := by
  refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
  filter_upwards [hr.gen, ht, (hr.ring t ht).energy] with _ he ht h
  rw [he t ht]
  exact h

public theorem RingEvolution.prop_bound (hr : RingEvolution p S F G) (b : Budget)
    {s t : Hy ℝ} (hs : Ev (s ∈ propInterval)) (ht : Ev (t ∈ propInterval)) :
    OBd b 1 1 (prop G t s) 1 :=
  prop_bound_adj hr.fGenOn zero_le_one hr.energy b hs ht

end

/-! ## Changing time scales and budgets -/

section

variable {b b' : Budget} {D D' p s t : Hy ℝ} {z : Hy (PS n)}
    {h : Hy (ℝ → PS n → ℝ)}

public theorem FlowJet.mono_budget (hf : FlowJet b D p h s z t) (hb : b ≤ b') :
    FlowJet b' D p h s z t :=
  AllJetAt.mono_budget hf hb

public theorem FlowJet.rescale (hf : FlowJet b D p h s z t)
    (hD : Ev (D ≠ 0)) (hDD : D ≲[b] D') :
    FlowJet b D' p h s z t := by
  have i : AllJetAt b 1 (fun v : (ℝ × ℝ) × PS n => v) 0 := AllJetAt.id (.const _)
  have hs : AllJetAt b 1 (fun v : (ℝ × ℝ) × PS n => ((D/D') • v.1, v.2)) 0 :=
    ((i.fst.const_smul (B := 1) (by fgrow [hDD])).mono (by fgrow [])).prodMk i.snd
  unfold FlowJet at *
  refine (hs.comp_left (hf.congr_point (.of_forall (by simp; intro; rfl)))).congr ?_
  filter_upwards [hD] with _ hD
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ← mul_assoc, div_eq_mul_inv,
    inv_mul_cancel₀ hD, one_mul]
  exact .rfl

variable [Fintype I] [DecidableEq I] {F : Hy (ℝ → MSym n I I)}
  {S : Hy (Set (Λ n × I))}

public theorem Matches.mono_budget (hm : Matches b D p h F t z) (hb : b ≤ b') :
    Matches b' D p h F t z :=
  ⟨hm.ham.mono_budget hb, hm.re.mono_budget hb, hm.sym.mono_budget hb, hm.im.mono_budget hb⟩

public theorem Matches.rescale (hm : Matches b D p h F t z)
    (hD : Ev (D ≠ 0)) (hp : Ev (p ≠ 0)) (hDD : D ≲[b] D') :
    Matches b D' p h F t z :=
  let h1 : Ev ((1:ℝ) ≠ 0) := .of_forall one_ne_zero
  ⟨(hm.ham.rescale hD hp h1 hDD (.refl _) (.refl _)).mono (by fgrow [hDD]),
   (hm.re.rescale hD hp h1 hDD (.refl _) (.refl _)).mono hDD,
   (hm.sym.rescale hD hp h1 hDD (.refl _) (.refl _)).mono (by fgrow [hDD]),
   (hm.im.rescale hD hp h1 hDD (.refl _) (.refl _)).mono (by fgrow [hDD])⟩

public theorem GoodRay.mono_budget (hg : GoodRay b D p h S F s z t) (hb : b ≤ b') :
    GoodRay b' D p h S F s z t :=
  ⟨fun u hu => ⟨(hg.freq u hu).1.mono hb, (hg.freq u hu).2.mono hb⟩,
   fun _ _ hu hv => (hg.flow _ _ hu hv).mono_budget hb,
   fun u hu => (hg.symbol u hu).mono_budget hb, hg.clear⟩

public theorem GoodRay.rescale (hg : GoodRay b D p h S F s z t)
    (hD : Ev (D ≠ 0)) (hp : Ev (p ≠ 0)) (hDD : D ≲[b] D') :
    GoodRay b D' p h S F s z t :=
  ⟨hg.freq, fun _ _ hu hv => (hg.flow _ _ hu hv).rescale hD hDD,
   fun u hu => (hg.symbol u hu).rescale hD hp hDD, hg.clear⟩

end

/-! ## Gated operators -/

section

variable [Freq] [Fintype I] {p : Hy ℝ} {S : Hy (Set (Λ n × I))} {x : Hy (FSeq n I)}

omit [Fintype I] in
public theorem RingGate.soft (hs : RingGate p S) (hp : High p)
    (hx : Ev (Supported S x)) (hb : OBall poly 1 x 1) :
    VSoft x :=
  .of_cap ((hx.and (hs.sub_cap hp)).mono fun h => h.1.mono h.2) hb

variable [PacketAPI]

public theorem RingGate.packet_of_supported (hs : RingGate p S)
    {f : Hy (V n → I → ℂ)} (hf : TReg f) (h : Ev (Supported S (vanalyze f))) :
    Packet p f := by
  have aux (k : Hy (Λ n)) (i : I) (hv : ¬ Tiny ‖vanalyze f (k, i)‖) :
      ‖freq k‖ ≐ₛ p :=
    hs (k, i) ((h.and (visible_ne_zero hv)).mono fun h => by_contra fun hn => h.2 (h.1 _ hn))
  refine ⟨hf, fun k hk => ?_⟩
  obtain ⟨i, hv|hv⟩ := spect_vector.mp hk
  · exact aux k i hv
  · simpa only [freq_neg, norm_neg] using aux (-k) i hv

public theorem RingGate.packet (hs : RingGate p S) (hp : High p)
    (hx : Ev (Supported S x)) (hb : OBall poly 1 x 1) :
    Packet p (vsynth x) := by
  have hu := hs.soft hp hx hb
  exact hs.packet_of_supported hu.reg_vsynth
    ((hx.and hu.vanalyze_vsynth).mono fun h => by rw [h.2]; exact h.1)

variable [SymbolAPI] {J : Type} [Fintype J] {q A : Hy ℝ}

public theorem Band.op_gate {a : Hy (MSym n I J)} (ha : Band p q A a)
    (hp : Gap p q) (hA : Tame A) (hs : RingGate p S) (θ : ℝ) :
    OBd subpow 1 1 (op capFreq θ a ∘ₗ projOp S) A := by
  apply RBd.of_ap_one
  intro v hv
  let u : Hy (FSeq n I) := projOp S v
  have hu : OBall subpow 1 u 1 := (oBd_projOp ..).ap_one hv
  have hsu : Ev (Supported S u) := .of_forall (supported_projOp _ _)
  have he := (hs.soft hp.high hsu (hu.mono subpow_le_poly)).vanalyze_vsynth
  have hpk := hs.packet hp.high hsu (hu.mono subpow_le_poly)
  have hc : (Tariff.basic subpow Unit).FieldCost (fun _ => vsynth u) 1 :=
    Tariff.fieldCost_basic.mpr ⟨ev_one_ne, fun _ => hu.congr (he.mono fun e => e.symm)⟩
  have hc' := ha.reg.act_field hp hA
    (fun _ => ha.on_packet hpk hp.freq) θ Tame.one hc
  have hx := (Tariff.fieldCost_basic.mp hc').2 ()
  simp only [vanalyze_act, mul_one] at hx
  exact hx.congr (he.mono fun e => congrArg _ e)

public theorem Band.boxGen_bd {a : Hy (MSym n I I)} (ha : Band p q A a)
    (hp : Gap p q) (hA : Tame A) (hs : RingGate p S) :
    OBd subpow 1 1 (boxGen capFreq S a) A :=
  ((oBd_projOp 1 S).comp (ha.op_gate hp hA hs (1/2))).trans
    (by simp only [one_mul]; exact .rfl)

end

/-! ## Equations on slices -/

section
variable [Freq] [PacketAPI] [Fintype I]
  {p : Hy ℝ} {S : Hy (Set (Λ n × I))} {G : Hy (ℝ → FOp n I I)}
  {u : Hy (V n → I → ℂ)} {f z : Hy (V (n + 1) → I → ℂ)}

namespace RingSolution

public theorem initial_field (hz : RingSolution p S G u f z) :
    Ev ((fun x => z (tx 0 x)) = realize (projOp S) u) := by
  filter_upwards [hz.initial, (hz.packet.reg.slice 0).vsynth_vanalyze] with _ he he'
  rw [realize_apply, ← he]
  exact he'.symm

public theorem initial_fuzz (hz : RingSolution p S G u f z) (hu : TReg u)
    (hs : ∀ k : Hy (Λ n), Spect u k → ∀ i : I, Ev ((k, i) ∈ S)) :
    (fun x => z (tx 0 x)) ≋ u :=
  (Fuzz.of_eq hz.initial_field).trans (hu.fuzz_proj hs)

public theorem equation_field (hz : RingSolution p S G u f z)
    {t : Hy ℝ} (ht : Ev (t ∈ propCap)) :
    Ev ((fun x => pd 0 z (tx t x)) =
      realize (G t) (fun x => z (tx t x)) +
      realize (projOp S) (fun x => f (tx t x))) := by
  filter_upwards [hz.equation, ht, ((hz.packet.reg.pd 0).slice t).vsynth_vanalyze]
    with _ he ht he'
  rw [realize_apply, realize_apply, ← map_add]
  unfold sliceHat at he
  rw [← he t ht]
  exact he'.symm

public theorem equation_fuzz [HardAPI] (hz : RingSolution p S G u f z)
    {b : Budget} {t q : Hy ℝ} {θ : ℝ} {a : Hy (MSym n I I)}
    (hp : Gap p q) (hb : b ≤ subpow) (ht : Ev (t ∈ propCap))
    (ha : SymReg q a)
    (hg : Ev (G t = projOp S ∘ₗ op capFreq θ a ∘ₗ projOp S))
    (hzp : Packed b p (fun x => z (tx t x)))
    (hf : Packed b p (fun x => f (tx t x)))
    (hs : ∀ k : Hy (Λ n), ‖freq k‖ ≐[b] p → ∀ i : I, Ev ((k, i) ∈ S)) :
    (fun x => pd 0 z (tx t x)) ≋
      act capFreq θ a (fun x => z (tx t x)) + fun x => f (tx t x) := by
  refine (Fuzz.of_eq (hz.equation_field ht)).trans
    (Fuzz.add ?_ (hf.reg.fuzz_proj fun k hk => hs k (hf.spect hk)))
  have hy := ha.act_packed hp.slow hp.gap hb θ hzp
  refine Fuzz.trans (.of_eq ?_) (hy.reg.fuzz_proj fun k hk => hs k (hy.spect hk))
  filter_upwards [hg, hz.support] with _ he h
  unfold sliceHat at h
  rw [he, realize_apply, realize_apply, vanalyze_act,
    LinearMap.comp_apply, LinearMap.comp_apply, (h t).proj]

end RingSolution
end

end Stat

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
