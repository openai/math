module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Vertices
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearMean

/-!
# Propagation, response, and open propagation API for Rf

* `respond_*`: mean bounds (and exponential discount).
* `StableGen`: unbundled-generator interface for these bounds; see
  `Good.lin_stable` and `Good.gen_stable` (using GalAPI, EnergyAPI).
* `OpenEnergyAPI`: Rf5.4 open propagation costs, also open insertion costs;
  both flavors, both orientations, all parameters in a cluster.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped FilterAll
open Micro Ultra Set
open scoped FastInstances

variable {G : Hy ℝ → Hy ℝ → Prop} {b : Budget}

section Mean

variable {I : Hy Type} {T : Hy (Set ℝ)} {S : Family (Set I)} {A : Family (ℝ → Op I I)}
variable {w : Family (Wt I)} {f : Family (Traj I)} {s t C : Hy ℝ} [rel : GRel G b]

include rel

theorem respond_clock (h : Ev (FGenOn T S A))
    (hs : Ev (s ∈ T)) (ht : Ev (t ∈ T)) (hle : Ev (s ≤ t)) (hf : Ev (ContinuousOn f T))
    {u u' : Hy (ℝ → ℝ)} (hu : Ev (Tick (Icc s t) u u'))
    (hb : ∀ r : Hy ℝ, Ev (r ∈ Icc s t) → RBall G w (prop A t r (f r)) (C * u' r)) :
    RBall G w (respond A s f t) (C * |u t - u s|) := by
  have d : Ev (PathDerivOn (Icc s t) (fun r => prop A t r (respond A s f r))
      (fun r => prop A t r (f r))) := filter_all _i => by
    apply PathDerivOn.mono _ ((¡h).interval.ordConnected.out ¡hs ¡ht)
    simpa only [add_sub_cancel_left] using
      (¡h).transport_deriv ¡ht ((¡h).respond_deriv ¡hs ¡hf)
  simpa only [respond_self, map_zero, sub_zero, prop_self, LinearMap.id_apply] using
    RBall.meanClock d (.of_forall isPreconnected_Icc)
      (hle.mono fun h => left_mem_Icc.mpr h) (hle.mono fun h => right_mem_Icc.mpr h) hu hb

theorem respond_bound (h : Ev (FGenOn T S A))
    (hs : Ev (s ∈ T)) (ht : Ev (t ∈ T)) (hle : Ev (s ≤ t)) (hf : Ev (ContinuousOn f T))
    (hb : ∀ r : Hy ℝ, Ev (r ∈ Icc s t) → RBall G w (prop A t r (f r)) C) :
    RBall G w (respond A s f t) (C * (t - s)) :=
  (respond_clock (C := C) h hs ht hle hf (.of_forall (.id _))
      (fun r hr => by simpa only [mul_one] using hb r hr)).trans
    (.mul (.refl C) (.abs (.refl _)))

omit rel in
theorem exp_tick (T : Set ℝ) {k : ℝ} (hk : 0 < k) :
    Tick T (fun r => Real.exp (k * r)) (fun r => k * Real.exp (k * r)) where
  nonneg _ _ := mul_nonneg hk.le (Real.exp_pos _).le
  deriv r _ := by
    simpa only [id_eq, mul_one, mul_comm _ k] using ((hasDerivWithinAt_id r T).const_mul k).exp

theorem respond_exp (h : Ev (FGenOn T S A))
    (hs : Ev (s ∈ T)) (ht : Ev (t ∈ T)) (hle : Ev (s ≤ t)) (hf : Ev (ContinuousOn f T))
    {k : Hy ℝ} (hk : Ev (0 < k))
    (hb : ∀ r : Hy ℝ, Ev (r ∈ Icc s t) → RBall G w (prop A t r (f r)) (C * Real.exp (k * r))) :
    RBall G w (respond A s f t) (C / k * Real.exp (k * t)) := by
  refine (respond_clock (C := C/k) h hs ht hle hf (hk.mono fun hk => exp_tick _ hk)
    (fun r hr => (hb r hr).trans (.of_ev_eq (hk.mono fun h => by
      rw [← mul_assoc, div_mul_cancel₀ _ h.ne'])))).trans ?_
  exact .mul (.refl _) (.of_le (.of_forall (abs_nonneg _)) (filter_all _i => by
    rw [abs_of_nonneg (sub_nonneg.mpr
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ¡hle (¡hk).le)))]
    exact sub_le_self _ (Real.exp_pos _).le))

end Mean

/-! ## Packages -/

variable {I : Type} {X : Indices}
local notation "N" => Freq.N
local notation "R" => radius N

structure StableGen [Freq] (T : Hy ℝ) (A : Hy (ℝ → FOp 3 I I)) : Prop where
  time : Ev (T ∈ Icc 0 1)
  gen : Ev (FGenOn (Icc 0 T) (cap N) A)
  flip : Ev (∀ u ∈ Icc 0 T, ∀ x, vflipConj (A u x) = A u (vflipConj x))
  prop {t τ : Hy ℝ} : Ev (t ∈ Icc 0 T) → Ev (τ ∈ Icc 0 t) → PropBounds (prop A t τ)

namespace Good
variable [Engine] [Freq] [GalAPI] [Fintype I] {s : Hy (Sys I X)}

theorem genBase (hs : Good s) : Ev (GenBase N s) :=
  filter_all _i => (¡hs.galData).genBase (¡Freq.huge.one_lt).le

variable [Later] [EnergyAPI] {T : Hy ℝ}

theorem lin_stable (hs : Good s) (hT : Ev (T ∈ Icc 0 1)) : StableGen T (s.lin N) where
  time := hT
  gen := filter_all _i => (¡hs.genBase).lin_fgen (¡Freq.huge.one_lt).le isPreconnected_Icc
  flip := filter_all _i => fun u _ x => (¡hs.genBase).flip_lin u x
  prop ht := EnergyAPI.prop_lin hs (filter_all _i => Icc_subset_Icc_right (¡hT).2 ¡ht)

theorem gen_stable (hs : Good s) (f : Flavor) {r : Hy (ℝ → FSeq 3 I)}
    (hr : Ev (Admissible N R T r)) : StableGen T (s.gen N f r) where
  time := hr.mono fun h => h.time
  gen := filter_all _i => (¡hs.genBase).admissible_fgen (¡Freq.huge.one_lt).le f ¡hr
  flip := filter_all _i => fun _ hu x => (¡hs.genBase).flip_gen f ((¡hr).real _ hu) x
  prop := EnergyAPI.prop_gen hs f hr

end Good

namespace StableGen

variable [Freq] {T : Hy ℝ} {A : Hy (ℝ → FOp 3 I I)} (h : StableGen T A)
include h

theorem restrict {t : Hy ℝ} (ht : Ev (t ∈ Icc 0 T)) : StableGen t A where
  time := filter_all _i => Icc_subset_Icc_right (¡h.time).2 ¡ht
  gen := filter_all _i => (¡h.gen).mono isPreconnected_Icc (Icc_subset_Icc_right (¡ht).2)
  flip := filter_all _i => fun u hu => (¡h.flip) u (Icc_subset_Icc_right (¡ht).2 hu)
  prop hu := h.prop (filter_all _i => Icc_subset_Icc_right (¡ht).2 ¡hu)

end StableGen

/-- An input and output weight in the response estimate. Use `.sob j` or `.l2`. -/
def RespWt [Freq] (w : Hy (Wt (Λ 3 × I))) : Prop :=
  ∀ {U : Hy (FOp 3 I I)}, PropBounds U → OBd sharp w w U 1

theorem RespWt.sob [Freq] (j : ℝ) : RespWt (I := I) (vsob j) := fun h => h.sob j
theorem RespWt.l2 [Freq] : RespWt (I := I) 1 := fun h => h.l2

namespace StableGen

variable [Freq] {T : Hy ℝ} {A : Hy (ℝ → FOp 3 I I)} (h : StableGen T A)
variable [rel : GRel G b]
variable {w : Hy (Wt (Λ 3 × I))} (hw : RespWt w) (hb : sharp ≤ b)
variable {t τ C : Hy ℝ}
include h rel hw hb

theorem carry (ht : Ev (t ∈ Icc 0 T)) (hτ : Ev (τ ∈ Icc 0 t))
    {x : Hy (FSeq 3 I)} (hx : RBall G w x C) :
    RBall G w (Micro.prop A t τ x) C := by
  simpa only [one_mul] using ((hw (h.prop ht hτ)).mono hb).ap_right hx

variable {f : Hy (ℝ → FSeq 3 I)} (hf : Ev (ContinuousOn f (Icc 0 T)))
include hf

theorem response_gain (ht : Ev (t ∈ Icc 0 T)) (hτ : Ev (τ ∈ Icc 0 t))
    (hx : ∀ u : Hy ℝ, Ev (u ∈ Icc τ t) → RBall G w (f u) C) :
    RBall G w (respond A τ f t) (C * (t - τ)) :=
  respond_bound h.gen (filter_all _i => Icc_subset_Icc_right (¡ht).2 ¡hτ)
    ht (hτ.mono fun h => h.2) hf fun u hu =>
      h.carry hw hb ht (filter_all _i => Icc_subset_Icc_left (¡hτ).1 ¡hu) (hx u hu)

theorem response (ht : Ev (t ∈ Icc 0 T))
    (hx : ∀ u : Hy ℝ, Ev (u ∈ Icc 0 t) → RBall G w (f u) C) :
    RBall G w (respond A 0 f t) C :=
  (h.response_gain hw hb hf ht (ht.mono fun h => left_mem_Icc.mpr h.1) hx).trans
    (.of_abs_le (filter_all _i => by
      rw [sub_zero, abs_mul, abs_of_nonneg (¡ht).1]
      exact mul_le_of_le_one_right (abs_nonneg _) ((¡ht).2.trans (¡h.time).2)))

theorem response_exp (ht : Ev (t ∈ Icc 0 T)) {k : Hy ℝ} (hk : Ev (0 < k))
    (hx : ∀ u : Hy ℝ, Ev (u ∈ Icc 0 t) → RBall G w (f u) (C * Real.exp (k * u))) :
    RBall G w (respond A 0 f t) (C / k * Real.exp (k * t)) :=
  respond_exp h.gen (h.time.mono fun h => left_mem_Icc.mpr h.1)
    ht (ht.mono fun h => h.1) hf hk fun u hu => h.carry hw hb ht hu (hx u hu)

end StableGen

/-! ## Open propagation -/

class OpenEnergyAPI [Engine] : Prop where
  /-- Insertion open bound, both orientations. -/
  ins {I : Type} {X : Indices} [Fintype I] [Freq] [Later] {P : Hy Type} [Testable P]
      {s : Hy (Sys I X)} (hs : Good s) (f : Flavor) (t : Hy ℝ) {v : Family (P → FSeq 3 I)}
      (hv : ∀ i : Family P, InsInput (v i)) (p : Hy ℝ) (rev : Bool) :
      OpenOp sharp rev (fun i => s.ins N f t (v i) ∘ₗ projOp (fball p)) ((R/N) * p)
  /-- Open bound for propagation on data at scale p, in either orientation.
  Parameters i in a d-cluster. -/
  prop_gen {I : Type} {X : Indices} [Fintype I] [Freq] [Later] {P : Hy Type} [Testable P]
      {s : Hy (Sys I X)} (hs : Good s) (f : Flavor)
      {d T : Hy ℝ} (hd : Ev (1/2 ≤ d))
      {r : Family (P → ℝ → FSeq 3 I)} (hr : Ev (Cluster N R T d (range r)))
      {t τ : Hy ℝ} (ht : Ev (t ∈ Icc 0 T)) (hτ : Ev (τ ∈ Icc 0 t))
      {p : Hy ℝ} (hp : p ≲[sharp] d * N) (rev : Bool) :
      OpenOp sharp rev (fun i => prop (s.gen N f (r i)) t τ ∘ₗ projOp (fball p)) (Real.exp (R^2))

theorem cluster_half {n c T : ℝ} {S : Set (ℝ → FSeq 3 I)}
    (hr : ∀ r ∈ S, Admissible n c T r) : Cluster n c T (1/2) S where
  admissible := hr
  near _ hx _ hy t ht :=
    ((((hr _ hx).ball t ht).sub ((hr _ hy).ball t ht)).mono (le_of_eq (by ring))).wmono
      (vsob_mono (by norm_num))

theorem OpenEnergyAPI.prop_small [Engine] [OpenEnergyAPI] [Fintype I] [Freq] [Later]
    {P : Hy Type} [Testable P]
    {s : Hy (Sys I X)} (hs : Good s) (f : Flavor) {T : Hy ℝ}
    {r : Family (P → ℝ → FSeq 3 I)} (hr : Ev (∀ i, Admissible N R T (r i)))
    {t τ : Hy ℝ} (ht : Ev (t ∈ Icc 0 T)) (hτ : Ev (τ ∈ Icc 0 t))
    {p : Hy ℝ} (hp : p ≲[sharp] N) (rev : Bool) :
    OpenOp sharp rev (fun i => prop (s.gen N f (r i)) t τ ∘ₗ projOp (fball p)) (Real.exp (R^2)) := by
  have g : Ev (Cluster N R T (1/2) (range r)) := hr.mono fun h =>
    cluster_half (by rintro _ ⟨i, rfl⟩; exact h i)
  refine OpenEnergyAPI.prop_gen hs f (.of_forall le_rfl) g ht hτ (hp.trans ?_) rev
  apply sharp.of_at (sharp.const 2)
  exact .of_forall (by
    intro
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    exact le_of_eq (by ring))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf
