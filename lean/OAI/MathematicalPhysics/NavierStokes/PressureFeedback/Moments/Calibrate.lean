module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Moments.MomentsFrame
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Moments.Stock
public import OAI.Analysis.AsymptoticField.MatrixJet
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Reader

/-!
# Calibrating moving measurements

A sample stencil is chosen once (standard finite). At every time use one
smooth raw profile per sample; after dividing these columns by their own
scalar masses, the measured test matrix stays close to the stencil.
Multiply targets by its inverse, giving exact moments at uniform
cost. All costs include **actual** dots through the requested count.

This file treats both momentum and beacon masks. In the latter,
measurements may not have spatial jet prices at all; only time jet
prices enter.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Moments
open Analysis.AsymptoticField Set
open scoped FastCol FastMatrix FastVJet Matrix Matrix.Norms.Elementwise

variable [Scale]

section Calibration

variable {ι : Type} [Fintype ι]
variable {I : Set 𝓡} {w : 𝓡 → ℝ} {d : Prop} {B A : ℝ} {t : 𝓡}

section Budget

variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {X₀ : ℕ → Type} [Model X X₀]
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {Y₀ : ℕ → Type} [Model Y Y₀]
variable {S : Set X} {F : X → Fan X} {f : X → Y}

/-! ## Whole-domain prices, including all requested slots -/

structure Budget (S : Set X) (F : X → Fan X) (f : X → Y) (A : ℝ) : Prop where
  reg : RegularOn f S
  pay : ∀ x ∈ S, Pay (F x) f x A

theorem Budget.mono (h : Budget S F f A) (ha : A ≤ B) : Budget S F f B :=
  ⟨h.reg, fun x hx => (h.pay x hx).mono ha⟩

theorem Budget.const (y : Y) : Budget S F (fun _ => y) ‖y‖ :=
  ⟨.const y, fun _ _ => .const y⟩

theorem Budget.sum [ModelVectorSpace Y Y₀] {g : ι → X → Y} (ha : 0 ≤ A)
    (h : ∀ i, Budget S F (g i) A) : Budget S F (fun x => ∑ i, g i x) A :=
  ⟨.sum (fun i _ => (h i).reg), fun x hx => .sum ha fun i _ => (h i).pay x hx⟩

theorem Budget.smul [ModelVectorSpace Y Y₀] {a : X → 𝓡} (ha : Budget S F a A) (h : Budget S F f B) :
    Budget S F (fun x => a x • f x) (A * B) :=
  ⟨ha.reg.smul h.reg, fun x hx => (ha.pay x hx).smul (h.pay x hx)⟩

theorem Budget.mul {a b : X → 𝓡} (ha : Budget S F a A) (h : Budget S F b B) :
    Budget S F (fun x => a x * b x) (A * B) :=
  ha.smul h

abbrev Pulse (I : Set 𝓡) (w : 𝓡 → ℝ) (d : Prop) :=
  Budget (Y := Y) I (fun t => tick d (w t))

abbrev Film (I : Set 𝓡) (w : 𝓡 → ℝ) (d : Prop) (s : Set AsymptoticVector3) :=
  Budget (Y := Y) (I ×ˢ univ) (fun p => dial d (w p.1) s)

theorem Budget.extend {s} {g : 𝓡 → Y} (h : Pulse I w d g A) :
    Film I w d s (fun p => g p.1) A :=
  ⟨h.reg.comp (RegularOn.id.fst) (fun _ hp => hp.1), fun (_, _) hp => (h.pay _ hp.1).extend⟩

abbrev resolution (B : ℝ) := steps (X := AsymptoticVector3) (bill B)⁻¹

variable {C : ℝ} {T : Set X} {g : X → Y}

theorem Budget.priced {u : TX → Y} (h : Film I w d (resolution B) u A) :
    Priced B I w d u A :=
  ⟨h.reg, fun t ht x => dial_paid (h.pay (t, x) ⟨ht, trivial⟩)⟩

theorem Budget.shrink (h : Budget S F f A) (hs : T ⊆ S) : Budget T F f A :=
  ⟨h.reg.mono hs, fun x hx => h.pay x (hs hx)⟩

theorem Budget.clock {s} {u : TX → Y} (h : Film I w d s u A) (ht : t ∈ I) (x : AsymptoticVector3)
    (hs : 0 ∈ s) : Pay (tick d (w t)) (fun v => u (v, x)) t A :=
  (dial_paid (h.pay _ ⟨ht, trivial⟩)).clock hs

variable [ModelVectorSpace Y Y₀]

theorem Budget.add (hf : Budget S F f A) (hg : Budget S F g C) :
    Budget S F (fun x => f x + g x) (max A C) :=
  ⟨hf.reg.add hg.reg, fun x hx => (hf.pay x hx).add (hg.pay x hx)⟩

end Budget

theorem Prices.tick_tiny (hp : Prices B I w) (ht : t ∈ I) :
    (tick d (w t)).Tiny (bill B)⁻¹ :=
  Moments.tick_tiny (hp.width t ht).2

theorem zero_resolution (hb : 1 < B) : 0 ∈ resolution B :=
  norm_zero.trans_le (by trop [hb])

/-! ## The measured matrix -/

namespace Sound

variable [DecidableEq ι] {M N : Matrix ι ι 𝓡}

theorem ne (h : Sound M) : M.det ≠ 0 := norm_pos_iff.mp (by rw [h.norm_det]; positivity)

theorem close (h : Sound M) (he : ‖N - M‖ < 1) : Sound N := by
  have hn : ‖N‖ ≤ 1 := um_pass he.le h.norm_le
  refine ⟨hn, um_eq h.norm_det (lt_of_le_of_lt ?_ he)⟩
  refine (RegularOn.det .id).lip_on_unit_ball (fun P hp => ?_) h.norm_le hn
  simpa using (JetBound.id (P := steps 1) hp (fun _ => id)).det

/-- Dimension-independent inverse budget on the unit group. -/
theorem jet (h : Sound M) : JetBound (steps 1) (fun P => P⁻¹) M 1 := by
  have hj := JetBound.id (P := steps 1) h.norm_le (fun _ => id)
  let e := Fintype.equivFin ι
  have hd : ‖(M.submatrix e.symm e.symm).det‖ = 1 := by
    rw [Matrix.det_submatrix_equiv_self, h.norm_det]
  have hi := (hj.submatrix e.symm e.symm).matInv
    (norm_pos_iff.mp (hd.symm ▸ one_pos)) (by rw [hd, one_pow])
  simpa [Matrix.inv_submatrix_equiv, Matrix.submatrix_submatrix] using hi.submatrix e e

end Sound

section
variable [DecidableEq ι] {M : 𝓡 → Matrix ι ι 𝓡}

/-- Budget entrywise for input and output (time varying). -/
theorem Pulse.inverse (hp : Prices B I w) (ha : 1 ≤ A) (hμ : (bill B)⁻¹ * A ≤ 1)
    (hs : ∀ t ∈ I, Sound (M t))
    (hm : ∀ i j, Pulse I w d (fun t => M t i j) A) (i j) :
    Pulse I w d (fun t => (M t)⁻¹ i j) (A ^ 2) := by
  have hr := RegularOn.of_entry (A := M) fun i j => (hm i j).reg
  refine ⟨(hr.matInv fun t ht => (hs t ht).ne).entry i j, fun t ht => ?_⟩
  have h0 := zero_le_one.trans ha
  have hc : Pay (tick d (w t)) M t A :=
    .pi h0 fun i => .pi h0 fun j => (hm i j).pay t ht
  have h := hc.after (tick_tiny (hp.width t ht).2) (hs t ht).jet one_pos ha hμ
  rw [div_one, mul_one] at h
  exact (h.apply i).apply j
end

/-- Raw moment integrands and weight functions. -/
structure Lump (B : ℝ) (I : Set 𝓡) (w : 𝓡 → ℝ) (d : Prop) (f : TX → 𝓡) : Prop where
  reg : RegularOn f (I ×ˢ univ)
  support : ∀ t ∈ I, ∀ x, B < ‖x‖ → f (t, x) = 0
  pay : ∀ t ∈ I, ∀ x, Pay (tick d (w t)) (fun v => f (v, x)) t (B ^ 10000)

def total (f : TX → 𝓡) (t : 𝓡) := spaceIntegral fun x => f (t, x)

variable {f : TX → 𝓡}

theorem Lump.space (h : Lump B I w d f) (ht : t ∈ I) :
    Spaceable (fun x => f (t, x)) :=
  ⟨(h.reg.comp ((RegularOn.const t).prod .id) (fun _ _ => ⟨ht, trivial⟩)).ni, B, h.support t ht⟩

theorem Lump.total (h : Lump B I w d f) (hp : Prices B I w) :
    Pulse I w d (total f) (B ^ 10003) := by
  let g := fun t x => f (t, x)
  refine ⟨RegOn.spaceIntegral_open (f := g) h.reg ⟨B, h.support⟩ hp.open_time, ?_⟩
  intro t ht
  have hb := hp.gt
  exact (pay_space (f := g) h.reg hp.open_time (by trop [hb]) h.support ht
    (h.pay t ht)).mono (by trop [hb])

def renorm (ω : TX → 𝓡) (t : 𝓡) := (total ω t)⁻¹

structure Mass (B : ℝ) (I : Set 𝓡) (w : 𝓡 → ℝ) (d : Prop) (ω : TX → 𝓡) : Prop
    extends Lump B I w d ω where
  nonneg : ∀ t ∈ I, ∀ x, 0 ≤ ω (t, x)
  lower : ∀ t ∈ I, (B ^ 1000)⁻¹ ≤ ‖total ω t‖

namespace Mass

variable {ω : TX → 𝓡}

theorem ne (h : Mass B I w d ω) (hb : 1 < B) (ht : t ∈ I) : total ω t ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by trop [hb]) (h.lower t ht))

theorem pulse (h : Mass B I w d ω) (hp : Prices B I w) :
    Pulse I w d (renorm ω) (B ^ 30000) := by
  have hb := hp.gt
  have p := h.total hp
  refine ⟨p.reg.inv (fun _ ht => h.ne hb ht), fun t ht => ?_⟩
  have hi : JetBound (steps (B ^ 1000)⁻¹) (fun z => z) (total ω t) ‖total ω t‖ :=
    JetBound.id le_rfl fun _ hv => le_trans hv (h.lower t ht)
  refine ((p.pay t ht).after (tick_tiny (hp.width t ht).2)
    (hi.inv (h.ne hb ht) le_rfl) ?_ ?_ ?_).mono ?_
  all_goals trop [hb, h.lower t ht]

theorem close (h : Mass B I w d ω) (hb : 1 < B) (ht : t ∈ I) (hf : Lump B I w d f)
    {r : 𝓡} {δ : ℝ} (hδ : 0 ≤ δ)
    (he : ∀ x, ‖f (t, x) - r • ω (t, x)‖ ≤ δ * ‖ω (t, x)‖) :
    ‖total f t * renorm ω t - r‖ ≤ δ := by
  have ho := h.space ht
  have hs := hf.space ht

  have hs' := ho.smul_left (.const r)
  have hi := norm_spaceIntegral_le_norm_spaceIntegral (hs.sub hs') ho (h.nonneg t ht) hδ he
  rw [spaceIntegral_sub hs hs', spaceIntegral_smul ho] at hi
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (h.ne hb ht))
  rw [← norm_mul, sub_mul, renorm, inv_mul_cancel_right₀ (h.ne hb ht)]
  exact hi

end Mass

theorem Lump.mass {ω} (h : Lump B I w d ω) (hb : 1 < B)
    (hp : ∀ t ∈ I, ∀ x, 0 ≤ ω (t, x))
    (hl : ∀ t ∈ I, ∃ x, ∀ y, ‖y - x‖ < (B ^ 100)⁻¹ → (B ^ 33)⁻¹ ≤ ‖ω (t, y)‖) :
    Mass B I w d ω := by
  refine ⟨h, hp, fun t ht => ?_⟩
  obtain ⟨x, hx⟩ := hl t ht
  simp_rw [← dist_eq_norm] at hx
  exact le_trans (by trop [hb]) (lower_spaceIntegral (by trop [hb]) (h.space ht) (hp t ht) hx)

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {J : Type} [AddCommGroup J] [Module 𝓡 J]

/-! ## Synthesis -/

abbrev Test (J Y : Type) [AddCommGroup J] [Module 𝓡 J] [AddCommGroup Y] [Module 𝓡 Y] :=
  TX → J →ₗ[𝓡] Y →ₗ[𝓡] 𝓡

def hit (L : Test J Y) (k : J) (v : TX → Y) (p : TX) := L p k (v p)

abbrev Requisition (J : Type) [AddCommGroup J] [Module 𝓡 J] := 𝓡 → J →ₗ[𝓡] 𝓡

variable {s : Set AsymptoticVector3} {L : Test J Y} {b : ι → J}

def Reads (L : Test J Y) (q : Requisition J) (u : TX → Y) (t : 𝓡) (k : J) : Prop :=
  Spaceable (fun x => hit L k u (t, x)) ∧ total (hit L k u) t = q t k

private theorem weighted {q u k} (c : ι → 𝓡) {f : ι → TX → 𝓡}
    (hs : ∀ i, Spaceable fun x => f i (t, x))
    (he : ∀ x, hit L k u (t, x) = ∑ i, c i • f i (t, x))
    (h : ∑ i, c i • total (f i) t = q t k) : Reads L q u t k := by
  have hp i := (hs i).smul_left (.const (c i))
  simp only [Reads, total, he]
  refine ⟨.sum fun i _ => hp i, ?_⟩
  rw [spaceIntegral_sum (fun i _ => hp i), ← h]
  exact Finset.sum_congr rfl fun i _ => spaceIntegral_smul (hs i) _

private theorem reads_all {q u} (hh : ∀ i, Reads L q u t (b i)) (k : J) (c : ι → 𝓡)
    (hc : ∑ i, c i • b i = k) : Reads L q u t k := by
  refine weighted (f := fun i => hit L (b i) u) c (fun i => (hh i).1) ?_ ?_
  · intro x
    rw [← hc]
    simp only [hit, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  · rw [← hc, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, (hh i).2]

variable {Y₀ : ℕ → Type} [Model Y Y₀]

/-- One raw profile; its normalized test hit samples the given column `r`. -/
structure Column (B : ℝ) (I : Set 𝓡) (w : 𝓡 → ℝ) (d : Prop) (s : Set AsymptoticVector3)
    (L : Test J Y) (b : ι → J) (r : ι → 𝓡) (δ : ℝ)
    (v : TX → Y) (ω : TX → 𝓡) : Prop where
  mass : Mass B I w d ω
  profile : Film I w d s v (B ^ 10000)
  test (i) : Lump B I w d (hit L (b i) v)
  error (i) : ∀ t ∈ I, ∀ x, ‖hit L (b i) v (t, x) - r i • ω (t, x)‖ ≤ δ * ‖ω (t, x)‖

/-- Linear synthesis of a profile for each measurement request;
at each point the profile lies in the span of the raw values. -/
structure CanRead (B : ℝ) (I : Set 𝓡) (w : 𝓡 → ℝ) (d : Prop) (s : Set AsymptoticVector3)
    (L : Test J Y) (b : ι → J) (v : ι → TX → Y)
    (F : Requisition J →ₗ[𝓡] (TX → Y)) : Prop where
  reads q : ∀ t ∈ I, ∀ k, Reads L q (F q) t k
  film q {A} : 0 ≤ A → (∀ i, Pulse I w d (fun t => q t (b i)) A) →
    Film I w d s (F q) (B ^ 200000 * A)
  shape (q p) : ∃ c : ι → 𝓡, F q p = ∑ j, c j • v j p

variable [DecidableEq ι] {v : ι → TX → Y} {ω : ι → TX → 𝓡}

section Synthesis

variable (b) (N : 𝓡 → Matrix ι ι 𝓡)

private def entry (q : Requisition J) (t : 𝓡) (j : ι) : 𝓡 :=
  ∑ i, (N t)⁻¹ j i * q t (b i)

variable (v ω)

private def synth : Requisition J →ₗ[𝓡] (TX → Y) where
  toFun q p := ∑ j, (renorm (ω j) p.1 * entry b N q p.1 j) • v j p
  map_add' q r := by
    funext p
    simp [entry, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' c q := by
    funext p
    simp [entry, mul_left_comm _ c, ← Finset.mul_sum, Finset.smul_sum, mul_smul]

end Synthesis

private theorem synth_reads {N : 𝓡 → Matrix ι ι 𝓡}
    (hn : (N t).det ≠ 0)
    (he : ∀ i j, N t i j = total (hit L (b i) (v j)) t * renorm (ω j) t)
    (hs : ∀ i j, Spaceable fun x => hit L (b i) (v j) (t, x))
    (q : Requisition J) (i) : Reads L q (synth b v ω N q) t (b i) := by
  let c j := renorm (ω j) t * entry b N q t j

  refine weighted (f := fun j => hit L (b i) (v j)) c (hs i) ?_ ?_
  · intro x
    change L (t, x) (b i) (∑ j, c j • v j (t, x)) = _
    simp only [map_sum, map_smul, hit]
  calc
    _ = ∑ j, N t i j * entry b N q t j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_eq_mul, mul_comm, he, mul_assoc]
    _ = _ := by
      change (N t *ᵥ ((N t)⁻¹ *ᵥ fun j => q t (b j))) i = _
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),
        Matrix.one_mulVec]

theorem calibrate [ModelVectorSpace Y Y₀]
    {M : Matrix ι ι 𝓡} {δ : ℝ}
    (hp : Prices B I w)
    (hb : ∀ k, ∃ c : ι → 𝓡, ∑ i, c i • b i = k)
    (hm : Sound M) (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (col : ∀ j, Column B I w d s L b (fun i => M i j) δ (v j) (ω j)) :
    ∃ F, CanRead B I w d s L b v F := by
  have hB := hp.gt
  let N t := Matrix.of fun i j => total (hit L (b i) (v j)) t * renorm (ω j) t
  have hs t (ht : t ∈ I) : Sound (N t) := by
    apply hm.close
    refine lt_of_le_of_lt ((Matrix.norm_le_iff hδ).mpr fun i j => ?_) hδ'
    exact (col j).mass.close hB ht ((col j).test i) hδ ((col j).error i t ht)
  refine ⟨synth b v ω N, ?_, ?_, ?_⟩
  · intro q t ht k
    obtain ⟨c, hc⟩ := hb k
    refine reads_all (synth_reads (hs t ht).ne (fun _ _ => rfl)
      (fun i j => ((col j).test i).space ht) q) k c hc
  · intro q A ha hq
    have hr j := (col j).mass.pulse hp
    have hn i j : Pulse I w d (fun t => N t i j) (B ^ 50000) :=
      ((((col j).test i).total hp).mul (hr j)).mono (by trop [hB])
    have hi := Pulse.inverse hp (by trop [hB]) (by trop [hB]) hs hn

    have he j : Pulse I w d (fun t => entry b N q t j) ((B ^ 50000) ^ 2 * A) :=
      Budget.sum (by positivity) fun i => (hi j i).mul (hq i)
    exact Budget.sum (by trop [hB, ha]) fun j =>
      (((hr j).mul (he j)).extend.smul (col j).profile).mono (by trop [hB, ha])
  · intro q p
    exact ⟨_, rfl⟩

end Calibration

/-!
## Normalizations shared by cavity moment constructions

* Price and gluing helpers; activating on the subdomain where a gate
  is positive, with a partition for nearly-internal gluing.
* Position `z` and pairings at position scale. Both prices and moment
  right hand sides are set in these normalized coordinates; this is
  how our bounds remain independent of jet degree.
-/

open HarmonicTransfer Slot Ports Filter
open scoped Topology

variable {B : ℝ} {I : Set 𝓡} {w : 𝓡 → ℝ} {d : Prop} {t : 𝓡}

/-! ### Activation and gluing -/

def gate := cramp (3 / 4) (1 / 8)

theorem gate_zero {x} (hx : x ≤ 3 / 4) : gate x = 0 :=
  cramp.left (by norm_num) hx

theorem gate_one {x} (hx : 7 / 8 ≤ x) : gate x = 1 :=
  cramp.right (by norm_num) (le_trans (by norm_num) hx)

theorem gate_nonneg (x) : 0 ≤ gate x := cstep_nonneg _

theorem regular_gate : Regular gate :=
  cramp.reg _ _

theorem jet_gate (x) : JetBound (steps 1) gate x 1 :=
  cramp.jetNorm (by simp [norm_ofNat_col])

theorem Ramp.pulse [Params] {V Γ p g} (h : Ramp B I V w d Γ p g) :
    Pulse I w d (fun t => gate (g t)) (B ^ 2) :=
  ⟨regular_gate.after h.reg_g, fun t ht =>
    ((h.paid_g t ht).pay.after (h.prices.tick_tiny ht) (jet_gate _) one_pos h.prices.gt.le
      (by trop [h.prices.gt])).mono (by simp)⟩

section Guard
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
variable [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀]
variable {S T : Set X} {g : X → 𝓡} {f : X → Y}

/-- An activation collar. -/
structure Guard (S T : Set X) (g : X → 𝓡) : Prop where
  source : IsOpen S
  reg : RegularOn g S
  enters : ∀ x ∈ S, 0 < g x → x ∈ T

theorem Guard.glue (h : Guard S T g) (hf : RegularOn f T)
    (hz : ∀ x ∈ S, g x ≤ 3 / 4 → f x = 0) : RegularOn f S := by
  exact regularOn_split h.source.uniqueDiffOn h.reg.ni h.reg.ni.continuousOn
    (by norm_num : (0 : 𝓡) < 3 / 4)
    ((RegularOn.const 0).congr fun x hx => hz x hx.1 hx.2.le)
    (hf.mono fun x hx => h.enters x hx.1 hx.2)

theorem Guard.budget {F A} (h : Guard S T g) (ha : 0 ≤ A) (hf : Budget T F f A)
    (hz : ∀ x ∈ S, g x ≤ 3 / 4 → f x = 0) : Budget S F f A := by
  refine ⟨h.glue hf.reg hz, fun x hx => ?_⟩
  rcases lt_or_ge 0 (g x) with hp | hp
  · exact hf.pay _ (h.enters _ hx hp)
  apply Charge.zero _ ha
  have hn := h.source.mem_nhds hx
  filter_upwards [hn, h.reg.ni.continuousOn.continuousAt hn
    (Iio_mem_nhds (hp.trans_lt (by norm_num : (0 : 𝓡) < 3 / 4)))] with y hy hy'
  exact hz y hy (le_of_lt hy')

end Guard

/-! ### Position prices and normalized fields -/

section
variable [Params]

theorem position_sub (t x y) : position t x - position t y = rStar⁻¹ • (x - y) := by
  rw [position, position, ← smul_sub, sub_sub_sub_cancel_right]

theorem regular_position : Regular (fun p : TX => position p.1 p.2) := by
  unfold position Slot.center
  fun_prop

section
variable [FarApart]

theorem Conditions.inverse (h : Conditions B I w) : ‖rStar⁻¹‖ ≤ B := by
  rw [norm_inv]
  exact (inv_anti₀ (by trop [h.gt]) h.small.le).trans_eq (inv_inv B)

theorem Conditions.boost (h : Conditions B I w) : ‖boost‖ ≤ B := by
  rw [norm_boost]
  trop [h.lower]

theorem Conditions.center_pay (h : Conditions B I w) (ht : t ∈ I) :
    Pay (tick d (w t)) center t B := by
  have hu : (tick d (w t)).Unit :=
    tick_unit ((h.width t ht).2.trans (by trop [h.gt]))
  have hi : Pay (tick d (w t)) (fun t => t) t 1 :=
    hu.centered.unshift le_rfl (h.duration t ht)
  exact (((Charge.const 1).sub hi).smul (.const _)).mono (by simpa using h.boost)

theorem position_clock {f : 𝓡 → AsymptoticVector3}
    (h : Conditions B I w) (ht : t ∈ I) (hf : Pay (tick d (w t)) f t B) :
    Pay (tick d (w t)) (fun u => position u (f u)) t (B ^ 2) :=
  ((Charge.const _).smul (hf.sub (h.center_pay ht))).mono
    (by rw [max_self, sq]; exact mul_le_mul_of_nonneg_right h.inverse hf.nonneg)

theorem position_pay {s : Set AsymptoticVector3} {x : AsymptoticVector3} {f : Profile}
    (h : Conditions B I w) (ht : t ∈ I)
    (hf : Pay (dial d (w t) s) f (t, x) B) :
    Pay (dial d (w t) s) (fun p => position p.1 (f p)) (t, x) (B ^ 2) :=
  ((Charge.const _).smul (hf.sub (h.center_pay ht).extend)).mono
    (by rw [max_self, sq]; exact mul_le_mul_of_nonneg_right h.inverse hf.nonneg)

/-- Position is stable on a small physical ball. -/
theorem Conditions.position_diff (h : Conditions B I w) (t x y) :
    ‖position t x - position t y‖ ≤ B * ‖x - y‖ := by
  rw [position_sub, norm_smul]
  exact mul_le_mul_of_nonneg_right h.inverse (norm_nonneg _)

end

theorem reg_eq [HarmCol] [HarmColShift] {n} (h : CJ n) (t x) :
    regField h x = VJet.ceval (Nscl • down t h) (position t x) := by
  rw [down, VJet.ceval_smul, VJet.ceval_cdown, smul_inv_smul₀ Nscl_pos.ne',
    position, ← mul_smul, rStar, div_eq_mul_inv, mul_inv_rev, inv_inv,
    inv_mul_cancel_left₀ Nscl_pos.ne', ← smul_add, add_sub_cancel]
  rfl

/-- Inward jet target as functional on normalized singular fields. -/
def address : Jet →ₗ[𝓡] Jet →ₗ[𝓡] 𝓡 :=
  (Nscl * rStar ^ 3) • ((ContinuousLinearMap.coeLM 𝓡).comp VJet.cform.toLinearMap).flip

theorem address_nscl (b j) : address b (Nscl • j) = target b j := by
  rw [map_smul, smul_eq_mul]
  change Nscl * (Nscl * rStar ^ 3 * VJet.cform j b) = _
  rw [← mul_assoc, ← mul_assoc, ← sq]
  rfl

theorem address_bound [FarApart] (b : Jet) {j} (hj : ‖j‖ ≤ 1) :
    ‖address b j‖ ≤ ‖b‖ := by
  change ‖Nscl * rStar ^ 3 * VJet.cform j b‖ ≤ _
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by trop [])).trans
    ((VJet.norm_cform_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hj))

end

theorem jet_exterior [HarmCol] {n} {j : CJ n} {x} (hj : ‖j‖ ≤ 1) (hx : 1 ≤ ‖x‖) :
    JetBound (steps 1) (VJet.couter j) x 1 :=
  (VJet.cjet_couter_far hj hx).right fun _ hv =>
    ⟨by simp, le_trans hv hx⟩

theorem reg_exterior [HarmCol] {n} (j : CJ n) : RegularOn (VJet.couter j) {0}ᶜ :=
  NearlyInternal.RegOn.couter (RegularOn.const j) .id fun _ hx => hx

/-! ### Sample tolerance -/

/-- Cutoff at accuracy δ, also our target error per matrix entry. -/
structure Window (B δ : ℝ) (χ : AsymptoticVector3 → 𝓡) : Prop extends BallMask 0 δ χ where
  gt : 1 < B
  lt : δ < 1
  lower : B⁻¹ ≤ δ

theorem window {ε} (hb : 1 < B) (he : ε < 1) :
    ∃ δ χ, ε < δ ∧ Window B δ χ := by
  obtain ⟨δ, hl, hu⟩ := exists_between (max_lt he (by trop [hb] : B⁻¹ < 1))
  obtain ⟨hl, hl'⟩ := max_lt_iff.mp hl
  obtain ⟨χ, hc⟩ := exists_ballMask (0 : AsymptoticVector3) (by trop [hb, hl'] : 0 < δ)
  exact ⟨δ, χ, hl, hc, hb, hu, hl'.le⟩

namespace Window

variable {δ : ℝ} {χ : AsymptoticVector3 → 𝓡}

theorem pos (h : Window B δ χ) : 0 < δ :=
  lt_of_lt_of_le (by trop [h.gt]) h.lower

theorem at_unit (h : Window B δ χ) {x} {a : Cyl} (hx : χ (x - a.point) ≠ 0) :
    ‖x‖ = 1 :=
  um_eq a.norm_point ((h.size hx).trans_lt h.lt)

end Window

end PressureFeedback.Moments

end

end OAI.MathematicalPhysics.NavierStokes
