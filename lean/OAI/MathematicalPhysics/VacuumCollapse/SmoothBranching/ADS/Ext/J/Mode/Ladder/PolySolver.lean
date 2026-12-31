module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Ladder.PolyAngle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Ladder.PolyMaterial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldLaws

/-!
# Joint packet solution

On a symmetric tensor source of packet form (after removing two
powers of the charge), solve the plane slot problem. We work at
the ideal key, or there with an extra admissible twist. Only in the
former case is there a slot. We solve in packets (after removing one
power of charge), thus also with clean uniqueness. The secular
coefficient is polynomial. We expose the leading symbol rule calculated
by the auxiliary-gauge and harmonic method; a transverse traceless
simplification comes later in the application.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Ladder

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Det
open scoped Matrix ComplexConjugate

variable [Zoom] [Request] [Design] [Forecast] {g : Setup}

namespace Row

variable (r : Row g)

/-- Scale factor for the secular coefficient. -/
def secular (b : Knobs → KC) : KC := (r.q : KC) ^ 2 * b r.desk

def slot (ℓ : K) : MF :=
  if ℓ = 0 then g.p.dual r.note else 0

theorem slot_zero : r.slot 0 = g.p.dual r.note := ite_eq_left rfl

variable [LightTheory]

theorem analysis : g.p.WaveAnalysis r.note :=
  (LightTheory.spectral g.hp).wave r.ne r.valid

theorem eliminator (ℓ : K) : g.p.LightLaws (r.label ℓ) :=
  (LightTheory.plane g.hp).light r.ne

theorem dual_ne : g.p.dual r.note ≠0 := by
  intro h
  have e := r.analysis.obs
  rw [h, listen_zero_left] at e
  exact zero_ne_one e

theorem slot_profile (ℓ : K) : Profile (r.label ℓ) (r.slot ℓ) := by
  unfold slot
  split
  · subst ℓ; rw [r.label_zero]; exact r.analysis.dual_profile
  · exact .zero

theorem waveSolution :
    g.p.rest.Solution (r.label 0) (r.slot 0) 0 1 (g.p.wave r.note) 0 := by
  rw [r.label_zero, r.slot_zero]
  refine ⟨r.analysis.wave_profile, r.analysis.wave_light, ?_, r.analysis.obs, fun _ => rfl⟩
  have e : g.p.Λ r.note = 0 := sub_self (g.p.baseKey r.r)
  rw [add_zero, r.analysis.density, e, mul_zero, zero_smul, zero_smul]

omit [LightTheory] in
theorem dual : g.p.dual r.note = g.p.toneDen g.σ (g.p.basis r.note) := by
  funext X
  unfold Plane.dual Plane.toneDen
  rw [← r.spin]
  simp only [Plane.clockRate, ← mul_div_assoc, mul_one]
  rfl

omit [LightTheory] in
theorem listen_dual (u : MF) :
    listen (g.p.dual r.note) u = g.p.coeff r.note (g.p.component g.σ u) := by
  rw [r.dual]
  unfold listen couple Plane.coeff
  refine congrArg pave (funext fun X => ?_)
  have pol (a : K) (i : Fin 4) :
      conj (Plane.pol g.σ a i) = Plane.pol (-g.σ) a i := by
    fin_cases i <;> simp [Plane.pol, KC.smul_def]
  have circ (a : K) (i j : Fin 4) :
      conj (Plane.circ g.σ a i j) = Plane.circ (-g.σ) a i j := by simp [Plane.circ, pol, map_ofNat]
  simp only [Plane.component, Plane.toneDen, EE.pair, bar_apply, Matrix.smul_apply,
    smul_eq_mul, KC.smul_def, map_mul, KC.conj_ofK, circ, Finset.mul_sum, mul_assoc]

end Row

section
omit [Request] [Design] [Forecast]

private theorem den_add (p : Plane) (τ : K) (u v : K4 → KC) :
    p.toneDen τ u + p.toneDen τ v = p.toneDen τ (u + v) := by
  funext X
  simp only [Pi.add_apply, Plane.toneDen, add_smul, smul_add]

private theorem den_smul (p : Plane) (τ : K) (u : K4 → KC) (a : KC) :
    p.toneDen τ (a • u) = a • p.toneDen τ u := by
  funext X
  simp only [Plane.toneDen, Pi.smul_apply, smul_eq_mul, mul_smul]
  rw [smul_comm _ a, smul_comm (p.A _) a]

private theorem den_zero (p : Plane) (τ : K) : p.toneDen τ 0 = 0 := by
  funext X; simp [Plane.toneDen]

private theorem coeff_mul (p : Plane) (n : Note) (u : K4 → KC) (a : KC) :
    p.coeff n (fun X => a * u X) = a * p.coeff n u := by
  rw [Plane.coeff, Plane.coeff, ← pave_const_mul]
  simp only [KC.smul_def]
  exact congrArg pave (funext fun _ => by ring)

private theorem coeff_zero (p : Plane) (n : Note) : p.coeff n 0 = 0 := by
  simp [Plane.coeff, pave_zero]

end

/-- Put a pair of scalar answers (same spin, opposite spin)
through gauge extension. -/
def Row.combine (r : Row g) (ℓ : K) (f : MF) (v w : K4 → KC) : MF :=
  g.p.aux (r.label ℓ) f +
    (g.p.extend (r.label ℓ) g.σ v + g.p.extend (r.label ℓ) (-g.σ) w)

variable [LightTheory] {ℓ : K}

omit [LightTheory] in
private theorem both {A : Type} [AddCommMonoid A] (f : K → A)
    {x : A} (h : x = f 1 + f (-1)) (g : Setup) :
    x = f g.σ + f (-g.σ) := by
  rcases g.spin with e|e
  · rw [e]; exact h
  · rw [e, neg_neg, add_comm]; exact h

theorem Row.combined (law : g.p.rest.FieldLaws) (r : Row g) {f : MF}
    (pf : Profile (r.label ℓ) f) (sf : SymF f) {v w : K4 → KC}
    (pv : Profile (r.label ℓ) v) (pw : Profile (r.label ℓ) w) {a : KC}
    (a0 : ℓ ≠0 → a = 0)
    (m0 : ℓ = 0 → g.p.coeff r.note v = 0)
    (ev : g.p.osc (r.label ℓ) g.σ v + g.p.forcing (r.label ℓ) g.σ f =
      a • g.p.basis r.note)
    (ew : g.p.osc (r.label ℓ) (-g.σ) w + g.p.forcing (r.label ℓ) (-g.σ) f = 0) :
    g.p.rest.Solution (r.label ℓ) (r.slot ℓ) f 0 (r.combine ℓ f v w) a := by
  have h := r.eliminator ℓ
  obtain ⟨pu, su⟩ := h.auxiliary pf sf
  obtain ⟨pv', sv⟩ := h.extension g.spin pv
  obtain ⟨pw', sw⟩ := h.extension g.spin.neg pw
  unfold Row.combine
  refine ⟨pu.add (pv'.add pw'), su.add (sv.add sw), ?_, ?_, ?_⟩
  · have res := both (fun τ => g.p.toneDen τ (g.p.forcing (r.label ℓ) τ f)) (h.residual pf sf) g
    rw [law.L_add pu.reg (pv'.add pw').reg, law.L_add pv'.reg pw'.reg,
      add_right_comm _ _ f, keepOff_add, res, keepOff_add,
      h.density g.spin pv, h.density g.spin.neg pw, add_comm, add_add_add_comm,
      den_add, den_add, ev, ew, den_zero, add_zero, den_smul, ← r.dual]
    by_cases e : ℓ = 0
    · rw [e, r.slot_zero]
    · rw [a0 e, zero_smul, zero_smul]
  · unfold Row.slot
    split
    next e =>
      have t := (h.component_ext g.spin.neg w).2
      rw [neg_neg] at t
      rw [listen_add_right, listen_add_right, r.listen_dual, r.listen_dual, r.listen_dual,
        h.component_aux g.spin, (h.component_ext g.spin v).1, t,
        coeff_zero, m0 e, add_zero, add_zero]
    · exact listen_zero_left _
  · intro n
    refine a0 ?_
    intro e
    rw [e, r.slot_zero] at n
    exact r.dual_ne n

omit [Request] [Design] [Forecast] [LightTheory] in
private theorem off_den (p : Plane) (τ : K) (v : K4 → KC) (X : K4) (i j : Fin 4)
    (h : i = 3 ∨ j = 3) : p.toneDen τ v X i j = 0 := by
  have e : Plane.pol τ (p.A (X 3))⁻¹ 3 = 0 := rfl
  rcases h with rfl|rfl <;> simp [Plane.toneDen, Plane.circ, e]

def tone (g : Setup) (ℓ τ : K) (f : Row g → MF) : Family g :=
  fun r X => r.scaleDown * g.p.forcing (r.label ℓ) τ (f r) X

omit [LightTheory] in
theorem Row.tone_small (r : Row g) (ℓ τ : K) (f : Row g → MF) (X : K4) :
    g.p.toneGet τ
      (small (fun r => g.p.rest.L (g.p.aux (r.label ℓ) (f r)) + f r) r) X =
      tone g ℓ τ f r X := by
  simp only [tone, small, Plane.forcing, Plane.toneGet, EE.pair, Pi.smul_apply,
    Matrix.smul_apply, smul_eq_mul, KC.smul_def, Finset.mul_sum]
  simp only [mul_left_comm r.scaleDown]

variable {d : ℕ} {f : Row g → MF} {F : PathPoint → KM}

theorem Tensor.profile_small (h : Tensor g ℓ d (small f) F) (r : Row g) :
    Profile (r.label ℓ) (f r) := by
  have he := (h.profile r).const_smul ((r.q : KC) ^ 2)
  rw [small, smul_smul, Row.scaleDown, mul_inv_cancel₀ (pow_ne_zero _ r.cne), one_smul] at he
  exact he

/-- Effective classical source after elimination; expressed
using full polarization. -/
def effective (g : Setup) (τ : K) (F A : PathPoint → KM) : PathPoint → KC :=
  fun z => readout g.p τ z (principal g.p z (A z) + F z)

/-- Remove a single power of charge. -/
def lightScale (f : Row g → MF) (r : Row g) : MF :=
  (r.q : KC)⁻¹ • f r

def leading (g : Setup) (V W : PathPoint → KC) : PathPoint → KM :=
  fun z => V z • principalWave g.p g.σ z + W z • principalWave g.p (-g.σ) z

structure Output (g : Setup) (ℓ : K) (d : ℕ) (F : PathPoint → KM)
    (u : Row g → MF) (b : Knobs → KC) : Prop where
  sec : Coin g (2 * (d + 422)) b
  off : ℓ ≠ 0 → b = fun _ => 0
  field : ∃ A : PathPoint → KM,
    let G := effective g g.σ F A
    let V := response g.p ℓ (g.σ - g.σ) (d + 422) G
    let W := response g.p ℓ (-g.σ - g.σ) (d + 422) (effective g (-g.σ) F A)
    (∀ z, (A z).IsSymm) ∧
    Tensor g ℓ (d + 425) (lightScale u) (leading g V W) ∧
    Symbol g ℓ (d + 423) V ∧
    ∀ z, transport g.p (g.σ - g.σ) V z + g.p.clockRate z.t * G z =
      g.p.clockRate z.t * b (face g.p z)

variable [PlaneTheory] [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]

theorem Tensor.reduced (h : Tensor g ℓ d (small f) F) (sf : ∀ r, SymF (f r)) :
    ∃ A : PathPoint → KM,
      (∀ z, (A z).IsSymm) ∧
      Tensor g ℓ (d + 280) (fun r => g.p.aux (r.label ℓ) (f r)) A ∧
      ∀ τ : K, UnitSign τ → Packet g ℓ (d + 422) (Ladder.tone g ℓ τ f) (effective g τ F A) := by
  obtain ⟨_, a⟩ := Bundle.auxiliary ⟨_, h⟩
  obtain ⟨A, a, sa⟩ := a.sym fun r =>
    ((r.eliminator ℓ).auxiliary (h.profile_small r) (sf r)).2.sym
  refine ⟨A, sa, a, fun τ ht => ?_⟩
  have res : Tensor g ℓ (d + 420)
      (small (fun r => g.p.rest.L (g.p.aux (r.label ℓ) (f r)) + f r))
      (fun z => principal g.p z (A z) + F z) := by
    rw [scale_add]; exact a.density.add (h.mono (by omega))
  refine (res.tone ht ?_).cong (fun r X => r.tone_small ..) (fun _ => rfl)
  intro r i j hi hj hij X
  have e := congrArg (fun u : MF => u X i j)
    ((r.eliminator ℓ).residual (h.profile_small r) (sf r))
  beta_reduce at e
  rw [keepOff_apply, ite_eq_right (not_or.mpr ⟨hi, hj⟩), Pi.add_apply, Matrix.add_apply] at e
  simp only [Pi.add_apply, Matrix.add_apply, off_den _ _ _ _ _ _ hij, add_zero] at e
  simp only [small, Pi.smul_apply, Pi.add_apply, Matrix.smul_apply, Matrix.add_apply, e, smul_zero]

omit [ElemTheory] in
theorem Answer.full_eqn {τ G v V b}
    (h : Answer g ℓ τ d (tone g ℓ τ f) G v V b) (r : Row g) :
    g.p.osc (r.label ℓ) τ (fun X => r.q * v r X) +
      g.p.forcing (r.label ℓ) τ (f r) =
      r.secular b • g.p.basis r.note := by
  funext X
  have e := h.equation r X
  rw [tone, Row.scaleDown, mul_inv_cancel_left₀ (pow_ne_zero _ r.cne)] at e
  exact e

variable [IntegrationTheory] [GenericTheory]

namespace Tensor

theorem solve_once (law : g.p.rest.FieldLaws) (h : Tensor g ℓ d (small f) F)
    (adm : Admissible g ℓ) (sf : ∀ r, SymF (f r)) :
    ∃ u b, Output g ℓ d F u b ∧
      ∀ r, g.p.rest.Solution (r.label ℓ) (r.slot ℓ) (f r) 0 (u r) (r.secular b) := by
  obtain ⟨A, sa, a, red⟩ := h.reduced sf
  obtain ⟨v, b, hv⟩ := (red _ g.spin).solve adm g.spin le_rfl
  obtain ⟨w, c, hw⟩ := (red _ g.spin.neg).solve adm g.spin.neg le_rfl
  let u := fun r : Row g => r.combine ℓ (f r) (fun X => r.q * v r X) (fun X => r.q * w r X)
  have off : ℓ ≠0 → b = fun _ => 0 := fun e => hv.off (fun h => e h.1)
  refine ⟨u, b, ⟨hv.sec, off, A, sa, ?_, hv.packet.symbol, hv.ray⟩, ?_⟩
  · have ext := (hv.packet.extend g.spin).add (hw.packet.extend g.spin.neg)
    refine ((a.inv.mono (by omega)).add ext).cong (fun r => ?_) (fun _ => zero_add _)
    rw [lightScale]
    unfold u Row.combine
    rw [hv.packet.extend_smul _ g.spin, hw.packet.extend_smul _ g.spin.neg, ← smul_add,
      smul_add, inv_smul_smul₀ r.cne]
  · intro r
    refine r.combined law (v := fun X => r.q * v r X) (w := fun X => r.q * w r X)
       (h.profile_small r) (sf r)
      ((hv.packet.profile r).const_smul (r.q : KC))
      ((hw.packet.profile r).const_smul (r.q : KC))
      ?_ ?_ (hv.full_eqn r) ?_
    · intro e; rw [Row.secular, off e, mul_zero]
    · intro e
      rw [coeff_mul, hv.meter e rfl, mul_zero]
    · have ne : -g.σ ≠ g.σ := by rcases g.spin with e|e <;> rw [e] <;> norm_num
      rw [hw.full_eqn r, Row.secular, hw.off (fun h => ne h.2), mul_zero, zero_smul]

/-- Joint clean solve. Use a second inhomogeneous solution, for
the solution as source, to witness cleanliness. -/
theorem solve (law : g.p.rest.FieldLaws) (h : Tensor g ℓ d (small f) F)
    (adm : Admissible g ℓ) (sf : ∀ r, SymF (f r)) :
    ∃ u b, Output g ℓ d F u b ∧
      ∀ r, g.p.rest.Clean (r.label ℓ) (r.slot ℓ) (f r) 0 (u r) (r.secular b) := by
  obtain ⟨u, b, T, S⟩ := h.solve_once law adm sf
  obtain ⟨_, _, t, -⟩ := T.field
  have tu : Tensor g ℓ (d + 426) (small u) (fun _ => 0) := by
    refine t.inv.cong (fun r => ?_) (fun _ => rfl)
    rw [lightScale, smul_smul, ← sq, inv_pow]; rfl
  obtain ⟨_, _, _, su⟩ := tu.solve_once law adm fun r => (S r).light.sym
  exact ⟨u, b, T, fun r => ⟨S r, r.slot_profile ℓ, h.profile_small r, _, _, su r⟩⟩

end Tensor

theorem Row.waveClean (law : g.p.rest.FieldLaws) (r : Row g) :
    g.p.rest.Clean r.note.lab (g.p.dual r.note) 0 1 (g.p.wave r.note) 0 := by
  have t : Tensor g 0 4 (small (fun r => g.p.wave r.note)) (fun _ => 0) := by
    refine Tensor.wave.inv.inv.cong (fun _ => ?_) (fun _ => rfl)
    rw [smul_smul, ← sq, inv_pow]; rfl
  obtain ⟨_, _, _, s⟩ := t.solve_once law .zero fun r => r.analysis.wave_light.sym
  rw [← r.label_zero, ← r.slot_zero]
  exact ⟨r.waveSolution, r.slot_profile _, .zero, _, _, s r⟩

theorem Row.pin (law : g.p.rest.FieldLaws) (r : Row g) {l : K} {f u a}
    (h : g.p.rest.Clean (r.label l) (r.slot l) f 0 u a)
    (b : KC) (hb : l ≠ 0 → b = 0) :
    g.p.rest.Clean (r.label l) (r.slot l) f b (u + b • g.p.wave r.note) a := by
  by_cases e : l = 0
  · subst l
    rw [r.label_zero, r.slot_zero] at h ⊢
    simpa using law.clean_add h (law.clean_smul (r.waveClean law) b)
  · rwa [hb e, zero_smul, add_zero]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Ladder
