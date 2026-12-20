module
public import OAI.NumberTheory.HeckeWeil.EN.Reading
public import OAI.NumberTheory.HeckeWeil.AR.Flow

/-!
# Finite-time heating

Includes a little calculus of limit passages for rays built from tensor
pieces.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open Filter Topology AR OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped unitInterval

variable {s : Scale} {G : Geo s} {A B : Reg s}
variable {t u : ℝ}

/-- Motion for time `t` towards a ray, presented with its chord limit. -/
def Drift (t : ℝ) (r : ℝ → G A) (x x' : G A) : Prop :=
  Tendsto (fun d => chord x (r d) (fraction t d)) atTop (𝓝 x')

section
variable {r : ℝ → G A} {x x' : G A}

lemma Drift.tendsto (hx : Drift t r x x') :
    Tendsto (fun d => chord x (r d) (fraction t d)) atTop (𝓝 x') :=
  hx

lemma Drift.unique (hx : Drift t r x x') {x''} (hy : Drift t r x x'') : x' = x'' :=
  tendsto_nhds_unique hx hy

lemma Drift.dist_le (hx : Drift t r x x') {y y'} (hy : Drift t r y y') :
    dist x' y' ≤ dist x y :=
  le_of_tendsto' (hx.tendsto.dist hy.tendsto) (fun _ => dist_chord_base_le ..)

lemma Drift.congr (hx : Drift t r x x') {q} (h : ∀ᶠ d in atTop, r d = q d) :
    Drift t q x x' :=
  hx.tendsto.congr' (h.mono fun d hd => by rw [hd])

lemma Drift.tensor (hx : Drift t r x x') {q : ℝ → G B} {y y'} (hy : Drift t q y y') :
    Drift t (fun d => r d ⊗ₑ q d) (x ⊗ₑ y) (x' ⊗ₑ y') := by
  simp_rw [Drift, chord_tensor]
  exact tendsto_tensor hx hy

lemma Drift.act (hx : Drift t r x x') (g : Gate A B) :
    Drift t (fun d => g.act (r d)) (g.act x) (g.act x') := by
  simp_rw [Drift, ← g.act_chord]
  exact g.continuous_act.continuousAt.tendsto.comp hx.tendsto

lemma Drift.disp_gate (hx : Drift t r x x') (g : Gate A A)
    (h : ∀ᶠ d in atTop, g.act (r d) = r d) :
    g.disp x' ≤ g.disp x :=
  hx.dist_le ((hx.act g).congr h)

/-- Shear displacement cannot increase under a motion whose directions pass the test. -/
lemma Drift.disp (hx : Drift t r x x') {q : ℝ → G B} {y y'} (hy : Drift t q y y')
    (f : Value A B) (h : ∀ᶠ d in atTop, Emit (r d) f (q d)) :
    disp x' f y' ≤ disp x f y :=
  (hx.tensor hy).disp_gate (Gate.shear f) h

end

lemma drift_const (x c : G A) (t : ℝ) :
    Drift t (fun _ => c) x x := by
  simpa [Drift] using
    tendsto_chord (tendsto_const_nhds (x := x)) (tendsto_const_nhds (x := c))
      (show Tendsto (fraction t) atTop (𝓝 0) from
        tendsto_subtype_rng.mpr (tendsto_fraction t))

lemma drift_zero (x : G A) (t : ℝ) : Drift t (fun _ => 0) x x := drift_const ..

lemma drift_shift (x : G A) (ht : 0 ≤ t) : Drift t anchor x (shift x t) := by
  refine ((drift_zero x t).tendsto.shift tendsto_const_nhds).congr' ?_
  filter_upwards [eventually_ge_atTop t] with d hd
  simpa [anchor, fraction_mul ht hd] using (chord_shift x 0 0 d (fraction t d)).symm

lemma drift_heat (x : G (A ×ₑ B)) (t : ℝ) :
    Drift t (reading G A B) x (heat x t) := by
  rw [heat_eq_flow]
  refine (tendsto_flow ..).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with d hd
  rw [readDir_apply _ _ _ hd]

lemma tendsto_heat (x : G (A ×ₑ B)) (t : ℝ) :
    Tendsto (fun d => chord x (reading G A B d) (fraction t d)) atTop (𝓝 (heat x t)) :=
  drift_heat x t

lemma dist_heat (x y : G (A ×ₑ B)) (t : ℝ) :
    dist (heat x t) (heat y t) ≤ dist x y :=
  (drift_heat x t).dist_le (drift_heat y t)

/-- Heating a split point simply shifts its first factor. -/
lemma heat_tensor (a : G A) (b : G B) (ht : 0 ≤ t) :
    heat (a ⊗ₑ b) t = shift a t ⊗ₑ b :=
  (drift_heat ..).unique ((drift_shift a ht).tensor (drift_zero b t))

lemma heat_zero (ht : 0 ≤ t) :
    heat (0 : G (A ×ₑ B)) t = reading G A B t := by
  simpa [reading, anchor] using heat_tensor (0 : G A) (0 : G B) ht

section
variable (x : G (A ×ₑ B))

lemma heat_nonpos (ht : t ≤ 0) : heat x t = x := by
  rw [heat_eq_flow, flow_nonpos _ _ ht]

@[simp] lemma heat_time_zero : heat x 0 = x := heat_nonpos x le_rfl

lemma heat_add (ht : 0 ≤ t) (hu : 0 ≤ u) : heat x (t + u) = heat (heat x t) u := by
  simp only [heat_eq_flow]
  exact flow_add _ _ ht hu

lemma dist_heat_reading (ht : 0 ≤ t) :
    dist (heat x t) (reading G A B t) ≤ size x := by
  simpa only [size, heat_zero ht] using dist_heat x 0 t

lemma dist_heat_time (ht : 0 ≤ t) (hu : 0 ≤ u) :
    dist (heat x t) (heat x u) = |t - u| * Real.sqrt A.rate := by
  rw [heat_eq_flow, heat_eq_flow, dist_flow_time _ _ ht hu,
    readDir_apply _ _ _ zero_le_one, size_reading, abs_one, one_mul]

lemma dist_heat_self (ht : 0 ≤ t) :
    dist (heat x t) x = t * Real.sqrt A.rate := by
  simpa [abs_of_nonneg ht] using dist_heat_time x ht le_rfl

lemma heat_ray : IsRay (heat x) :=
  isRay_of_dist (fun _ _ => dist_heat_time x)

lemma chord_heat (ht : 0 ≤ t) (r : I) :
    chord x (heat x t) r = heat x (r * t) := by
  simpa using (heat_ray x).chord le_rfl ht r

lemma heat_approx (ht : 0 ≤ t) (r : I) :
    dist (heat x (r * t)) (chord x (reading G A B t) r) ≤ r * size x := by
  rw [← chord_heat x ht]
  exact (dist_chord_tip ..).trans
    (mul_le_mul_of_nonneg_left (dist_heat_reading x ht) r.property.1)

lemma heat_shift (a t : ℝ) : heat (shift x a) t = shift (heat x t) a := by
  rw [heat_eq_flow, heat_eq_flow, flow_shift]

lemma dil_heat [Conical G] {r : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    dil r (heat x t) = heat (dil r x) (r * t) := by
  rw [heat_eq_flow, heat_eq_flow]
  exact dil_flow _ hr x ht

lemma len_heat (ht : 0 ≤ t) : len (heat x t) = len x + A.rate * t := by
  apply tendsto_nhds_unique ((axialLen_lipschitz.continuous.tendsto _).comp (tendsto_heat x t))
  have h : Tendsto (fun d => (1 - (fraction t d : ℝ)) * len x) atTop (𝓝 (len x)) := by
    simpa using ((tendsto_fraction t).const_sub 1).mul_const (len x)
  refine (h.add_const _).congr' ?_
  filter_upwards [eventually_ge_atTop t] with d hd
  rw [Function.comp_apply, len_chord, len_reading, mul_left_comm _ A.rate, fraction_mul ht hd]

end

end OAI.NumberTheory.HeckeWeil.Ent
