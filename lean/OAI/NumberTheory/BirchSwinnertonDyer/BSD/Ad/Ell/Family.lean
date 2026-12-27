module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell.Layer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell.Gate

/-!
# Theta family of gate blocks

For a grid layer. The cusp rates, near-ray approximation at every cusp,
and period of the family up to projective scalar. On a sheet, relating
the exit family J to that same M gate. Log costs in RMS over grid indices.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell

open Theta MatU Filter Topology Info
open scoped UpperHalfPlane MatrixGroups Matrix.Norms.Elementwise

/-- Scalar RMS estimate. -/
structure SmallAvg {X : Type} (f : X → ℝ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  le : avg (fun x => f x ^ 2) ≤ C^2

/-- RMS bound for the logarithmic norms. -/
@[expose] def Budget {X : Type} (g : X → Gl) (C : ℝ) : Prop :=
  ∃ f, SmallAvg f C ∧ ∀ x, (g x).Bound (f x)

section
variable {X Y : Type} {f g : X → ℝ} {u : X → Gl} {a b : ℝ}

lemma SmallAvg.mono (h : SmallAvg f a) (ha : a ≤ b) : SmallAvg f b :=
  ⟨h.nonneg.trans ha, h.le.trans (pow_le_pow_left₀ h.nonneg ha _)⟩

lemma Budget.mono (h : Budget u a) (ha : a ≤ b) : Budget u b :=
  let ⟨f,hf,hv⟩ := h
  ⟨f,hf.mono ha,hv⟩


variable [Finite X]

lemma SmallAvg.const [Nonempty X] (ha : 0 ≤ a) : SmallAvg (fun _ : X => a) a :=
  ⟨ha,by simp⟩

lemma SmallAvg.add (h : SmallAvg f a) (h' : SmallAvg g b) :
    SmallAvg (fun x => f x + g x) (a+b) := by
  refine ⟨add_nonneg h.nonneg h'.nonneg,?_⟩
  have cs : avg (fun x => f x * g x) ≤ a*b := by
    apply le_of_sq_le_sq _ (mul_nonneg h.nonneg h'.nonneg)
    rw [mul_pow]
    apply le_trans _ (mul_le_mul h.le h'.le (avg_nonneg fun _ => sq_nonneg _) (sq_nonneg _))
    obtain ⟨_⟩ := nonempty_fintype X
    simp only [avg_eq_expect]
    exact Finset.expect_mul_sq_le_sq_mul_sq ..
  simp only [add_sq, mul_assoc, avg_add, avg_mul]
  exact add_le_add (add_le_add h.le (mul_le_mul_of_nonneg_left cs (by norm_num))) h'.le

lemma Budget.uniform [Nonempty X] (h : ∀ x, (u x).Bound a) : Budget u a :=
  ⟨_, SmallAvg.const (h (Classical.ofNonempty)).nonneg, h⟩

variable [Finite Y] [Nonempty Y]

lemma SmallAvg.fst (h : SmallAvg f a) : SmallAvg (fun d : X × Y => f d.1) a :=
  ⟨h.nonneg,(avg_fst (fun x => f x ^ 2)).le.trans h.le⟩

lemma SmallAvg.snd (h : SmallAvg f a) : SmallAvg (fun d : Y × X => f d.2) a :=
  ⟨h.nonneg,(avg_snd (fun x => f x ^ 2)).le.trans h.le⟩

end

/-- Global scalar as block family. -/
@[expose] def scal {D : Type} (c : ℂˣ) : D → Gl := fun _ => scalar _ c

/-- Gate lifted from the classical label to all frequencies. -/
@[expose] def bit {X A : Type} (f : X → Gl) : X × A → Gl := fun d => f d.1

/-- Gate depending on frequency alone. -/
@[expose] def ghost {X A : Type} (f : A → Gl) : X × A → Gl := fun d => f d.2

/-- Block ray. -/
@[expose] def runup {X A : Type} (f : X → V) (w : A → V) (t : ℝ) : X × A → Gl :=
  fun d => rise t (f d.1) (w d.2)

namespace Layer

variable (l : Layer)

lemma avg_f (g) : SmallAvg (fun x => depth (l.f g x)) 9 :=
  ⟨by norm_num,(l.f_depth g).trans (by norm_num)⟩

lemma avg_w (g) : SmallAvg (fun a => depth ((2:ℝ) • l.w g a)) 9 :=
  ⟨by norm_num,(l.w_depth g).trans (by norm_num)⟩


/-- Gate family. -/
def gate (τ : ℍ) : l.D → Gl := fun d => mg τ (tile third d.1) (tile third d.2)

lemma gate_analytic (τ : ℍ) (d : l.D) :
    AnalyticAt ℂ (fun z => ((l.gate (UpperHalfPlane.ofComplex z)) d).mat) τ :=
  mg_analytic (dlat_tile_pos _) (dlat_tile_double_pos _) _


lemma gate_period (τ : ℍ) (γ : SL(2,ℤ))
    (h : (↑(labelSL γ) : SL(2,ZMod (level (3*l.N)))) = 1) :
    ∃ c, l.gate (γ • τ) = scal c * l.gate τ := by
  obtain ⟨c,hc⟩ := mg_period _ _ h
  refine ⟨c τ, funext fun d => hc _ _ _ ?_ ?_ (dlat_tile_pos _) (dlat_tile_double_pos _)⟩
  · simpa using l.f_deno 1 d.1
  · simpa using l.w_deno 1 d.2

lemma gate_modular (γ : SL(2,ℤ)) :
    ∃ u : Gl, u.Unitary ∧ ∀ τ : ℍ, ∃ c, ∀ d,
      (scal c * l.gate (γ • τ) : l.D → Gl) d =
        mg τ (l.f (labelSL γ⁻¹) d.1) (l.w (labelSL γ⁻¹) d.2) * u := by
  obtain ⟨c,u,hu,he⟩ := mg_modular γ
  refine ⟨u,hu,fun τ => ⟨(c τ)⁻¹,fun d => ?_⟩⟩
  simp only [scal, Pi.mul_apply, gate]
  rw [he _ _ _ (dlat_tile_pos _) (dlat_tile_double_pos _), scalar_inv,
    mul_assoc (scalar ..), inv_mul_cancel_left]
  rfl


private lemma mg_cost_frac (τ : ℍ) (v w : V)
    (hv : 0 < dlat v) (hw : 0 < dlat ((2:ℝ) • w)) (r u : Gl) (C : ℝ)
    (h : (mg τ (frac v) w * r).Bound C) :
    (mg τ v w * u * (right (floors v) * u)⁻¹ * r).Bound C := by
  have hv' : 0 < dlat (frac v) := by
    rwa [frac_def, sub_eq_add_neg, ← map_neg, dlat_add_zcast]
  have e := mg_add (τ := τ) hv' hw (floors v)
  rw [add_comm, zcast_add_frac] at e
  rw [mul_inv_rev, ← mul_assoc _ u⁻¹, mul_inv_cancel_right, e,
    mul_inv_cancel_right, mul_assoc]
  exact (unitary_left ..).bound_mul h


/-- Cusp rate ray approximates inverse gate: after composition,
log cost uniformly bounded in every cusp. We allow a scalar
and an X-only unitary on the right of the gate. -/
lemma gate_cusp :
    ∃ C ≥ 1, ∀ (l : Layer) (γ : SL(2,ℤ)),
      let g := labelSL γ⁻¹
      ∃ v : l.X → Gl, (∀ x, (v x).Unitary) ∧
        ∀ (τ : ℍ), 1 ≤ τ.im → ∃ c, ∀ t : ℝ, |t - τ.im| ≤ 1 →
          Budget (scal c * l.gate (γ • τ) * (bit v)⁻¹ *
            runup (fun x => frac (l.f g x)) (l.w g) t) C := by
  obtain ⟨C,hC,h⟩ := mg_cusp
  refine ⟨C+(9+9), by linarith, ?_⟩
  intro l γ g
  obtain ⟨u,hu,he⟩ := l.gate_modular γ
  refine ⟨fun x => right (floors (l.f g x)) * u,
    fun _ => (unitary_right _).mul hu, fun τ hτ => ?_⟩
  obtain ⟨c,hc⟩ := he τ
  refine ⟨c,fun t ht => ⟨_, (SmallAvg.const (by linarith : 0 ≤ C)).add
    ((l.avg_f g).fst.add (l.avg_w g).snd), fun d => ?_⟩⟩
  rw [Pi.mul_apply, Pi.mul_apply, hc]
  have hv := l.f_pos g d.1
  have hw := l.w_pos g d.2
  apply mg_cost_frac _ _ _ hv hw
  have hv' : 0 < dlat (frac (l.f g d.1)) := by
    rwa [frac_def, sub_eq_add_neg, ← map_neg, dlat_add_zcast]
  refine h τ hτ t ht _ _ hv' hw _ ?_
  rw [neg_add, Real.exp_add, ← depth_frac (l.f g d.1),
    exp_neg_depth _ hv', exp_neg_depth _ hw]

variable {H : ℝ} (s : Sheet H) {k : ℕ}

/-- Gate for exit: bit blocks normalized for analytic dependence
on elliptic variable (up to phases). -/
def wing (z : l.X → ℂ) (d : l.D) : Gl :=
  jg s.τ (l.arg s z d.1) (l.w s.g d.2)

variable (hk : k = l.P^2)

lemma wing_cont {z} (hz : z ∈ (l.run s hk).arena) : ContinuousAt (l.wing s) z :=
  continuousAt_pi.mpr fun d =>
    (jg_cont (l.arg_pos s hk hz d.1) (l.w_pos s.g d.2)).comp
      (f := fun z => l.arg s z d.1) (continuousAt_const.add (continuous_apply _).continuousAt)

lemma wing_phase (z : ℂ → l.X → ℂ) (t : ℂ) (ha : ∀ x, AnalyticAt ℂ (fun u => z u x) t)
    (hz : z t ∈ (l.run s hk).arena) :
    ∃ c : ℂ → l.X → ℂˣ, (∀ u x, ‖(c u x : ℂ)‖ = 1) ∧
      ∀ d : l.D, AnalyticAt ℂ (fun u => (l.wing s (z u) d * scalar _ (c u d.1)).mat) t := by
  choose c hc h using fun x => jg_phase (l.arg_pos s hk hz x)
  refine ⟨fun u x => c x (l.arg s (z u) x), fun _ _ => hc _ _, fun d =>
    (h d.1 _ (l.w_pos s.g d.2)).comp (f := fun u => l.arg s (z u) d.1) ?_⟩
  exact analyticAt_const.add (ha d.1)


lemma box_control (H : ℝ) :
    ∃ C ≥ 1, ∀ s : Sheet H, Control s.τ C := by
  obtain ⟨C,hC,h⟩ := laws.compact (box_compact H) (fun _ h => h.1) (fun _ h => h.2.2)
  exact ⟨C,hC,fun s => h _ s.mem⟩


private lemma exp_dlat {v} (h : 0 < dlat v) : Real.exp (-depth v) ≤ dlat v :=
  (exp_neg_depth v h).le.trans (dstar_le _)


variable {C : ℝ} (hC : 1 ≤ C) (h : Control s.τ C)
include hC h

lemma wing_start :
    ∃ c v, Budget v (C+9) ∧
      l.wing s (l.run s hk).start = scal c * l.gate (s.γ • s.τ) * bit v := by
  obtain ⟨u,hu,he⟩ := l.gate_modular s.γ
  obtain ⟨c,hc⟩ := he s.τ
  let n (x) := Theta.N s.τ (l.f s.g x)
  have hp (x) : 0 < n x := N_pos (l.f_pos s.g x)
  let r (x) := Units.mk0 (n x : ℂ) (by exact_mod_cast (hp x).ne')
  have hn (x) : ‖(r x : ℂ)‖ = n x := by simp [r, abs_of_pos (hp x)]
  refine ⟨c,fun x => u⁻¹ * scalar _ (r x), ⟨_, (SmallAvg.const (by linarith : 0 ≤ C)).add
    (l.avg_f s.g), fun x => hu.inv.bound_mul ?_⟩, funext fun d => ?_⟩
  · have hv := l.f_pos s.g x
    exact cost_scalar ((hn x).le.trans (h.n_bound hv)) (by rw [hn]; exact h.n_inv_bound hv)
      (exp_dlat hv)
  rw [wing, arg_start, Pi.mul_apply, hc, bit, ← mul_assoc, mul_inv_cancel_right,
    jg_ell (l.f_pos ..) (l.w_pos ..) (r _) rfl]
  rfl

omit hC h in
private lemma avg_escape (k : ℕ) :
    SmallAvg (fun x => 10*k + depth (l.f s.g x) + boxL H) (10*k+9+boxL H) :=
  ((SmallAvg.const (by positivity : 0 ≤ (10:ℝ)*k)).add (l.avg_f s.g)).add
    (SmallAvg.const (boxL_pos H).le)


lemma wing_bounded :
    ∃ B, ∀ z ∈ (l.run s hk).arena, Budget (l.wing s z) B := by
  have ht := (l.avg_escape s k).add (l.avg_escape s k)
  refine ⟨_,fun z hz => ⟨_,(SmallAvg.const (by linarith : 0 ≤ 2*C)).add
    (ht.fst.add (l.avg_w s.g).snd),fun d => ?_⟩⟩
  have hw := l.w_pos s.g d.2
  have hv := l.arg_pos s hk hz d.1
  apply cost_both (by rw [wing, jg_mat hv hw]; exact h.j_bound hv hw)
  have hd := (l.arena_distance s hk hz d.1).trans (min_le_left ..)
  rw [neg_add, Real.exp_add, neg_add, Real.exp_add, ← sq]
  exact mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le hd _) (exp_dlat hw)
    (Real.exp_pos _).le (sq_nonneg _)


end Layer


/-- Family of tiny holomorphic-error blocks. The factor extends
locally with frequency-uniform control over the entire small disk,
and determinant independent of frequency. -/
structure SmallDisk (A : Type) (C : ℝ) where
  u : A → ℂ → Gl
  zero (a) : u a 0 = 1
  analytic (a z) : ‖z‖ < C⁻¹ → AnalyticAt ℂ (fun zz => (u a zz).mat) z
  bound (a z) : ‖z‖ < C⁻¹ → ‖(u a z).mat‖ ≤ C ∧ ‖(u a z)⁻¹.mat‖ ≤ C
  det (a b z) : ‖z‖ < C⁻¹ → (u a z).det = (u b z).det

@[expose] def Floats {X A : Type} (b : X × A → Gl) (C : ℝ) (k : ℕ) : Prop :=
  ∃ (U : SmallDisk A C) (z : X → ℂ), (∀ x, ‖z x‖ ≤ Real.exp (-10 * k)) ∧
    ∀ x a, b (x,a) = U.u a (z x)


private lemma factor_disk {A : Type} (w : A → V)
    (hw : ∀ a, 0 < dlat ((2:ℝ) • w a))
    {C : ℝ} (hC : 1 ≤ C) {τ : ℍ} (F : Factor τ C) :
    ∃ U : SmallDisk A C, ∀ a z, ‖z‖ < C⁻¹ → (U.u a z).mat = F.U (w a) z := by
  let u a z := unitize (F.U (w a) z)
  have he a z (hz : ‖z‖ < C⁻¹) : (u a z).mat = F.U (w a) z :=
    unitize_mat (F.u_bound (hw a) hz).isUnit
  refine ⟨⟨u, fun a => MatU.ext ?_, fun a z hz => ?_, fun a z hz => ?_, fun a b z hz => ?_⟩,
    he⟩
  · rw [he _ _ (by rw [norm_zero]; positivity), F.u_zero (hw a), mat_one]
  · apply (F.analytic (hw a) hz).congr
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hz)] with x hx
    exact (he a x hx).symm
  · rw [mat_inv, he _ _ hz]
    have h := F.u_bound (hw a) hz
    exact ⟨h.norm_le,h.inv_le⟩
  · rw [det_eq,det_eq,he _ _ hz,he _ _ hz,F.u_det (hw a) hz,F.u_det (hw b) hz]


namespace Layer

variable (l : Layer) {H : ℝ} (s : Sheet H) {k : ℕ} (hk : k = l.P^2)

/-- Diagonal Fourier tag. -/
@[expose] def tag (t : l.X → l.A) : l.D → Gl :=
  fun d => diag (fun i => chi i (t d.1) d.2)


/-- Separated template at a hit knot. Modulo the Fourier tag, the
correction is a product of low-cost bit-only, frequency-only, and
tiny holomorphic factors. -/
theorem wing_hit {C : ℝ} (hC : 1 ≤ C) (h : Control s.τ C)
    (hole : Exit.hole k < C⁻¹)
    {z} (hz : z ∈ (l.run s hk).arena) {n} (hn : (l.run s hk).Near z n) :
    ∃ a b u p, Budget a (2*C + (10*k + 9 + boxL H)) ∧
      Budget b (2*C + 9) ∧ Floats u C k ∧ Budget p 0 ∧
      l.wing s z = l.tag (l.twist s.g n) * (bit a * (ghost b * (u * bit p))) := by
  obtain ⟨F⟩ := h.factor
  have hw := l.w_pos s.g
  obtain ⟨U,hu⟩ := factor_disk _ hw hC F
  let δ x := z x - (l.run s hk).knot n x
  have hδ x : ‖δ x‖ < C⁻¹ := (hn x).trans_lt hole
  let v x := (ell s.τ).symm (δ x)
  let i x := floors (l.f s.g x) + n x
  have hv x : 0 < dlat (v x) := by
    have h₀ := l.arg_pos s hk hz x
    rw [l.arg_near s hk z n, map_add, ContinuousLinearEquiv.symm_apply_apply,
      dlat_add_zcast] at h₀
    exact h₀
  have hd := l.arena_sub_knot s hk hz n
  have hne x : δ x ≠ 0 := norm_pos_iff.mp ((Real.exp_pos _).trans_le (hd x))
  choose r hr hleft using fun x => left_tile (n := l.N) s.g (i x) (v x) third
  have ha x := F.a_bound (hne x) (hδ x)
  have hb y := F.b_bound (hw y)
  have hc : 0 ≤ 2*C := by linarith
  refine ⟨fun x => r x * unitize (F.A (δ x)), fun y => unitize (F.B (l.w s.g y)),
    fun d => U.u d.2 (δ d.1), fun x => right (i x),
    ⟨_,(SmallAvg.const hc).add (l.avg_escape s k),fun x =>
      (hr x).bound_mul (cost_unitize (ha x) (hd x))⟩,
    ⟨_,(SmallAvg.const hc).add (l.avg_w s.g),fun y => cost_unitize (hb y) (exp_dlat (hw y))⟩,
    ⟨U,δ,hn,fun _ _ => rfl⟩,
    .uniform (fun _ => (unitary_right _).bound),
    funext fun ⟨x,y⟩ => ?_⟩
  have hj : jg s.τ (δ x) (l.w s.g y) =
      unitize (F.A (δ x)) * unitize (F.B (l.w s.g y)) * U.u y (δ x) := by
    apply MatU.ext
    rw [mat_mul, mat_mul, unitize_mat (ha x).isUnit, unitize_mat (hb y).isUnit, hu _ _ (hδ x),
      jg_mat (hv x) (hw y)]
    exact F.mul_eq (hw y) (hne x) (hδ x)
  dsimp only [wing,Pi.mul_apply,bit,ghost]
  rw [l.arg_near s hk z n, jg_add (hv x) (hw y), hj, w, hleft x y]
  simp only [mul_assoc]
  rfl

end Layer
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell
