module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Model.Weight
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CHwords.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CI.Spec

/-!
# Interpretation of the formal weights; drift and blank calibration

The formal calculation of §CHwords is carried out with an abstract
coefficient algebra. Here we interpret in actual germs. The formal
weights give the expected estimates, by induction. The distinction
between charging η with weight one or not is convenient: we get the
weaker exponent −ε per weight in the former case, −0.0009 in the latter.

We use in particular the relations attached to the positive block.
* In the drift D, we see the leading sums of the error logs; everything
  else has high weight or is scaled by the action unit. Thus D is
  calibrated after normalizing by the number of bottom ticks.
* And in d₃ times each W, the leading term is the corresponding blank
  linear coefficient.
-/

open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.Three.FastCore

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Model
open Filter Asymptotics CHwords PolyHam MvPolynomial

variable {ι : Type} {l : Filter ι} {D : Dim} {R : Type*} [CommRing R] [Poisson R]

/-- Calibration conditions on the interpretation of the seed atoms. -/
structure Realizes (M : Model D l) (c : Seed R) (π : R →+* NGerm D l ℝ) (ε : ℝ) : Prop where
  pos : 0 < ε
  le : ε ≤ 0.0009
  s : Units.map π.toMonoidHom c.s = M.s
  pb : ∀ x y, π (pb x y) = M.tensor.pb (π x) (π y)
  pure : ∀ x ∈ c.pure, M.Pure 0.0002 (π x)
  coeff : ∀ x ∈ c.coeff, M.Unitless (-0.0009) (π x)
  eta : M.Unitless (-ε) (π c.eta)

namespace Realizes

variable {M : Model D l} {c : Seed R} {π : R →+* NGerm D l ℝ}
  {ε : ℝ} (h : M.Realizes c π ε)
  {i e : ℕ} {x : R}

include h

theorem val_s : π c.s.val = M.s.val :=
  congrArg Units.val h.s

theorem inv_s : π c.s⁻¹.val = M.s⁻¹.val := by
  change (Units.map π.toMonoidHom c.s⁻¹).val = _
  rw [map_inv]
  exact congrArg (fun u => u⁻¹.val) h.s

theorem reidx {κ : Type} {u : Filter κ} {ρ : κ → ι} (e : Tendsto ρ u l) :
    (M.reindex e).Realizes c ((AGerm.reidxHom e).toRingHom.comp π) ε where
  pos := h.pos
  le := h.le
  s := Units.ext ((congrArg (AGerm.reidx e) h.val_s).trans (M.reidx_s e))
  pb x y := by
    change (π _).reidx e = _
    rw [h.pb, Tensor.reidx_pb, M.reidx_tensor]
    rfl
  pure x hx := (h.pure x hx).reidx e
  coeff x hx := (h.coeff x hx).reidx e
  eta := h.eta.reidx e

theorem map_logPb (x : R) :
    letI := M.tensor.poisson
    π (logPb c.s x) = logPb M.s (π x) := by
  unfold logPb
  rw [map_mul, h.inv_s, h.pb, h.val_s]
  rfl

theorem map_thinPb (x y : R) :
    letI := M.tensor.poisson
    π (thinPb c.s x y) = thinPb M.s (π x) (π y) := by
  unfold thinPb
  rw [map_mul, map_pow, h.val_s, h.pb]
  rfl

theorem map_thin (x : R) :
    letI := M.tensor.poisson
    π (thin c.s x) = thin M.s (π x) := by
  unfold thin
  rw [map_mul, map_pow, h.val_s, h.map_logPb]

/-! ## Per-weight gain p -/

private theorem pure_aux {p : ℝ} (hp : p ≤ 0.0009) (hx : c.Pure i x) :
    M.Pure (-p * i + 0.0011) (π x) := by
  induction hx with
  | atom hx =>
      exact (h.pure _ hx).mono (by rw [Nat.cast_one]; linarith)
  | bracket _ _ hx hy =>
      rw [h.pb, Nat.cast_add, mul_add]
      exact (hx.pb hy).mono (by linarith only)

private theorem coeff_aux {p : ℝ} (hp : p ≤ 0.0009) (he : p * e ≤ ε) (hx : c.Coeff e i x) :
    M.Unitless (-p * i) (π x) := by
  let := M.tensor.poisson
  induction hx with
  | atom hx =>
      exact (h.coeff _ hx).mono (by rw [Nat.cast_one]; linarith)
  | eta =>
      rw [neg_mul]
      exact h.eta.mono (neg_le_neg he)
  | one =>
      rw [map_one, Nat.cast_zero, mul_zero]
      exact Unitless.one
  | mul _ _ hx hy =>
      rw [map_mul, Nat.cast_add, mul_add]
      exact hx.mul hy
  | action hx _ hy =>
      rw [h.pb, Nat.cast_add, mul_add]
      exact ((h.pure_aux hp hx).pb_unitless hy).mono (by linarith only)
  | log hx =>
      rw [h.map_logPb]
      exact (h.pure_aux hp hx).logPb.mono (by linarith only)
  | bracket _ _ hx hy =>
      rw [h.map_thinPb, Nat.cast_add, Nat.cast_add, Nat.cast_one, mul_add, mul_add]
      exact (hx.thinPb hy).mono (by linarith only [hp])
  | scaled _ hx =>
      rw [h.map_thin, Nat.cast_add, Nat.cast_one, mul_add]
      exact hx.thin.mono (by linarith only [hp])

variable [Algebra ℚ R] {p : ℝ}

omit h in
private theorem exponent_mono {j : ℕ} (hp : 0 ≤ p) (hij : i ≤ j) :
    -p * j ≤ -p * i :=
  mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hij) (neg_nonpos.mpr hp)

theorem P_gen (hp₀ : 0 ≤ p) (hp : p ≤ 0.0009) (hx : x ∈ c.P i) :
    M.Pure (-p * i + 0.0011) (π x) := by
  refine high_induction (p := fun x => M.Pure _ (π x)) hx ?_ ?_ ?_ ?_
  · intro _ hij _ hx
    exact (h.pure_aux hp hx).mono (add_le_add_left (exponent_mono hp₀ hij) _)
  · rw [map_zero]; exact Pure.zero
  · intro _ _ hx hy; rw [map_add]; exact hx.add hy
  · intro q _ hx; rw [map_rat_smul]; exact hx.rat_smul q

theorem A_gen (hp₀ : 0 ≤ p) (hp : p ≤ 0.0009) (he : p * e ≤ ε) (hx : x ∈ c.A e i) :
    M.Unitless (-p * i) (π x) := by
  refine high_induction (p := fun x => M.Unitless _ (π x)) hx ?_ ?_ ?_ ?_
  · intro _ hij _ hx
    exact (h.coeff_aux hp he hx).mono (exponent_mono hp₀ hij)
  · rw [map_zero]; exact Unitless.zero
  · intro _ _ hx hy; rw [map_add]; exact hx.add hy
  · intro q _ hx; rw [map_rat_smul]; exact hx.rat_smul q

variable {H : PolyHam D.d R}

theorem W_gen (hp₀ : 0 ≤ p) (hp : p ≤ 0.0009) (he : p * e ≤ ε)
    (hH : H ∈ c.W D.d e i) :
    M.Weight (-p * i) (MvPolynomial.map π H) := by
  refine space_induction (mot := fun H => M.Weight _ (MvPolynomial.map π H)) hH ?_ ?_ ?_
  · intro b hb
    rw [map_C]
    exact (h.P_gen hp₀ hp hb).weight_C
  · intro m a ha
    rw [map_nmono, h.s]
    exact (h.A_gen hp₀ hp he ha).weight_nmono _
  · intro _ _ hx hy; rw [map_add]; exact hx.add hy

theorem P (hx : x ∈ c.P i) :
    M.Pure (-0.0009 * i + 0.0011) (π x) :=
  h.P_gen (by norm_num) le_rfl hx

theorem A0 (hx : x ∈ c.A 0 i) :
    M.Unitless (-0.0009 * i) (π x) :=
  h.A_gen (by norm_num) le_rfl (by simpa only [Nat.cast_zero, mul_zero] using h.pos.le) hx

theorem A1 (hx : x ∈ c.A 1 i) :
    M.Unitless (-ε * i) (π x) :=
  h.A_gen h.pos.le h.le (by rw [Nat.cast_one, mul_one]) hx

theorem W0 (hH : H ∈ c.W D.d 0 i) :
    M.Weight (-0.0009 * i) (MvPolynomial.map π H) :=
  h.W_gen (by norm_num) le_rfl (by simpa only [Nat.cast_zero, mul_zero] using h.pos.le) hH

theorem W1 (hH : H ∈ c.W D.d 1 i) :
    M.Weight (-ε * i) (MvPolynomial.map π H) :=
  h.W_gen h.pos.le h.le (by rw [Nat.cast_one, mul_one]) hH

/-! ## Instantiating the seed conditions -/

omit h in
theorem of_tick {n : ι → ℝ} {F : NHam D l} (hn : CI.Count M n)
    (hF : M.Tick 1 (F.scale n⁻¹)) :
    M.Weight (-0.0009) F := by
  have hw := hF.weight.scale hn.2
  have eq : n * n⁻¹ =ᶠ[l] 1 :=
    hn.1.mono fun _ hi => mul_inv_cancel₀ (zero_lt_one.trans_le hi).ne'
  rw [← mul_scale, scale_congr F eq, one_scale] at hw
  exact hw.mono (by norm_num)

omit h in
theorem of_universal {B : ℕ} (U : Universal D.d B) {φ : U.R →+* NGerm D l ℝ}
    (hε₀ : 0 < ε) (hε : ε ≤ 0.0009)
    (hpb : ∀ x y, φ (OAI.MathematicalPhysics.NewtonianGravity.Three.pb x y) = M.tensor.pb (φ x) (φ y))
    (hs : Units.map φ.toMonoidHom U.c.s = M.s)
    (hη : M.Unitless (-ε) (φ U.c.eta))
    {n : ι → ℝ} (hn : CI.Count M n)
    (ht : ∀ a, M.Tick 1 (PolyHam.scale n⁻¹ (MvPolynomial.map φ (U.I.err a)))) :
    M.Realizes U.c φ ε := by
  refine ⟨hε₀, hε, hs, hpb, ?_, ?_, hη⟩
  · intro _ hx
    obtain ⟨a, rfl⟩ := U.pure _ hx
    rw [← coeff_map]
    exact (of_tick hn (ht a)).base.mono (by norm_num)
  · intro _ hx
    obtain ⟨a, m, hm, -, rfl⟩ := U.coeff _ hx
    rw [← ncoeff_map, hs]
    exact (of_tick hn (ht a)).offsets m hm

/-! ## Drift and blanks -/

open AGerm (const)

variable {n : ι → ℝ} {T : Table D.d R} {I : Input c D.d}
  {t : CHwords.Trunc} {J : Cut c D.d t}

private theorem pure_parts {b a : R} (hb : b ∈ c.P i) (ha : a ∈ c.A 1 1)
    (hp : -0.0009 * i + 0.0011 ≤ p) (hp' : -0.005 ≤ p) :
    M.Pure p (π (b + c.s.val ^ 2 * a)) := by
  rw [map_add, map_mul, map_pow, h.val_s]
  refine ((h.P hb).mono hp).add ((h.A1 ha).to_pure.mono ?_)
  rw [Nat.cast_one, mul_one]
  linarith only [hp', h.pos]

theorem drift (hT : T.Valid I J) :
    M.Pure 0.0002 (π T.D) := by
  obtain ⟨b, hb, a, ha, eq⟩ := (mem_space_iff.mp hT.bounds.D).1
  rw [coeff_C, ite_eq_left rfl] at eq
  rw [eq]
  exact h.pure_parts hb ha (by norm_num) (by norm_num)

omit h in
private theorem bdd {n : ι → ℝ} (hn : CI.Count M n) :
    n⁻¹ =O[l] (1 : ι → ℝ) := by
  refine isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [hn.1] with i hi
  rw [Pi.inv_apply, norm_inv, Pi.one_apply, norm_one, one_mul]
  exact inv_le_one_of_one_le₀ (hi.trans (le_abs_self _))

omit h in
private theorem normalize {n : ι → ℝ} {k : ℝ} {f : NGerm D l ℝ} (hn : CI.Count M n)
    (hk : 1 ≤ k) (hf : M.Calibrated (fun _ => k) (const n⁻¹ * f)) :
    ∃ n', CI.Count M n' ∧ M.Calibrated 1 (const n'⁻¹ * f) := by
  let c := fun _ : ι => k
  have hc : c⁻¹ * c = 1 := funext fun _ => inv_mul_cancel₀ (zero_lt_one.trans_le hk).ne'
  refine ⟨c * n, ⟨hn.1.mono (fun _ hi => one_le_mul_of_one_le_of_one_le hk hi),
    hn.2.const_mul_left k⟩, ?_⟩
  rw [mul_inv, AGerm.const_mul, mul_assoc, ← hc]
  exact hf.scale (isBigO_const_one ℝ k⁻¹ l)

theorem drift_calibration (hT : T.Valid I J) (hn : CI.Count M n)
    (ht : ∀ a, M.Tick 1 (PolyHam.scale n⁻¹ (MvPolynomial.map π (I.err a)))) :
    ∃ n', CI.Count M n' ∧ M.Calibrated 1 (const n'⁻¹ * π T.D) := by
  let H := fun a => (I.err a).coeff 0
  have sum (w : List (Letter D.d)) : M.Calibrated (fun _ => w.length)
      (const n⁻¹ * π (w.map H).sum) := by
    induction w with
    | nil =>
        rw [List.map_nil, List.sum_nil, map_zero, mul_zero, List.length_nil, Nat.cast_zero]
        exact Aligned.zero
    | cons a w ih =>
        have ca := (ht a).cal
        rw [PolyHam.coeff_scale, coeff_map] at ca
        rw [List.map_cons, List.sum_cons, map_add, mul_add, List.length_cons, Nat.cast_add,
          Nat.cast_one, add_comm (w.length : ℝ)]
        exact ca.add ih
  obtain ⟨w, len, -, b, hb, a, ha, eq⟩ := hT.words.idle
  have cal := (h.pure_parts (p := -0.0007) hb ha (by norm_num) (by norm_num)).calibrated
    (by norm_num)
  have adj := cal.scale (bdd hn)
  rw [mul_zero] at adj
  have plus := adj.add (sum w)
  rw [zero_add, ← mul_add, ← map_add, ← sub_eq_iff_eq_add.mp eq, len] at plus
  exact normalize hn (Nat.one_le_cast.mpr hT.words.length) plus

omit h in
private theorem blank_diff (hT : T.Valid I J) (a : Axis D.d) :
    T.d3 * T.W a - ncoeff c.s (Finsupp.single a 1) (I.err .blank) ∈ c.A 0 2 := by
  have hw := hT.bounds.W a
  have hW : T.W a ∈ c.A 0 1 := by
    have hd := Seed.A_anti (show 1 ≤ 2 by decide) hw
    exact (Submodule.sub_mem_iff_left _
      (Seed.ncoeff_mem (I.err_mem .blank) (Finsupp.single_ne_zero.mpr one_ne_zero))).mp hd
  have hd := Seed.mul_mem_A hT.bounds.d3 hW
  rw [sub_mul, one_mul] at hd
  rw [← sub_add_sub_cancel _ (T.W a)]
  exact Submodule.add_mem _ hd hw

omit h in
private theorem sign (a : Axis D.d) (f : NGerm D l ℝ) :
    (a.sign : ℚ) • f = (a.sign : ℝ) • f := by
  cases a <;> simp only [Axis.sign, neg_smul, one_smul]

/-- The drift and blank coefficients meet the calibration assumptions of §CI. -/
theorem ci (hT : T.Valid I J) (hn : CI.Count M n)
    (ht : ∀ a, M.Tick 1 (PolyHam.scale n⁻¹ (MvPolynomial.map π (I.err a))))
    (hm : M.Mark 1 (PolyHam.scale n⁻¹ (MvPolynomial.map π (I.err .blank)))) :
    CI.Input M (π T.D)
      (fun a => π ((Axis.sign a.swap : ℚ) • (T.d3 * T.W a.swap))) := by
  refine ⟨h.drift_calibration hT hn ht, n, hn, fun a => ?_⟩
  have diff := ((h.A0 (blank_diff hT a.swap)).scale_bdd (bdd hn)).const_smul (Axis.sign a.swap)
  rw [map_sub, mul_sub, smul_sub, ← ncoeff_map, h.s, ← ncoeff_scale, ← component] at diff
  have mark := hm a
  rw [AGerm.const_one, one_mul] at mark
  beta_reduce
  rw [map_rat_smul, sign, mul_smul_comm, ← sub_add_sub_cancel _ (M.component a _)]
  exact (diff.mono (by norm_num)).add mark

end Realizes
end OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Model
