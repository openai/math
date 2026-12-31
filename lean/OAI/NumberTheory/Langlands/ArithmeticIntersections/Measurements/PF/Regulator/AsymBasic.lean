module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Regulator.Asym
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.BlendBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples.Pack

/-! Closure properties of secant certificates. -/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Regulator

open Filter
open scoped Topology

variable {N L K : Type} [Finite L] [Finite K] {B : Samples N}
variable {R : Regulator B} [R.Law]
variable {A : Account} {F : Set Nat.Primes} {c c' : ℝ}

namespace Asym

variable {x x' : ℝ → B.Pack L} {y y' : B.Pack L}

theorem mono (h : R.Asym A F x y c) (hx : x =ᶠ[𝓝[≥] (0 : ℝ)] x')
    (hy : ∀ p ∈ A.E, y p ≤ y' p) (hc : c ≤ c') :
    R.Asym A F x' y' c' := by
  intro ε he
  have h0 : x 0 = x' 0 := hx.self_of_nhdsWithin (by simp)
  filter_upwards [h he,
    hx.filter_mono (nhdsWithin_mono _ Set.Ioi_subset_Ici_self), self_mem_nhdsWithin]
    with δ hh hδ d
  change 0 < δ at d
  intro w p hp i
  refine (hh w p hp i).mono (Probe.shift_mono ?_ ?_) ?_
  · rw [hδ]
  · exact_mod_cast neg_le_neg (mul_le_mul_of_nonneg_left (add_le_add_left hc ε) d.le)
  · rintro (_ | _)
    · simp [h0]
    · exact R.draw_mono A hy p i

omit [R.Law] in
theorem congr (h : R.Asym A F x y c) (hx : ∀ δ, x δ = x' δ) (hy : y = y') :
    R.Asym A F x' y' c :=
  funext hx ▸ hy ▸ h

theorem pull (h : R.Asym A F x y c) (f : K → L) :
    R.Asym A F (fun δ => B.pull f (x δ)) (B.pull f y) c := by
  intro ε he
  filter_upwards [h he] with δ hh
  intro w p hp i
  refine ((hh w p hp i).pull f).mono ?_ ?_
  · rw [Probe.pull_shift]; exact le_rfl
  · rintro (_ | _)
    · exact le_rfl
    · exact R.draw_pull A f y p i

theorem push (h : R.Asym A F x y c) (f : L → K) :
    R.Asym A F (fun δ => B.push f (x δ)) (B.push f y) c := by
  intro ε he
  filter_upwards [h he] with δ hh
  intro w p hp i
  refine ((hh w p hp i).push f).mono ?_ ?_
  · rw [Probe.push_shift]; exact le_rfl
  · rintro (_ | _)
    · exact le_rfl
    · exact R.draw_push A f y p i

theorem mul (h : R.Asym A F x y c) (k : R.Asym A F x' y' c') :
    R.Asym A F (fun δ => x δ * x' δ) (y * y') (c + c') := by
  intro ε he
  filter_upwards [h (half_pos he), k (half_pos he)] with δ hh kk
  intro w p hp i
  refine ((hh w p hp i).mul (kk w p hp i)).mono ?_ ?_
  · rw [Probe.mul_shift, Probe.shift_mul, Probe.shift_shift, ← EReal.coe_add]
    ring_nf
    exact le_rfl
  · rintro (_ | _)
    · exact le_rfl
    · exact R.draw_mul A y y' p i

theorem vertAvg (h : R.Asym A F x y c)
    (u : ℝ) (v : Nat.Primes → ℝ) (havg : ∑ p ∈ A.E, v p = A.rate * u) :
    R.Asym A F (fun δ => B.vert u (x δ)) (B.mix fun p => B.vert (v p) y) c := by
  intro ε he
  filter_upwards [h he] with δ hh
  intro w p hp i
  refine ((hh w p hp i).vert (Weight.bary_const _ u).symm).mono ?_ ?_
  · rw [Scene.vert_shift]; exact le_rfl
  · rintro (_ | _)
    · exact le_rfl
    · exact R.draw_vert A y u v havg p i

theorem vert (h : R.Asym A F x y c) (u : ℝ) :
    R.Asym A F (fun δ => B.vert u (x δ)) (B.vert (A.t * u) y) c :=
  h.vertAvg u (fun _ => A.t * u) (by simp [Account.rate]; ring)

end Asym

omit [R.Law] in
theorem asym_of_draw_shift [Nontrivial N] {x y : B.Pack L}
    (h : B.shift x (-(c / A.rate) : ℝ) ≤ R.draw A y) :
    R.Asym A F (fun _ => x) y c := by
  intro ε he
  filter_upwards [self_mem_nhdsWithin] with δ hd
  change 0 < δ at hd
  intro w p _ i
  let u : Bool → ℝ := fun b => if b then -(c / A.rate) else 0
  have hu : -(δ * c) = (Weight.pair _ w).bary u := by
    simp [Weight.pair_bary, u]
    rw [mul_assoc, mul_div_cancel₀ _ A.rate_pos.ne']
  refine (((B.loc p i).D.blend_const _ (x p i)).shift hu).mono ?_ ?_
  · refine Probe.shift_mono le_rfl (EReal.coe_le_coe_iff.mpr ?_)
    linarith [mul_pos hd he]
  · rintro (_ | _)
    · simp [u]
    · exact h p i

omit [R.Law] in
theorem asym_of_draw [Nontrivial N] {x y : B.Pack L} (h : x ≤ R.draw A y) :
    R.Asym A F (fun _ => x) y 0 :=
  asym_of_draw_shift (by simpa)

namespace Regular

variable {x y : B.Pack L}

theorem pull (h : R.Regular x) (f : K → L) : R.Regular (B.pull f x) :=
  let ⟨_, hc⟩ := h.asym
  ⟨h.safe.pull f, _, fun A hA => (hc A hA).pull f⟩

theorem push (h : R.Regular x) (f : L → K) : R.Regular (B.push f x) :=
  let ⟨_, hc⟩ := h.asym
  ⟨h.safe.push f, _, fun A hA => (hc A hA).push f⟩

theorem mul (h : R.Regular x) (k : R.Regular y) : R.Regular (x * y) :=
  let ⟨_, hc⟩ := h.asym
  let ⟨_, hd⟩ := k.asym
  ⟨h.safe.mul k.safe, _, fun A hA => (hc A hA).mul (hd A hA)⟩

theorem vert (h : R.Regular x) (u : ℝ) : R.Regular (B.vert u x) :=
  let ⟨c, hc⟩ := h.asym
  ⟨h.safe.vert u, c, fun A hA => by simpa [hA] using (hc A hA).vert u⟩

end Regular

namespace Compare

variable {E : Finset Nat.Primes} {x x' : ℝ → B.Pack L} {y y' : B.Pack L}

theorem mono (h : R.Compare E x y c) (hx : x =ᶠ[𝓝[≥] (0 : ℝ)] x')
    (hy : ∀ p ∈ E, y p ≤ y' p) (hc : c ≤ c') :
    R.Compare E x' y' c' :=
  ⟨fun e => (h.regular e).mp (hx.mono fun _ h => h ▸ id), fun e => (h.asym e).mono hx hy hc⟩

theorem mul (h : R.Compare E x y c) (k : R.Compare E x' y' c') :
    R.Compare E (fun δ => x δ * x' δ) (y * y') (c + c') :=
  ⟨fun e => ((h.regular e).and (k.regular e)).mono fun _ p => p.1.mul p.2,
    fun e => (h.asym e).mul (k.asym e)⟩

theorem pull (h : R.Compare E x y c) (f : K → L) :
    R.Compare E (fun δ => B.pull f (x δ)) (B.pull f y) c :=
  ⟨fun e => (h.regular e).mono fun _ hx => hx.pull f, fun e => (h.asym e).pull f⟩

theorem push (h : R.Compare E x y c) (f : L → K) :
    R.Compare E (fun δ => B.push f (x δ)) (B.push f y) c :=
  ⟨fun e => (h.regular e).mono fun _ hx => hx.push f, fun e => (h.asym e).push f⟩

theorem vertAvg (h : R.Compare E x y c)
    (u : ℝ) (v : Nat.Primes → ℝ) (havg : ∑ p ∈ E, v p = E.card * u) :
    R.Compare E (fun δ => B.vert u (x δ)) (B.mix fun p => B.vert (v p) y) c :=
  ⟨fun e => (h.regular e).mono fun _ hx => hx.vert u,
    fun e => (h.asym e).vertAvg u v (by simpa)⟩

end Compare

namespace Dil

variable {x y : ℝ → B.Pack L}

omit [R.Law] in
theorem regular (h : R.Dil x) {u : ℝ} (hu : 0 ≤ u) : R.Regular (x u) :=
  let ⟨c, hc⟩ := h.asym hu
  ⟨h.safe hu, c, fun A hA => by simpa [hA] using hc A⟩

omit [R.Law] in
theorem congr (h : R.Dil x) (k : ∀ u, 0 ≤ u → x u = y u) : R.Dil y where
  safe hu := k _ hu ▸ h.safe hu
  asym hu := (h.asym hu).imp fun _ hc A =>
    (hc A).congr (fun _ => k _ hu) (k _ (mul_nonneg A.pos.le hu))
  blend w s v hs := by
    have hw : 0 ≤ w.bary s := (w.bary_const 0).symm.trans_le (w.bary_mono hs)
    simpa only [k _ hw, k _ (hs _)] using h.blend w s v hs

theorem mul (h : R.Dil x) (k : R.Dil y) : R.Dil (fun t => x t * y t) where
  safe ht := (h.safe ht).mul (k.safe ht)
  asym ht :=
    let ⟨_, hc⟩ := h.asym ht
    let ⟨_, hd⟩ := k.asym ht
    ⟨_, fun A => (hc A).mul (hd A)⟩
  blend w s v hs := by simpa using (h.blend w s v hs).mul (k.blend w s v hs)

theorem pull (h : R.Dil x) (f : K → L) : R.Dil (fun t => B.pull f (x t)) where
  safe ht := (h.safe ht).pull f
  asym ht := (h.asym ht).imp fun _ hc A => (hc A).pull f
  blend w s v hs := by simpa [Samples.vert_pull] using (h.blend w s v hs).pull f

theorem push (h : R.Dil x) (f : L → K) : R.Dil (fun t => B.push f (x t)) where
  safe ht := (h.safe ht).push f
  asym ht := (h.asym ht).imp fun _ hc A => (hc A).push f
  blend w s v hs := by simpa [Samples.vert_push] using (h.blend w s v hs).push f

end Dil

private lemma bary_mul {ι : Type} [Finite ι] (w : Weight ι) (s : ι → ℝ) (u : ℝ) :
    w.bary (fun i => s i * u) = w.bary s * u :=
  (w.bary_map s (LinearMap.lsmul ℝ ℝ |>.flip u)).symm

namespace Dil

variable {x : ℝ → B.Pack L}

theorem vert (h : R.Dil x) (u : ℝ) : R.Dil (fun t => B.vert (t * u) (x t)) where
  safe ht := (h.safe ht).vert _
  asym {t} ht := (h.asym ht).imp fun _ hc A => by simpa [mul_assoc] using (hc A).vert (t * u)
  blend w s v hs := by
    simpa only [Samples.vert_vert, Weight.bary_add, bary_mul]
      using h.blend w s (fun i => s i * u + v i) hs

omit [R.Law] in
theorem reparam (h : R.Dil x) {u : ℝ} (hu : 0 ≤ u) : R.Dil (fun t => x (t * u)) where
  safe ht := h.safe (mul_nonneg ht hu)
  asym ht := by simpa [mul_assoc] using h.asym (mul_nonneg ht hu)
  blend w s v hs := by
    simpa only [bary_mul] using h.blend w (fun i => s i * u) v (fun i => mul_nonneg (hs i) hu)

end Dil

variable [Nontrivial N]

omit [R.Law] in
theorem Background.dil {x : ℝ → B.Pack L} (h : R.Background x) : R.Dil x where
  safe := h.safe
  asym ht := h.funds.imp fun _ hc A => asym_of_draw_shift (hc A ht)
  blend := h.blend

omit [R.Law] in
theorem Link.compare {Z} {x y : ℝ → B.Pack L} (h : R.Link Z x y)
    (E : Finset Nat.Primes) (γ : Nat.Primes → ℝ)
    (hn : ∀ p ∈ E, 0 ≤ γ p) (hs : ∑ p ∈ E, γ p = Z) :
    R.Compare E (fun _ => x (Z / E.card)) (B.mix fun p => y (γ p)) 0 where
  regular _ := Eventually.of_forall fun _ =>
    h.left.dil.regular (div_nonneg (hs ▸ Finset.sum_nonneg hn) (by positivity))
  asym e := asym_of_draw (h.funds e γ hn hs)

variable (R)

theorem dil_one : R.Dil (fun _ => (1 : B.Pack L)) where
  safe _ := R.safe_one
  asym _ := ⟨_, fun A => asym_of_draw (R.draw_one A)⟩
  blend w s v _ := by simpa using B.blend_one (L := L) w

theorem regular_one : R.Regular (1 : B.Pack L) :=
  R.dil_one.regular zero_le_one

theorem compare_one (E) : R.Compare E (fun _ => (1 : B.Pack L)) 1 0 where
  regular _ := Eventually.of_forall fun _ => R.regular_one
  asym _ := asym_of_draw (R.draw_one _)

variable (a : Apt N)

theorem dil_score (u : Plane) (f : L → K) (s : K → ℝ) :
    R.Dil (fun t => B.score (a.site (t • u)) f (fun k => t * s k)) where
  safe _ := R.safe_score ..
  asym {t} _ := ⟨0, fun A =>
    asym_of_draw (R.draw_score A a _ (fun _ => (A.t * t) • u) f _ (fun _ k => A.t * t * s k)
      (by
        rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, Account.rate]
        ring_nf)
      (fun k => by rw [Finset.sum_const, nsmul_eq_mul, Account.rate]; ring))⟩
  blend w t v _ :=
    (B.blend_score _ a _ (w.bary_map t (LinearMap.lsmul ℝ Plane |>.flip u)) (by
      funext k
      rw [Weight.bary_apply, bary_mul])).vert rfl

theorem regular_score (u : Plane) (f : L → K) (s : K → ℝ) :
    R.Regular (B.score (a.site u) f s) := by
  simpa using (R.dil_score a u f s).regular zero_le_one

theorem compare_score (E : Finset Nat.Primes)
    (u : Plane) (v : Nat.Primes → Plane) (f : L → K)
    (s d : K → ℝ) (t : Nat.Primes → K → ℝ)
    (hu : ∑ p ∈ E, v p = (E.card : ℝ) • u)
    (hs : ∀ k, ∑ p ∈ E, t p k = E.card * s k + d k) :
    R.Compare E (fun δ => B.score (a.site u) f (fun k => s k + δ * d k))
      (B.mix fun p => B.score (a.site (v p)) f (t p)) 0 where
  regular _ := Eventually.of_forall fun _ => R.regular_score ..
  asym e := by
    let A := Account.standard e
    let s' k := s k + d k / A.rate
    have h := R.draw_score A a u v f s' t (by simpa [A]) (fun k => by
      change ∑ p ∈ E, t p k = A.rate * (s k + d k / A.rate)
      rw [mul_add, mul_div_cancel₀ _ A.rate_pos.ne', hs]
      simp [A])
    intro ε he
    filter_upwards [self_mem_nhdsWithin] with δ dδ
    change 0 < δ at dδ
    intro w p _ i
    let m := Weight.pair (δ * A.rate) w
    have eq : (fun k => s k + δ * d k) = m.bary (fun b => if b then s' else s) := by
      funext k
      rw [Weight.bary_apply]
      simp [m, Weight.pair_bary, s']
      rw [mul_add, mul_assoc δ _ (_ / _), mul_div_cancel₀ _ A.rate_pos.ne']
      ring
    refine (B.blend_score m a f (m.bary_const u).symm eq p i).mono ?_ ?_
    · apply (Probe.shift_mono le_rfl ?_).trans (Probe.shift_zero _).le
      rw [zero_add]
      exact_mod_cast neg_nonpos_of_nonneg (mul_nonneg dδ.le he.le)
    · rintro (_ | _)
      · simp
      · exact h p i

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Regulator
