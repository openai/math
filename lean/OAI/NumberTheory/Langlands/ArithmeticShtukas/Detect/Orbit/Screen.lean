module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Orbit.Defs

/-! # Elementary screen estimates and isometry -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Orbit.Screen

open Equiv Filter Topology

variable {E O G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (S : Screen E O) {f g : O → ℝ} {c : ℝ} {r : Reading E O}

def Finite (f : O → ℝ) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ X, |f X| ≤ c * S.m X

variable {S}

lemma Finite.size_nonneg (h : S.Finite f) : 0 ≤ S.size f :=
  le_csInf h fun _ a => a.1

lemma size_le (hc : 0 ≤ c) (h : ∀ X, |f X| ≤ c * S.m X) : S.size f ≤ c :=
  csInf_le ⟨0, fun _ a => a.1⟩ ⟨hc,h⟩

lemma Finite.abs_le (h : S.Finite f) (X) : |f X| ≤ S.size f * S.m X := by
  rcases (S.nonneg X).eq_or_lt with z|p
  · obtain ⟨b,_,k⟩ := h
    simpa only [← z,mul_zero] using k X
  exact (div_le_iff₀ p).mp (le_csInf h fun _ a => (div_le_iff₀ p).mpr (a.2 X))

lemma Finite.add_bound (h : S.Finite f) (k : S.Finite g) (X) :
    |(f+g) X| ≤ (S.size f + S.size g) * S.m X := by
  rw [Pi.add_apply,add_mul]
  exact (abs_add_le ..).trans (add_le_add (h.abs_le X) (k.abs_le X))

lemma Finite.add (h : S.Finite f) (k : S.Finite g) : S.Finite (f+g) :=
  ⟨_, add_nonneg h.size_nonneg k.size_nonneg, h.add_bound k⟩

lemma Finite.size_add (h : S.Finite f) (k : S.Finite g) :
    S.size (f+g) ≤ S.size f + S.size g :=
  size_le (add_nonneg h.size_nonneg k.size_nonneg) (h.add_bound k)

lemma Finite.smul_bound (h : S.Finite f) (c : ℝ) (X) :
    |(c • f) X| ≤ |c| * S.size f * S.m X := by
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.abs_le X) (abs_nonneg _)

lemma Finite.smul (h : S.Finite f) (c : ℝ) : S.Finite (c • f) :=
  ⟨_, mul_nonneg (abs_nonneg _) h.size_nonneg, h.smul_bound c⟩

lemma Finite.size_smul_le (h : S.Finite f) (c : ℝ) : S.size (c • f) ≤ |c| * S.size f :=
  size_le (mul_nonneg (abs_nonneg _) h.size_nonneg) (h.smul_bound c)

lemma Finite.size_smul (h : S.Finite f) (c : ℝ) : S.size (c • f) = |c| * S.size f := by
  refine (h.size_smul_le c).antisymm ?_
  by_cases hc : c = 0
  · simpa only [hc,abs_zero,zero_mul] using (h.smul c).size_nonneg
  simpa [abs_inv,hc] using
    mul_le_mul_of_nonneg_left ((h.smul c).size_smul_le c⁻¹) (abs_nonneg c)


variable (S)

lemma zero : S.Finite 0 := ⟨0,le_rfl,by simp⟩

@[simp] lemma size_zero : S.size 0 = 0 :=
  (size_le le_rfl (by simp)).antisymm S.zero.size_nonneg

lemma finite_sum {ι : Type*} [Fintype ι] {f : ι → O → ℝ} (h : ∀ i, S.Finite (f i)) :
    S.Finite (∑ i, f i) :=
  Finset.sum_induction _ _ (fun _ _ => Finite.add) S.zero fun i _ => h i

def seminorm {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V →ₗ[ℝ] (O → ℝ)) (h : ∀ x, S.Finite (L x)) :
    Seminorm ℝ V where
  toFun x := S.size (L x)
  map_zero' := by rw [map_zero,size_zero]
  add_le' x y := by rw [map_add]; exact (h x).size_add (h y)
  neg' x := by rw [← neg_one_smul ℝ, map_smul,(h x).size_smul]; simp
  smul' c x := by rw [map_smul,(h x).size_smul,Real.norm_eq_abs]

theorem pin_mem (σ) : S.pin σ ∈ S.span :=
  Submodule.subset_span ⟨σ,rfl⟩

lemma pin_apply (σ w X) : S.pin σ w X = S.base w (S.perm σ X) := rfl

lemma pin_mul (σ τ w X) : S.pin (σ * τ) w X = S.pin σ w (S.perm τ X) :=
  (S.mul ..).symm

lemma paired (hr : r ∈ S.span) (σ τ : Perm ℕ) (h : σ*τ=1) (w X) :
    r w (S.perm σ (S.perm τ X)) = r w X := by

  induction hr using Submodule.span_induction with
  | mem _ h' =>
    obtain ⟨ν,rfl⟩ := h'
    rw [← S.pin_mul, ← S.pin_mul, mul_assoc, h, mul_one]
  | zero => rfl
  | add _ _ _ _ a b => simp only [LinearMap.add_apply, Pi.add_apply, a,b]
  | smul _ _ _ ih => simp only [LinearMap.smul_apply, Pi.smul_apply, ih]

lemma span_bound (hr : r ∈ S.span) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w X, |r w X| ≤ C*‖w‖*S.m X := by
  induction hr using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨σ,rfl⟩ := h
    obtain ⟨C,hc,b⟩ := S.bound
    exact ⟨C,hc.le,fun w X => by simpa [S.pin_apply,S.m_perm] using b w (S.perm σ X)⟩
  | zero => exact ⟨0,le_rfl,by simp⟩
  | add _ _ _ _ ih jh =>
    obtain ⟨c,hc,m⟩ := ih
    obtain ⟨d,hd,n⟩ := jh
    exact ⟨c+d, add_nonneg hc hd, fun w X =>
      by rw [LinearMap.add_apply, Pi.add_apply, add_mul,add_mul]
         exact (abs_add_le ..).trans (add_le_add (m w X) (n w X))⟩
  | smul a _ _ ih =>
    obtain ⟨c,hc,m⟩ := ih
    exact ⟨|a| * c, by positivity, fun w X =>
      by rw [LinearMap.smul_apply, Pi.smul_apply,smul_eq_mul,abs_mul,mul_assoc |a|, mul_assoc |a|]
         exact mul_le_mul_of_nonneg_left (m w X) (abs_nonneg _)⟩

lemma finite (hr : r ∈ S.span) (w) : S.Finite (r w) := by
  obtain ⟨c,h,b⟩ := S.span_bound hr
  exact ⟨_,mul_nonneg h (norm_nonneg _),b w⟩

lemma size_eq_perm (hr : r ∈ S.span) (σ w) {f}
    (h : ∀ X, f X = r w (S.perm σ X)) :
    S.size f = S.size (r w) := by
  have k := S.finite hr w
  have b : ∀ X, |f X| ≤ S.size (r w) * S.m X :=
    fun X => by simpa [h,S.m_perm] using k.abs_le (S.perm σ X)
  have l : S.Finite f := ⟨_,k.size_nonneg,b⟩
  refine (size_le k.size_nonneg b).antisymm (size_le l.size_nonneg fun X => ?_)
  simpa only [h,S.paired hr σ σ⁻¹ (mul_inv_cancel σ),S.m_perm] using l.abs_le (S.perm σ⁻¹ X)

lemma size_cont (hr : r ∈ S.span) : Continuous fun w => S.size (r w) := by
  obtain ⟨C,hc,b⟩ := S.span_bound hr
  change Continuous (S.seminorm r (S.finite hr))
  apply Seminorm.continuous_of_continuousAt_zero
  rw [ContinuousAt,map_zero]
  apply squeeze_zero (fun w => (S.finite hr w).size_nonneg) (fun w => size_le (by positivity) (b w))
  simpa using ((show Continuous (fun w : E => C * ‖w‖) from continuous_const.mul continuous_norm).tendsto 0)

/-- Translation preserves size if it can be witnessed by limiting
contact tests at cost one. -/
theorem isometric [Group G] {T : G → E → E}
    (inv : ∀ g w, T g⁻¹ (T g w) = w)
    (h : ∀ g X, ∃ (Y : ℕ → O) (b : ℕ → ℝ),
      (∀ i, S.m (Y i) ≤ b i) ∧ Tendsto b atTop (𝓝 (S.m X)) ∧
      ∀ σ w, Tendsto (fun i => S.pin σ w (Y i)) atTop (𝓝 (S.pin σ (T g w) X))) :
    S.Isometric T := by
  intro r hr
  have lim (g w) : S.size (r (T g w)) ≤ S.size (r w) := by
    refine size_le (S.finite hr w).size_nonneg fun X => ?_
    obtain ⟨Y,b,c,t,f⟩ := h g X
    have l : Tendsto (fun i => r w (Y i)) atTop (𝓝 (r (T g w) X)) := by
      induction hr using Submodule.span_induction with
      | mem _ e => obtain ⟨_,rfl⟩ := e; exact f _ _
      | zero => exact tendsto_const_nhds
      | add _ _ _ _ a b => exact a.add b
      | smul t _ _ a => exact a.const_smul t
    apply le_of_tendsto_of_tendsto' l.abs (t.const_mul _)
    exact fun i => ((S.finite hr w).abs_le _).trans
      (mul_le_mul_of_nonneg_left (c i) (S.finite hr w).size_nonneg)
  exact fun g w => (lim g w).antisymm (by simpa [inv] using lim g⁻¹ (T g w))

theorem split_near {d : ℝ} (hd : 0 < d) {w₀ : E} {X : O}
    (h : ∀ σ τ : Perm ℕ, σ 0 = 0 → τ 0 ≠ 0 →
      d ≤ S.pin σ w₀ X - S.pin τ w₀ X) :
    ∃ r : ℝ, 0 < r ∧ ∀ W ⊆ Metric.closedBall w₀ r, S.Split W := by
  obtain ⟨C,hc,b⟩ := S.bound
  have cap (w) (σ) : |S.pin σ w X| ≤ C * ‖w‖ * S.m X := by
    simpa [S.pin_apply,S.m_perm] using b w (S.perm σ X)
  have p : 0 < S.m X := (S.nonneg X).lt_or_eq.resolve_right fun z => by
    have zero (σ) : S.pin σ w₀ X = 0 := by simpa [← z] using cap w₀ σ
    have := h 1 (Equiv.swap 0 1) rfl (by simp)
    rw [zero,zero] at this
    linarith
  let r := d / 4 / S.m X / C
  refine ⟨r, by unfold r; positivity,
    fun W hw => ⟨d/2,r+‖w₀‖,X,by positivity,p,fun w hz => ?_⟩⟩
  have near : ‖w-w₀‖ ≤ r := by rw [← dist_eq_norm]; exact hw hz
  refine ⟨(norm_le_norm_sub_add w w₀).trans (by gcongr), fun σ τ s t => ?_⟩

  have e (σ) : |S.pin σ w X - S.pin σ w₀ X| ≤ d/4 := by
    rw [← Pi.sub_apply, ← map_sub]
    refine (cap _ _).trans ?_
    exact (le_div_iff₀ p).mp ((le_div_iff₀' hc).mp near)
  linarith [(abs_le.mp (e σ)).1,(abs_le.mp (e τ)).2,h σ τ s t]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Orbit.Screen
