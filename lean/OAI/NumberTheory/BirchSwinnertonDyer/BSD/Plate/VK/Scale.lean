module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Kahler.Pairing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VK.Weight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VK.Space

/-!
# Weighted L² energy

Smooth forms, with pairing weighted by exp(−φ).
Genuine estimates for test forms.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VK

open scoped ComplexConjugate
open Module (End)

variable {X : Type} [TopologicalSpace X]

lemma Test.on {M : Stage X} {a : M.dR} (ha : Test a) : M.Test a.val :=
  ⟨a.2, ha⟩

lemma Scalar.rev_act {M : Stage X} (s : Scalar M) (a) :
    M.rev (s.act a) = s.act (M.rev a) := by
  apply Subtype.ext; funext x; rw [Stage.rev_apply, Scalar.act_apply, map_smul,
    Scalar.act_apply, Stage.rev_apply]

variable {C : Scene X}

lemma ip_act (g : Kahler C) (s : Scalar C.toStage) (a b : C.dR) :
    g.ip (s.act a).val b.val = g.ip a.val (s.bar.act b).val := by
  unfold Kahler.ip
  congr 1
  funext x
  unfold Kahler.pair
  rw [s.act_apply, s.bar.act_apply, s.bar_apply, Herm.pair_smul_left,
    Herm.pair_smul_right, starRingEnd_self_apply]

lemma ip_through (g : Kahler C) (a b : C.dR) :
    g.ip a.val b.val = C.integral (C.rev a * g.W (C.tau b)).val := by
  have e : g.pair a.val b.val = C.topPart (C.rev a * g.W (C.tau b)).val :=
    funext fun x ↦ g.pair_eq a b x
  unfold Kahler.ip Scene.integral
  rw [e,C.orientation.integral_topPart]

structure Scale (C : Scene X) where
  g : Kahler C
  wt : Weight C.toStage

namespace Scale

variable (s : Scale C)

@[expose] def mass := (-s.wt).exp
@[expose] def m : End ℂ C.dR := s.mass.c.act

lemma short_m : Short s.m := s.mass.c.short

lemma m_apply (a x) :
    (s.m a).val x = (Real.exp (-s.wt x) : ℂ) • a.val x :=
  s.mass.c.act_apply a x

lemma m_injective : Function.Injective s.m := by
  apply Function.LeftInverse.injective (g := s.wt.exp.c.act)
  intro a
  rw [← Module.End.mul_apply, m, ← Weight.act_mul, mass, Weight.exp_mul_neg,
    Weight.act_one, Module.End.one_apply]

lemma m_surjective : Function.Surjective s.m := by
  intro a
  exact ⟨s.wt.exp.c.act a, by
    rw [← Module.End.mul_apply, m, ← Weight.act_mul, mass,
      Weight.exp_neg_mul, Weight.act_one, Module.End.one_apply]⟩

lemma supp_m (a) : C.supp (s.m a).val = C.supp a.val := by
  refine (s.short_m a).antisymm ?_
  have h := s.wt.exp.c.short (s.m a)
  rw [← Module.End.mul_apply, m, ← Weight.act_mul, mass, Weight.exp_mul_neg,
    Weight.act_one, Module.End.one_apply] at h
  exact h

def sigma := ((1/2 : ℝ) • (-s.wt)).exp

lemma mass_eq : s.mass = s.sigma * s.sigma := by
  ext x
  simp only [mass, sigma, Weight.mul_apply, Weight.exp_apply, Weight.smul_apply]
  rw [← Real.exp_add]; congr 1; ring

def p (a b : C.dR) : ℂ := s.g.ip (s.m a).val b.val

lemma p_left (a b) : s.p a b = s.g.ip (s.m a).val b.val := by rfl

lemma p_right (a b) : s.p a b = s.g.ip a.val (s.m b).val := by
  unfold p m; rw [ip_act, Weight.bar_c]

lemma p_half (a b) :
    s.p a b = s.g.ip (s.sigma.c.act a).val (s.sigma.c.act b).val := by
  unfold p m
  rw [s.mass_eq, Weight.act_mul, Module.End.mul_apply, ip_act, Weight.bar_c]

lemma p_act (w : Scalar C.toStage) (a b) :
    s.p (w.act a) b = s.p a (w.bar.act b) := by
  unfold p m; rw [Scalar.act_comm, ip_act]

lemma bal (w : Weight C.toStage) (a b) :
    s.p (w.c.act a) b = s.p a (w.c.act b) := by
  rw [p_act, Weight.bar_c]

lemma inner : IP (tests C.toStage) s.p where
  add_left _ _ _ := by rw [p_right, p_right, p_right]; exact s.g.ip_add_left ..
  add_right _ _ _ := s.g.ip_add_right ..
  smul_left _ _ _ := by rw [p_right, p_right]; exact s.g.ip_smul_left ..
  smul_right _ _ _ := s.g.ip_smul_right ..
  flip a b _ := by rw [p_left, Kahler.conj_ip, p_right]
  pos {a} ha h := by
    rw [p_half]
    apply s.g.ip_pos (s.sigma.c.test ha).on
    intro e
    have z : s.sigma.c.act a = 0 := Subtype.ext e
    apply h
    apply s.m_injective
    rw [map_zero, m, s.mass_eq, Weight.act_mul, Module.End.mul_apply, z, map_zero]

lemma unique (a b) (h : ∀ v, Test v → s.p v a = s.p v b) : a = b := by
  refine Weight.dual_unique _ s.bal ?_ a b h
  intro x y hx hy he
  apply sub_eq_zero.mp
  exact s.inner.definite (hx.sub hy) (by rw [s.inner.sub_right, he, sub_self])

abbrev nrm := size s.p

lemma nonneg (a) : 0 ≤ s.nrm a := size_nonneg ..

lemma nrm_half (a) : s.nrm a = s.g.L2 (s.sigma.c.act a).val := by
  unfold nrm size; rw [p_half]; rfl

variable {a b : C.dR}

lemma length_act (w : Scalar C.toStage) (a : C.dR) (x) :
    s.g.length (w.act a).val x = ‖w x‖ * s.g.length a.val x := by
  unfold Kahler.length
  rw [w.act_apply, Herm.length_smul]

lemma bound (ha : Test a) (hb : Test b)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ x, s.g.length a.val x ≤ B * s.g.length b.val x) :
    s.nrm a ≤ B * s.nrm b := by
  rw [nrm_half,nrm_half]
  refine s.g.L2_bound (s.sigma.c.test ha).on (s.sigma.c.test hb).on hB (fun x ↦ ?_)
  rw [length_act,length_act,mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (h x) (norm_nonneg _)

lemma bound_act (ha : Test a) (w : Scalar C.toStage)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ x ∈ C.supp a.val, ‖w x‖ ≤ B) :
    s.nrm (w.act a) ≤ B * s.nrm a := by
  apply s.bound (w.test ha) ha hB
  intro x
  rw [length_act]
  by_cases hx : x ∈ C.supp a.val
  · exact mul_le_mul_of_nonneg_right (h x hx) (s.g.length_nonneg ..)
  · rw [(s.g.length_zero_iff ..).mpr (C.eq_zero_of_notMem_supp hx)]
    simp

lemma bound_act_one (ha : Test a) (w : Scalar C.toStage) (h : ∀ x, ‖w x‖ ≤ 1) :
    s.nrm (w.act a) ≤ s.nrm a :=
  (s.bound_act ha w zero_le_one (fun x _ ↦ h x)).trans_eq (one_mul _)

lemma through_image (d : C.dR) : ∃ a, s.g.W (C.tau (s.m a)) = d := by
  obtain ⟨b,rfl⟩ := s.g.exists_W_tau d
  obtain ⟨a,rfl⟩ := s.m_surjective b
  exact ⟨a,rfl⟩

lemma represent {d : C.dR} (hd : Test d) :
    ∃ a, Test a ∧
      ∀ (w : Scalar C.toStage) (v : C.dR),
        s.p v (w.bar.act a) = C.integral (w.act (C.rev v * d)).val := by
  obtain ⟨a,rfl⟩ := s.through_image d
  refine ⟨a, ?_, fun w v ↦ ?_⟩
  · rwa [Test, Kahler.supp_W, Scene.supp_tau, supp_m] at hd
  · rw [← p_act, p_right, ip_through, Scalar.rev_act, Scalar.act_mul]

/-! ### Localizing the regularity and compactness estimate -/

open Filter
open scoped Topology

@[expose] def WeakZero (U : ℕ → C.dR →ₗ[ℂ] ℂ) : Prop :=
  ∀ v, Test v → Tendsto (fun n ↦ U n v) atTop (𝓝 0)

/-- Localized goal at a cutoff w. -/
@[expose] def Gain (U : ℕ → C.dR →ₗ[ℂ] ℂ) (w : Weight C.toStage) : Prop :=
  ∃ a : ℕ → C.dR, (∀ n, Test (a n)) ∧
    (∀ n v, s.p v (a n) = U n (w.c.act v)) ∧
    (WeakZero U → Tendsto (fun n ↦ s.nrm (a n)) atTop (𝓝 0))

lemma localize (U : ℕ → C.dR →ₗ[ℂ] ℂ)
    (h : ∀ x : X, ∃ V ∈ 𝓝 x, ∀ w : Weight C.toStage,
      HasCompactSupport w → tsupport w ⊆ V → s.Gain U w)
    (w : Weight C.toStage) (hw : HasCompactSupport w) : s.Gain U w := by
  refine Weight.localize _ ?_ ?_ h hw
  · refine ⟨fun _ ↦ 0, fun _ ↦ .zero, ?_, ?_⟩
    · intro n v; rw [s.inner.zero_right, Weight.act_zero, LinearMap.zero_apply, map_zero]
    · intro _; simp [nrm, s.inner.size_zero]
  · rintro w u ⟨a,ha,ga,la⟩ ⟨b,hb,gb,lb⟩
    exact ⟨fun n ↦ a n + b n, fun n ↦ (ha n).add (hb n),
      fun n v ↦ by rw [Weight.act_add, LinearMap.add_apply, map_add, s.inner.add_right,ga,gb],
      fun hz ↦ s.inner.tendsto_add ha hb (la hz) (lb hz)⟩

@[expose] def Iter (D : End ℂ C.dR) (U : ℕ → C.dR →ₗ[ℂ] ℂ) : Prop :=
  ∀ k : ℕ, ∃ B, ∀ n v, Test v → ‖U n ((D^k) v)‖ ≤ B * s.nrm v

@[expose] def Regular (D : End ℂ C.dR) : Prop :=
  ∀ U, s.Iter D U → ∀ w : Weight C.toStage, HasCompactSupport w → s.Gain U w

lemma global {D} (h : s.Regular D) (U : C.dR →ₗ[ℂ] ℂ)
    (bound : ∀ k : ℕ, ∃ B, ∀ v, Test v → ‖U ((D^k) v)‖ ≤ B * s.nrm v) :
    ∃ u, ∀ v, Test v → U v = s.p v u := by
  apply Weight.dual_glue _ s.bal s.unique
  intro w hw
  obtain ⟨a,-,ha,-⟩ := h (fun _ ↦ U)
    (fun k ↦ (bound k).imp (fun _ hb _ ↦ hb)) w hw.compact
  exact ⟨a 0, fun v _ ↦ ha 0 v⟩

lemma split [CompactSpace X] {D} (h : s.Regular D)
    (sym : ∀ v u, s.p (D v) u = s.p v (D u)) : Split D := by
  refine s.inner.split _ (fun _ ↦ Test.compact _) sym ?_
  intro U b
  obtain ⟨a,-,ha,la⟩ := h U
    (fun k ↦ (b k).imp (fun _ hb n v _ ↦ hb n v)) 1
    (HasCompactSupport.of_compactSpace _)
  rw [Weight.act_one] at ha
  exact ⟨a, fun n v ↦ (ha n v).symm, fun l ↦ la (fun v _ ↦ l v)⟩

private lemma tends_act {a : C.dR} (ha : Test a) (g : ℕ → Scalar C.toStage)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x, ‖g n x‖ ≤ ε) :
    Tendsto (fun n ↦ s.nrm ((g n).bar.act a)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < s.nrm a + 1 := add_pos_of_nonneg_of_pos (s.nonneg _) zero_lt_one
  let δ := ε / (s.nrm a + 1)
  have hδ : 0 < δ := div_pos hε hp
  have hlt : δ * s.nrm a < ε := by
    calc _ < δ * (s.nrm a + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hδ
         _ = ε := div_mul_cancel₀ _ hp.ne'
  filter_upwards [h δ hδ] with n hn
  rw [Real.dist_0_eq_abs, abs_of_nonneg (s.nonneg _)]
  exact (s.bound_act ha _ hδ.le (fun x _ ↦ by simpa using hn x)).trans_lt hlt

private lemma p_sum {I : Type*} (t : Finset I) (a : I → C.dR) (v) :
    s.p v (∑ i ∈ t, a i) = ∑ i ∈ t, s.p v (a i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [s.inner.zero_right]
  | @insert i t h ih => rw [Finset.sum_insert h, Finset.sum_insert h, s.inner.add_right, ih]

lemma gain_sum {U : ℕ → C.dR →ₗ[ℂ] ℂ} {w : Weight C.toStage}
    {I : Type*} [Fintype I] (d : I → C.dR) (hd : ∀ i, Test (d i))
    (g : I → ℕ → Scalar C.toStage)
    (he : ∀ n v, U n (w.c.act v) =
      ∑ i, C.integral ((g i n).act (C.rev v * d i)).val)
    (hl : WeakZero U → ∀ i, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x, ‖g i n x‖ ≤ ε) :
    s.Gain U w := by
  choose a ta ea using fun i ↦ s.represent (hd i)
  let b := fun i n ↦ (g i n).bar.act (a i)
  have tb : ∀ i n, Test (b i n) := fun i n ↦ (g i n).bar.test (ta i)
  refine ⟨fun n ↦ ∑ i, b i n, ?_, ?_, ?_⟩
  · exact fun n ↦ (tests C.toStage).sum_mem (fun i _ ↦ tb i n)
  · intro n v
    rw [s.p_sum, he]
    exact Finset.sum_congr rfl (fun i _ ↦ ea i (g i n) v)
  · exact fun h ↦ s.inner.tendsto_sum _ tb (fun i ↦ s.tends_act (ta i) _ (hl h i))

end Scale
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VK
