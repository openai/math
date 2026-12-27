module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.StageBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Terminal.Contest
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorGeneric

/-! # Stage guard for terminal obstruction

Propagation across hot and cold convex blends, stopped by
the strict numerical margin estimate. -/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.FullSha.Terminal

variable {k : Knob}

/-- The lower test with signal L⁻² wins over
* horizontal fee allowance θ L⁻¹⁰
* vertical rank/exhaustion allowance (including band width error), times signal cap 4L
* thermal d₁ error P⁻⁶
* signal cost.
-/
def Margin (s : Stage k) : Prop :=
  s.P ^ (-5:ℝ) * (s.θ*s.L ^ (-10:ℝ) + 4*s.L*s.P ^ (0.56:ℝ)) +
    2*s.θ*(4*s.L)*s.P ^ (-6:ℝ) <
  s.P ^ (-5:ℝ) * (s.θ/4*s.L ^ (-2:ℝ) - s.P ^ (10*k.a))

private theorem vanishes (k : Knob) (y : ℝ) {x : ℝ} (hx : x < 0) :
    Tendsto (fun s : Stage k => s.P ^ x * s.L ^ y) k.life (𝓝 0) := by
  refine ((isLittleO_log_rpow_rpow_atTop (0.01*y)
    (neg_pos.mpr hx)).tendsto_div_nhds_zero.comp k.tendsto_P).congr fun s => ?_
  dsimp
  rw [Real.rpow_mul s.log_P_pos.le, Real.rpow_neg s.P_pos.le, div_inv_eq_mul, mul_comm]
  rfl

theorem eventually_margin (k : Knob) : ∀ᶠ s in k.life, Margin s := by
  have ha : k.a ≤ 0.01 := by
    rw [Knob.a, div_le_iff₀ (by positivity)]
    have : (1000000000000 : ℝ) ≤ k.u := by exact_mod_cast k.umin
    linarith
  have h : Tendsto (fun s : Stage k =>
      s.L ^ (-8:ℝ) +
      4*(s.P ^ (0.56 - (0.6-k.a)) * s.L ^ (3:ℝ)) +
      8*(s.P ^ (-1:ℝ) * s.L ^ (3:ℝ)) +
      s.P ^ (10*k.a - (0.6-k.a)) * s.L ^ (2:ℝ)) k.life (𝓝 (0+4*0+8*0+0)) :=
    (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 8)).comp k.tendsto_L).add
      ((vanishes k _ (by linarith)).const_mul 4) |>.add
      ((vanishes k _ (by norm_num)).const_mul 8)).add (vanishes k _ (by linarith))
  filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ)+4*0+8*0+0 < 1/4 by norm_num))] with s hs
  rw [Real.rpow_sub s.P_pos, Real.rpow_sub s.P_pos (10*k.a)] at hs
  unfold Margin Stage.θ
  simp only [Real.rpow_neg s.P_pos.le, Real.rpow_neg s.L_pos.le,
    Real.rpow_ofNat, Real.rpow_one] at hs ⊢
  field_simp at hs ⊢
  linear_combination hs

namespace Contest
open _root_.CategoryTheory CategoryTheory CategoryTheory.MonoidalCategory
open BSD.SharedCat BSD.P2 BSD.P2.H
open scoped SimpleScore
variable {A : Arith.{u}} {V M : A.C} {ι : Type} [Fintype ι]
variable (C : Contest V M ι)

/-- A stage challenge with the desired signal advantage. -/
structure Advantage (s : Stage k) (π : Gate V M) (σ : M ≅ M) : Prop where
  θ : C.e.θ = s.θ
  cap : C.cap = 4*s.L
  ε : C.ε = s.P ^ (-5:ℝ)
  signal : s.L ^ (-2:ℝ) ≤ C.Y.d₁ (σ ▶ₐ C.Y)
  cost : C.Y.cost ≤ s.P ^ (10*k.a)
  challenge : C.Challenge π σ

variable (T : Tape A) (K : Level)

/-- Hot if the landing action upper bound holds. -/
def Hot (s : Stage k) (x : SimpleScore (Cut V)) : Prop :=
  C.Safe T K x ∧ ∀ F, C.Laws T K F →
    F x ≤ C.ε * (s.θ*s.L ^ (-10:ℝ) + C.cap*s.P ^ (0.56:ℝ))

/-- Cold if stable under the extra gate. -/
def Cold (π : Gate V M) (x : SimpleScore (Cut V)) : Prop :=
  C.Safe T K x ∧ π.Fixes x

variable {C T K} {s : Stage k} {π : Gate V M} {σ : M ≅ M}
variable {x y : SimpleScore (Cut V)}

theorem Sound.mix_safe (h : C.Sound T K) (hx : C.Safe T K x) (hy : C.Safe T K y) (a b) :
    C.Safe T K (x.scale a + y.scale b) := by
  obtain ⟨_,L⟩ := h
  exact SimpleScore.All.add L.closed
    (SimpleScore.All.scale hx a) (SimpleScore.All.scale hy b)

theorem Sound.mix_hot (h : C.Sound T K) (hx : C.Hot T K s x) (hy : C.Hot T K s y)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    C.Hot T K s (x.scale a + y.scale b) := by
  refine ⟨h.mix_safe hx.1 hy.1 _ _, fun F L => ?_⟩
  refine (L.convex hx.1 hy.1 ha hb hab).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left (hx.2 _ L) ha)
    (mul_le_mul_of_nonneg_left (hy.2 _ L) hb)).trans ?_
  rw [← add_mul, hab, one_mul]

theorem Sound.mix_cold (h : C.Sound T K) (hx : C.Cold T K π x) (hy : C.Cold T K π y) (a b) :
    C.Cold T K π (x.scale a + y.scale b) :=
  ⟨h.mix_safe hx.1 hy.1 _ _, (hx.2.scale _).add (hy.2.scale _)⟩

theorem Sound.separate (h : C.Sound T K) (m : Margin s)
    (g : C.Advantage s π σ) (hx : C.Hot T K s x) (hy : C.Cold T K π y) :
    s.P ^ (-6:ℝ) < x.d₁ y := by
  obtain ⟨F,L⟩ := h
  by_contra! hxy
  apply not_le_of_gt m
  rw [← g.ε, ← g.cap]
  have lo : s.θ/4*s.L ^ (-2:ℝ) - s.P ^ (10*k.a) ≤ C.value σ := by
    rw [value, g.θ]
    exact sub_le_sub (mul_le_mul_of_nonneg_left g.signal (by positivity)) g.cost
  apply le_trans (mul_le_mul_of_nonneg_left lo C.ε_pos.le)
  apply le_trans (L.lower g.challenge hy.1 hy.2)
  apply le_trans (L.lip hx.1 hy.1)
  apply add_le_add (hx.2 _ L)
  rw [g.θ]
  exact mul_le_mul_of_nonneg_left hxy (mul_nonneg (by positivity) C.cap_nonneg)

theorem Advantage.hot (g : C.Advantage s π σ)
    {p} {D : Series T V} (h : D.Rules K p (s.P ^ (-5:ℝ))) (had : ∀ i, D.Admits (C.U i))
    {B S : A.C} [Bundle B] [Bundle S] {t r err} {j : B ⟶ S ⊗ V} {dest}
    (hl : D.Landed (s.P ^ (-5:ℝ)) t r err j dest)
    (he : err + 2*s.P ^ (-5:ℝ)*D.z*s.θ/mass B ≤ s.P ^ (0.56:ℝ))
    {ok} (hm : C.e.HasMask (4*s.L) (mass B*s.θ*s.L ^ (-10:ℝ)) C.U C.Y j ok)
    (hg : ∀ t', ok (dest (D.L t'))) :
    C.Hot T K s D.flag := by
  rw [← g.ε] at h hl he
  rw [← g.cap] at hm
  refine ⟨C.safe_of_series h had, fun F L => (L.upper_of_mask h had hl hm hg).trans ?_⟩
  rw [g.θ, mul_assoc (mass B), mul_div_cancel_left₀ _ hl.mass_pos.ne']
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left he C.cap_nonneg))
    C.ε_pos.le

theorem Advantage.cold (g : C.Advantage s π σ)
    {p} {D : Series T V} (h : D.Rules K p (s.P ^ (-5:ℝ))) (had : ∀ i, D.Admits (C.U i))
    (hπ : D.Admits π) :
    C.Cold T K π D.flag := by
  rw [← g.ε] at h
  exact ⟨C.safe_of_series h had, hπ.fixes⟩

/-! Advantage is retained by spectator extension. -/

def after (C : Contest V M ι) (N : A.C) (hN : mass N = 1) :
    Contest V (M ⊗ N) ι where
  e := C.e
  U := fun i => (C.U i).after N
  Y := C.Y.cylL N
  cap := C.cap
  ε := C.ε
  mass_V := C.mass_V
  mass_M := by rw [mass_tensor, C.mass_M, hN, one_mul]
  rational := C.rational.cylL N
  lower := by simpa using SimpleScore.cylL_mono (Y := N) C.lower
  upper := by simpa using SimpleScore.cylL_mono (Y := N) C.upper
  cap_nonneg := C.cap_nonneg
  ε_pos := C.ε_pos

theorem Challenge.after (h : C.Challenge π σ) {N : A.C} (hN : mass N = 1) :
    (C.after N hN).Challenge (π.after N) (σ ▷ᵢ N) := by
  intro t i
  simp only [Contest.after, SimpleScore.level_cylL, whiskerRightIso_hom]
  have hσ : pushCut (σ.hom ▷ N) (C.Y.level t ⊗ₖ ⊤) = pushCut σ.hom (C.Y.level t) ⊗ₖ ⊤ := by
    exact pushCut_whiskerRight ..
  rw [hσ, ← Gate.target_trans, ← Gate.after_trans, Gate.target_after, Gate.target_trans, h t i]
  split <;> rw [Gate.target_after]

theorem Advantage.after (g : C.Advantage s π σ) [Bundle M]
    {N : A.C} [Bundle N] (hN : mass N = 1) :
    (C.after N hN).Advantage s (π.after N) (σ ▷ᵢ N) where
  θ := g.θ
  cap := g.cap
  ε := g.ε
  signal := by
    change _ ≤ (C.Y.cylL N).d₁ (_ ▶ₐ C.Y.cylL N)
    rw [← SimpleScore.tensor_zero, SimpleScore.slide_whiskerRight,
      SimpleScore.d₁_tensor_right, hN, one_mul]
    exact g.signal
  cost := by
    change (C.Y.cylL N).cost ≤ _
    rw [SimpleScore.cost_cylL C.rational, hN, one_mul]
    exact g.cost
  challenge := g.challenge.after hN

end Contest
end BSD.FullSha.Terminal

end OAI.NumberTheory.BirchSwinnertonDyer
