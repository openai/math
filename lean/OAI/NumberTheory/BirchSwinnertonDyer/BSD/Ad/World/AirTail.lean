module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.AirLeak
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Tail

/-!
# Tails on active systems

Two displacement criteria: accurate identity gates; or moderate gates
with little leakage between endpoints with controlled tails. All in D units.
Uniform at natural scale w=√r.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World

open H.Row _root_.Filter Filter Topology

variable {S : World} {A B : Slot} [Live A] [Live B]

namespace Air

private def tailMeter (s : ℝ) : Meter S A := Core.tail (s/S.μ)

def tail (s : ℝ) (x y : S.Air A) : ℝ :=
  reading (tailMeter s) x y

variable {s t : ℝ} {x y : S.Air A}

private lemma tailReads (s : ℝ) : Reads (S:=S) (A:=A) (tailMeter s) where
  perm _ _ _ := Core.tail_perm ..
  pad _ _ _ := (Core.tail_perm ..).trans (Core.tail_ten_right ..)
  base := ⟨_, fun _ => Core.tail_ten_right ..⟩
  lip _ _ _ _ := Core.tail_lip ..

lemma tail_lim (s : ℝ) {w : S.Layout} {a b : w.Shot A}
    (ha : x.val.Rep w a) (hb : y.val.Rep w b) :
    Tendsto (fun n => S.μ * Core.tail (s/S.μ) (a n) (b n))
      deep (𝓝 (tail s x y)) :=
  (tailReads s).limit ha hb

lemma tail_core (s : ℝ) (a b : Core S.e A) :
    tail s (S.air a) (S.air b) = S.μ * Core.tail (s/S.μ) a b := by
  apply tendsto_nhds_unique (tail_lim s (air_rep a default) (air_rep b _))
  simp [Core.tail_ten_right]

lemma tail_nonneg (s : ℝ) (x y : S.Air A) : 0 ≤ tail s x y := by
  obtain ⟨w,a,b,ha,hb⟩ := x.val.common₂ y.val
  exact ge_of_tendsto' (tail_lim s ha hb) fun _ =>
    mul_nonneg S.μ_pos.le (Core.tail_nonneg ..)

lemma tail_le (hs : 0 ≤ s) (x y : S.Air A) : tail s x y ≤ dist x y := by
  obtain ⟨w,a,b,ha,hb⟩ := x.val.common₂ y.val
  exact le_of_tendsto_of_tendsto' (tail_lim s ha hb) (ha.air_dist hb) fun _ =>
    mul_le_mul_of_nonneg_left (Core.tail_le (div_nonneg hs S.μ_pos.le) ..) S.μ_pos.le

lemma tail_self (hs : 0 ≤ s) (x : S.Air A) : tail s x x = 0 :=
  le_antisymm ((tail_le hs ..).trans_eq (dist_self _)) (tail_nonneg ..)

lemma tail_comm (s : ℝ) (x y : S.Air A) : tail s x y = tail s y x := by
  obtain ⟨w,a,b,ha,hb⟩ := x.val.common₂ y.val
  exact tendsto_nhds_unique (tail_lim s ha hb)
    ((tail_lim s hb ha).congr fun n => by rw [Core.tail_comm])

lemma tail_triangle (s t : ℝ) (x y z : S.Air A) :
    tail (s+t) x z ≤ tail s x y + tail t y z := by
  obtain ⟨w,a,b,c,ha,hb,hc⟩ := x.val.common₃ y.val z.val
  refine le_of_tendsto_of_tendsto' (tail_lim _ ha hc)
    ((tail_lim s ha hb).add (tail_lim t hb hc)) fun n => ?_
  rw [←mul_add,add_div]
  exact mul_le_mul_of_nonneg_left (Core.tail_triangle ..) S.μ_pos.le

lemma dist_sq_tail_le (hs : 0 ≤ s) (x y : S.Air A) :
    dist x y ^ 2 ≤ 2 * tail s x y ^ 2 + 4 * s * x.leak 1 y := by
  obtain ⟨w,a,b,ha,hb⟩ := x.val.common₂ y.val
  refine le_of_tendsto_of_tendsto' ((ha.air_dist hb).pow 2)
    ((((tail_lim s ha hb).pow 2).const_mul 2).add ((leak_lim .one ha hb).const_mul (4*s)))
    fun n => ?_
  rw [mul_pow,Mat.kron_one,Cloud.leak_one]
  refine (mul_le_mul_of_nonneg_left (Core.dist_sq_tail_le (div_nonneg hs S.μ_pos.le) ..)
    (sq_nonneg _)).trans_eq ?_
  field_simp [S.μ_pos.ne']

end Air

lemma Space.Rep.air_act {x : S.Air A} {w : S.Layout} {a : w.Shot A}
    (ha : x.val.Rep w a) (g : Gate S.e A B) :
    (x.act g).val.Rep w (fun n => (a n).act (g.kron (.refl _))) :=
  ha.act _

lemma Space.Rep.air_ten {x : S.Air A} {y : S.Air B} {w v : S.Layout}
    {a : w.Shot A} {b : v.Shot B} (ha : x.val.Rep w a) (hb : y.val.Rep v b) :
    (x ⊗ₛ y).val.Rep (w.pair v) (w.pairs v a b) :=
  ha.ten hb

namespace Air

variable {s : ℝ} {g : Gate S.e A A}

lemma tail_act (s : ℝ) (g : Gate S.e A B) (x y : S.Air A) :
    tail s (x.act g) (y.act g) = tail s x y := by
  obtain ⟨w,a,b,ha,hb⟩ := x.val.common₂ y.val
  apply tendsto_nhds_unique (tail_lim s (ha.air_act g) (hb.air_act g))
  simp only [Core.tail_act]
  exact tail_lim s ha hb

lemma tail_perm (s : ℝ) (p : Reindex A B) (x y : S.Air A) :
    tail s (p ◂ₛ x) (p ◂ₛ y) = tail s x y := tail_act ..

lemma tail_ten_right (s : ℝ) (x y : S.Air A) (u : S.Air B) :
    tail s (x ⊗ₛ u) (y ⊗ₛ u) = tail s x y := by
  obtain ⟨w,a,b,ha,hb⟩ := x.val.common₂ y.val
  obtain ⟨v,c,_,hc,_⟩ := u.val.common₂ u.val
  apply tendsto_nhds_unique (tail_lim s (ha.air_ten hc) (hb.air_ten hc))
  simp only [Layout.pairs,Core.tail_perm,Core.tail_ten_right]
  exact tail_lim s ha hb

lemma tail_ten_left (s : ℝ) (x : S.Air A) (u v : S.Air B) :
    tail s (x ⊗ₛ u) (x ⊗ₛ v) = tail s u v := by
  rw [←tail_perm s (.swap A B), ten_swap, ten_swap, tail_ten_right]

lemma tail_le_ten (s : ℝ) (x y : S.Air A) (u v : S.Air B) :
    tail s x y ≤ tail s (x ⊗ₛ u) (y ⊗ₛ v) := by
  obtain ⟨w,a,b,ha,hb⟩ := x.val.common₂ y.val
  obtain ⟨r,c,d,hc,hd⟩ := u.val.common₂ v.val
  refine le_of_tendsto_of_tendsto' (tail_lim s ha hb)
    (tail_lim s (ha.air_ten hc) (hb.air_ten hd)) fun n => ?_
  simp only [Layout.pairs,Core.tail_perm]
  exact mul_le_mul_of_nonneg_left (Core.tail_le_ten ..) S.μ_pos.le

lemma residual (hs : 0 < s) (h : S.e.Cost (g.mat - 1) (-(2 * (s/S.μ))))
    (x : S.Air A) : dist (x.act g) x ≤ 4 * tail s 0 x := by
  obtain ⟨w,a,_,ha,_⟩ := x.val.common₂ x.val
  refine le_of_tendsto_of_tendsto' ((ha.air_act g).air_dist ha)
    ((tail_lim s (air_zero_rep w) ha).const_mul 4) fun n => ?_
  rw [mul_left_comm 4]
  exact mul_le_mul_of_nonneg_left (Core.residual_tensor (div_pos hs S.μ_pos) h ..) S.μ_pos.le

lemma perturb {p : ℝ} {g h : Gate S.e A B} (hs : 0 < s)
    (hgh : S.e.Cost (g.mat - h.mat) (-(2 * (s/S.μ)) - p))
    (hb : S.e.Cost h.symm.mat p)
    (x : S.Air A) :
    dist (x.act g) (x.act h) ≤ 4 * tail s 0 x := by
  rw [← dist_act h.symm, act_symm_act, ←act_trans]
  refine residual hs ?_ _
  convert hb.mm hgh using 1
  · rw [Mat.mm_sub,←Gate.mat_trans,←Gate.mat_trans]
    simp
  · ring

/-! ## Controlled tails -/

@[expose] def Controlled (x y : S.Air A) (K : ℝ) : Prop :=
  ∀ ⦃s : ℝ⦄, 0 < s → s * tail s x y ≤ K

variable {K L : ℝ} {x y z : S.Air A} {u v : S.Air B}

namespace Controlled

lemma mono (h : x.Controlled y K) (e : K ≤ L) : x.Controlled y L :=
  fun _ hs => (h hs).trans e

lemma refl (x : S.Air A) : x.Controlled x 0 :=
  fun _ hs => by rw [tail_self hs.le, mul_zero]

lemma symm (h : x.Controlled y K) : y.Controlled x K :=
  fun _ hs => by rw [tail_comm];exact h hs

lemma trans (h : x.Controlled y K) (k : y.Controlled z L) :
    x.Controlled z (2 * (K + L)) := by
  intro s hs
  have t := tail_triangle (s/2) (s/2) x y z
  rw [add_halves] at t
  refine (mul_le_mul_of_nonneg_left t hs.le).trans ?_
  linarith only [h (half_pos hs), k (half_pos hs)]

lemma act (h : x.Controlled y K) (g : Gate S.e A B) :
    (x.act g).Controlled (y.act g) K :=
  fun _ hs => by rw [tail_act]; exact h hs

lemma perm (h : x.Controlled y K) (p : Reindex A B) :
    (p ◂ₛ x).Controlled (p ◂ₛ y) K :=
  h.act _

lemma ten_left (h : u.Controlled v K) (x : S.Air A) :
    (x ⊗ₛ u).Controlled (x ⊗ₛ v) K :=
  fun _ hs => by rw [tail_ten_left]; exact h hs

lemma ten_right (h : x.Controlled y K) (u : S.Air B) :
    (x ⊗ₛ u).Controlled (y ⊗ₛ u) K :=
  fun _ hs => by rw [tail_ten_right]; exact h hs

lemma ten (h : x.Controlled y K) (k : u.Controlled v L) :
    (x ⊗ₛ u).Controlled (y ⊗ₛ v) (2 * (K + L)) :=
  (h.ten_right _).trans (k.ten_left _)

lemma of_ten (h : (x ⊗ₛ u).Controlled (y ⊗ₛ v) K) :
    x.Controlled y K :=
  fun _ hs => (mul_le_mul_of_nonneg_left (tail_le_ten ..) hs.le).trans (h hs)

end Controlled

/-! ## Uniform displacement criteria -/

private lemma tail_small {ε w P : ℝ} (hw : 0 < w) (hP : 0 < P)
    (hK : K ≤ P * (ε / 8)) (h : x.Controlled y (K*w^2)) :
    tail (P*w) x y ≤ ε / 8 * w := by
  refine le_of_mul_le_mul_left ((h (mul_pos hP hw)).trans ?_) (mul_pos hP hw)
  exact (mul_le_mul_of_nonneg_right hK (sq_nonneg w)).trans_eq (by ring)

private lemma sound {ε w δ P : ℝ} (he : 0 < ε) (hw : 0 < w) (hP : 0 < P)
    (hK : K ≤ P * (ε / 8)) (hd : δ ≤ ε / 8) (hc : P * δ ≤ ε ^ 2 / 32)
    (hg : g.Modest (δ*w / S.μ)) (hl : x.leak g.mat y ≤ δ*w)
    (hx : x.Controlled 0 (K*w^2)) (hy : y.Controlled 0 (K*w^2)) :
    dist (x.act g) y ≤ ε*w := by
  have c : S.μ * (δ*w / S.μ) = δ*w := by field_simp [S.μ_pos.ne']
  have hl' := hg.leak_air x y
  rw [c] at hl'
  have ht : tail (P*w + P*w) (x.act g) y ≤ ε/2 * w := by
    have m := tail_triangle (P*w) 0 (x.act g) ((0 : S.Air A).act g) 0
    rw [add_zero,tail_act] at m
    have d := (tail_le le_rfl ..).trans hg.dist_air
    rw [c] at d
    refine (tail_triangle _ _ _ 0 _).trans ?_
    linarith only [m, d, tail_small hw hP hK hx,tail_small hw hP hK hy.symm,
      mul_le_mul_of_nonneg_right hd hw.le, mul_pos he hw]
  refine le_of_sq_le_sq ((dist_sq_tail_le (by positivity : 0 ≤ P*w+P*w) ..).trans ?_)
    (mul_pos he hw).le
  linarith only [pow_le_pow_left₀ (tail_nonneg ..) ht 2,
    mul_le_mul_of_nonneg_left (hl'.trans (add_le_add_left hl _)) (mul_pos hP hw).le,
    mul_le_mul_of_nonneg_right hc (sq_nonneg w)]

/-- Uniform, in particular independent of array sizes and operator
complexity. `L` is the precision needed for perturbation and `δ` the
allowed leakage and cost. -/
structure Brake (K ε δ L : ℝ) : Prop where
  transports {S : World} {A : Slot} [Live A]
    {w : ℝ} {g : Gate S.e A A} {x y : S.Air A} :
    0 < w →
    g.Modest (δ*w / S.μ) → x.leak g.mat y ≤ δ*w →
    x.Controlled 0 (K*w^2) → y.Controlled 0 (K*w^2) →
    dist (x.act g) y ≤ ε*w
  perturbs {S : World} {A B : Slot} [Live A] [Live B]
    {w : ℝ} {g h : Gate S.e A B} {x : S.Air A} :
    0 < w →
    S.e.Cost (g.mat - h.mat) (-(L*w / S.μ)) → h.Modest (δ*w / S.μ) →
    x.Controlled 0 (K*w^2) →
    dist (x.act g) (x.act h) ≤ ε*w

theorem brake (K : ℝ) {ε : ℝ} (he : 0 < ε) : ∃ δ > 0, ∃ L > 0, Brake K ε δ L := by
  let P := max 1 (K / (ε/8))
  have hP : 0 < P := one_pos.trans_le (le_max_left ..)
  have hK : K ≤ P * (ε/8) := (div_le_iff₀ (by positivity)).mp (le_max_right ..)
  let δ := min (ε/8) (ε ^ 2 / 32 / P)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ, hd, 2*P + δ, by positivity, ⟨?_,?_⟩⟩
  · intro S A _ w g x y hw
    exact sound he hw hP hK (min_le_left ..) ((le_div_iff₀' hP).mp (min_le_right ..))
  · intro S A B _ _ w g h x hw c m hx
    rw [show -((2 * P + δ) * w / S.μ) =
      -(2 * (P*w / S.μ)) - δ*w / S.μ by ring] at c
    exact (perturb (mul_pos hP hw) c m.back x).trans (by
      linarith only [tail_small hw hP hK hx.symm,mul_pos he hw])

end Air
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World
