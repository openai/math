module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.UltraAdd
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Force
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Params

/-!
# Entropy transfer and hyperinteger actions
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

open Filter
open scoped ENNReal Topology

def unit (n : ℕ) : ℝ := Real.log (q n)

def weight (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (unit n)⁻¹

abbrev Transfer (src : ℕ → Point) (κ : ℕ → Cardinal.{0}) :=
  Point.Transfer src uf.ultra weight κ

lemma unit_pos (n : ℕ) : 0 < unit n := Real.log_pos (by exact_mod_cast q_gt_one n)

lemma unit_eq (n : ℕ) : unit n = (n+1)*Real.log 2 := by simp [unit, q, Real.log_pow]

lemma weight_pos (n : ℕ) : 0 < weight n := ENNReal.ofReal_pos.mpr (inv_pos.mpr (unit_pos n))

lemma weight_ne_top (n : ℕ) : weight n ≠ ⊤ := ENNReal.ofReal_ne_top

lemma unit_tendsto : Tendsto unit uf.f atTop := by
  simp_rw [show unit = _ from funext unit_eq]
  apply Tendsto.atTop_mul_const (Real.log_pos (by norm_num))
  exact tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
    (tendsto_natCast_atTop_atTop.mono_left uf_le)

lemma weight_tendsto : Tendsto weight uf.f (𝓝 0) := by
  rw [← ENNReal.ofReal_zero]
  exact ENNReal.tendsto_ofReal unit_tendsto.inv_tendsto_atTop

lemma weight_cancel (n : ℕ) : weight n * ENNReal.ofReal (unit n) = 1 := by
  rw [weight, ← ENNReal.ofReal_mul (inv_nonneg.mpr (unit_pos n).le),
    inv_mul_cancel₀ (unit_pos n).ne', ENNReal.ofReal_one]

lemma transfer_exists (h : Point.Completion) (src : ℕ → Point) (κ : ℕ → Cardinal.{0}) :
    Nonempty (Transfer src κ) :=
  h src _ _ κ (fun n => (weight_pos n).ne') weight_ne_top

lemma uf_read {X : Type*} {x : ℕ → X} {v : uf.H X} (h : uf.cls x = v) :
    ∀ᶠ i in uf.f, v.rep i = x i :=
  (uf.cls_eq ..).mp (v.cls_rep.trans h.symm)

namespace Transfer

variable {src : ℕ → Point} {κ : ℕ → Cardinal.{0}} (T : Transfer src κ)
variable {V : ℕ → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (src i).R (V i)]

theorem subset_of_le_one {X : ℕ → Type} [∀ i, MulAction (src i).M (X i)]
    [∀ i, Nonempty (X i)] {A B : ∀ i, Set (X i)}
    (ha : ∀ᶠ i in uf.f, (src i).Stable (A i))
    (hb : ∀ᶠ i in uf.f, (src i).Stable (B i))
    (hh : ∀ᶠ i in uf.f, (src i).h (A i) (B i) ≤ 1) :
    T.set A ⊆ T.set B :=
  (T.set_subset_iff_tendsto ha hb).mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds weight_tendsto
      (Eventually.of_forall fun _ => bot_le)
      (hh.mono fun _ e => mul_le_of_le_one_right' e)

theorem reflect_force {X : ℕ → Type} [∀ i, MulAction (src i).M (X i)]
    [∀ i, Nonempty (X i)] {A : ∀ i, Set (X i)}
    (ha : ∀ᶠ i in uf.f, (src i).Stable (A i)) {x : T.Obj X}
    (hx : ∀ᶠ ω in T.env, (src (T.idx ω)).Force 1 (fun m => m • T.rep x ω ∈ A (T.idx ω))) :
    x ∈ T.set A := by
  let B := fun i => {y : X i | (src i).Force 1 (fun m => m • y ∈ A i)}
  have hb (i : ℕ) : (src i).Stable (B i) := by
    intro m y hy
    exact ((show (src i).Force _ _ from hy).residual m).imp fun n h => by rwa [← mul_smul]
  refine T.subset_of_le_one (Eventually.of_forall hb) ha ?_ hx
  exact Eventually.of_forall fun _ => (Point.Force.h_le (fun _ hy => hy)).trans ENNReal.ofReal_one.le

def zlin (a : HZ) : Module.End T.target.R (T.Obj V) :=
  T.lin fun i => a.rep i • LinearMap.id

private theorem rep_zlin {a : HZ} {d : ℕ → ℤ} (h : uf.cls d = a)
    (x : T.Obj V) :
    ∀ᶠ ω in T.env, T.rep (zlin T a x) ω = d (T.idx ω) • T.rep x ω := by
  filter_upwards [T.rep_lin (fun i => a.rep i • LinearMap.id) x, T.eventually (uf_read h)]
    with ω hx ha
  exact hx.trans (congrArg (· • T.rep x ω) ha)

variable (V) in
def hz : HZ →+* Module.End T.target.R (T.Obj V) where
  toFun := zlin T
  map_zero' := by
    apply LinearMap.ext; intro x
    apply T.ext
    filter_upwards [rep_zlin T (show uf.cls (fun _ => (0:ℤ)) = 0 by ultra; simp) x,
      T.rep_zero (X := V)] with ω h h'
    exact h.trans ((zero_smul ..).trans h'.symm)
  map_add' a b := by
    apply LinearMap.ext; intro x
    apply T.ext
    filter_upwards [rep_zlin T (show uf.cls (fun i => a.rep i + b.rep i) = a+b by ultra; simp) x,
      rep_zlin T a.cls_rep x, rep_zlin T b.cls_rep x,
      T.rep_add (zlin T a x) (zlin T b x)] with ω h ha hb he
    rw [ha, hb, ← add_smul] at he
    exact h.trans he.symm
  map_one' := by
    apply LinearMap.ext; intro x
    apply T.ext
    filter_upwards [rep_zlin T (show uf.cls (fun _ => (1:ℤ)) = 1 by ultra; simp) x] with ω h
    exact h.trans (one_smul ..)
  map_mul' a b := by
    apply LinearMap.ext; intro x
    apply T.ext
    filter_upwards [rep_zlin T (show uf.cls (fun i => a.rep i * b.rep i) = a*b by ultra; simp) x,
      rep_zlin T a.cls_rep (zlin T b x), rep_zlin T b.cls_rep x] with ω h ha hb
    rw [hb, ← mul_smul] at ha
    exact h.trans ha.symm

theorem rep_hz {a : HZ} {d : ℕ → ℤ} (h : uf.cls d = a)
    (x : T.Obj V) :
    ∀ᶠ ω in T.env, T.rep (T.hz V a x) ω = d (T.idx ω) • T.rep x ω :=
  rep_zlin T h x

theorem hz_cls (d : ℕ → ℤ) :
    T.hz V (uf.cls d) = T.lin (fun i => d i • LinearMap.id) := by
  apply LinearMap.ext; intro x
  apply T.ext
  filter_upwards [T.rep_hz (d := d) rfl x, T.rep_lin (fun i => d i • LinearMap.id) x]
    with ω h h'
  exact h.trans h'.symm

variable {W : ℕ → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module (src i).R (W i)]

theorem lin_hz (f : ∀ i, V i →ₗ[(src i).R] W i) (a : HZ) (x : T.Obj V) :
    T.lin f (T.hz V a x) = T.hz W a (T.lin f x) := by
  apply T.ext
  filter_upwards [T.rep_lin f (T.hz V a x), T.rep_lin f x, T.rep_hz a.cls_rep x,
    T.rep_hz a.cls_rep (T.lin f x)] with ω h g e k
  rw [h, k, e, g, map_zsmul]

end Transfer

end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
