module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Lobe

/-!
# Reading and forcing ball membership via finite-stage representatives
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

open Function

open Filter
open scoped ENNReal Topology

/-- Clearing factor at fiber i. -/
def liftD (k i : ℕ) : ℤ := (dg i : ℤ)^k

abbrev Padding := {c : HR // 1 ≤ c ∧ QP c}

instance : Nonempty Padding := ⟨⟨1, le_rfl, qp_one⟩⟩

theorem cls_liftD (k : ℕ) : uf.cls (liftD k) = D^k := by
  unfold D
  ultra
  exact Eventually.of_forall fun _ => rfl

theorem den_liftD (k : ℕ) : Den (uf.cls (liftD k)) := by
  rw [cls_liftD]
  exact ⟨pow_pos D_pos _, k, dvd_refl _⟩

namespace Transfer
variable {src : ℕ → Point} {κ : ℕ → Cardinal.{0}}
variable (T : Transfer src κ)

/-- Positive cost transfer from finite-stage estimate at the representative. -/
theorem force {X : ℕ → Type} [∀ i, MulAction (src i).M (X i)]
    [∀ i, Nonempty (X i)] {A : ∀ i, Set (X i)}
    (ha : ∀ᶠ i in uf.f, (src i).Stable (A i)) {x : T.Obj X} {c : ℝ} (hc : 0 ≤ c)
    (hx : ∀ᶠ ω in T.env, (src (T.idx ω)).Force (c * unit (T.idx ω))
      (fun m => m • T.rep x ω ∈ A (T.idx ω))) :
    T.target.Force c (fun m => m • x ∈ T.set A) := by
  let B := fun i => {y : X i | (src i).Force (c * unit i) (fun m => m • y ∈ A i)}
  have hb (i : ℕ) : (src i).Stable (B i) := by
    intro m y hy
    exact ((show (src i).Force _ _ from hy).residual m).imp fun n h => by rwa [← mul_smul]
  refine Point.Force.of_h hc (le_of_tendsto (T.tendsto_h (Eventually.of_forall hb) ha) ?_) hx
  refine Eventually.of_forall fun i => ?_
  have h : (src i).h (B i) (A i) ≤ ENNReal.ofReal (c * unit i) :=
    Point.Force.h_le (fun _ hy => hy)
  exact (mul_le_mul_of_nonneg_left h bot_le).trans
    (by rw [ENNReal.ofReal_mul hc,mul_left_comm,weight_cancel,mul_one])

variable {V : ℕ → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (src i).R (V i)]
variable {P : ∀ i, ℝ → Set (V i)} {x : T.Obj V}

private theorem pad_low (h : Gauge src P) {r : ℕ → ℝ}
    (hr : 1 ≤ uf.cls r) (hx : T.Low P (uf.cls r) x) :
    ∀ᶠ c : Padding in atTop, x ∈ T.set (fun i => P i (c.val.rep i * r i)) := by
  obtain ⟨s,c,hs,hc,hq,g,e⟩ := hx
  let b : Padding := ⟨1+c, by simpa,QP.add qp_one hq⟩
  filter_upwards [eventually_ge_atTop b] with p hp
  have bd : uf.cls s ≤ p.val * uf.cls r :=
    g.trans (mul_le_mul_of_nonneg_right
      (le_trans (show c ≤ b.val by dsimp [b]; linarith) hp) (zero_le_one.trans hr))
  obtain ⟨_,_,_,hh⟩ := h
  ultra at bd
  rw [T.mem_set] at e ⊢
  filter_upwards [e,T.eventually hh,T.eventually hs,T.eventually bd]
    with ω hw he hs hb using he.mono hs hb hw

/-- Eventualizes low-radius witnesses, for obtaining joint witnesses. -/
theorem lift_low (h : Gauge src P) {r : ℕ → ℝ}
    (hr : 1 ≤ uf.cls r) (hx : x ∈ h.b T (uf.cls r)) :
    ∀ᶠ k in atTop, ∀ᶠ c : Padding in atTop, ∀ᶠ ω in T.env,
      liftD k (T.idx ω) • T.rep x ω ∈
        P (T.idx ω) (c.val.rep (T.idx ω) * (liftD k (T.idx ω) * r (T.idx ω))) := by
  obtain ⟨d,hd,hx⟩ := (h.mem_b hr).mp hx
  obtain ⟨k₀,h₀⟩ := hd.2
  filter_upwards [eventually_ge_atTop k₀] with k hk
  have den := den_liftD k
  have j : T.Low P ((uf.cls (liftD k)).intReal * uf.cls r) (T.hz V (uf.cls (liftD k)) x) := by
    have : d ∣ uf.cls (liftD k) := by rw [cls_liftD]; exact h₀.trans (pow_dvd_pow _ hk)
    obtain ⟨a,e⟩ := this
    rw [mul_comm] at e
    have ha : Den a := den.of_dvd
      (pos_of_mul_pos_left (e ▸ den.pos) hd.pos.le) (by rw [e]; exact dvd_mul_right ..)
    rw [e,map_mul,intReal_mul,mul_assoc]
    exact h.low_expand (hd.raise hr) ha hx
  have eq : (uf.cls (liftD k)).intReal * uf.cls r =
      uf.cls (fun i => liftD k i * r i) := by ultra; simp
  have hh := den.raise hr
  rw [eq] at hh j
  filter_upwards [T.pad_low h hh j] with c hc
  rw [T.mem_set] at hc
  filter_upwards [hc,T.rep_hz (d := liftD k) rfl x] with ω h e
  rwa [← e]


variable {A : ∀ i, Submodule (src i).R (V i)}

theorem lift_lobe (h : Gauge src (restricted A P)) {r : ℕ → ℝ}
    (hr : 1 ≤ uf.cls r) (hx : x ∈ T.lobe A P (uf.cls r)) :
    ∀ᶠ k in atTop, ∀ᶠ c : Padding in atTop, ∀ᶠ ω in T.env,
      liftD k (T.idx ω) • T.rep x ω ∈
        P (T.idx ω) (c.val.rep (T.idx ω) * (liftD k (T.idx ω) * r (T.idx ω))) := by
  obtain ⟨x,rfl⟩ := T.carry_onto A (T.lobe_le _ _ _ hx)
  filter_upwards [T.lift_low h hr ((T.carry_lobe h).mp hx)] with k hk
  filter_upwards [hk] with c hc
  filter_upwards [hc,T.rep_carry A x] with ω h e
  rw [e]
  exact h

/-- Forcing into a scale ball at a fixed cost. -/
theorem force_ball (h : Gauge src P) {r : HR} (hr : 1 ≤ r)
    {s : ℕ → ℝ} (hs : ∀ᶠ i in uf.f, 1 ≤ s i) (k : ℕ) (p : Padding)
    (hbound : uf.cls s ≤ p.val * ((uf.cls (liftD k)).intReal * r))
    {c : ℝ} (hc : 0 ≤ c)
    (hx : ∀ᶠ ω in T.env, (src (T.idx ω)).Force (c * unit (T.idx ω))
      (fun m => m • liftD k (T.idx ω) • T.rep x ω ∈ P (T.idx ω) (s (T.idx ω)))) :
    T.target.Force c (fun m => m • x ∈ h.b T r) := by
  refine (T.force (x := T.hz V (uf.cls (liftD k)) x) (h.stable hs) hc (by
    filter_upwards [hx,T.rep_hz (d := liftD k) rfl x] with ω hx e using by rwa [e])).imp ?_
  intro m hm
  rw [h.mem_b hr]
  exact ⟨_,den_liftD k,s,p.val,hs,zero_le_one.trans p.property.1,
    p.property.2,hbound,by rwa [T.target.equivar_linearMap]⟩

theorem force_lobe (h : Gauge src (restricted A P)) (hw : x ∈ T.submodule A)
    {r : HR} (hr : 1 ≤ r) {s : ℕ → ℝ} (hs : ∀ᶠ i in uf.f, 1 ≤ s i) (k : ℕ) (p : Padding)
    (hbound : uf.cls s ≤ p.val * ((uf.cls (liftD k)).intReal * r))
    {c : ℝ} (hc : 0 ≤ c)
    (hx : ∀ᶠ ω in T.env, (src (T.idx ω)).Force (c * unit (T.idx ω))
      (fun m => m • liftD k (T.idx ω) • T.rep x ω ∈ P (T.idx ω) (s (T.idx ω)))) :
    T.target.Force c (fun m => m • x ∈ T.lobe A P r) := by
  obtain ⟨x,rfl⟩ := T.carry_onto A hw
  refine (T.force_ball (x := x) h hr hs k p hbound hc (by
    filter_upwards [hx,T.rep_carry A x] with ω hx e
    rw [e] at hx
    exact hx)).imp fun m hm => ?_
  rw [← T.target.equivar_linearMap]
  exact (T.carry_lobe h).mpr hm

end Transfer
end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
