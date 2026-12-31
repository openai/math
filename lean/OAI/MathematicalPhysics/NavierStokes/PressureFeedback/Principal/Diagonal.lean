module

import Mathlib.Topology.MetricSpace.Contracting
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Principal.EnergyOnSlot
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Principal.Shear


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Principal

open Analysis.AsymptoticField Set
open scoped Matrix Matrix.Norms.Elementwise FastCol Fast

set_option autoImplicit false

variable [Scale] {X ι : Type} [Fintype ι] [DecidableEq ι]

/-!
## Stability drivers
-/

section Diagonal

open Packet Realm

/-! ### Fixed point tool -/

omit [Scale] in
/-- An iterate is contracting. Phrased in terms of trails for the
homogeneous error relation; avoids a continuity check on a solver. -/
theorem fixed_of_trail {E : Type} [NormedAddCommGroup E] [CompleteSpace E]
    {S : Set E} (closed : IsClosed S) (ne : S.Nonempty)
    (step err : E → E → Prop)
    (total : ∀ x ∈ S, ∃ y ∈ S, step x y)
    (sub : ∀ x ∈ S, ∀ y ∈ S, step x y →
      ∀ x' ∈ S, ∀ y' ∈ S, step x' y' → err (x - x') (y - y'))
    {δ K : ℝ} (hd : δ ∈ Ioo 0 1) (hk : 0 ≤ K)
    (decay : ∀ x : ℕ → E, (∀ i, err (x i) (x (i + 1))) →
      ∀ i, ‖x i‖ ≤ K * δ ^ i * ‖x 0‖) :
    ∃ x ∈ S, step x x := by
  have : CompleteSpace S := closed.completeSpace_coe
  have : Nonempty S := ne.to_subtype
  have ex (x : S) : ∃ y : S, step x y := by
    obtain ⟨y, hy, h⟩ := total x x.property
    exact ⟨⟨y, hy⟩, h⟩
  choose F hF using ex
  obtain ⟨i, hi⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hd.1.le hd.2).const_mul K
    |>.eventually (gt_mem_nhds (by simp : K * 0 < 1))).exists
  have cont : ContractingWith ⟨K * δ ^ i, mul_nonneg hk (pow_nonneg hd.1.le _)⟩ F^[i] := by
    refine ⟨hi, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact decay (fun j => (F^[j] x : E) - F^[j] y) (fun j => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact sub _ (F^[j] x).property _ (F _).property (hF _)
        _ (F^[j] y).property _ (F _).property (hF _)) i
  let x := cont.fixedPoint F^[i]
  have e : F x = x := cont.isFixedPt_fixedPoint_iterate
  exact ⟨x, x.property, by simpa only [e] using hF x⟩

variable {R : Realm X ι} {T : Tube X}

/-! ### Gain profiles -/

namespace Fiber
variable {p : Packet R} {q : ℕ}

/-- The bound on the lagged profile through the past. -/
structure Past (p : Packet R) (T : Tube X) (S : Set 𝓡) (t : 𝓡)
    (g : 𝓡 → ℝ) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  all (s) (hs : s ∈ Icc T.o t) : g s ≤ B
  entering (s) (hs : s ∈ Icc T.o t) (out : s ∉ S) : g s ≤ B / p.C ^ 100

/-- A fiber profile with gain δ, on times in S. -/
structure Improves (f : Fiber p q T) (S : Set 𝓡) (δ : ℝ) (n : Frame R) (A : VOp R)
    (N : Vec R.A → 𝓡 → ℝ) : Prop where
  rate : δ ∈ Ioo 0 1
  upper {t x B} (ht : t ∈ T.I) (hx : f.Bound t x B) :
    N x t ≤ p.C ^ 100 * B
  lower {t} (ht : t ∈ T.I) (x) :
    ‖f.ve t f.center x‖ ≤ p.C ^ 2000 * N x t
  improve {t} (ht : t ∈ T.I ∩ S) {x z} (hx : p.Z q x) (hz : p.Z q z) {r}
    (eq : ClosedFor (p.D q) (r - (A - n.gram) x - n.gram z))
    {B} (small : f.Bound t r (B / p.C ^ 100)) (past : Past p T S t (N x) B) :
    N z t ≤ δ * B

/-- Exists a local contracting profile (`Improves`). -/
def Gain (f : Fiber p q T) (S : Set 𝓡) (δ : ℝ) (n : Frame R) (A : VOp R) :=
  ∃ N, f.Improves S δ n A N

variable {f : Fiber p q T} {n : Frame R} {A : VOp R} {δ : ℝ}

/-- Absorb on this fiber. Outside-S times in the past may be paid separately. -/
theorem Gain.estimate {S} (hg : f.Gain S δ n A) (hp : 1 < p.C)
    {x r} (hx : p.Z q x) (eq : ClosedFor (p.D q) (r - A x))
    (w : T.Weight) {M} (hm : 0 ≤ M)
    (small : ∀ t ∈ T.I ∩ S, f.Bound t r (M * w.w t))
    (enter : ∀ t ∈ T.I ∩ S, ∀ s ∈ Icc T.o t, s ∉ S → f.Bound s x (M * w.w s)) :
    ∀ t ∈ T.I ∩ S, ‖f.ve t f.center x‖ ≤ p.C ^ 2200 * M * w.w t := by
  obtain ⟨N, h⟩ := hg
  let Y := ↥(T.I ∩ S)
  suffices ∀ t : Y, N x t ≤ p.C ^ 200 * M * w.w t by
    intro t ht
    have b := this ⟨t, ht⟩
    trop [hp, hm, b, h.lower ht.1 x, w.pos _ ht.1]
  refine absorb (w := w) (fun t : Y => t) _ (fun t => t.2.1)
    ⟨_, fun t => h.upper t.2.1 (f.bound_norm _ x)⟩ h.rate (by trop [hp, hm]) ?_
  intro B le maj t
  have wt := w.pos _ t.2.1
  have b₀ : 0 ≤ B := (show 0 ≤ p.C ^ 200 * M by trop [hp, hm]).trans le
  refine h.improve t.2 hx hx (r := r) ?_
    ((small _ t.2).mono (by trop [hp, hm, b₀, wt, le])) ?_
  · rwa [LinearMap.sub_apply, sub_sub, sub_add_cancel]
  have inLe s (hs : s ∈ Icc T.o (t : 𝓡)) (out : s ∉ S) :
      N x s ≤ B * w.w t / p.C ^ 100 := by
    have hs' := Tube.mem t.2.1 hs
    refine (h.upper hs' (enter _ t.2 s hs out)).trans ?_
    trop [hp, hm, wt, le, b₀, w.pos s hs', w.less t.2.1 hs]
  refine ⟨mul_nonneg b₀ wt.le, fun s hs => ?_, inLe⟩
  by_cases hsS : s ∈ S
  · exact (maj ⟨s, Tube.mem t.2.1 hs, hsS⟩).trans
      (mul_le_mul_of_nonneg_left (w.less t.2.1 hs) b₀)
  · exact (inLe s hs hsS).trans (by trop [hp, wt, b₀])

private theorem Gain.decay (hg : f.Gain univ δ n A) (hp : 1 < p.C)
    (x : ℕ → Vec R.A)
    (hx : ∀ i, p.Z q (x i))
    (eq : ∀ i, ClosedFor (p.D q) (0 - (A - n.gram) (x i) - n.gram (x (i + 1))))
    (i) {t} (ht : t ∈ T.I) :
    ‖f.ve t f.center (x i)‖ ≤ p.C ^ 2100 * δ ^ i * ‖x 0‖ := by
  obtain ⟨N, h⟩ := hg
  have pos := h.rate.1.le
  suffices ∀ s ∈ T.I, N (x i) s ≤ δ ^ i * (p.C ^ 100 * ‖x 0‖) by
    refine (h.lower ht _).trans ?_
    rw [show (2100 : ℕ) = 2000 + 100 from rfl, pow_add]
    trop [hp, pow_nonneg pos i, this t ht]
  induction i with
  | zero =>
    intro s hs
    rw [pow_zero, one_mul]
    exact h.upper hs (f.bound_norm _ _)
  | succ i ih =>
    intro s hs
    rw [pow_succ', mul_assoc]
    refine h.improve ⟨hs, trivial⟩ (hx _) (hx _) (eq i) ?_
      ⟨by trop [hp, pow_nonneg pos i], fun _ hr => ih _ (Tube.mem hs hr),
        fun _ _ out => (out trivial).elim⟩
    intro θ _
    rw [map_zero, norm_zero]
    trop [hp, pow_nonneg pos i]

end Fiber

namespace Packet

variable {p : Packet R} {q : ℕ}

/-- Gram solver + gains all through with uniform δ give a full solver. -/
theorem SlotSolver.perturb [CompleteSpace R.A]
    {n : Frame R} (gramOK : p.SlotSolver q n.gram)
    (hp : 1 < p.C) (hn : p.Framed (q + 1) n)
    {A : VOp R} (through : ∀ x, R.freeV (q + 1) x → R.freeV (q + 1) (A x))
    {δ} (hd : δ ∈ Ioo (0 : ℝ) 1)
    (gain : ∀ T ∈ R.tubes, ∀ f : Fiber p q T, f.Gain univ δ n A) :
    p.SlotSolver q A := by
  intro r hr
  let step b x z := ClosedFor (p.D q) (b - (A - n.gram) x - n.gram z)
  suffices ∃ x, p.Z q x ∧ step r x x by
    simpa only [step, LinearMap.sub_apply, sub_sub, sub_add_cancel] using this
  refine fixed_of_trail isClosed_Z ⟨0, Z.zero⟩ (step r)
    (fun x z => p.Z q x ∧ step 0 x z) ?_ ?_ hd
    (by trop [hp] : 0 ≤ p.C ^ 2100) ?_
  · intro x hx
    have fr := Z.free hx
    exact gramOK _ (hr.sub ((through x fr).sub (hn.freeG.mulVec fr)))
  · intro x hx z _ h x' hx' z' _ h'
    refine ⟨Z.sub hx hx', ?_⟩
    dsimp only [step]
    rw [map_sub, map_sub, ← sub_self r, sub_sub_sub_comm r, sub_sub_sub_comm]
    exact h.sub h'
  · intro x hx i
    refine vec_norm_le (mul_nonneg (by trop [hp, pow_nonneg hd.1.le i]) (norm_nonneg _))
      fun y θ => ?_
    obtain ⟨T, hT, t, ht, rfl⟩ := R.cover y
    exact (gain T hT ⟨θ⟩).decay hp x (fun i => (hx i).1) (fun i => (hx i).2) i ht

end Packet

namespace Fiber
variable {p : Packet R} {q : ℕ}

/-- Stability objective at one fiber, for the actual child slot problem.
Output needed at the center only. -/
def Stable (f : Fiber p q T) (w : T.Weight) (n : Frame R) :=
  ∀ x r, R.freeV (q + 1) r → p.Z q x →
    ClosedFor (p.D q) (r - n.act x) →
    ∀ M, w.Cost r M →
      ∀ t ∈ T.I, ‖f.ve t f.center x‖ ≤ p.C ^ 10000 * M * w.w t

variable {f : Fiber p q T} {δ : ℝ}

/-- Single regime throughout. -/
theorem Gain.stable {n child : Frame R}
    (hg : f.Gain univ δ n child.act) (hp : 1 < p.C) (w : T.Weight) :
    f.Stable w child := by
  intro x r _ hx eq M small t ht
  refine (hg.estimate hp hx eq w small.nonneg
    (fun _ hs θ _ => small _ hs.1 θ) (fun _ _ _ _ out => (out trivial).elim)
    t ⟨ht, trivial⟩).trans ?_
  trop [hp, small.nonneg, w.pos _ ht]

/-! ### Gain from plain weighted energy -/

variable (h : p.Here q) {n : Frame R} {l : ℕ} (hn : p.Framed l n)
include h hn

theorem physical_lower (t x) :
    ‖f.ve t f.center x‖ ≤ p.C ^ 1002 * f.size t (n.F *ᵥ x) := by
  refine (hn.lower (T.path t) f.center _).trans ?_
  rw [← ve_mulVec]
  trop [h.valid.price, f.size_lower h t (n.F *ᵥ x)]

theorem Bound.physical {t x B} (hx : f.Bound t x B) :
    f.size t (n.F *ᵥ x) ≤ p.C * B := by
  apply f.size_upper h
  intro θ hθ
  rw [ve_mulVec]
  trop [h.valid.price, hx.nonneg, hx θ hθ, hn.sizeF (T.path t) θ]

theorem Bound.price {t x B} (hx : f.Bound t x B) :
    f.Price n t x (p.C ^ 2 * B) := by
  apply Price.of_size hn
  apply f.size_upper h
  intro θ hθ
  rw [ve_mulVec]
  trop [h.valid.price, hx.nonneg, hx θ hθ, hn.sizeC (T.path t) θ]

theorem weighted {A} {S : Set 𝓡}
    (w : 𝓡 → ℝ) (hw : ∀ t ∈ T.I, w t ∈ Icc 1 (p.C ^ 10))
    (hd : δ ∈ Ico p.C⁻¹ 1)
    (step : ∀ t ∈ T.I ∩ S, ∀ x, p.Z q x → ∀ B, 0 ≤ B →
      (∀ s ∈ Icc T.o t, f.size s (n.F *ᵥ x) ≤ B * w s) →
      f.Price n t ((A - n.gram) x) (δ * B * w t)) :
    f.Gain S δ n A := by
  have hp := h.valid.price
  refine ⟨fun x t => f.size t (n.F *ᵥ x) / w t, ⟨by trop [hp, hd.1], hd.2⟩,
    fun {t x B} ht hx => ?_, fun {t} ht x => ?_, ?_⟩
  · trop [hp, (hw t ht).1, hx.physical h hn, hx.nonneg]
  · refine (physical_lower h hn t x).trans ?_
    trop [hp, (hw t ht).1, (hw t ht).2]
  · intro t ht x z hx hz r eq B small past
    have wt := (hw _ ht.1).1
    apply (div_le_iff₀ (zero_lt_one.trans_le wt)).mpr
    have pr : f.Price n t r (δ * B * w t) :=
      (small.price h hn).mono (by trop [hp, wt, hd.1, past.nonneg])
    have pe := step t ht x hx B past.nonneg (fun s hs =>
      (div_le_iff₀ (zero_lt_one.trans_le (hw s (Tube.mem ht.1 hs)).1)).mp (past.all s hs))
    exact ((pr.sub pe).of_closed h eq).energy hn hz

end Fiber

/-! ### Early and weak fibers

Here decompose around the **child** Gram. We use a single weight even
for the weak case (increase it on the late part).
-/

namespace Fiber

variable {p : Packet R} {q : ℕ} {f : Fiber p q T} {n : Frame R}

/-- After dropping an axial skew matrix. -/
def Absorbable (f : Fiber p q T) (n : Frame R) (w : 𝓡 → ℝ) (δ : ℝ) (t : 𝓡) :=
  ∃ b, f.Kills t b ∧
    ∀ s ∈ Icc T.o t, ∀ θ ∈ f.circle,
      ‖f.me t θ n.C * (f.me t θ n.B - crossHat b) * (f.me s θ n.C)ᵀ‖ ≤ δ * w t / w s

def Weighted (f : Fiber p q T) (n : Frame R) (S : Set 𝓡) :=
  ∃ w, (∀ t ∈ T.I, w t ∈ Icc 1 (p.C ^ 10)) ∧
    ∃ δ ∈ Ico p.C⁻¹ 1, ∀ t ∈ T.I ∩ S, f.Absorbable n w δ t

variable {l : ℕ}

/-- Early weight, optionally extending through a late part. -/
private theorem extend_weight {S late : Set 𝓡} (he : f.Early n late)
    (hp : 1 < p.C) (hn : p.Framed l n) {ε : ℝ} (heps : ε < 1)
    (late_kernel : ∀ t ∈ T.I ∩ S, t ∈ late → ∃ b, f.Kills t b ∧
      ∀ s ∈ Icc T.o t ∩ late, ∀ θ ∈ f.circle,
        ‖f.me t θ n.C * (f.me t θ n.B - crossHat b) * (f.me s θ n.C)ᵀ‖ ≤ ε) :
    f.Weighted n S := by
  classical
  obtain ⟨prefix', e, he, w, hw⟩ := he
  let δ := max p.C⁻¹ (max e ε)
  have hd : δ ∈ Ico p.C⁻¹ 1 :=
    ⟨le_max_left .., max_lt (by trop [hp]) (max_lt he.2 heps)⟩
  have d₁ : e ≤ δ := le_max_of_le_right (le_max_left ..)
  have d₂ : ε ≤ δ := le_max_of_le_right (le_max_right ..)
  refine ⟨fun t => if t ∈ late then p.C ^ 10 else w t, ?_, δ, hd, ?_⟩
  · intro t ht
    dsimp only
    split
    · exact ⟨by trop [hp], le_rfl⟩
    · rename_i no
      have wt := (hw t ht no).1
      exact ⟨wt.1, by trop [hp, wt.1, wt.2]⟩
  intro t ht
  by_cases ht' : t ∈ late
  · obtain ⟨b, hb, hk⟩ := late_kernel t ht ht'
    refine ⟨b, hb, fun s hs θ hθ => ?_⟩
    simp only [ite_eq_left ht']
    split
    · rename_i hl
      refine (hk s ⟨hs, hl⟩ θ hθ).trans (d₂.trans ?_)
      trop [hp, hd.1]
    rename_i out
    -- Crossing kernel: pass through time t.
    have k := (hk t ⟨Tube.now ht.1, ht'⟩ θ hθ).trans d₂
    have ws := (hw s (Tube.mem ht.1 hs) out).1
    have c : (f.me s θ n.C)ᵀ =
        (f.me t θ n.C)ᵀ * (f.me t θ n.F * (f.me s θ n.C)ᵀ) := by
      rw [← mul_assoc, (hn.point _ _).left, one_mul]
    rw [c, ← mul_assoc]
    trop [hp, hd.1, k, ws.1, ws.2, hn.sizeF (T.path t) θ, hn.sizeC (T.path s) θ]
  · refine ⟨0, fun _ _ _ _ => zero_dotProduct _, fun s hs θ hθ => ?_⟩
    have out := prefix' t ht.1 ht' s hs
    simp only [crossHat_zero, sub_zero, ite_eq_right ht', ite_eq_right out]
    have wt := hw t ht.1 ht'
    refine (wt.2 s hs θ hθ).trans ?_
    trop [he.1, d₁, wt.1.1, (hw s (Tube.mem ht.1 hs) out).1.1]

theorem early_univ : f.Early n univ :=
  ⟨fun _ _ he => (he trivial).elim,
   1 / 2, ⟨by norm_num, by norm_num⟩, 0, fun _ _ he => (he trivial).elim⟩

theorem Early.recenter {late} (he : f.Early n late) {θ} (hθ : θ ∈ f.circle) :
    (mk θ : Fiber p q T).Early n late := by
  simpa only [Early, f.recenter hθ, me] using he

theorem Weighted.gain {S} (hw : f.Weighted n S)
    (h : p.Here q) (hT : T ∈ R.tubes) (hn : p.Framed l n) :
    ∃ δ, f.Gain S δ n n.act := by
  obtain ⟨w, hw, δ, hd, small⟩ := hw
  refine ⟨δ, weighted h hn w hw hd (fun t ht x hx B hb past => ?_)⟩
  obtain ⟨b, kill, test⟩ := small t ht
  rw [LinearMap.sub_apply, Frame.act_apply, Frame.gram_apply, add_sub_cancel_left]
  refine kill.price h hT hn ht.1 hx _ (fun s hs => ⟨_, test s hs, ?_⟩)
  trop [hb, hd.1, h.valid.price, past s hs, (hw t ht.1).1, (hw s (Tube.mem ht.1 hs)).1]

theorem Weak.stable (hf : f.Weak n) (h : p.Here q) (hT : T ∈ R.tubes)
    (hn : p.Framed l n) (w : T.Weight) : f.Stable w n := by
  obtain ⟨late, he, ε, heps, hk⟩ := hf
  have hw : f.Weighted n univ :=
    extend_weight he h.valid.price hn heps.2 (fun t ht hl => hk t ⟨ht.1, hl⟩)
  obtain ⟨_, g⟩ := hw.gain h hT hn
  exact g.stable h.valid.price w

/-- Bounds through the early part, used at later times as entering
data (even if switching to transformed variables).
The conclusion is a bound on the whole circle, by applying the gain
with varying choices of fiber center. -/
theorem Early.estimate {late} (he : f.Early n late)
    (h : p.Here q) (hT : T ∈ R.tubes) (hn : p.Framed l n)
    {w : T.Weight} {x r} (hx : p.Z q x) (eq : ClosedFor (p.D q) (r - n.act x))
    {M} (hr : w.Cost r M) {t} (ht : t ∈ T.I) (out : t ∉ late) :
    f.Bound t x (p.C ^ 2200 * M * w.w t) := by
  intro θ hθ
  have hw : (mk θ : Fiber p q T).Weighted n lateᶜ :=
    extend_weight (he.recenter hθ) h.valid.price hn zero_lt_one
      (fun s hs hl => (hs.2 hl).elim)
  obtain ⟨_, g⟩ := hw.gain h hT hn
  exact g.estimate h.valid.price hx eq w hr.nonneg
    (fun _ hs _ _ => hr _ hs.1 _)
    (fun _ hs _ hu hn => (hn (he.1 _ hs.1 hs.2 _ hu)).elim)
    t ⟨ht, out⟩

end Fiber

end Diagonal

/-!
## Around the parent diagonal

If the parent has planar vorticity (to tolerance), its skew term
drops (to tolerance). This already handles the RX blank regime.

The stronger slim case also fits: at a fast detail, if the derivative
is effectively one-dimensional, the terms due to the change of frame
vanish as well on oscillatory input.
-/

section Planar

open Realm Packet Stack

variable {R : Realm X ι} {p : Packet R} {s : Stack R}
  {T : Tube X} {q : ℕ}

namespace Fiber

variable {f : Fiber p q T}

/-! ### Planar skew term -/

/-- The parent skew term costs almost nothing in the testing norm. -/
theorem Planar.price (plan : f.Planar s)
    (h : p.Layer s q) (hT : T ∈ R.tubes) {t} (ht : t ∈ T.I)
    {x} (hx : p.Z q x) {B} (past : ∀ r ∈ Icc T.o t, f.size r ((s.N q).F *ᵥ x) ≤ B) :
    f.Price (s.N q) t ((s.N q).B *ᵥ vec R.P x) (B / p.C ^ 9000) := by
  obtain ⟨b, kill, small⟩ := plan t ht
  refine kill.price h.here hT h.parent ht hx _ (fun r hr => ⟨(p.C ^ 9000)⁻¹, ?_, ?_⟩)
  · intro θ hθ
    rw [f.matrix h.parent.freeB hθ]
    trop [h.price, h.parent.sizeC (T.path t) θ, h.parent.sizeC (T.path r) θ, small]
  · trop [h.price, past r hr]

private theorem Planar.gain (plan : f.Planar s)
    (h : p.Layer s q) (hT : T ∈ R.tubes)
    (change : ∀ t ∈ T.I, ∀ x, p.Z q x → ∀ B, 0 ≤ B →
      (∀ r ∈ Icc T.o t, f.size r ((s.N q).F *ᵥ x) ≤ B) →
      f.Price (s.N q) t ((s.N (q + 1)).act x - (s.N q).act x) (B / p.C)) :
    f.Gain univ p.C⁻¹ (s.N q) (s.N (q + 1)).act := by
  have hp := h.price
  apply weighted h.here h.parent (fun _ => 1) (fun _ _ => ⟨le_rfl, by trop [hp]⟩)
    ⟨le_rfl, by trop [hp]⟩
  simp only [mul_one]
  intro t ht x hx B hb past
  have p₁ := change t ht.1 x hx B hb past
  have p₂ := plan.price h hT ht.1 hx past
  rw [LinearMap.sub_apply, Frame.gram_apply, ← sub_add_sub_cancel _ ((s.N q).act x)]
  exact Price.add (p₁.mono (by trop [hp, hb])) (by
    rw [Frame.act_apply, add_sub_cancel_left]
    exact p₂.mono (by trop [hp, hb]))

/-! ### Blank -/

private theorem small_gram (h : p.Layer s q) {A : Mat R.A}
    (small : ∀ x θ, ‖R.me x θ A‖ ≤ (p.C ^ 10000)⁻¹)
    {x B t} (bound : f.size t ((s.N q).F *ᵥ x) ≤ B) :
    f.Price (s.N q) t (A *ᵥ x) (B / p.C) := by
  apply Price.of_size h.parent
  have pos : 0 ≤ p.C⁻¹ := by trop [h.price]
  rw [div_eq_inv_mul]
  refine le_trans (f.size_le h.here pos ?_) (mul_le_mul_of_nonneg_left bound pos)
  intro θ _
  simp only [ve_mulVec]
  trop [h.price, h.parent.sizeC (T.path t) θ,
    h.parent.lower (T.path t) θ (f.ve t θ x), small (T.path t) θ]

theorem blank_gain (blank : p.Blank s) (h : p.Layer s p.b)
    (hT : T ∈ R.tubes) (f : Fiber p p.b T) :
    f.Gain univ p.C⁻¹ (s.N p.b) (s.N (p.b + 1)).act := by
  apply (blank.planar T hT f).gain h hT
  intro t ht x _ B _ past
  rw [Frame.act_apply, Frame.act_apply, add_sub_add_comm,
    ← Matrix.sub_mulVec, ← Matrix.sub_mulVec]
  refine (small_gram h blank.gram (past t (Tube.now ht))).add ?_
  refine price_kernel h.here hT h.parent ht _ x _ (fun r hr => ⟨p.C⁻¹, ?_, ?_⟩)
  · intro θ _
    trop [h.price, h.parent.sizeC (T.path t) θ, h.parent.sizeC (T.path r) θ,
      blank.skew (T.path t) θ]
  · trop [h.price, past r hr]

/-! ### Slim -/

namespace Line

variable {i : ι} {k : Vec 𝓒} (line : f.Line i k)
  (hc : p.Here q) (fast : p.b < q) {t : 𝓡} (ht : t ∈ T.I)

include line hc fast ht

theorem fast_D {θ} (hθ : θ ∈ f.circle) {a} (ha : R.free (q + 1) a) (j) :
    f.ev t θ (p.D q j a) = k j * f.ev t θ (R.d i a) := by
  rw [hc.fast fast]
  exact line.eq t ht θ hθ a ha j

/-- A ripple row, being a gradient, is parallel to k. -/
theorem parallel {A} (h : p.Ripple q A) {θ} (hθ : θ ∈ f.circle) (m) :
    ∃ c : 𝓒, f.me t θ A m = c • k := by
  have row : R.freeV (q + 1) (A m) := h.free m
  obtain ⟨a, ha, eq⟩ := hc.closed_potential (b := A m)
    (by rw [proj_fastV fast row, show vec (R.cut q) (A m) = 0 from funext (h.mean m), sub_zero])
    (by rw [hc.fast fast]; exact h.row m)
  change ∃ c : 𝓒, f.ve t θ (A m) = c • k
  rw [← eq]
  exact ⟨_, funext fun j => (line.fast_D hc fast ht hθ ha j).trans (mul_comm ..)⟩

theorem tangent {x} (hx : p.Z q x) {θ} (hθ : θ ∈ f.circle) : k ⬝ᵥ f.ve t θ x = 0 := by
  obtain ⟨H, hfree, eq⟩ := hx.potential hc
  simp only [dotProduct, ve_apply, ← eq, map_sum, map_sub,
    line.fast_D hc fast ht hθ (hfree _ _), Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  rw [sub_eq_zero, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem annihilate {A} (h : p.Ripple q A) {x} (hx : p.Z q x) {θ} (hθ : θ ∈ f.circle) :
    f.ve t θ (A *ᵥ x) = 0 := by
  rw [ve_mulVec]
  funext j
  obtain ⟨c, eq⟩ := line.parallel hc fast ht h hθ j
  rw [Matrix.mulVec, eq, smul_dotProduct, line.tangent hc fast ht hx hθ, smul_zero, Pi.zero_apply]

theorem closed {A} (h : p.Ripple q A) {x} (hx : R.freeV (q + 1) x) :
    f.Closed t (Aᵀ *ᵥ x) := by
  intro θ hθ j l
  rw [← sub_eq_zero, ← map_sub, h.curl_transpose, map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  obtain ⟨c, eq⟩ := line.parallel hc fast ht h hθ m
  have e r : f.ev t θ (A m r) = c * k r := congrFun eq r
  simp only [map_sub, map_mul, line.fast_D hc fast ht hθ (hx m), e]
  ring

end Line

/-- Fast, effectively one-dimensional. Use the planar parent argument.
Here even a large shear is free: the terms from `corr` vanish
and the terms in `edge` are closed on this fiber. -/
theorem Slim.gain (slim : f.Slim s)
    (h : p.Layer s q) (fast : p.b < q) (hT : T ∈ R.tubes) :
    f.Gain univ p.C⁻¹ (s.N q) (s.N (q + 1)).act := by
  obtain ⟨plan, i, k, line⟩ := slim
  apply plan.gain h hT
  intro t ht x hx B hb _
  have hy := h.free_push hx.free
  have free_edge : f.Price (s.N q) t (s.edge q (s.push q x)) (B / p.C) := by
    have pos : 0 ≤ B / p.C := by trop [h.price, hb]
    apply Price.sub
    · exact (line.closed h.here fast ht h.rippleH (h.parent.succ.free_act hy)).free h.here pos
    · exact (line.closed h.here fast ht h.rippleJ
        (h.parent.succ.freeG.mulVec hy.prim)).free h.here pos
  refine free_edge.congr h.here ?_
  intro θ hθ
  suffices f.ve t θ ((s.N q).act (s.corr q x)) = 0 by
    rw [h.act_edge, add_sub_right_comm, ← map_sub, map_add, push, add_sub_cancel_left, this,
      zero_add]
  rw [Frame.act_apply, h.prim_corr, map_add, ve_mulVec, ve_mulVec (A := (s.N q).B), corr, map_add,
    line.annihilate h.here fast ht h.rippleH hx hθ,
    line.annihilate h.here fast ht h.rippleJ (hx.prim h.here) hθ,
    line.annihilate h.here fast ht h.rippleH (hx.prim h.here) hθ]
  simp

end Fiber

end Planar

end PressureFeedback.Principal

end

end OAI.MathematicalPhysics.NavierStokes
