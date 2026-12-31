module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.Canyon
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Internal form of canyon hypotheses (PRS III.G1)

Useful with overspill (to change standardness level).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm

set_option autoImplicit false

@[expose] public section

open scoped Extensions.Matrix Ultra.Grow

open WJ Ultra
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {I E : Type*} [Fintype I] [SeminormedAddCommGroup E]

def Slide (R : V 4 → ℝ) (f₀ f : V 4 → E) (ε δ : ℝ) : Prop :=
  ∃ m : V 4 → E, ∀ x, ‖m x - f₀ x‖ ≤ ε ∧ |R x * ‖f x - m x‖| ≤ δ

structure Steep (K : ℝ) (R : V 4 → ℝ)
    (a₀ a : V 4 → Mat 4 4) (B ε δ : ℝ) : Prop where
  frames : ∃ A : V 4 → Mat 4 4,
    Reach K R A B δ ∧ ContDiff ℝ 1 A ∧ (∀ x, GoodA (A x)) ∧
    ∀ x, ‖j1 A x - j1 a₀ x‖ ≤ ε ∧ ‖a x - A x‖ ≤ δ
  grad : Slide R (SmoothBranching.grad a₀) (SmoothBranching.grad a) ε δ

structure Rift (K : ℝ) (R : V 4 → ℝ)
    (L₀ L : Ground (LC I ℝ)) (B ε δ : ℝ) : Prop where
  a : Steep K R (canyonA L₀) (canyonA L) B ε δ
  b : Slide R (canyonB L₀) (canyonB L) ε δ

structure Canyon (K : ℝ) (R : V 4 → ℝ)
    (L₀ L : Ground (LC I ℝ)) (B ε δ : ℝ) : Prop extends Rift K R L₀ L B ε δ where
  c : Slide R (canyonC L₀) (canyonC L) ε δ

section Mono

variable {K : ℝ} {R : V 4 → ℝ} {B ε δ B' ε' δ' : ℝ}
  {L₀ L : Ground (LC I ℝ)} {a₀ a : V 4 → Mat 4 4} {f₀ f : V 4 → E}

theorem ReachAt.mono {x : V 4} (h : ReachAt K R a B δ x)
    (hR : ∀ y, 0 ≤ R y) (hB : 0 < B) (hb : B ≤ B') (hd : δ ≤ δ') :
    ReachAt K R a B' δ' x := by
  have i := one_div_le_one_div_of_le hB hb
  simp only [one_div] at i
  rcases h with h | ⟨z, ht, hy⟩
  · exact .inl (fun y hy => i.trans (h y (hy.trans_le i)))
  · refine .inr ⟨z, fun t g => (ht t (g.trans_le i)).imp_right (·.trans hd),
      fun y g => (hy y (g.trans_le i)).trans (mul_le_mul_of_nonneg_right hb (hR y))⟩

theorem Reach.mono (h : Reach K R a B δ) (hb : B ≤ B') (hd : δ ≤ δ') :
    Reach K R a B' δ' where
  one := h.one.trans hb
  pos := h.pos
  bound x := (h.bound x).trans hb
  patches x := (h.patches x).mono (fun y => (h.pos y).le) (zero_lt_one.trans_le h.one) hb hd

theorem Slide.mono (h : Slide R f₀ f ε δ) (he : ε ≤ ε') (hd : δ ≤ δ') :
    Slide R f₀ f ε' δ' :=
  let ⟨m, hm⟩ := h
  ⟨m, fun x => ⟨(hm x).1.trans he, (hm x).2.trans hd⟩⟩

theorem Steep.mono (h : Steep K R a₀ a B ε δ) (hb : B ≤ B') (he : ε ≤ ε') (hd : δ ≤ δ') :
    Steep K R a₀ a B' ε' δ' where
  frames :=
    let ⟨A, hr, cd, good, hm⟩ := h.frames
    ⟨A, hr.mono hb hd, cd, good, fun x => ⟨(hm x).1.trans he, (hm x).2.trans hd⟩⟩
  grad := h.grad.mono he hd

theorem Rift.mono (h : Rift K R L₀ L B ε δ) (hb : B ≤ B') (he : ε ≤ ε') (hd : δ ≤ δ') :
    Rift K R L₀ L B' ε' δ' :=
  ⟨h.a.mono hb he hd, h.b.mono he hd⟩

theorem Canyon.mono (h : Canyon K R L₀ L B ε δ) (hb : B ≤ B') (he : ε ≤ ε') (hd : δ ≤ δ') :
    Canyon K R L₀ L B' ε' δ' :=
  ⟨h.toRift.mono hb he hd, h.c.mono he hd⟩

end Mono

section

variable {K : ℝ} {R : V 4 → ℝ} {B ε δ : ℝ}
  {a : V 4 → Mat 4 4} {f₀ f : V 4 → E}

theorem Reach.lower (h : Reach K R a B δ) (hk : 1 ≤ K) (x : V 4) :
    K⁻¹ ≤ B * R x := by
  have hb : 0 < B := zero_lt_one.trans_le h.one
  have h0 : ‖x - x‖ < B⁻¹ := by simpa only [sub_self, norm_zero] using inv_pos.mpr hb
  rcases h.patches x with h | ⟨_, _, h⟩
  · calc
      K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk
      _ = B * B⁻¹ := (mul_inv_cancel₀ hb.ne').symm
      _ ≤ B * R x := mul_le_mul_of_nonneg_left (h x h0) hb.le
  · exact (le_add_of_nonneg_right (norm_nonneg _)).trans (h x h0)

theorem Slide.nonneg (h : Slide R f₀ f ε δ) : 0 ≤ ε ∧ 0 ≤ δ :=
  let ⟨_, hm⟩ := h
  ⟨(norm_nonneg _).trans (hm 0).1, (abs_nonneg _).trans (hm 0).2⟩

theorem Slide.bound (h : Slide R f₀ f ε δ) {x : V 4} (hr : 0 < R x) :
    ‖f x - f₀ x‖ ≤ δ / R x + ε :=
  let ⟨m, hm⟩ := h
  (norm_sub_le_norm_sub_add_norm_sub _ (m x) _).trans
    (add_le_add ((le_div_iff₀' hr).mpr ((le_abs_self _).trans (hm x).2)) (hm x).1)

end

/-! ### External–internal -/

private theorem tiny {b : Budget} {ε f : Hy ℝ} (he : ε ≺[b] 1) (h : Ev (|f| ≤ ε)) :
    f ≺[b] 1 :=
  fun g => he (g.trans (b.of_bound (.of_abs_le (h.mono fun h => h.trans (le_abs_self _)))))

private theorem tiny_max {b : Budget} {x y : Hy ℝ} (hx : x ≺[b] 1) (hy : y ≺[b] 1) :
    max x y ≺[b] 1 := by
  rintro ⟨C, c, p, h⟩
  rcases ev_or.mp (show Ev ((x : ℝ) ≤ y ∨ (y : ℝ) ≤ x) from .of_forall (le_total _ _)) with g|g
  · exact hy ⟨C, c, p, (h.and g).mono fun ⟨hi, gi⟩ => by
      simpa only [max_eq_right gi] using hi⟩
  · exact hx ⟨C, c, p, (h.and g).mono fun ⟨hi, gi⟩ => by
      simpa only [max_eq_left gi] using hi⟩

private theorem tiny_uniform {b : Budget} (f : Hy (V 4 → ℝ))
    (h : ∀ x : Hy (V 4), f x ≺[b] 1) :
    ∃ ε : Hy ℝ, ε ≺[b] 1 ∧ Ev (∀ x, |f x| ≤ ε) := by
  obtain ⟨ε, he, -, hu⟩ := b.uniform_little (α := V 4) (fun _ => True) f (fun _ => 1)
    (fun x _ => (h x).little)
  exact ⟨ε, he, hu.mono fun g x => by simpa only [abs_one, mul_one] using g x trivial⟩

variable {n : ℕ} {K : Hy ℝ} {R : Hy (V 4 → ℝ)}
  {L₀ L : Hy (Ground (LC I ℝ))} {a₀ a : Hy (V 4 → Mat 4 4)} {f₀ f : Hy (V 4 → E)}

theorem slips_iff : Slips n K R f₀ f ↔
    ∃ ε δ : Hy ℝ, ε ≺[Budget.level n] 1 ∧ δ ≺[Budget.subpow n K] 1 ∧
      Ev (Slide R f₀ f ε δ) := by
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨ε, he, g⟩ := tiny_uniform (fun x => ‖m x - f₀ x‖) (fun x => (hm x).1)
    obtain ⟨δ, hd, g'⟩ := tiny_uniform (fun x => R x * ‖f x - m x‖) (fun x => (hm x).2)
    exact ⟨ε, δ, he, hd, (g.and g').mono fun ⟨hx, hy⟩ =>
      ⟨m, fun x => ⟨(le_abs_self _).trans (hx x), hy x⟩⟩⟩
  · rintro ⟨ε, δ, he, hd, h⟩
    unfold Slide at h
    obtain ⟨m, hm⟩ := ev_exists.mp h
    refine ⟨m, fun x => ⟨tiny he ?_, tiny hd (hm.mono fun g => (g x).2)⟩⟩
    filter_upwards [hm] with i g
    rw [abs_of_nonneg (norm_nonneg _)]
    exact (g x).1

theorem steeply_iff : Steeply n K R a₀ a ↔
    ∃ B ε δ : Hy ℝ, Std n B ∧ ε ≺[Budget.level n] 1 ∧ δ ≺[Budget.subpow n K] 1 ∧
      Ev (Steep K R a₀ a B ε δ) := by
  constructor
  · intro h
    obtain ⟨A, B, d, hB, hd, hr, hA⟩ := h.frames
    obtain ⟨e₁, he₁, g⟩ := tiny_uniform (fun x => ‖j1 A x - j1 a₀ x‖) (fun x => (hA x).1)
    obtain ⟨d₁, hd₁, g'⟩ := tiny_uniform (fun x => ‖a x - A x‖) (fun x => (hA x).2)
    obtain ⟨e₂, d₂, he₂, hd₂, hg⟩ := slips_iff.mp h.grad
    refine ⟨B, _, _, hB, tiny_max he₁ he₂, tiny_max (tiny_max hd hd₁) hd₂, ?_⟩
    filter_upwards [hr, g, g', hg] with i hr g g' hg
    exact ⟨⟨A, hr.1.mono le_rfl ((le_max_left ..).trans (le_max_left ..)), hr.2.1, hr.2.2,
      fun x => ⟨((le_abs_self _).trans (g x)).trans (le_max_left ..),
        ((le_abs_self _).trans (g' x)).trans ((le_max_right ..).trans (le_max_left ..))⟩⟩,
      hg.mono (le_max_right ..) (le_max_right ..)⟩
  · rintro ⟨B, ε, δ, hB, he, hd, h⟩
    obtain ⟨A, hA⟩ := ev_exists.mp (h.mono fun g => g.frames)
    refine ⟨⟨A, B, δ, hB, hd, hA.mono fun g => ⟨g.1, g.2.1, g.2.2.1⟩,
      fun x => ⟨tiny he ?_, tiny hd ?_⟩⟩,
      slips_iff.mpr ⟨ε, δ, he, hd, h.mono fun g => g.grad⟩⟩
    · exact hA.mono fun g => (abs_of_nonneg (norm_nonneg _)).le.trans (g.2.2.2 x).1
    · exact hA.mono fun g => (abs_of_nonneg (norm_nonneg _)).le.trans (g.2.2.2 x).2

theorem rifting_iff : Rifting n K R L₀ L ↔
    ∃ B ε δ : Hy ℝ, Std n B ∧ ε ≺[Budget.level n] 1 ∧ δ ≺[Budget.subpow n K] 1 ∧
      Ev (Rift K R L₀ L B ε δ) := by
  constructor
  · intro h
    obtain ⟨B, _, _, hB, he, hd, g⟩ := steeply_iff.mp h.a
    obtain ⟨_, _, he', hd', g'⟩ := slips_iff.mp h.b
    refine ⟨B, _, _, hB, tiny_max he he', tiny_max hd hd', ?_⟩
    exact (g.and g').mono fun ⟨g, g'⟩ => ⟨g.mono le_rfl (le_max_left ..) (le_max_left ..),
      g'.mono (le_max_right ..) (le_max_right ..)⟩
  · rintro ⟨_, _, _, hb, he, hd, h⟩
    exact ⟨steeply_iff.mpr ⟨_, _, _, hb, he, hd, h.mono (·.a)⟩,
      slips_iff.mpr ⟨_, _, he, hd, h.mono (·.b)⟩⟩

theorem across_iff : Across n K R L₀ L ↔
    ∃ B ε δ : Hy ℝ, Std n B ∧ ε ≺[Budget.level n] 1 ∧ δ ≺[Budget.subpow n K] 1 ∧
      Ev (Canyon K R L₀ L B ε δ) := by
  constructor
  · intro h
    obtain ⟨B, _, _, hB, he, hd, g⟩ := rifting_iff.mp h.toRifting
    obtain ⟨_, _, he', hd', g'⟩ := slips_iff.mp h.c
    refine ⟨B, _, _, hB, tiny_max he he', tiny_max hd hd', ?_⟩
    exact (g.and g').mono fun ⟨g, g'⟩ => ⟨g.mono le_rfl (le_max_left ..) (le_max_left ..),
      g'.mono (le_max_right ..) (le_max_right ..)⟩
  · rintro ⟨_, _, _, hb, he, hd, h⟩
    exact ⟨rifting_iff.mpr ⟨_, _, _, hb, he, hd, h.mono (·.toRift)⟩,
      slips_iff.mpr ⟨_, _, he, hd, h.mono (·.c)⟩⟩

/-!
### Operations on external predicates

For `Slips`, there are two behaviors, outside a core of power width and
within **any** core of power width. This characterization, not involving
a choice of splitting of the coefficient error, facilitates combining
hypotheses.
-/

open Ultra.Budget

theorem canyon_level (n : ℕ) (K : Hy ℝ) : level n ≤ subpow n K := by
  rintro x ⟨C, hC, e⟩
  exact (subpow n K).down (e.mono fun h => h.trans (le_abs_self _)) (hC.subpow_ok _)

namespace Slips

/-- Behavior in any core. -/
theorem inner (h : Slips n K R f₀ f) (x : Hy (V 4))
    (hx : R x ≺[subpow n K] 1) :
    R x * ‖f x - f₀ x‖ ≺[subpow n K] 1 := by
  obtain ⟨m, hm⟩ := h
  have g : Ev (‖f x - f₀ x‖ ≤ ‖f x - m x‖ + ‖m x - f₀ x‖) :=
    .of_forall (norm_sub_le_norm_sub_add_norm_sub ..)
  ugrow [hx, hm x, g, canyon_level n K]

/-- Behavior beyond some fixed core. (The choice of width matters.) -/
theorem outer (h : Slips n K R f₀ f) :
    ∃ r : Hy ℝ, r ≺[subpow n K] 1 ∧ ∀ x : Hy (V 4),
      r ≺[subpow n K] R x → ‖f x - f₀ x‖ ≺[level n] 1 := by
  obtain ⟨ε, δ, he, hd, h⟩ := slips_iff.mp h
  obtain ⟨m, hm⟩ := ev_exists.mp h
  refine ⟨δ, hd, fun x hx => ?_⟩
  have g : Ev (‖f x - f₀ x‖ ≤ ‖f x - m x‖ + ‖m x - f₀ x‖) :=
    .of_forall (norm_sub_le_norm_sub_add_norm_sub ..)
  ugrow [hx, he, hm.mono (fun g => g x), g, canyon_level n K]

theorem of_parts (r : Hy ℝ) (hr : r ≺[subpow n K] 1)
    (outer : ∀ x : Hy (V 4), r ≺[subpow n K] R x → ‖f x - f₀ x‖ ≺[level n] 1)
    (inner : ∀ x : Hy (V 4), R x ≺[subpow n K] 1 → R x * ‖f x - f₀ x‖ ≺[subpow n K] 1) :
    Slips n K R f₀ f := by
  let m : Hy (V 4 → E) := fun x => if √|r| < |R x| then f x else f₀ x
  refine ⟨m, fun x => ?_⟩
  by_cases h : Ev (√|r| < |R x|)
  · have g : Ev (‖m x - f₀ x‖ = ‖f x - f₀ x‖ ∧ ‖f x - m x‖ = 0) :=
      h.mono fun h => by simp only [m, ite_eq_left h, sub_self, norm_zero, and_self]
    ugrow [outer x (by ugrow [hr, h]), g]
  · have g : Ev (‖m x - f₀ x‖ = 0 ∧ ‖f x - m x‖ = ‖f x - f₀ x‖) :=
      (ev_not.mpr h).mono fun h => by simp only [m, ite_eq_right h, sub_self, norm_zero, and_self]
    ugrow [inner x (by ugrow [hr, h]), g]

theorem of_close (h : ∀ x : Hy (V 4), ‖f x - f₀ x‖ ≺[level n] 1) :
    Slips n K R f₀ f := by
  refine ⟨f, fun x => ⟨h x, ?_⟩⟩
  simp only [sub_self, norm_zero, mul_zero]
  ugrow []

theorem of_power (h : ∀ x : Hy (V 4), R x * ‖f x - f₀ x‖ ≺[subpow n K] 1) :
    Slips n K R f₀ f := by
  refine ⟨f₀, fun x => ⟨?_, h x⟩⟩
  simp only [sub_self, norm_zero]
  ugrow []

variable {F : Type*} [SeminormedAddCommGroup F] {g₀ g : Hy (V 4 → F)}

theorem dom (h : Slips n K R f₀ f)
    (e : ∀ x : Hy (V 4), ‖g x - g₀ x‖ ≲[level n] ‖f x - f₀ x‖) :
    Slips n K R g₀ g := by
  obtain ⟨r, hr, out⟩ := h.outer
  exact of_parts r hr (fun x hx => by ugrow [e x, out x hx])
    (fun x hx => by ugrow [e x, h.inner x hx, canyon_level n K])

theorem symm (h : Slips n K R f₀ f) : Slips n K R f f₀ := by
  refine h.dom fun x => ?_
  simp only [norm_sub_rev]
  exact .refl _

theorem comp (h : Slips n K R f₀ f) (ϕ : Hy (V 4 → V 4)) :
    Slips n K (R ∘ ϕ) (f₀ ∘ ϕ) (f ∘ ϕ) :=
  let ⟨m, hm⟩ := h
  ⟨m ∘ ϕ, fun x => hm (ϕ x)⟩

theorem prod (h : Slips n K R f₀ f) (h' : Slips n K R g₀ g) :
    Slips n K R (fun x => (f₀ x, g₀ x)) (fun x => (f x, g x)) := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨m', hm'⟩ := h'
  refine ⟨fun x => (m x, m' x), fun x => ?_⟩
  have g₁ : Ev (‖(m x, m' x) - (f₀ x, g₀ x)‖ ≤ ‖m x - f₀ x‖ + ‖m' x - g₀ x‖) :=
    .of_forall (pair ..)
  have g₂ : Ev (‖(f x, g x) - (m x, m' x)‖ ≤ ‖f x - m x‖ + ‖g x - m' x‖) :=
    .of_forall (pair ..)
  exact ⟨by ugrow [(hm x).1, (hm' x).1, g₁], by ugrow [(hm x).2, (hm' x).2, g₂]⟩
where
  pair (a b : E) (c d : F) : ‖(a,c)-(b,d)‖ ≤ ‖a-b‖+‖c-d‖ :=
    max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

theorem trans {f' : Hy (V 4 → E)} (h : Slips n K R f₀ f) (h' : Slips n K R f f') :
    Slips n K R f₀ f' := by
  refine (h'.prod h).dom fun x => ?_
  have g : Ev (‖f' x - f₀ x‖ ≤ 2 * ‖(f' x, f x) - (f x, f₀ x)‖) := by
    refine .of_forall ?_
    intro
    rw [two_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (f x) _).trans
      (add_le_add (le_max_left ..) (le_max_right ..))
  ugrow [g]

theorem congr {g₀ g : Hy (V 4 → E)} (h : Slips n K R f₀ f)
    (e₀ : Ev ((f₀ : V 4 → E) = g₀)) (e : Ev ((f : V 4 → E) = g)) :
    Slips n K R g₀ g :=
  h.dom fun x => (level n).of_bound (.of_abs_le ((e₀.and e).mono fun ⟨h,h'⟩ => by rw [h,h']))

end Slips

namespace Steeply

theorem pos (h : Steeply n K R a₀ a) : Ev (∀ x, 0 < R x) :=
  let ⟨_, _, _, _, _, g, _⟩ := h.frames
  g.mono fun e => e.1.pos

theorem bound (h : Steeply n K R a₀ a) (x : Hy (V 4)) : R x ≲[level n] 1 := by
  obtain ⟨_, B, _, hb, _, g, _⟩ := h.frames
  exact (bound_one _).mpr ⟨B, hb, g.mono fun e =>
    (abs_of_pos (e.1.pos x)).le.trans (e.1.bound x)⟩

theorem lower (h : Steeply n K R a₀ a) (hk : Huge n K) (x : Hy (V 4)) :
    K⁻¹ ≲[level n] R x := by
  obtain ⟨_, B, _, hb, _, g, _⟩ := h.frames
  refine (level n).of_at (ok_level hb) ?_
  filter_upwards [hk.pos, hk.one_lt, g] with i k k' g
  simpa only [abs_of_pos (inv_pos.mpr k), abs_of_pos (g.1.pos x)] using g.1.lower k'.le x

theorem close (h : Steeply n K R a₀ a) (x : Hy (V 4)) :
    ‖a x - a₀ x‖ ≺[level n] 1 := by
  obtain ⟨A, _, _, _, _, _, g⟩ := h.frames
  have e : Ev (‖a x - a₀ x‖ ≤ ‖a x - A x‖ + ‖j1 A x - j1 a₀ x‖) :=
    .of_forall ((norm_sub_le_norm_sub_add_norm_sub _ (A x) _).trans
      (add_le_add le_rfl (le_max_left ..)))
  ugrow [e, g x, canyon_level n K]

theorem slips (h : Steeply n K R a₀ a) : Slips n K R a₀ a := .of_close h.close

variable {a' : Hy (V 4 → Mat 4 4)}

theorem step (h : Steeply n K R a₀ a)
    (e : ∀ x : Hy (V 4), ‖a' x - a x‖ ≺[subpow n K] 1)
    (g : Slips n K R (SmoothBranching.grad a) (SmoothBranching.grad a')) : Steeply n K R a₀ a' where
  grad := h.grad.trans g
  frames := by
    obtain ⟨A, _, _, hb, hd, hr, ha⟩ := h.frames
    refine ⟨A, _, _, hb, hd, hr, fun x => ⟨(ha x).1, ?_⟩⟩
    have le : Ev (‖a' x - A x‖ ≤ ‖a' x - a x‖ + ‖a x - A x‖) :=
      .of_forall (norm_sub_le_norm_sub_add_norm_sub ..)
    ugrow [le, e x, (ha x).2]

theorem perturb (h : Steeply n K R a₀ a)
    (e : ∀ x : Hy (V 4), ‖j1 a' x - j1 a x‖ ≺[subpow n K] 1) :
    Steeply n K R a₀ a' := by
  refine h.step (fun x => ?_) (.of_close fun x => ?_)
  · have le : Ev (‖a' x - a x‖ ≤ ‖j1 a' x - j1 a x‖) := .of_forall (le_max_left ..)
    ugrow [le, e x]
  · have le : Ev (‖SmoothBranching.grad a' x - SmoothBranching.grad a x‖ ≤ ‖j1 a' x - j1 a x‖) :=
      .of_forall (le_max_right ..)
    ugrow [le, e x, canyon_level n K]

end Steeply

theorem Across.slips (h : Across n K R L₀ L) : Slips n K R L₀.uncurry L.uncurry :=
  h.a.slips.prod (h.b.prod h.c)

/-- Perturb all coefficients in value, and the principal gradient. -/
theorem Across.perturb {L' : Hy (Ground (LC I ℝ))} (h : Across n K R L₀ L)
    (e : ∀ x : Hy (V 4), ‖L'.uncurry x - L.uncurry x‖ ≺[subpow n K] 1)
    (g : ∀ x : Hy (V 4), ‖grad (canyonA L') x - grad (canyonA L) x‖ ≺[subpow n K] 1) :
    Across n K R L₀ L' := by
  refine ⟨⟨h.a.step (fun x => ?_) (.of_close fun x => ?_), h.b.trans (.of_close fun x => ?_)⟩,
    h.c.trans (.of_close fun x => ?_)⟩
  · have le : Ev (‖canyonA L' x - canyonA L x‖ ≤ ‖L'.uncurry x - L.uncurry x‖) :=
      .of_forall (le_max_left ..)
    ugrow [le, e x]
  · exact fun p => g x (p.mono (canyon_level ..))
  · have le : Ev (‖canyonB L' x - canyonB L x‖ ≤ ‖L'.uncurry x - L.uncurry x‖) :=
      .of_forall ((le_max_left ..).trans (le_max_right ..))
    ugrow [le, e x, canyon_level n K]
  · have le : Ev (‖canyonC L' x - canyonC L x‖ ≤ ‖L'.uncurry x - L.uncurry x‖) :=
      .of_forall ((le_max_right ..).trans (le_max_right ..))
    ugrow [le, e x, canyon_level n K]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm
