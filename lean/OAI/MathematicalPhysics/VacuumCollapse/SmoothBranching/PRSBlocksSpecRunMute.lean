module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.RunEuler
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Propagation of smallness for oscillators

High-frequency toolkit (PRS I.C.4; SB Rb7). We use the fixed ultrafilter
to talk about uniformly bounded and convergent quantities.
The oscillator argument (`mute`) is a Gronwall lemma allowing for
tiny *local corrections* on the interior.

* `Loose` : uniformly bounded (by a standard constant).
* `Tiny` : tends to zero.

All asymptotic notions are absolute (not level-relative).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace PRS.Spec.Run.Piccolo
open scoped RealArith

open Set Filter Ultra
open scoped Topology FastInstances FastInstances.Normed Tempo

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {u v : Hy E} {w : Hy F} {h : Hy (E × F)} {a b : Hy ℝ}

def Loose (u : Hy E) := ∃ C : ℝ, Ev (‖u‖ ≤ C)

def Tiny (u : Hy E) := Near (𝓝 0) u

theorem Tiny.near (ht : Tiny u) : Near (𝓝 0) u := ht

/-! ## Size calculus -/

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.loose {x : E} (h : Near (𝓝 x) u) : Loose u :=
  let ⟨_, _, k⟩ := h.bounded
  ⟨_, k.mono fun h => h.le⟩

theorem Tiny.loose (ht : Tiny u) : Loose u := ht.near.loose

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.tiny (h : Near (𝓝 0) u) : Tiny u := h

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.tiny_sub {x : E} (h : Near (𝓝 x) u) (k : Near (𝓝 x) v) :
    Tiny (u - v) :=
  (sub_self x ▸ h.sub k : Near (𝓝 0) (u - v)).tiny

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.cofReal {x : ℝ} (h : Near (𝓝 x) a) :
    Near (𝓝 (x : ℂ)) (Complex.ofReal a) :=
  h.tendsto.ofReal

namespace Loose

theorem near (g : Loose u) [ProperSpace E] : ∃ x, Near (𝓝 x) u :=
  let ⟨_, g⟩ := g; exists_near_of_norm_le g

theorem map [ProperSpace E] (g : Loose u) (f : E → F) (hc : Continuous f) :
    Loose (f u) :=
  let ⟨_, k⟩ := g.near
  (k.map_nhds hc.continuousAt).loose

theorem const (x : E) : Loose x := (Near.const x).loose

theorem zero : Loose (E := E) 0 := const _

theorem congr (g : Loose u) (e : Ev (u = v)) : Loose v :=
  let ⟨_, g⟩ := g; ⟨_, (g.and e).mono fun h => (congrArg norm h.2).ge.trans h.1⟩

theorem upper (g : Loose a) : ∃ C, Ev (a ≤ C) :=
  let ⟨_, g⟩ := g; ⟨_, g.mono fun h => (le_abs_self a).trans h⟩

theorem dominates (g : Loose a) (e : Ev (‖u‖ ≤ a)) : Loose u :=
  let ⟨_, g⟩ := g.upper; ⟨_, (g.and e).mono fun h => h.2.trans h.1⟩

protected theorem norm (g : Loose u) : Loose ‖u‖ :=
  let ⟨_, g⟩ := g; ⟨_, g.mono fun h => (norm_norm u).le.trans h⟩

protected theorem add (g : Loose u) (k : Loose v) : Loose (u + v) :=
  let ⟨_, g⟩ := g; let ⟨_, k⟩ := k
  ⟨_, (g.and k).mono fun h => (norm_add_le ..).trans (add_le_add h.1 h.2)⟩

protected theorem neg (g : Loose u) : Loose (-u) :=
  g.norm.dominates (.of_forall (norm_neg _).le)

protected theorem sub (g : Loose u) (k : Loose v) : Loose (u - v) := by
  simpa only [sub_eq_add_neg] using g.add k.neg

theorem pair (g : Loose u) (k : Loose w) : Loose (u, w) :=
  let ⟨_, g⟩ := g; let ⟨_, k⟩ := k
  ⟨_, (g.and k).mono fun h => max_le_max h.1 h.2⟩

theorem fst (g : Loose h) : Loose h.1 := g.norm.dominates (.of_forall (le_max_left ..))
theorem snd (g : Loose h) : Loose h.2 := g.norm.dominates (.of_forall (le_max_right ..))

theorem ofReal (g : Loose a) : Loose (Complex.ofReal a) :=
  g.map _ Complex.continuous_ofReal

protected theorem max (g : Loose a) (k : Loose b) : Loose (max a b) :=
  (g.pair k).map (fun p => max p.1 p.2) (continuous_fst.max continuous_snd)

variable {R : Type*} [NontriviallyNormedField R] {x y : Hy R}

protected theorem mul [ProperSpace R] (g : Loose x) (k : Loose y) : Loose (x*y) :=
  (g.pair k).map (fun p => p.1 * p.2) continuous_mul

protected theorem inv [ProperSpace R] (g : Loose x) (hx : ¬Tiny x) : Loose x⁻¹ :=
  let ⟨_, k⟩ := g.near
  (k.inv (by rintro rfl; exact hx k)).loose

variable [NormedSpace R E] [NormedSpace R F] {L : Hy (E →L[R] F)}

protected theorem smul (g : Loose x) (k : Loose u) : Loose (x • u) :=
  (g.norm.mul k.norm).dominates (.of_forall (norm_smul ..).le)

theorem apply (g : Loose L) (k : Loose u) : Loose (L u) :=
  (g.norm.mul k.norm).dominates (.of_forall (L.le_opNorm _))

theorem uniform {α : Type*} (p : Hy (α → Prop)) (f : Hy (α → E))
    (h : ∀ x : Hy α, Ev (p x) → Loose (f x)) :
    ∃ C > 0, Ev (∀ x, p x → ‖f x‖ ≤ C) := by
  have k (x : Hy α) (hx : Ev (p x)) : ‖f x‖ ≲ 1 :=
    let ⟨C, e⟩ := h x hx; .of_at C (by simpa only [abs_norm, abs_one, mul_one])
  simpa only [abs_norm, abs_one, mul_one] using uniformizeBound p (fun x => ‖f x‖) (fun _ => 1) k

end Loose

namespace Tiny

theorem of_lt (g : ∀ ε : ℝ, 0 < ε → Ev (‖u‖ < ε)) : Tiny u :=
  Metric.tendsto_nhds.mpr (by simpa only [dist_zero_right])

theorem lt (g : Tiny u) {ε : ℝ} (hε : 0 < ε) : Ev (‖u‖ < ε) := by
  simpa only [dist_zero_right] using! Metric.tendsto_nhds.mp g ε hε

theorem zero : Tiny (E := E) 0 := Near.const _

theorem congr (g : Tiny u) (e : Ev (u = v)) : Tiny v := g.near.congr e

theorem dominates (g : Tiny a) (e : Ev (‖u‖ ≤ a)) : Tiny u := squeeze_zero_norm' e g

protected theorem norm (g : Tiny u) : Tiny ‖u‖ := tendsto_zero_iff_norm_tendsto_zero.mp g

protected theorem add (g : Tiny u) (k : Tiny v) : Tiny (u + v) := by
  simpa only [Tiny, add_zero] using g.near.add k.near

protected theorem sub (g : Tiny u) (k : Tiny v) : Tiny (u - v) :=
  g.near.tiny_sub k.near

protected theorem neg (g : Tiny u) : Tiny (-u) := by
  simpa only [Tiny, neg_zero] using g.near.neg

theorem unadd (g : Tiny u) (k : Tiny (v-u)) : Tiny v :=
  (k.add g).congr (.of_forall (sub_add_cancel ..))

theorem pair (g : Tiny u) (k : Tiny w) : Tiny (u, w) := g.near.prodMk k.near

theorem fst (g : Tiny h) : Tiny h.1 := g.near.fst
theorem snd (g : Tiny h) : Tiny h.2 := g.near.snd

theorem ofReal (g : Tiny a) : Tiny (Complex.ofReal a) := by
  simpa only [Tiny, Complex.ofReal_zero] using g.near.cofReal

protected theorem max (g : Tiny a) (k : Tiny b) : Tiny (max a b) := by
  simpa only [Tiny, max_self] using g.near.max k.near

end Tiny

section

variable {R : Type*} [NontriviallyNormedField R] {x y : Hy R}

theorem Tiny.mul [ProperSpace R] (g : Tiny x) (k : Loose y) : Tiny (x*y) := by
  obtain ⟨_, k⟩ := k.near
  simpa only [Tiny, zero_mul] using g.near.mul k

theorem Loose.mulT [ProperSpace R] (g : Loose x) (k : Tiny y) : Tiny (x*y) :=
  (k.mul g).congr (.of_forall (mul_comm ..))

variable [NormedSpace R E] [NormedSpace R F] {L : Hy (E →L[R] F)}

theorem Tiny.smul (g : Tiny x) (k : Loose u) : Tiny (x • u) :=
  (g.norm.mul k.norm).dominates (.of_forall (norm_smul ..).le)

theorem Loose.smulT (g : Loose x) (k : Tiny u) : Tiny (x • u) :=
  (g.norm.mulT k.norm).dominates (.of_forall (norm_smul ..).le)

theorem Tiny.apply (g : Tiny L) (k : Loose u) : Tiny (L u) :=
  (g.norm.mul k.norm).dominates (.of_forall (L.le_opNorm _))

theorem Loose.applyT (g : Loose L) (k : Tiny u) : Tiny (L u) :=
  (g.norm.mulT k.norm).dominates (.of_forall (L.le_opNorm _))

end

theorem above (h : ¬Tiny u) : ∃ ε > 0, Ev (ε ≤ ‖u‖) := by
  contrapose! h
  exact Tiny.of_lt fun ε he => (ev_not.mpr (h ε he)).mono lt_of_not_ge

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.swivel {x : E} (g : Near (𝓝 x) u)
    (h : Tiny (v-u)) : Near (𝓝 x) v := by
  have k := h.near.add g
  simpa only [zero_add, sub_add_cancel] using k

/-- A positive infinitesimal. -/
theorem sparkle : ∃ e : Hy ℝ, Ev (0 < e) ∧ Tiny e :=
  let ⟨e, g⟩ := exists_near (𝓝[>] (0 : ℝ))
  ⟨e, g.mem_of_within, g.of_within⟩

theorem bud (p : Hy (ℝ → Prop))
    (h : ∀ t : Hy ℝ, Tiny t → Ev (0 ≤ t) → Ev (p t)) :
    ∃ δ : ℝ, 0 < δ ∧ Ev (∀ t ∈ Icc 0 δ, p t) := by
  obtain ⟨_, g, k⟩ := exists_set_of_near (l := 𝓝[≥] 0) p fun t ht =>
    h t ht.of_within ht.mem_of_within
  obtain ⟨δ, pos, sub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp g
  exact ⟨_, pos, k.mono fun k _ ht => k _ (sub ht)⟩

theorem Tiny.of_le (g : Tiny a) (h : Ev (0 ≤ b ∧ b ≤ a)) : Tiny b :=
  g.dominates (h.mono fun h => (abs_of_nonneg h.1).trans_le h.2)

theorem Loose.of_le (g : Loose a) (h : Ev (0 ≤ b ∧ b ≤ a)) : Loose b :=
  g.dominates (h.mono fun h => (abs_of_nonneg h.1).trans_le h.2)

/-! ## Backward transport -/

section

variable [NormedSpace ℂ E] [NormedSpace ℝ E]

/-- A differential inequality for backward propagation. -/
def Drift (g : ℝ → E) (t C D : ℝ) : Prop :=
  ∃ (z : ℂ) (v : E), HasDerivAt g v t ∧
    ‖v - z • g t‖ ≤ (z.re + C) * ‖g t‖ + D

variable {C : ℝ} {f : Hy (ℝ → E)} {t : Hy ℝ}

/-- Allows only infinitesimal additive error. -/
def Soft (f : Hy (ℝ → E)) (t : Hy ℝ) (C : ℝ) : Prop :=
  ∀ D : ℝ, 0 < D → Ev (Drift f t C D)

theorem soft_of_tiny {z : Hy ℂ} {v : Hy E} (d : Ev (HasDerivAt f v t))
    (k : Ev (-C ≤ z.re)) (r : Tiny (v - z • f t)) :
    Soft f t C := by
  intro D hD
  filter_upwards [d, k, r.lt hD] with _ d k r
  exact ⟨z, v, d, r.le.trans (le_add_of_nonneg_left (mul_nonneg
    (neg_le_iff_add_nonneg.mp k) (norm_nonneg _)))⟩

theorem soft_of_linear {z : Hy ℂ} {v : Hy E} (d : Ev (HasDerivAt f v t))
    (k : Ev (0 ≤ z.re)) {A : Hy (E →L[ℂ] E)} (b : Ev (‖A‖ ≤ C))
    (r : Tiny (v - z • f t - A (f t))) :
    Soft f t C := by
  intro D hD
  filter_upwards [d, k, b, r.lt hD] with _ d k b r
  refine ⟨z, v, d, (norm_le_insert' ..).trans (add_le_add ?_ r.le)⟩
  exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right
    (b.trans (le_add_of_nonneg_left k)) (norm_nonneg _))

theorem drift {g : ℝ → E} {x y C D : ℝ} (h : x ≤ y) (c : 0 ≤ C) (d : 0 ≤ D)
    (der : ∀ t ∈ Icc x y, Drift g t C D) :
    ‖g x‖ ≤ Real.exp ((C+1)*(y-x)) * max ‖g y‖ D :=
  Damping.ordinary h c d
    (fun _ ht =>
      let ⟨_, _, d, _⟩ := der _ ht; d.continuousAt.continuousWithinAt)
    (fun _ ht =>
      let ⟨_, _, d, w⟩ := der _ (Ico_subset_Icc_self ht); ⟨_, _, d.hasDerivWithinAt, w⟩)

theorem propagate (ab : Ev (a ≤ b)) (len : Loose (b-a)) (c : 0 ≤ C)
    (d : ∀ t : Hy ℝ, Ev (t ∈ Icc a b) → Soft f t C) (endTiny : Tiny (f b)) :
    Tiny (f a) := by
  obtain ⟨R, len⟩ := len.upper
  refine Tiny.of_lt fun ε he => ?_
  let D := (ε / 2) / Real.exp ((C+1)*R)
  have hD : 0 < D := by unfold D; positivity
  have e : Ev (∀ t ∈ Icc a b, Drift f t C D) :=
    ev_forall.mpr fun t => ev_imp.mpr fun ht => d t ht D hD
  filter_upwards [e, len, ab, endTiny.lt hD] with _ e len ab endD
  apply (drift ab c hD.le e).trans_lt
  rw [max_eq_right endD.le]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left len (by positivity))) hD.le)
  rw [mul_comm, div_mul_cancel₀ _ (Real.exp_pos _).ne']
  exact half_lt_self he

end

theorem near_norm {x : ℝ} (h : Near (𝓝 x) ‖u‖) (g : Tiny (v - u)) :
    Near (𝓝 x) ‖v‖ :=
  h.swivel (g.norm.dominates (.of_forall (abs_norm_sub_norm_le ..)))

/-! ## Oscillations -/

private theorem hill {g : ℝ → E} {a b : ℝ} (h : a ≤ b) (c : ℝ)
    (hg : ContinuousOn g (Icc a b)) :
    ∃ x ∈ Icc a b, ∀ t ∈ Icc a b, Real.exp (c*(t-x)) * ‖g t‖ ≤ ‖g x‖ := by
  have r := ((continuousOn_const (c := c)).mul (continuousOn_id' _)).rexp.mul hg.norm
  obtain ⟨x, hx, k⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h) r
  refine ⟨x, hx, fun t ht => ?_⟩
  rw [mul_sub, Real.exp_sub, div_mul_eq_mul_div]
  apply (div_le_iff₀' (Real.exp_pos _)).mpr
  exact k ht

/-- The interior regime for `mute`: right endpoint not infinitesimally close. -/
structure Solo (a b t : Hy ℝ) : Prop where
  mem : Ev (t ∈ Ico a b)
  long : ¬Tiny (b-t)

section

variable {f : Hy (ℝ → E)}

private theorem peak (ab : Ev (a < b)) (len : Loose (b-a))
    (cont : Ev (ContinuousOn f (Ico a b)))
    (edge : ∀ t : Hy ℝ, Ev (t ∈ Ico a b) → Tiny (b-t) → Tiny (f t))
    (c : ℝ) (loud : ¬Tiny (f a)) :
    ∃ x : Hy ℝ, Solo a b x ∧ ¬Tiny (f x) ∧ ∃ R : ℝ, 0 < R ∧
      ∀ t : Hy ℝ, Ev (t ∈ Icc x (x + R)) →
        Solo a b t ∧ Ev (Real.exp (c*(t-x)) * ‖f t‖ ≤ ‖f x‖) := by
  obtain ⟨e, he, w⟩ := sparkle
  let d : Hy ℝ := max a (b-e)
  have hd : Ev (d ∈ Ico a b) := (ab.and he).mono fun h =>
    ⟨le_max_left .., max_lt h.1 (sub_lt_self _ h.2)⟩
  have z : Tiny (b-d) := w.of_le (hd.mono fun h =>
    ⟨sub_nonneg.mpr h.2.le, sub_le_comm.mp (le_max_right ..)⟩)
  have s := ev_exists.mp ((cont.and hd).mono fun h => hill h.2.1 c
    (h.1.mono (Icc_subset_Ico_right h.2.2)))
  obtain ⟨x, s⟩ := s
  have hx : Ev (x ∈ Ico a b) := (hd.and s).mono fun h => Icc_subset_Ico_right h.1.2 h.2.1
  have loudx (q : Tiny (f x)) : False := by
    have l : Loose (x-a) := len.of_le (hx.mono fun h =>
      ⟨sub_nonneg.mpr h.1, sub_le_sub_right h.2.le _⟩)
    apply loud
    refine ((((Loose.const c).mul l).map Real.exp Real.continuous_exp).mulT q.norm).dominates ?_
    filter_upwards [hd, s] with _ hd s
    rw [← neg_sub a, mul_neg, Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos _)]
    exact s.2 a ⟨le_rfl, hd.1⟩
  have long : ¬Tiny (b-x) := fun q => loudx (edge x hx q)
  obtain ⟨C, pos, k⟩ := above (show ¬Tiny (d-x) from fun q =>
    long ((z.add q).congr (.of_forall (sub_add_sub_cancel ..))))
  refine ⟨x, ⟨hx, long⟩, loudx, C/2, half_pos pos, fun t ht => ?_⟩
  have g : Ev (C/2 ≤ d-t) := by
    filter_upwards [ht, s, k] with _ ht s k
    rw [Real.norm_of_nonneg (sub_nonneg.mpr s.1.2)] at k
    rarith [k, ht.2]
  have j := ((g.and ht).and s).mono (q := t ∈ Icc a d) fun h =>
    ⟨h.2.1.1.trans h.1.2.1, sub_nonneg.mp ((half_pos pos).le.trans h.1.1)⟩
  refine ⟨⟨(j.and hd).mono fun h => Icc_subset_Ico_right h.2.2 h.1, ?_⟩,
    (j.and s).mono fun h => h.2.2 _ h.1⟩
  intro q
  apply (half_pos pos).not_ge
  exact (Near.const _).le q.near ((g.and hd).mono fun h =>
    h.1.trans (sub_le_sub_right h.2.2.le _))

variable [NormedSpace ℂ E] [NormedSpace ℝ E]

/-- On the interior, we can make an infinitesimal local correction
after which a differential inequality holds up to infinitesimal errors. -/
def Tremolo (f : Hy (ℝ → E)) (a b : Hy ℝ) (C : ℝ) : Prop :=
  ∀ x : Hy ℝ, Solo a b x →
    Loose (f x) ∧ ∃ g : Hy (ℝ → E),
      (∀ t : Hy ℝ, Solo a b t → Tiny (g t - f t)) ∧
      (∀ t : Hy ℝ, Solo a b t → Tiny (t-x) → Soft g t C)

/-- Backward propagation with local corrections.
In the application the uncorrected equation has an order-one
oscillatory source term. We can neutralize it in a microscopic
neighborhood using **frozen** coefficients. -/
theorem mute (ab : Ev (a < b)) (len : Loose (b-a))
    (cont : Ev (ContinuousOn f (Ico a b)))
    (edge : ∀ t : Hy ℝ, Ev (t ∈ Ico a b) → Tiny (b-t) → Tiny (f t))
    {C : ℝ} (c : 0 ≤ C) (h : Tremolo f a b C) :
    Tiny (f a) := by
  by_contra notTiny
  obtain ⟨x, hx, loud, R, pos, test⟩ := peak ab len cont edge (C+2) notTiny
  obtain ⟨jx, g, same, soft⟩ := h x hx
  obtain ⟨X, nx⟩ := jx.norm.near
  obtain ⟨_, hp, p⟩ := above loud
  have Xp := hp.trans_le ((Near.const _).le nx p)
  let D := X / Real.exp ((C+2)*R)
  have Dp : 0 < D := div_pos Xp (Real.exp_pos _)
  -- Interior control on a standard interval (depending on the peak).
  obtain ⟨r, rp, k⟩ := bud (fun δ => Drift g (x+δ) C D) (by
    intro δ small nonneg
    have step : Ev (x+δ ∈ Icc x (x+R)) :=
      (nonneg.and (small.near.ev_lt (Near.const _) pos)).mono fun h =>
        ⟨le_add_of_nonneg_right h.1, add_le_add_right h.2.le _⟩
    exact soft _ (test _ step).1 (by simpa) D Dp)
  let d := min r R
  have dp : 0 < d := lt_min rp pos
  have step : Ev (x+d ∈ Icc x (x+R)) :=
    .of_forall ⟨le_add_of_nonneg_right dp.le, add_le_add_right (min_le_right ..) _⟩
  obtain ⟨ht, j⟩ := test _ step
  obtain ⟨Y, nt⟩ := (h _ ht).1.norm.near
  have w : Real.exp ((C+2)*d) * Y ≤ X :=
    ((Near.const _).mul nt).le nx (by simpa using j)
  have z : X ≤ Real.exp ((C+1)*d) * max Y D := by
    apply (near_norm nx (same _ hx)).le ((Near.const _).mul
      ((near_norm nt (same _ ht)).max (Near.const _)))
    filter_upwards [k, step] with _ k step
    have bnd := drift step.1 c Dp.le (g := g)
    rw [add_sub_cancel_left] at bnd
    refine bnd (fun t h => ?_)
    simpa using k (t-x) ⟨sub_nonneg.mpr h.1, (sub_le_iff_le_add'.mpr h.2).trans (min_le_left ..)⟩
  apply (lt_div_iff₀' (Real.exp_pos _)).mp _ |>.not_ge z
  suffices max Y D ≤ X / Real.exp ((C+2)*d) from
    this.trans_lt (div_lt_div_of_pos_left Xp (Real.exp_pos _) (Real.exp_lt_exp.mpr
      (mul_lt_mul_of_pos_right (add_lt_add_right (by norm_num) _) dp)))
  exact max_le ((le_div_iff₀' (Real.exp_pos _)).mpr w)
    (div_le_div_of_nonneg_left Xp.le (Real.exp_pos _)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_right ..) (by positivity))))

end

section

variable [NormedSpace ℂ E] [NormedSpace ℝ E]

/-- A source that admits a tiny local antiderivative modulo a
specified scalar phase (on the interior regime). -/
def Beat (a b : Hy ℝ) (z : Hy (ℝ → ℂ)) (src : Hy (ℝ → E)) : Prop :=
  ∀ x : Hy ℝ, Solo a b x →
    ∃ g : Hy (ℝ → E), (∀ t : Hy ℝ, Solo a b t → Tiny (g t)) ∧
      ∀ t : Hy ℝ, Solo a b t → Tiny (t-x) →
        ∃ v : Hy E, Ev (HasDerivAt g v t) ∧ Tiny (v - z t • g t - src t)

variable {z : Hy (ℝ → ℂ)} {src src' f : Hy (ℝ → E)}

theorem Beat.add (h : Beat a b z src) (k : Beat a b z src') :
    Beat a b z (fun t => src t + src' t) := by
  intro x hx
  obtain ⟨g, tg, dg⟩ := h x hx
  obtain ⟨f, tf, df⟩ := k x hx
  refine ⟨fun t => g t + f t, fun t ht => (tg _ ht).add (tf _ ht), ?_⟩
  intro t ht dt
  obtain ⟨v, hv, rv⟩ := dg t ht dt
  obtain ⟨w, hw, rw⟩ := df t ht dt
  refine ⟨v+w, (hv.and hw).mono fun h => h.1.add h.2, (rv.add rw).congr (.of_forall ?_)⟩
  intro
  rw [smul_add]
  dsimp only
  abel

theorem Beat.tremolo (h : Beat a b z src) {C : ℝ}
    (d : ∀ t : Hy ℝ, Solo a b t → Loose (f t) ∧ Ev (0 ≤ (z t).re) ∧
      ∃ (A : Hy (E →L[ℂ] E)) (v : Hy E), Ev (‖A‖ ≤ C) ∧ Ev (HasDerivAt f v t) ∧
        Tiny (v - z t • f t - A (f t) - src t)) :
    Tremolo f a b C := by
  intro x hx
  obtain ⟨g, tg, dg⟩ := h x hx
  refine ⟨(d x hx).1, fun t => f t - g t, fun t ht => ?_, fun t ht dt => ?_⟩
  · simpa using (tg _ ht).neg
  obtain ⟨w, hw, rw⟩ := dg t ht dt
  obtain ⟨_, k, A, v, hA, hv, rv⟩ := d t ht
  refine soft_of_linear ((hv.and hw).mono fun h => h.1.sub h.2) k hA ?_
  refine ((rv.sub rw).add (Loose.applyT ⟨_, hA⟩ (tg _ ht))).congr (.of_forall ?_)
  intro
  dsimp only
  rw [map_sub, smul_sub]
  abel

variable [NormedSpace ℂ F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem beat_calc {lam r : ℂ} (hl : lam ≠ 0) (hr : r ≠ 0)
    (z s : ℂ) (v w : F) (A B : F →L[ℂ] E) :
    let q := lam⁻¹ * r⁻¹
    q • A (w - (z+lam*s) • v) + (r⁻¹ * (s-r)) • A v + (A-B) v =
      q • A w - z • (q • A v) - B v := by
  dsimp only
  rw [map_sub, map_smul, sub_apply]
  rw [smul_sub, add_smul, smul_add, smul_comm _ z, smul_smul _ (lam*s),
    show lam⁻¹ * r⁻¹ * (lam*s) = r⁻¹ * s by field_simp, mul_sub,
    inv_mul_cancel₀ hr, sub_smul, one_smul]
  abel

/-- An off-speed forcing. We need the coupling matrix and the
(relative) principal coefficient to vary negligibly near each
interior hyperpoint, but no derivative bounds on them. -/
theorem Beat.off {lam : Hy ℂ} (hl : Ev (lam ≠ 0)) (hi : Tiny lam⁻¹)
    (M : Hy (ℝ → F →L[ℂ] E)) (u : Hy (ℝ → F)) (σ : Hy (ℝ → ℂ))
    (coef : ∀ x : Hy ℝ, Solo a b x → Loose (M x) ∧ Loose (σ x) ∧ ¬Tiny (σ x) ∧
      ∀ t : Hy ℝ, Solo a b t → Tiny (t-x) → Tiny (M t - M x) ∧ Tiny (σ t - σ x))
    (d : ∀ t : Hy ℝ, Solo a b t →
      Loose (u t) ∧ ∃ w : Hy F, Ev (HasDerivAt u w t) ∧ Loose (w - (z t + lam * σ t) • u t)) :
    Beat a b z (fun t => M t (u t)) := by
  intro x hx
  obtain ⟨m, s, n, k⟩ := coef x hx
  have p := hi.mul (s.inv n)
  refine ⟨fun t => (lam⁻¹ * (σ x)⁻¹) • M x (u t), fun t ht => p.smul (m.apply (d t ht).1),
    fun t ht dt => ?_⟩
  obtain ⟨l, w, hw, rw⟩ := d t ht
  obtain ⟨dm, ds⟩ := k t ht dt
  refine ⟨(lam⁻¹ * (σ x)⁻¹) • M x w, hw.mono (fun h =>
    (((M x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _ h).const_smul _), ?_⟩
  have mx : Tiny (M x - M t) := by simpa using dm.neg
  have sx : Ev (σ x ≠ 0) := ev_not.mpr fun g => n (Tiny.zero.congr (g.mono Eq.symm))
  exact (((p.smul (m.apply rw)).add (((s.inv n).mulT ds).smul (m.apply l))).add
    (mx.apply l)).congr ((hl.and sx).mono fun h => beat_calc h.1 h.2 ..)

end

/-! ## Endpoint lemmas -/

section

variable [NormedSpace ℝ E] {f : Hy (ℝ → E)}

/-- Uniform derivative bound on a punctured interval. -/
def Mild (f : Hy (ℝ → E)) (b : Hy ℝ) : Prop :=
  ∀ r : Hy ℝ, Ev (r ∈ Ioo 0 b) →
    ∃ v : Hy E, Ev (HasDerivAt f v r) ∧ Loose v

theorem Mild.bound (h : Mild f b) :
    ∃ C > 0, Ev (∀ t ∈ Ioo 0 b, DifferentiableAt ℝ f t ∧ ‖deriv f t‖ ≤ C) := by
  obtain ⟨C, hC, k⟩ := Loose.uniform (fun r => r ∈ Ioo 0 b) (deriv f) fun r hr =>
    let ⟨_, d, l⟩ := h r hr
    l.congr (d.mono fun d => d.deriv.symm)
  refine ⟨C, hC, ev_forall.mpr fun r => ev_imp.mpr fun hr => ?_⟩
  obtain ⟨_, d, _⟩ := h r hr
  exact (d.and (k.and hr)).mono fun h => ⟨h.1.differentiableAt, h.2.1 _ h.2.2⟩

theorem Mild.limits [CompleteSpace E] (h : Mild f b) (hb : Ev (0 < b)) :
    Ev (∃ v : E, Tendsto f (𝓝[>] 0) (𝓝 v)) := by
  obtain ⟨C, hC, k⟩ := h.bound
  filter_upwards [hb, k] with _ hb k
  have l : LipschitzOnWith ⟨C, hC.le⟩ f (Ioo 0 b) :=
    (convex_Ioo ..).lipschitzOnWith_of_nnnorm_deriv_le (fun _ ht => (k _ ht).1)
      (fun _ ht => (k _ ht).2)
  exact CompleteSpace.complete ((cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le
    l.uniformContinuousOn (le_principal_iff.mpr (Ioo_mem_nhdsGT hb)))

theorem Mild.grows (h : Mild f b) (zero : Ev (Tendsto f (𝓝[>] 0) (𝓝 0)))
    {r : Hy ℝ} (hr : Ev (r ∈ Ioo 0 b)) :
    Loose (r⁻¹ • f r) := by
  obtain ⟨C, hC, k⟩ := h.bound
  refine ⟨C, ?_⟩
  filter_upwards [hr, k, zero] with _ hr k zero
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr.1).le, inv_mul_le_iff₀ hr.1, mul_comm]
  have dist := le_of_tendsto_of_tendsto
    ((tendsto_const_nhds (x := f r)).sub zero).norm
    ((((tendsto_const_nhds (x := r)).sub (tendsto_id.mono_left nhdsWithin_le_nhds)).norm).const_mul C)
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (hr.1.trans hr.2))).mono fun _ ht =>
      (convex_Ioo ..).norm_image_sub_le_of_norm_deriv_le (fun _ h => (k _ h).1)
        (fun _ h => (k _ h).2) ht hr)
  simpa [abs_of_pos hr.1] using dist

end

theorem Loose.wane {f : Hy (ℝ → E)}
    (h : ∀ r : Hy ℝ, Tiny r → Ev (0 < r) → Loose (f r)) :
    ∃ C > 0, ∃ d ∈ Ioo (0 : ℝ) 1, Ev (∀ r ∈ Ioc 0 d, ‖f r‖ ≤ C) := by
  obtain ⟨C, hC, s, hs, k⟩ := uniformizeBound_near (l := 𝓝 0)
    (fun r => 0 < r) (fun r => ‖f r‖) (fun _ => 1) (by
      intro r g p
      obtain ⟨C, h⟩ := h r g p
      exact .of_at C (by simpa))
  obtain ⟨d, hd, m⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (inter_mem (mem_nhdsWithin_of_mem_nhds hs) (Ioo_mem_nhdsGT zero_lt_one))
  simp only [abs_norm, abs_one, mul_one] at k
  exact ⟨C, hC, d, (m (right_mem_Ioc.mpr hd)).2, k.mono fun k _ hr => k _ (m hr).1 hr.1⟩

section

variable [NormedSpace ℝ E] {f : Hy (ℝ → E)}

/-- Uniform at-worst-linear decay (O(r)) at zero. -/
def Fades (f : Hy (ℝ → E)) : Prop :=
  ∀ r : Hy ℝ, Tiny r → Ev (0 < r) → Loose (r⁻¹ • f r)

theorem tiny_of_fade (t : Tiny a) (ha : Ev (0 < a)) (q : Loose (a⁻¹ • u)) : Tiny u :=
  (t.smul q).congr (ha.mono fun h => smul_inv_smul₀ h.ne' _)

theorem Fades.limit (h : Fades f) :
    Ev (Tendsto f (𝓝[>] 0) (𝓝 0)) := by
  obtain ⟨C, hC, d, hd, n⟩ := Loose.wane (f := fun r => r⁻¹ • f r) h
  filter_upwards [n] with _ k
  refine squeeze_zero_norm' (a := fun r => r*C) ?_ ?_
  case refine_2 =>
    simpa using ((show Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds).mul_const C)
  filter_upwards [Ioc_mem_nhdsGT hd.1] with r hr
  have q := k r hr
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr.1).le, inv_mul_le_iff₀ hr.1] at q
  exact q

/-! ## Fading with a scalar diagonal -/

variable [NormedSpace ℂ E]

private theorem bar_left {g : ℝ → E} {z : ℝ → ℂ} {R D : ℝ} (hD : 0 < D)
    (h : Tendsto g (𝓝[>] 0) (𝓝 0))
    (diff : ∀ t ∈ Ioc 0 R, (z t).re ≤ 0 ∧ DifferentiableAt ℝ g t ∧
      ‖deriv g t - z t • g t‖ < D)
    (hR : 0 < R) : ‖g R‖ ≤ D*R := by
  apply ge_of_tendsto (show Tendsto (fun t => D*R + ‖g t‖) (𝓝[>] 0) (𝓝 (D*R)) by
    simpa using h.norm.const_add (D*R))
  filter_upwards [Ioc_mem_nhdsGT hR] with t ht
  let B (x : ℝ) := D*(-x) + ‖g t‖
  have sub (x : ℝ) (hx : x ∈ Icc (-R) (-t)) : -x ∈ Ioc 0 R :=
    ⟨ht.1.trans_le (le_neg.mpr hx.2), neg_le.mpr hx.1⟩
  suffices ‖g (- -R)‖ ≤ B (-R) by simpa [B]
  apply Damping.compare (y := fun x => g (-x)) (neg_le_neg ht.2)
  · exact fun x hx => ((diff _ (sub x hx)).2.1.continuousAt.comp
      continuousAt_id.neg).continuousWithinAt
  · unfold B; fun_prop
  · simp only [B, neg_neg]
    exact le_add_of_nonneg_left (mul_nonneg hD.le ht.1.le)
  intro x hx _
  obtain ⟨p, a, n⟩ := diff _ (sub x (Ico_subset_Icc_self hx))
  refine ⟨_, _, 1, -z (-x), one_pos,
    a.hasDerivAt.scomp _ (hasDerivAt_id' x).neg |>.hasDerivWithinAt,
    (((hasDerivAt_id' x).neg.const_mul _).add_const _).hasDerivWithinAt, ?_⟩
  rw [one_mul, mul_neg_one, one_smul, neg_smul, neg_smul, one_smul, neg_sub_neg, Complex.neg_re]
  exact (neg_add_neg_iff.mpr n).trans_le (mul_nonneg (neg_nonneg.mpr p) (norm_nonneg _))

private theorem bar_right {g : ℝ → E} {z : ℝ → ℂ} {r d D : ℝ} (hD : 0 < D)
    (h : ‖g d‖ ≤ D*d)
    (diff : ∀ t ∈ Ioc 0 d, 3/2 ≤ t * (z t).re ∧ DifferentiableAt ℝ g t ∧
      ‖deriv g t - z t • g t‖ ≤ D/2)
    (hr : r ∈ Ioc 0 d) : ‖g r‖ ≤ D*r := by
  apply Damping.compare (B := fun t => D*t) hr.2
    (fun t ht => (diff _ (Icc_subset_Ioc_left hr.1 ht)).2.1.continuousAt.continuousWithinAt)
    (by fun_prop) h
  intro t ht k
  have pos := hr.1.trans_le ht.1
  obtain ⟨p, a, n⟩ := diff t ⟨pos, ht.2.le⟩
  refine ⟨_, _, 1, z t, one_pos, a.hasDerivAt.hasDerivWithinAt,
    ((hasDerivAt_id' t).const_mul D).hasDerivWithinAt, ?_⟩
  rw [one_mul, mul_one, one_smul, norm_sub_rev]
  have pz := pos_of_mul_pos_right ((show (0 : ℝ) < 3/2 by norm_num).trans_le p) pos.le
  rarith [p * hD, n, k * pz]

omit [NormedSpace ℂ E] [NormedSpace ℝ E] in
private theorem Loose.clip {P : Hy (ℝ → Prop)}
    (h : ∀ r : Hy ℝ, Tiny r → Ev (0 < r) → Ev (P r) ∧ Loose (f r)) :
    ∃ C > 0, ∃ d ∈ Ioo (0 : ℝ) 1, Ev (∀ r ∈ Ioc 0 d, P r ∧ ‖f r‖ ≤ C) := by
  obtain ⟨C, hC, d, hd, k⟩ := Loose.wane (fun r tr hr => (h r tr hr).2)
  obtain ⟨e, he, j⟩ := bud (fun r => 0 < r → P r) (fun r tr _ => ev_imp.mpr fun hr =>
    (h r tr hr).1)
  refine ⟨C, hC, min d e, ⟨lt_min hd.1 he, (min_le_left ..).trans_lt hd.2⟩, (j.and k).mono ?_⟩
  intro _ a r hr
  obtain ⟨h1, h2⟩ := le_min_iff.mp hr.2
  exact ⟨a.1 r ⟨hr.1.le, h2⟩ hr.1, a.2 r ⟨hr.1, h1⟩⟩

/-- Fading regime: loose residual after a scalar diagonal,
with a condition P (will be a one-sided bound). -/
def Runs (f : Hy (ℝ → E)) (P : ℝ → ℂ → Prop) : Prop :=
  ∃ z : Hy (ℝ → ℂ), ∀ r : Hy ℝ, Tiny r → Ev (0 < r) → Ev (P r (z r)) ∧
    ∃ w : Hy E, Ev (HasDerivAt f w r) ∧ Loose (w - z r • f r)

private theorem Runs.collar {P : ℝ → ℂ → Prop} (h : Runs f P) :
    ∃ z : Hy (ℝ → ℂ), ∃ C > 0, ∃ d ∈ Ioo (0 : ℝ) 1, Ev (∀ r ∈ Ioc 0 d,
      (P r (z r) ∧ DifferentiableAt ℝ f r) ∧ ‖deriv f r - z r • f r‖ ≤ C) := by
  obtain ⟨z, h⟩ := h
  refine ⟨z, Loose.clip (f := fun r => deriv f r - z r • f r)
    (P := fun r => P r (z r) ∧ DifferentiableAt ℝ f r) ?_⟩
  intro r tr hr
  obtain ⟨p, _, w, b⟩ := h r tr hr
  exact ⟨p.and (w.mono fun g => g.differentiableAt),
    b.congr (w.mono fun g => by dsimp only; rw [g.deriv])⟩

theorem fade_left (zero : Ev (Tendsto f (𝓝[>] 0) (𝓝 0)))
    (h : Runs f (fun _ z => z.re ≤ 0)) : Fades f := by
  obtain ⟨z, C, hC, d, hd, g⟩ := h.collar
  intro r tr hr
  refine ⟨C+1, ?_⟩
  filter_upwards [g, hr, tr.near.ev_lt (Near.const d) hd.1, zero] with _ g hr lt zero
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le, inv_mul_le_iff₀ hr, mul_comm]
  refine bar_left (z := z) (by positivity) zero (fun t ht => ?_) hr
  obtain ⟨⟨p, l⟩, n⟩ := g t ⟨ht.1, ht.2.trans lt.le⟩
  exact ⟨p, l, n.trans_lt (lt_add_one C)⟩

theorem fade_right (edge : ∀ d ∈ Ioo (0 : ℝ) 1, Loose (f d))
    (h : Runs f (fun t z => 3/2 ≤ t * z.re)) : Fades f := by
  obtain ⟨z, C, hC, d, hd, g⟩ := h.collar
  obtain ⟨M, m⟩ := edge d hd
  let D := max (2*C) (M/d)
  have big : 2*C ≤ D := le_max_left ..
  intro r tr hr
  refine ⟨D, ?_⟩
  filter_upwards [g, hr, tr.near.ev_lt (Near.const d) hd.1, m] with _ g hr lt m
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le, inv_mul_le_iff₀ hr, mul_comm]
  refine bar_right (z := z) (lt_of_lt_of_le (by positivity) big)
    (m.trans ((div_le_iff₀ hd.1).mp (le_max_right ..))) (fun t ht => ?_) ⟨hr, lt.le⟩
  obtain ⟨⟨p, l⟩, n⟩ := g t ht
  exact ⟨p, l, n.trans (by rarith [big])⟩

end

/-- Picking an interior value arbitrarily near an endpoint value.
No uniformity in the endpoint convergence is needed. -/
theorem cadential {f : Hy (ℝ → E)}
    (h : Ev (Tendsto f (𝓝[<] b) (𝓝 u))) (ab : Ev (a < b)) :
    ∃ t : Hy ℝ, Ev (t ∈ Ioo a b) ∧ Tiny (f t - u) := by
  obtain ⟨e, he, s⟩ := sparkle
  have j : Ev (∃ t ∈ Ioo a b, ‖f t - u‖ ≤ e) := by
    filter_upwards [h, ab, he] with _ h ab he
    obtain ⟨t, ht, d⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT ab)).and
      (Metric.tendsto_nhds.mp h _ he)).exists
    rw [dist_eq_norm] at d
    exact ⟨t, ht, d.le⟩
  obtain ⟨t, m⟩ := ev_exists.mp j
  exact ⟨t, m.mono And.left, s.dominates (m.mono And.right)⟩

end PRS.Spec.Run.Piccolo

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
