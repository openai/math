module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthLineJoin
-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.AccSlot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
-- end internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Overlap lemma

On the transition strip, wave difference and velocity difference are
negligible. Indeed, a size bound on the difference renews spatial
derivatives at cost K and time derivatives at cost K⁴ by interpolation
within the overlap. But the equation then controls the **second**
time derivative with loss only K⁶! Integrating twice from the matching
slice over length K⁻⁴ improves the size bound by K².
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate

noncomputable section

open Filter Topology

namespace Scale

variable (K : Scale) {E : Type} [AddCommGroup E] [Module ℝ E]

public theorem join_early [Cur] {t : ℝ} {x : X 4} (f g : X 4 → E)
    (h : (x 0 - t) * K.val ^ 4 < -2) :
    K.join t f g =ᶠ[𝓝 x] f := /-impl-/ by
  have c : ContinuousAt (fun y : X 4 => (y 0 - t) * K.val ^ 4) x :=
    (((continuous_apply _).sub continuous_const).mul continuous_const).continuousAt
  filter_upwards [c.eventually (gt_mem_nhds h)] with y hy
  rw [join, joinCut, Real.smoothTransition.zero_of_nonpos (by linarith only [hy]),
    zero_smul, add_zero]

public theorem join_late [Cur] {t : ℝ} {x : X 4} (f g : X 4 → E)
    (h : -1 < (x 0 - t) * K.val ^ 4) :
    K.join t f g =ᶠ[𝓝 x] g := /-impl-/ by
  have c : ContinuousAt (fun y : X 4 => (y 0 - t) * K.val ^ 4) x :=
    (((continuous_apply _).sub continuous_const).mul continuous_const).continuousAt
  filter_upwards [c.eventually (lt_mem_nhds h)] with y hy
  rw [join, joinCut, Real.smoothTransition.one_of_one_le (by linarith only [hy]), one_smul,
    add_sub_cancel]

end Scale

namespace Wave.Window
open scoped Dominance VDom

variable {ι : Type} [Fintype ι]
variable {K : Scale} {o x : ℋ (X 4)} {L : ℋ (LinearEq ι)} {f g : ℋ (X 4 → ι → ℝ)}

-- begin internal

open Set

/-- The anisotropic renewal region. -/
structure Strip (K : Scale) (o x : ℋ (X 4)) : Prop where
  space : K.Bd (-1) (x-o)
  time : K.Bd (-4) (x 0-o 0)
  side : Ev (x 0 ≤ o 0)

def cost : Fin 4 → ℝ := Fin.cases 4 (fun _ => 1)

lemma cost_range (i) : 1 ≤ cost i ∧ cost i ≤ 4 := by
  cases i using Fin.cases <;> norm_num [cost]

lemma rich (K : Scale) (o : ℋ (X 4)) (ε : ℝ) (hε : 0 < ε) :
    K.g.Rich (fun i => K.val ^ cost i * K.val ^ ε)
      {x | Strip K o x} (fun _ => 1) := by
  intro x hx i
  change Strip K o x at hx
  refine ⟨0, -(K.val ^ (-cost i - ε)), ⟨.zero, fun _ _ => ⟨?_, .refl⟩⟩, ?_, by dominance only⟩
  · simpa only [smul_zero, add_zero]
  simp only [zero_add]
  refine ⟨((Gauge.Box.axis i).smul .refl).mono (by dominance only), ?_⟩
  intro t ht
  have ht0 : Ev (0 ≤ t ∧ t ≤ 1) := ht
  refine ⟨⟨?_, ?_, ?_⟩, .refl⟩
  · vdom [hx.space, ht0, hε, (cost_range i).1]
  · simp only [Pi.add_apply, Pi.smul_apply, axis_apply]
    split
    · subst i
      vdom [hx.time, ht0, hε, show cost 0 = 4 from rfl]
    · simpa only [smul_zero, add_zero] using hx.time
  · evt [hx.side, ht0] with hs ht
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, axis_apply]
    refine le_trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.1 ?_)) hs
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.rpow_nonneg K.pos.le _))
      (by split <;> simp)

lemma isotropic {m : ℝ} (hf : K.ASym cost m f x) : K.Sym 4 m f x :=
  hf.cost fun i => by vdom [(cost_range i).2]

lemma acc_bd {p : ℋ (Coeff ι)} {m : ℝ} (hp : K.Bd 1 p)
    (hf : K.ASym cost m f x) : K.Bd (m+6) (p.acc f x) := by
  rw [show m+6 = 1+(m+5) by ring]
  simp only [Coeff.acc_slots]
  refine Scale.Bd.sum _ fun s _ =>
    Scale.of_dom_bd (hp.dom.bilinear (hf.bound s.part le_top) s.form)
      ((K.pow_mag 1).bd.mul ((K.pow_mag m).bd.mul ?_))
  have step (i) : K.Bd 4 (K.val ^ cost i) := (K.pow_mag _).bd.mono (cost_range i).2
  rcases s with ij | i | (_ | i) <;>
    simp only [AccSlot.part, Option.toList_none, Option.toList_some,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  · exact ((K.pow_mag 1).bd.mul (step ij.2.succ)).mono (by norm_num)
  · exact ((K.pow_mag 1).bd.mul (step 0)).mono (by norm_num)
  · exact (K.const_bd 1).mono (by norm_num)
  · exact (step i).mono (by norm_num)

/-- Integrate from the terminal slice. -/
lemma integrate {a : ℝ}
    (h : ∀ y : ℋ (X 4), Strip K o y →
      UCAt ⊤ f y ∧ K.Bd a (pd 0 f y) ∧ (Ev (y 0 = o 0) → K.Negl (f y)))
    (hx : Strip K o x) : K.Bd (a-4) (f x) := by
  let y : ℋ (X 4) := x - (x 0 - o 0) • axis _ 0
  have hy : Ev (y 0 = o 0) := .all (by simp [y, axis_apply])
  have d : K.Bd (-4) (x-y) := by
    simp only [y, sub_sub_cancel]
    vdom [hx.time]
  have strip (z : ℋ (X 4)) (hz : Ev (z ∈ segment ℝ y x)) : Strip K o z := by
    have c := d.sub_flip.segment_right hz
    have t : K.Bd (-4) (z 0-x 0) := c.coord 0
    refine ⟨by vdom [hx.space, c], by vdom [hx.time, t], ?_⟩
    evt [hy, hx.side, hz] with hy hx hz
    have : Convex ℝ {w : X 4 | w 0 ≤ o 0} :=
      convex_halfSpace_le ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _
    exact this.segment_subset hy.le hx hz
  have bd : K.Bd (a-4) (f x-f y) := by
    refine .of_dom (Gauge.dom_segment' ?_)
    intro z hz
    obtain ⟨uc, dz, -⟩ := h z (strip z hz)
    refine ⟨uc.diff le_top, ?_⟩
    simp only [y, sub_sub_cancel, map_smul]
    change K.g.Dom ((x 0 - o 0) • pd 0 f z) _
    vdom [hx.time, dz]
  vdom [bd, (h y (strip y (.all (left_mem_segment ..)))).2.2 hy]

section bootstrap

variable (h : Window K o L f g)
include h

lemma regular (hx : Strip K o x) : UCAt ⊤ f x ∧ UCAt ⊤ g x := by
  obtain ⟨_, cap⟩ := h.cap
  obtain ⟨a, b⟩ := cap x hx.space hx.side
  exact ⟨a.uc, b.uc⟩

lemma diff_pds (hx : Strip K o x) (w : List (Fin 4)) :
    Ev (pds w (f-g) x = pds w f x - pds w g x) := by
  obtain ⟨a, b⟩ := regular h hx
  evt [a w.length le_top, b w.length le_top] with a b
  exact pds_sub w a b

lemma wave (hx : Strip K o x) :
    K.Negl (pd 0 (pd 0 (f-g)) x - (L x).acc (f-g) x) := by
  apply (h.residual x hx.space hx.side).congr
  obtain ⟨a, b⟩ := regular h hx
  evt [a 2 le_top, b 2 le_top, diff_pds h hx [0, 0]] with a b d
  change pd 0 (pd 0 (f-g)) x = _ at d
  rw [d, Coeff.acc_sub _ a b]
  abel

/-- Improvement on values from wave equation. -/
lemma improve {m : ℝ}
    (hs : ∀ y : ℋ (X 4), Strip K o y → K.ASym cost m (f-g) y)
    (hx : Strip K o x) : K.Bd (m-2) (f x - g x) := by
  rw [show m-2 = m+6-4-4 by ring]
  refine integrate (f := f-g) (fun y hy => ⟨(hs y hy).uc, integrate ?_ hy,
    fun e => (h.data y hy.space e).1⟩) hx
  intro z hz
  refine ⟨((isotropic (hs z hz)).kpd 0).uc, ?_, ?_⟩
  · vdom [wave h hz, acc_bd (h.coeff z hz.space hz.side) (hs z hz)]
  · intro e
    apply (h.data z hz.space e).2.congr
    exact (diff_pds h hz [0]).mono fun he => he.symm

/-- Improvement on symbol by interpolation. -/
lemma gain {m : ℝ}
    (hs : ∀ y : ℋ (X 4), Strip K o y → K.ASym cost m (f-g) y)
    (hx : Strip K o x) : K.ASym cost (m-2) (f-g) x := by
  have hit := Gauge.renew (c := fun i => K.val ^ cost i) (f := f-g)
    (x := x) (s := K.val ^ (m-2)) (rich K o)
  simp only [one_mul, mem_ofPred_eq] at hit
  refine hit ⟨2, fun y hy => (hs y hy).mono (by dominance only)⟩
    (fun _ hy => (improve h hs hy).dom) hx

lemma small (hx : Strip K o x) (b : ℝ) : K.Sym 4 b (f-g) x := by
  obtain ⟨a, cap⟩ := h.cap
  have step (n : ℕ) (y : ℋ (X 4)) (hy : Strip K o y) : K.ASym cost (a-n*2) (f-g) y := by
    induction n generalizing y with
    | zero =>
      rw [Nat.cast_zero, zero_mul, sub_zero]
      obtain ⟨hf, hg⟩ := cap y hy.space hy.side
      exact (hf.sub hg).cost (fun i => by vdom [(cost_range i).1])
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, sub_add_eq_sub_sub]
      exact gain h ih hy
  obtain ⟨n, hn⟩ := exists_nat_gt ((a-b)/2)
  exact (isotropic (step n x hx)).kmono (by linarith only [hn])

end bootstrap

lemma negligible {b : ℝ} (hs : ∀ a, K.Sym b a f x) (w : List (Fin 4)) :
    K.Negl (pds w f x) := by
  intro a
  simpa only [sub_add_cancel] using (hs (a - b * w.length)).kword w

-- end internal

/-- Gluing estimate on the overlap; the splice uses this same
bootstrap internally. -/
public theorem overlap (h : Window K o L f g) (hx : K.Bd (-1) (x - o))
    (ht : K.Bd (-4) (x 0 - o 0)) (hs : Ev (x 0 ≤ o 0))
    (w : List (Fin 4)) :
    K.Negl (pds w f x - pds w g x) := /-impl-/
  (negligible (small h ⟨hx, ht, hs⟩) w).congr (diff_pds h ⟨hx, ht, hs⟩ w)

/-! ## Splice -/

-- begin internal

lemma cutoff (hi : Ev (-2 ≤ (x 0 - o 0) * K.val ^ 4 ∧ (x 0 - o 0) * K.val ^ 4 ≤ 0)) :
    K.Sym 4 0 (fun y => K.joinCut (o 0) (y 0)) x := by
  have hp [Cur] : K.val ^ (4 : ℝ) = K.val ^ (4 : ℕ) := by norm_num
  have h : K.Wander 4 (-4) (fun y => y 0 - o 0) x :=
    ((Gauge.Drift.kid x).apply 0).sub (.const _)
  have d : K.Wander 4 0 (fun y => (y 0 - o 0) * K.val ^ 4) x := by
    simpa only [hp, smul_eq_mul, mul_comm, add_neg_cancel] using
      h.ksmul (K.pow_mag 4).bd
  simp only [Scale.Wander, Scale.Sym, Real.rpow_zero] at d ⊢
  refine ((Gauge.Drift.const 2).add d).smooth (S := Icc 0 2)
    (fun _ _ => Real.smoothTransition.contDiffAt) (.of_compact isCompact_Icc ?_)
  evt [hi] with h
  exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

-- end internal

section

variable
  (h : ¬ Ev ((x 0 - o 0) * K.val ^ 4 < -2) →
    Window K o L f g ∧ K.Bd (-1) (x - o))
  (hs : Ev (x 0 ≤ o 0))
include h hs

-- begin internal

def correction (K : Scale) [Cur] (t : ℝ) (f g : X 4 → ι → ℝ) (y : X 4) :=
  K.joinCut t (y 0) • (g y - f y)

lemma cases_join :
    Ev (K.join (o 0) f g =ᶠ[𝓝 x] f) ∨
    (UCAt ⊤ f x ∧ ∀ a, K.Sym 4 a (correction K (o 0) f g) x) := by
  by_cases e : Ev ((x 0 - o 0) * K.val ^ 4 < -2)
  · exact .inl (e.mono fun he => K.join_early _ _ he)
  right
  obtain ⟨hw, hx⟩ := h e
  have hi : Ev (-2 ≤ (x 0 - o 0) * K.val ^ 4 ∧ (x 0 - o 0) * K.val ^ 4 ≤ 0) := by
    evt [Ev.not_iff.mpr e, hs] with he hs
    exact ⟨not_lt.mp he, mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs)
      (pow_nonneg K.pos.le _)⟩
  have ht : Strip K o x := by
    refine ⟨hx, ?_, hs⟩
    have hp [Cur] : K.val ^ (4 : ℕ) = K.val ^ (4 : ℝ) := by norm_num
    simp only [hp] at hi
    vdom [hi]
  refine ⟨(regular hw ht).1, fun a => (cutoff hi).ksmul₀
    (show K.Sym 4 a (g-f) x from ?_)⟩
  refine (small hw ht a).neg.congr (.all (Eventually.of_forall fun _ => (neg_sub _ _).symm))

-- end internal

/-- All jets at a point up to and including the slice agree
modulo negligible errors with the early solution. We only assume
`Window` conditionally, since it is not needed before transition. -/
public theorem join_jets (w : List (Fin 4)) :
    K.Negl (pds w (K.join (o 0) f g) x - pds w f x) := /-impl-/ by
  rcases cases_join h hs with e | ⟨hf, hc⟩
  · refine Scale.Negl.zero.congr (e.mono fun he => ?_)
    rw [pds_congr w he, sub_self]
  apply (negligible hc w).congr
  evt [hf w.length le_top, (hc 0).uc w.length le_top] with a b
  change _ = pds w (fun y => f y + correction K (o 0) f g y) x - _
  rw [pds_add w a b, add_sub_cancel_left]

/-- Symbol bounds transfer from the early solution. -/
public theorem join_sym {d a : ℝ} (hf : K.Sym d a f x) :
    K.Sym d a (K.join (o 0) f g) x := /-impl-/ by
  rcases cases_join h hs with e | ⟨-, hc⟩
  · exact hf.congr e
  exact hf.add (Gauge.Sym.kmk (hc 0).uc (fun w => negligible hc w _))

end

end Wave.Window

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
