module

public import OAI.MathematicalPhysics.NewtonianGravity.Ultra
public import OAI.MathematicalPhysics.NewtonianGravity.EstimatesDefs
import OAI.MathematicalPhysics.NewtonianGravity.Bound
import OAI.MathematicalPhysics.NewtonianGravity.UMonad
import OAI.MathematicalPhysics.NewtonianGravity.Trop.VectorRules.TropVector
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Calculus of coarse jet estimates

For `Jets` and `Good` (bounds at a point respectively on a monad) we develop
combinators for the usual calculus operations (composition, algebra,
differentiation). Each order is tested separately; no constants need to be
uniform in the order. We do this by working with ordinary `CBound` on
the standard side — here called `ubound` — and tracking its
bound up to the valuation. For estimates on a whole monad, overspill
(`SmallGauge.overspill`) lets us first pass to an internal ball when the valuation is
nontrivial (`SmallGauge`: the gauge admits nonzero infinitesimals).
-/

public section
noncomputable section

open OAI.MathematicalPhysics.NewtonianGravity.Ul
open scoped OAI.MathematicalPhysics.NewtonianGravity.Gauge

namespace OAI.MathematicalPhysics.NewtonianGravity

variable [World] {E F G H ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {g g' : Gauge (Ul ℝ)} {k m : ℕ∞} {f f' : Ul E → Ul F}
  {x y : Ul E} {w v : Ul ℝ}

/-- The internal CBound predicate. -/
@[expose, ultra] def ubound (j : ℕ) (f : Ul E → Ul F) (x : Ul E) (M : Ul ℝ) : Prop :=
  std (fun f : E → F => CBound j f) (pack f) x M

theorem Jets.ubound (h : Jets g k f x w) (j : ℕ) (hj : j ≤ k) :
    ∃ M, M ≼⟦g⟧ w ∧ ubound j f x M := by
  obtain ⟨f, rfl⟩ := h.internal
  obtain ⟨i, hi⟩ := Finite.exists_max (fun i : Fin (j+1) => un (uiterated i f x))
  refine ⟨_, h.bound i ((Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)).trans hj), ?_⟩
  transfer [h.cont j hj, hi]
  exact fun hc h => ⟨hc, fun k hk => h ⟨k, Nat.lt_succ_of_le hk⟩⟩

theorem jets_iff_ubound :
    Jets g k f x w ↔ Internal f ∧ ∀ j : ℕ, j ≤ k → ∃ M, M ≼⟦g⟧ w ∧ ubound j f x M := by
  refine ⟨fun h => ⟨h.internal, h.ubound⟩, ?_⟩
  rintro ⟨hi, h⟩
  obtain ⟨f, rfl⟩ := hi
  refine ⟨⟨internal_app _, ?_⟩, ?_⟩
  · intro j hj
    obtain ⟨_, _, hM⟩ := h j hj
    transfer [hM]
    exact CBound.contDiffAt
  · intro j hj
    obtain ⟨M, hle, hM⟩ := h j hj
    refine (g.of_le (un_nonneg _) ?_).trans hle
    transfer [hM]
    exact fun h => h.bound _ le_rfl

theorem Good.jets (h : Good g k f x w) : Jets g k f x w :=
  h (by rw [sub_self]; trop)

theorem Good.internal (h : Good g k f x w) : Internal f := h.jets.internal

omit [NormedSpace ℝ E] in
private theorem close_trans {z : Ul E}
    (hy : un (y-x) ≺⟦g⟧ 1) (hz : un (z-y) ≺⟦g⟧ 1) :
    un (z-x) ≺⟦g⟧ 1 := by
  rw [← sub_add_sub_cancel z y x]
  trop [hy, hz]

theorem Good.shift (h : Good g k f x w) (hy : un (y - x) ≺⟦g⟧ 1) : Good g k f y w :=
  fun _ hz => h (close_trans hy hz)

/-- Overspill: for a nontrivial valuation, each finite jet bound on the monad
already holds with a uniform bound on some ball of unit radius (in valuation). -/
theorem Good.ubound (h : Good g k f x w) (hg : SmallGauge g) (j : ℕ) (hj : j ≤ k) :
    ∃ r > 0, r ≍⟦g⟧ 1 ∧ ∃ M, M ≼⟦g⟧ w ∧ ∀ y, un (y - x) < r → ubound j f y M := by
  obtain ⟨f, rfl⟩ := h.internal
  -- Ask simultaneously for a radius r and a bound |w|/r.
  let P := pred (fun r => ∀ y, un (y - x) < r → OAI.MathematicalPhysics.NewtonianGravity.ubound j f y
    (|w|/r))
  have hP (r) : (P r : Prop) ↔ ∀ y, un (y - x) < r → OAI.MathematicalPhysics.NewtonianGravity.ubound j
    f y (|w|/r) := by
    unfold P; transfer; rfl
  have hp (r) (hr : 0 < r) (hs : r ≺⟦g⟧ 1) : P r := by
    refine (hP r).mpr fun y hy => ?_
    obtain ⟨M, hle, hM⟩ := (@h y (by trop [hy, hs])).ubound j hj
    have hm : M ≤ |w|/r := by trop [hr, hs, hle]
    transfer [hM, hm]
    exact CBound.mono
  obtain ⟨r, hr, hr', h⟩ := hg.overspill P hp
  exact ⟨r, hr, hr', |w|/r, by trop [hr'], (hP r).mp (h r hr le_rfl)⟩

theorem Good.lip (h : Good g k f x w) (hk : 1 ≤ k) (hy : un (y - x) ≺⟦g⟧ 1) :
    un (f y - f x) ≼⟦g⟧ w * un (y - x) := by
  rcases eq_or_ne y x with rfl | hne
  · rw [sub_self]; trop
  obtain ⟨f, rfl⟩ := h.internal
  have hg : SmallGauge g := ⟨_, (un_pos_iff.mpr (sub_ne_zero.mpr hne)).ne', hy⟩
  obtain ⟨r, hr, hr', M, hle, hM⟩ := h.ubound hg 1 (by simpa)
  have hyr : un (y - x) < r := by trop [hy, hr, hr']
  refine (g.of_le (un_nonneg _) ?_).trans (hle.mul (.refl ..))
  transfer [hr, hyr, hM]
  intro hr hy h
  simp only [← dist_eq_norm, ← Metric.mem_ball] at hy h
  exact (convex_ball ..).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (h z hz).contDiffAt.differentiableAt (by simp))
    (fun z hz => (h z hz).norm_fderiv_le le_rfl)
    (Metric.mem_ball_self hr) hy

theorem Good.close (h : Good g k f x w) (hk : 1 ≤ k) (hw : w ≠ 0)
    (hy : un (y - x) ≺⟦g⟧ 1) :
    un (f y - f x) ≺⟦g⟧ w := by
  trop [h.lip hk hy, hy, hw]

namespace Jets

protected theorem ucont (h : Jets g k f x w) : UCont k f x := h.toUCont

theorem of_le (h : Jets g k f x w) (hm : m ≤ k) : Jets g m f x w :=
  ⟨h.ucont.of_le hm, fun j hj => h.bound j (hj.trans hm)⟩

theorem mono (h : Jets g k f x w) (hw : w ≼⟦g⟧ v) : Jets g k f x v :=
  ⟨h.ucont, fun j hj => (h.bound j hj).trans hw⟩

theorem gauge (h : Jets g k f x w) (hg : g ≤ g') : Jets g' k f x w :=
  ⟨h.ucont, fun j hj => (h.bound j hj).mono hg⟩

theorem congr (h : Jets g k f x w) (hg : SmallGauge g) (hf' : Internal f')
    (he : ∀ y, un (y - x) ≺⟦g⟧ 1 → f' y = f y) :
    Jets g k f' x w := by
  have heq := ueq_of_monad hg hf' h.internal he
  refine jets_iff_ubound.mpr ⟨hf', fun j hj => ?_⟩
  obtain ⟨f, rfl⟩ := h.internal
  obtain ⟨f', rfl⟩ := hf'
  obtain ⟨M, hle, hM⟩ := h.ubound j hj
  refine ⟨M, hle, ?_⟩
  transfer [hM, heq]
  exact CBound.congr

theorem val (h : Jets g k f x w) : un (f x) ≼⟦g⟧ w := by
  obtain ⟨f, rfl⟩ := h.internal
  obtain ⟨_, hle, hM⟩ := h.ubound 0 (by simp)
  refine (g.of_le (un_nonneg _) ?_).trans hle
  transfer [hM]
  exact CBound.norm_le

theorem fderiv (h : Jets g k f x w) (hm : m + 1 ≤ k) :
    Jets g m (ufderiv f) x w := by
  obtain ⟨f, rfl⟩ := h.internal
  refine jets_iff_ubound.mpr ⟨internal_ufderiv _, fun j hj => ?_⟩
  obtain ⟨_, hle, hM⟩ := h.ubound (j+1)
    (by simpa using (add_le_add_left hj 1).trans hm)
  refine ⟨_, hle, ?_⟩
  transfer [hM]
  exact CBound.fderiv

theorem fderiv_le (h : Jets g k f x w) (hk : 1 ≤ k) :
    un (ufderiv f x) ≼⟦g⟧ w :=
  (h.fderiv (m := 0) (by simpa)).val

theorem ud_le (h : Jets g k f x w) (hk : 1 ≤ k) (a : Ul E) :
    un (ud f x a) ≼⟦g⟧ w * un a := by
  obtain ⟨f, rfl⟩ := h.internal
  refine (g.of_le (un_nonneg _) ?_).trans ((h.fderiv_le hk).mul (.refl ..))
  transfer
  exact ContinuousLinearMap.le_opNorm ..

theorem iterated (h : Jets g k f x w) (j : ℕ) (hm : m + j ≤ k) :
    Jets g m (uiterated j f) x w := by
  obtain ⟨f, rfl⟩ := h.internal
  refine jets_iff_ubound.mpr ⟨internal_uiterated .., fun i hi => ?_⟩
  obtain ⟨_, hle, hM⟩ := h.ubound (i+j)
    (by simpa using (add_le_add_left hi j).trans hm)
  refine ⟨_, hle, ?_⟩
  transfer [hM]
  exact fun h => h.iteratedFDeriv j le_rfl

/-! ### Linear operations -/

private theorem build
    (h : ∀ j : ℕ, j ≤ k → ∃ M, M ≼⟦g⟧ w ∧ Internal f ∧ OAI.MathematicalPhysics.NewtonianGravity.ubound
      j f x M) :
    Jets g k f x w := by
  obtain ⟨_, _, hi, _⟩ := h 0 (by simp)
  refine jets_iff_ubound.mpr ⟨hi, fun j hj => ?_⟩
  obtain ⟨_, hm, _, hb⟩ := h j hj
  exact ⟨_, hm, hb⟩

theorem const (c : Ul F) : Jets g k (fun _ => c) x (un c) := by
  refine build fun _ _ => ⟨_, .refl .., ?_⟩
  transfer
  exact ⟨trivial, CBound.const _⟩

theorem zero : Jets g k (fun _ => (0 : Ul F)) x 0 :=
  (const 0).mono (by trop)

theorem add (h : Jets g k f x w) (h' : Jets g k f' x w) :
    Jets g k (fun y => f y + f' y) x w := by
  obtain ⟨f, rfl⟩ := h.internal
  obtain ⟨f', rfl⟩ := h'.internal
  refine build fun j hj => ?_
  obtain ⟨_, hm, hf⟩ := h.ubound j hj
  obtain ⟨_, hn, hf'⟩ := h'.ubound j hj
  refine ⟨_, hm.add hn, ?_⟩
  transfer [hf, hf']
  exact fun h h' => ⟨trivial, h.add h'⟩

theorem neg (h : Jets g k f x w) : Jets g k (fun y => -f y) x w := by
  obtain ⟨f, rfl⟩ := h.internal
  refine build fun j hj => ?_
  obtain ⟨_, hm, hf⟩ := h.ubound j hj
  refine ⟨_, hm, ?_⟩
  transfer [hf]
  exact fun h => ⟨trivial, h.neg⟩

theorem sub (h : Jets g k f x w) (h' : Jets g k f' x w) :
    Jets g k (fun y => f y - f' y) x w := by
  simp only [sub_eq_add_neg]
  exact h.add h'.neg

theorem sum {s : Finset ι} {f : ι → Ul E → Ul F} (h : ∀ i ∈ s, Jets g k (f i) x w) :
    Jets g k (fun y => ∑ i ∈ s, f i y) x w := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using (zero.mono (g.zero_le w))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

protected theorem pair {d : Ul E → Ul G} (h : Jets g k f x w) (h' : Jets g k d x w) :
    Jets g k (fun y => pair (f y) (d y)) x w := by
  obtain ⟨f, rfl⟩ := h.internal
  obtain ⟨d, rfl⟩ := h'.internal
  refine build fun j hj => ?_
  obtain ⟨M, hm, hf⟩ := h.ubound j hj
  obtain ⟨N, hn, hd⟩ := h'.ubound j hj
  refine ⟨max M N, by trop [hm, hn], ?_⟩
  transfer [hf, hd]
  exact fun h h' => ⟨trivial, h.prodMk h'⟩

theorem clm (h : Jets g k f x w) (A : F →L[ℝ] G) :
    Jets g k (fun y => std (fun z => A z) (f y)) x w := by
  obtain ⟨f, rfl⟩ := h.internal
  refine build fun j hj => ?_
  obtain ⟨M, hm, hf⟩ := h.ubound j hj
  refine ⟨std ‖A‖ * M, by trop [hm], ?_⟩
  transfer [hf]
  exact fun h => ⟨trivial, h.clm A⟩

theorem fst {f : Ul E → Ul (F × G)} (h : Jets g k f x w) :
    Jets g k (fun y => (f y).fst) x w :=
  h.clm (.fst ℝ F G)

theorem snd {f : Ul E → Ul (F × G)} (h : Jets g k f x w) :
    Jets g k (fun y => (f y).snd) x w :=
  h.clm (.snd ℝ F G)

theorem translate {c : Ul E} (h : Jets g k f (c + x) w) :
    Jets g k (fun y => f (c + y)) x w := by
  obtain ⟨f, rfl⟩ := h.internal
  refine build fun j hj => ?_
  obtain ⟨_, hm, hf⟩ := h.ubound j hj
  refine ⟨_, hm, ?_⟩
  transfer [hf]
  exact fun h => ⟨trivial, h.translate⟩

protected theorem id (hx : un x ≼⟦g⟧ 1) : Jets g k (fun y => y) x 1 := by
  refine build fun _ _ => ⟨max 1 (un x), by trop [hx], ?_⟩
  transfer
  exact ⟨trivial, CBound.id⟩

theorem sub_center : Jets g k (fun y => y - x) x 1 := by
  refine build fun _ _ => ⟨_, .refl .., ?_⟩
  transfer
  exact ⟨trivial, CBound.sub_id⟩

/-! ### Products and composition -/

theorem bilin {d : Ul E → Ul G} (B : F →L[ℝ] G →L[ℝ] H)
    (h : Jets g k f x w) (h' : Jets g k d x v) :
    Jets g k (fun y => std (fun a b => B a b) (f y) (d y)) x (w * v) := by
  obtain ⟨f, rfl⟩ := h.internal
  obtain ⟨d, rfl⟩ := h'.internal
  refine build fun j hj => ?_
  obtain ⟨M, hm, hf⟩ := h.ubound j hj
  obtain ⟨N, hn, hd⟩ := h'.ubound j hj
  refine ⟨std (2^j * ‖B‖) * M * N, by trop [hm, hn], ?_⟩
  transfer [hf, hd]
  exact fun h h' => ⟨trivial, h.bilin B h'⟩

protected theorem uclm {A : Ul E → Ul (F →L[ℝ] G)}
    (h : Jets g k A x w) (h' : Jets g k f x v) :
    Jets g k (fun y => uclm (A y) (f y)) x (w * v) :=
  h.bilin (.id ℝ (F →L[ℝ] G)) h'

theorem smul {d : Ul E → Ul ℝ} (h : Jets g k d x w) (h' : Jets g k f x v) :
    Jets g k (fun y => d y • f y) x (w * v) := by
  let B := ContinuousLinearMap.lsmul ℝ ℝ (E := F)
  have he (a : Ul ℝ) (b : Ul F) : a • b = std (fun a b => B a b) a b := by transfer; rfl
  simp only [he]
  exact h.bilin B h'

theorem mul {d e : Ul E → Ul ℝ} (h : Jets g k d x w) (h' : Jets g k e x v) :
    Jets g k (fun y => d y * e y) x (w * v) :=
  h.smul h'

theorem pow {d : Ul E → Ul ℝ} (h : Jets g k d x w) (n : ℕ) :
    Jets g k (fun y => d y ^ n) x (w ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact (const 1).mono (by trop)
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul h

private theorem pow_le_one (hw : w ≼⟦g⟧ 1) (n : ℕ) : w ^ n ≼⟦g⟧ 1 := by
  induction n with
  | zero => rw [pow_zero]
  | succ n ih => rw [pow_succ]; trop [hw, ih]

theorem comp {d : Ul F → Ul G} (hd : Jets g k d (f x) w) (hf : Jets g k f x 1) :
    Jets g k (fun y => d (f y)) x w := by
  obtain ⟨f, rfl⟩ := hf.internal
  obtain ⟨d, rfl⟩ := hd.internal
  refine build fun j hj => ?_
  obtain ⟨M, hm, hf⟩ := hf.ubound j hj
  obtain ⟨N, hn, hd⟩ := hd.ubound j hj
  have hp : max 1 M ^ j ≼⟦g⟧ 1 := pow_le_one (by trop [hm]) _
  refine ⟨std (j.factorial : ℝ) * N * max 1 M ^ j, by trop [hn, hp], ?_⟩
  transfer [hd, hf]
  exact fun h h' => ⟨trivial, h.comp h'⟩

theorem post {d : Ul F → Ul G} (hf : Jets g k f x 1) (hd : Jets g k d (f x) w) :
    Jets g k (fun y => d (f y)) x w :=
  hd.comp hf

theorem comp' {d : Ul F → Ul G} (hd : Jets g k d (f x) w)
    (hf : Jets g k (fun y => f y - f x) x 1) :
    Jets g k (fun y => d (f y)) x w := by
  have hd' : Jets g k d (f x + (f x - f x)) w := by simpa
  simpa only [add_sub_cancel] using hf.post hd'.translate

end Jets

namespace Good

protected theorem std {f : E → F} {a : E} (hf : ContDiffAt ℝ k f a) :
    Good g k (std f) (std a) 1 := by
  intro y hy
  refine jets_iff_ubound.mpr ⟨internal_app _, fun j hj => ?_⟩
  have hj' : (j : WithTop ℕ∞) ≤ k := WithTop.coe_le_coe.mpr hj
  obtain ⟨M, hM⟩ := exists_gt (jNorm j f a)
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp
    ((cBound_jNorm (hf.of_le hj')).eventually hM)
  refine ⟨std M, by trop, ?_⟩
  have hr' : 0 < std r := by transfer; exact hr
  have hlt : un (y - std a) < std r := by trop [hr', hy]
  transfer [hlt]
  exact fun h => hb (by rwa [dist_eq_norm])

end Good

namespace Jets

protected theorem std {f : E → F} {a : E} (hf : ContDiffAt ℝ k f a) :
    Jets g k (std f) (std a) 1 :=
  (Good.std hf).jets

theorem inv {d : Ul E → Ul ℝ} (h : Jets g k d x v)
    (hx : v ≼⟦g⟧ d x) (hne : d x ≠ 0) :
    Jets g k (fun y => (d y)⁻¹) x v⁻¹ := by
  -- Normalize d x to 1, and use a standard function there.
  have hc : Jets g k (fun _ => (d x)⁻¹) x v⁻¹ := (const _).mono (by trop [hx, hne, h.val])
  let p (y) := (d x)⁻¹ * d y
  have hp : Jets g k p x 1 := (hc.mul h).mono (by trop)
  have px : p x = std (1:ℝ) := by
    rw [show p x = 1 from inv_mul_cancel₀ hne]
    transfer; rfl
  have hi : Jets g k (fun z => z⁻¹) (p x) 1 := by
    have he : (fun z => z⁻¹) = (std fun z : ℝ => z⁻¹).app := by funext; transfer; rfl
    rw [px, he]
    exact Jets.std (contDiffAt_id.inv (by simp))
  simpa only [p, mul_inv, inv_inv, inv_mul_cancel_left₀ hne, mul_one] using hc.mul (hi.comp hp)

theorem div {d e : Ul E → Ul ℝ} (hd : Jets g k d x w) (he : Jets g k e x v)
    (hx : v ≼⟦g⟧ e x) (hne : e x ≠ 0) :
    Jets g k (fun y => d y / e y) x (w / v) := by
  simp only [div_eq_mul_inv]
  exact hd.mul (he.inv hx hne)

end Jets

namespace Good

/-! ### Monad estimates -/

protected theorem ucont (h : Good g k f x w) : UCont k f x :=
  h.jets.ucont

theorem val (h : Good g k f x w) : un (f x) ≼⟦g⟧ w :=
  h.jets.val

theorem fderiv_le (h : Good g k f x w) (hk : 1 ≤ k) :
    un (ufderiv f x) ≼⟦g⟧ w :=
  h.jets.fderiv_le hk

theorem ud_le (h : Good g k f x w) (hk : 1 ≤ k) (a : Ul E) :
    un (ud f x a) ≼⟦g⟧ w * un a :=
  h.jets.ud_le hk a

theorem gauge (h : Good g k f x w) (hg : g ≤ g') : Good g' k f x w :=
  fun _ hy => (h (hy.mono hg)).gauge hg

theorem congr (h : Good g k f x w) (hg : SmallGauge g) (hf' : Internal f')
    (he : ∀ y, un (y - x) ≺⟦g⟧ 1 → f' y = f y) :
    Good g k f' x w :=
  fun _ hy => (h hy).congr hg hf' fun z hz => he z (close_trans hy hz)

theorem const (c : Ul F) : Good g k (fun _ => c) x (un c) :=
  fun _ _ => Jets.const _

theorem zero : Good g k (fun _ => (0 : Ul F)) x 0 :=
  fun _ _ => Jets.zero

theorem sum {s : Finset ι} {f : ι → Ul E → Ul F} (h : ∀ i ∈ s, Good g k (f i) x w) :
    Good g k (fun y => ∑ i ∈ s, f i y) x w :=
  fun _ hy => Jets.sum fun i hi => h i hi hy

protected theorem id (hx : un x ≼⟦g⟧ 1) : Good g k (fun y => y) x 1 :=
  fun y hy => Jets.id (by trop [hx, hy])

theorem sub_center : Good g k (fun y => y - x) x 1 := by
  intro y hy
  simpa only [← add_sub_assoc, sub_add_cancel] using
    (Jets.sub_center (x := y)).add ((Jets.const (y - x)).mono hy.le)

theorem translate {c : Ul E} (h : Good g k f (c + x) w) :
    Good g k (fun y => f (c + y)) x w :=
  fun _ hy => (h (by rwa [add_sub_add_left_eq_sub])).translate

theorem of_le (h : Good g k f x w) (hm : m ≤ k) : Good g m f x w :=
  fun _ hy => (h hy).of_le hm

theorem mono (h : Good g k f x w) (hw : w ≼⟦g⟧ v) : Good g k f x v :=
  fun _ hy => (h hy).mono hw

theorem fderiv (h : Good g k f x w) (hm : m + 1 ≤ k) :
    Good g m (ufderiv f) x w :=
  fun _ hy => (h hy).fderiv hm

theorem iterated (h : Good g k f x w) (j : ℕ) (hm : m + j ≤ k) :
    Good g m (uiterated j f) x w :=
  fun _ hy => (h hy).iterated j hm

theorem add (h : Good g k f x w) (h' : Good g k f' x w) :
    Good g k (fun y => f y + f' y) x w :=
  fun _ hy => (h hy).add (h' hy)

theorem neg (h : Good g k f x w) : Good g k (fun y => -f y) x w :=
  fun _ hy => (h hy).neg

theorem sub (h : Good g k f x w) (h' : Good g k f' x w) :
    Good g k (fun y => f y - f' y) x w :=
  fun _ hy => (h hy).sub (h' hy)

theorem clm (h : Good g k f x w) (A : F →L[ℝ] G) :
    Good g k (fun y => std (fun z => A z) (f y)) x w :=
  fun _ hy => (h hy).clm A

protected theorem pair {d : Ul E → Ul G} (h : Good g k f x w) (h' : Good g k d x w) :
    Good g k (fun y => pair (f y) (d y)) x w :=
  fun _ hy => (h hy).pair (h' hy)

theorem fst {f : Ul E → Ul (F × G)} (h : Good g k f x w) :
    Good g k (fun y => (f y).fst) x w :=
  fun _ hy => (h hy).fst

theorem snd {f : Ul E → Ul (F × G)} (h : Good g k f x w) :
    Good g k (fun y => (f y).snd) x w :=
  fun _ hy => (h hy).snd

theorem bilin {d : Ul E → Ul G} (B : F →L[ℝ] G →L[ℝ] H)
    (h : Good g k f x w) (h' : Good g k d x v) :
    Good g k (fun y => std (fun a b => B a b) (f y) (d y)) x (w * v) :=
  fun _ hy => (h hy).bilin B (h' hy)

protected theorem uclm {A : Ul E → Ul (F →L[ℝ] G)}
    (h : Good g k A x w) (h' : Good g k f x v) :
    Good g k (fun y => uclm (A y) (f y)) x (w * v) :=
  fun _ hy => (h hy).uclm (h' hy)

theorem smul {d : Ul E → Ul ℝ} (h : Good g k d x w) (h' : Good g k f x v) :
    Good g k (fun y => d y • f y) x (w * v) :=
  fun _ hy => (h hy).smul (h' hy)

theorem mul {d e : Ul E → Ul ℝ} (h : Good g k d x w) (h' : Good g k e x v) :
    Good g k (fun y => d y * e y) x (w * v) :=
  fun _ hy => (h hy).mul (h' hy)

theorem pow {d : Ul E → Ul ℝ} (h : Good g k d x w) (n : ℕ) :
    Good g k (fun y => d y ^ n) x (w ^ n) :=
  fun _ hy => (h hy).pow n

theorem comp {d : Ul F → Ul G} (hd : Good g k d (f x) w) (hf : Good g k f x 1) (hk : 1 ≤ k) :
    Good g k (fun y => d (f y)) x w :=
  fun _ hy => (hd (hf.close hk one_ne_zero hy)).comp (hf hy)

theorem post {d : Ul F → Ul G} (hf : Good g k f x 1) (hd : Good g k d (f x) w) (hk : 1 ≤ k) :
    Good g k (fun y => d (f y)) x w :=
  hd.comp hf hk

theorem comp' {d : Ul F → Ul G} (hd : Good g k d (f x) w)
    (hf : Good g k (fun y => f y - f x) x 1) (hk : 1 ≤ k) :
    Good g k (fun y => d (f y)) x w := by
  have hd' : Good g k d (f x + (f x - f x)) w := by simpa
  simpa only [add_sub_cancel] using hf.post hd'.translate hk

theorem inv {d : Ul E → Ul ℝ} (h : Good g k d x v) (hk : 1 ≤ k)
    (hx : v ≼⟦g⟧ d x) (hne : d x ≠ 0) :
    Good g k (fun y => (d y)⁻¹) x v⁻¹ := by
  have hv : v ≠ 0 := by trop [hne, h.val]
  intro y hy
  have hy' := h.close hk hv hy
  have hvy : v ≼⟦g⟧ d y := by trop [hx, hy']
  exact (h hy).inv hvy (hvy.ne_zero hv)

theorem div {d e : Ul E → Ul ℝ} (hd : Good g k d x w) (he : Good g k e x v) (hk : 1 ≤ k)
    (hx : v ≼⟦g⟧ e x) (hne : e x ≠ 0) :
    Good g k (fun y => d y / e y) x (w / v) := by
  simp only [div_eq_mul_inv]
  exact hd.mul (he.inv hk hx hne)

end Good

end OAI.MathematicalPhysics.NewtonianGravity
