module

public import OAI.MathematicalPhysics.NewtonianGravity.Recedes
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Basic
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Dynamics
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import OAI.MathematicalPhysics.NewtonianGravity.Extra
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
# Change of frame, measurability and basic geometry of `Recedes`

Paper I, properties of two-ended escape (ZA).
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One

open Filter Set
open scoped Topology RealInnerProductSpace

noncomputable section

variable {ι : Type} [Fintype ι] {d : ℕ}
variable {m : Mass ι} {s : Side} {ε ε' : ℝ} {ij : ShrinkingPair ι} {x : Phase ι d}

public lemma offLine_smul (e : V d) (a : ℝ) (x : V d) :
    offLine e (a • x) = a • offLine e x := by
  rw [offLine, offLine, real_inner_smul_left, smul_sub, mul_smul]

private def q (m : Mass ι) (s : Side) (x : Phase ι d) (t : ℝ) : Config ι d :=
  ((m.vf d).flow (s.time t) x).1

private lemma central_sub_central (m : Mass ι) (q : Config ι d) (i j : ι) :
    m.central q i - m.central q j = q i - q j := by
  rw [m.central_apply, m.central_apply, sub_sub_sub_cancel_right]

variable {e : V d}

private def Scales (a : ℝ) (m : Mass ι) (s : Side) (x : Phase ι d)
    (m' : Mass ι) (s' : Side) (y : Phase ι d) : Prop :=
  0 < a ∧ ∃ u, ((m'.vf d).endFilter s' y).map u = (m.vf d).endFilter s x ∧
    ∀ᶠ t in (m'.vf d).endFilter s' y,
      m'.central (q m' s' y t) = a • m.central (q m s x (u t))

namespace Scales

variable {a : ℝ} {m' : Mass ι} {s' : Side} {y : Phase ι d}

private lemma diam (m m' : Mass ι) (ha : 0 < a) {p q : Config ι d}
    (h : m'.central q = a • m.central p) :
    diameter q = a * diameter p := by
  rw [← m'.diameter_central, h, diameter_smul, abs_of_pos ha, m.diameter_central]

private lemma line (g : Scales a m s x m' s' y) (h : m.LineAt s x e) : m'.LineAt s' y e := by
  obtain ⟨ha, u, map_u, hf⟩ := g
  have hu : Tendsto u _ _ := map_u.le
  refine ⟨h.1, fun δ hδ => ?_⟩
  filter_upwards [hf, hu.eventually (h.2 δ hδ)] with t ht he i
  change ‖offLine e (m'.central (q m' s' y t) i)‖ ≤ δ * diameter (q m' s' y t)
  rw [diam _ _ ha ht, ht, Pi.smul_apply, offLine_smul, norm_smul,
    Real.norm_of_nonneg ha.le, mul_left_comm δ a]
  exact mul_le_mul_of_nonneg_left (he i) ha.le

private lemma gaps {z z' : Config ι d}
    (ha : 0 < a) (hz : m'.central z' = a • m.central z) (i j : ι) :
    ‖z' i - z' j‖ = a * ‖z i - z j‖ := by
  rw [← central_sub_central m', hz, Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul,
    Real.norm_of_nonneg ha.le, central_sub_central]

private lemma recedes (g : Scales a m s x m' s' y) (h : Recedes m s ε ij x)
    (hs : ∀ᶠ t in (m.vf d).endFilter s x,
      (a * diameter (q m s x t)) ^ (1 - ε') ≤ a * diameter (q m s x t) ^ (1 - ε)) :
    Recedes m' s' ε' ij y := by
  obtain ⟨e, he⟩ := h.line
  have hl := g.line (e := e) he
  obtain ⟨ha, u, map_u, hf⟩ := g
  have hu : Tendsto u _ _ := map_u.le
  constructor
  · filter_upwards [hf, hu.eventually h.far, hu.eventually hs]
      with t ht he hl i
    change diameter (q m' s' y t) ^ (1 - ε') ≤ ‖m'.central (q m' s' y t) i‖
    rw [diam _ _ ha ht, ht, Pi.smul_apply, norm_smul, Real.norm_of_nonneg ha.le]
    exact hl.trans (mul_le_mul_of_nonneg_left (he i) ha.le)
  · have hm := (h.pair.comp hu).const_mul a
    rw [mul_zero] at hm
    refine hm.congr' (hf.mono fun t ht => ?_)
    exact (gaps ha ht _ _).symm
  · exact ⟨e, hl⟩
  · intro k r hr R
    have visits := h.visits k _ (div_pos hr ha) (R/a)
    rw [← map_u, frequently_map] at visits
    refine (visits.and_eventually hf).mono fun t ⟨hv, ht⟩ => ?_
    exact ⟨(gaps ha ht _ _).trans_lt ((lt_div_iff₀' ha).mp hv.1),
      fun l l' ne => ((div_lt_iff₀' ha).mp (hv.2 l l' ne)).trans_eq (gaps ha ht _ _).symm⟩

private lemma recedes_one (g : Scales 1 m s x m' s' y) (h : Recedes m s ε ij x) :
    Recedes m' s' ε ij y :=
  g.recedes h (.of_forall fun _ => by rw [one_mul, one_mul])

private lemma flow {t : ℝ} (ht : t ∈ (m.vf d).times x) :
    Scales 1 m s x m s ((m.vf d).flow t x) := by
  have hy := (m.vf d).flow_mem ht
  refine ⟨zero_lt_one, _, (m.vf d).map_endFilter s ht, ?_⟩
  refine ((m.vf d).eventually_time_mem_times s hy).mono fun u hu => ?_
  rw [one_smul, q, q, s.time_add, s.time_time, ((m.vf d).flow_add_pair ht hu.2).2]

private lemma reverse : Scales 1 m s.flip x m s (reversePhase x) := by
  refine ⟨zero_lt_one, id, ?_, .of_forall fun t => ?_⟩
  · rw [VF.endFilter, Mass.life_reversePhase]; exact map_id
  · rw [one_smul, q, q, Mass.flow_reversePhase, s.time_flip]; rfl

private lemma boost (hm : m.Pos) (w : V d × V d) :
    Scales 1 m s x m s (galilean w x) := by
  have cen (w : V d × V d) (x : Phase ι d) : m.central (galilean w x).1 = m.central x.1 := by
    funext i
    have : Nonempty ι := ⟨i⟩
    rw [galilean_fst, m.central_apply, m.central_apply, hm.cm_add_constConfig,
      Pi.add_apply, constConfig_apply, add_sub_add_right_eq_sub]
  refine ⟨zero_lt_one, id, ?_, .of_forall fun t => ?_⟩
  · rw [VF.endFilter, Mass.life_galilean]; exact map_id
  rw [one_smul, q, q, id]
  by_cases ht : s.time t ∈ (m.vf d).times x
  · rw [m.flow_galilean w ht, cen]
  · have ht' : s.time t ∉ (m.vf d).times (galilean w x) := by rwa [m.times_galilean]
    rw [(m.vf d).flow_of_notMem ht', (m.vf d).flow_of_notMem ht, cen]

private lemma sim (ha : 0 < a) : Scales (a ^ 2) m s x m s (similarity a x) := by
  refine ⟨pow_pos ha 2, fun t => t / a ^ 3, ?_, .of_forall fun t => ?_⟩
  · rw [VF.endFilter, m.life_similarity ha]
    exact map_div_endFilter (pow_pos ha 3) _
  · have he : s.time t / a ^ 3 = s.time (t / a ^ 3) := by cases s <;> simp [neg_div]
    rw [q, q, m.flow_similarity ha, he, ← map_smul]; rfl

end Scales

public lemma Recedes.flow (h : Recedes m s ε ij x) {t : ℝ} (ht : t ∈ (m.vf d).times x) :
    Recedes m s ε ij ((m.vf d).flow t x) :=
  (Scales.flow ht).recedes_one h

public lemma Recedes.reverse (h : Recedes m s.flip ε ij x) :
    Recedes m s ε ij (reversePhase x) :=
  Scales.reverse.recedes_one h

public lemma Recedes.galilean (h : Recedes m s ε ij x)
    (hm : m.Pos) (w : V d × V d) :
    Recedes m s ε ij (galilean w x) :=
  (Scales.boost hm w).recedes_one h

private lemma scale_loss {a : ℝ} (ha : 0 < a) (hε : ε < ε') :
    ∀ᶠ D : ℝ in atTop, (a * D) ^ (1 - ε') ≤ a * D ^ (1 - ε) := by
  filter_upwards [eventually_gt_atTop 0, (tendsto_rpow_atTop (sub_pos.mpr hε)).eventually
    (eventually_ge_atTop (a ^ (1 - ε') / a))] with D hD hl
  rw [Real.mul_rpow ha.le hD.le,
    show 1 - ε = (ε' - ε) + (1 - ε') by est,
    Real.rpow_add hD, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀' ha).mp hl) (Real.rpow_nonneg hD.le _)

/-- Recession persists through scaling (including changes in mass unit), at the
cost of arbitrarily small exponent loss. -/
public lemma Recedes.scale (h : Recedes m s ε ij x)
    (hd : Tendsto (fun t => diameter ((m.vf d).flow (s.time t) x).1)
      ((m.vf d).endFilter s x) atTop) {a : ℝ} (ha : 0 < a) (hε : ε < ε')
    {m' : Mass ι} {y : Phase ι d} (hc : ∀ q : Config ι d, m'.cm q = m.cm q)
    {u : ℝ → ℝ} (hu : ((m'.vf d).endFilter s y).map u = (m.vf d).endFilter s x)
    (hf : ∀ᶠ t in (m'.vf d).endFilter s y,
      ((m'.vf d).flow (s.time t) y).1 = a • ((m.vf d).flow (s.time (u t)) x).1) :
    Recedes m' s ε' ij y := by
  refine Scales.recedes ?_ h (hd.eventually (scale_loss ha hε))
  refine ⟨ha, u, hu, hf.mono fun t ht => ?_⟩
  rw [q, q, ht, ← map_smul]
  funext i; rw [m'.central_apply, m.central_apply, hc]

public lemma Recedes.similarity (h : Recedes m s ε ij x)
    (hd : Tendsto (fun t => diameter ((m.vf d).flow (s.time t) x).1)
      ((m.vf d).endFilter s x) atTop) {a : ℝ} (ha : 0 < a) (hε : ε < ε') :
    Recedes m s ε' ij (similarity a x) := by
  exact (Scales.sim ha).recedes h (hd.eventually (scale_loss (pow_pos ha 2) hε))

/-- Existential form explicitly using `LineAt`. -/
public lemma hasLine_iff : m.HasLine s x ↔ ∃ e, m.LineAt s x e := Iff.rfl

public lemma lineAt_flow {t : ℝ} (ht : t ∈ (m.vf d).times x) :
    m.LineAt s ((m.vf d).flow t x) e ↔ m.LineAt s x e := by
  refine ⟨fun h => ?_, (Scales.flow ht).line⟩
  simpa only [(m.vf d).flow_neg ht] using (Scales.flow ((m.vf d).neg_pair ht).1).line h

public lemma hasLine_flow {t : ℝ} (ht : t ∈ (m.vf d).times x) :
    m.HasLine s ((m.vf d).flow t x) ↔ m.HasLine s x :=
  exists_congr fun _ => lineAt_flow ht

public lemma lineAt_reversePhase :
    m.LineAt s (reversePhase x) e ↔ m.LineAt s.flip x e := by
  refine ⟨fun h => ?_, Scales.reverse.line⟩
  simpa only [reversePhase_reversePhase, Side.flip_flip] using (Scales.reverse (s := s.flip)).line
    (e := e) (x := reversePhase x) (by rwa [Side.flip_flip])

public lemma hasLine_reversePhase :
    m.HasLine s (reversePhase x) ↔ m.HasLine s.flip x :=
  exists_congr fun _ => lineAt_reversePhase

public lemma lineAt_galilean (hm : m.Pos) (w : V d × V d) :
    m.LineAt s (galilean w x) e ↔ m.LineAt s x e := by
  refine ⟨fun h => ?_, (Scales.boost hm w).line⟩
  simpa only [galilean_galilean, neg_add_cancel, galilean_zero] using (Scales.boost hm (-w)).line h

public lemma hasLine_galilean (hm : m.Pos) (w : V d × V d) :
    m.HasLine s (galilean w x) ↔ m.HasLine s x :=
  exists_congr fun _ => lineAt_galilean hm w

public lemma lineAt_similarity {a : ℝ} (ha : 0 < a) :
    m.LineAt s (similarity a x) e ↔ m.LineAt s x e := by
  refine ⟨fun h => ?_, (Scales.sim ha).line⟩
  simpa only [similarity_similarity, inv_mul_cancel₀ ha.ne', similarity_one] using (Scales.sim (inv_pos.mpr ha)).line h

public lemma hasLine_similarity {a : ℝ} (ha : 0 < a) :
    m.HasLine s (similarity a x) ↔ m.HasLine s x :=
  exists_congr fun _ => lineAt_similarity ha

section Rotation

variable (R : V d ≃ₗᵢ[ℝ] V d)
local notation "L" => R.toContinuousLinearEquiv.toContinuousLinearMap

public lemma lineAt_rotatePhase :
    m.LineAt s (rotatePhase L x) (R e) ↔ m.LineAt s x e := by
  have hR : ∀ v, ‖L v‖ = ‖v‖ := R.norm_map
  have hoff (v : V d) : offLine (R e) (L v) = L (offLine e v) := by
    change offLine _ (R v) = R _
    rw [offLine, offLine, R.inner_map_map, map_sub, map_smul]
  unfold Mass.LineAt
  simp only [R.norm_map, VF.endFilter, m.life_rotatePhase hR, m.flow_rotatePhase hR,
    rotatePhase_fst, diameter_rotateConfig hR, rotateConfig_apply, m.cm_rotateConfig,
    ← map_sub, hoff, hR]

public lemma hasLine_rotatePhase :
    m.HasLine s (rotatePhase L x) ↔ m.HasLine s x := by
  rw [hasLine_iff, hasLine_iff, R.surjective.exists]
  exact exists_congr fun _ => lineAt_rotatePhase R

end Rotation

/-! ### Geometry of a limiting line -/

public lemma offLine_neg (e x : V d) : offLine (-e) x = offLine e x := by
  rw [offLine, offLine, inner_neg_right, neg_smul_neg]

public lemma offLine_sub (e x y : V d) : offLine e (x - y) = offLine e x - offLine e y := by
  rw [offLine, offLine, offLine, inner_sub_left, sub_smul, sub_sub_sub_comm]

private def CloseTo (m : Mass ι) (δ : ℝ) (e : V d) (q : Config ι d) : Prop :=
  ∀ i, ‖offLine e (q i - m.cm q)‖ ≤ δ * diameter q

private lemma CloseTo.replace {e f : V d} {δ : ℝ} {q : Config ι d}
    (h : CloseTo m δ e q) (hm : m.Pos) (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hd : δ + 2 * dist e f ≤ ε) : CloseTo m ε f q := by
  intro i
  have : Nonempty ι := ⟨i⟩
  have hb : ‖q i - m.cm q‖ ≤ diameter q :=
    (norm_le_pi_norm (m.central q) i).trans (hm.norm_central_le _)
  have hi := h i
  unfold offLine at hi ⊢
  generalize q i - m.cm q = x at hb hi ⊢
  rw [dist_eq_norm] at hd
  calc
    _ = ‖(x - ⟪x, e⟫ • e) + ⟪x, e⟫ • (e - f) + ⟪x, e - f⟫ • f‖ := by
      rw [smul_sub, inner_sub_right, sub_smul, ← add_sub_assoc,
        ← add_sub_assoc, sub_add_cancel, sub_add_cancel]
    _ ≤ δ * diameter q + diameter q * ‖e - f‖ + diameter q * ‖e - f‖ := by
      refine (norm_add_le ..).trans (add_le_add
        ((norm_add_le ..).trans (add_le_add hi ?_)) ?_)
      · est [hb, he]
      · est [hb, hf]
    _ ≤ _ := by est [hd, diameter_nonneg q]

private lemma diameter_chord [Nonempty ι] (q : Config ι d) (e : V d) :
    ∃ i j, ‖q i - q j‖ = diameter q ∧ 0 ≤ ⟪q i - q j, e⟫ := by
  obtain ⟨i, j, h⟩ := exists_diameter q
  rcases le_total 0 ⟪q i - q j, e⟫ with hs|hs
  · exact ⟨i, j, h.symm, hs⟩
  · refine ⟨j, i, ?_⟩
    rw [← neg_sub (q i), norm_neg, inner_neg_left]
    exact ⟨h.symm, neg_nonneg.mpr hs⟩

private lemma CloseTo.chord {e : V d} {δ : ℝ} {q : Config ι d} (h : CloseTo m δ e q)
    (he : ‖e‖ = 1) {i j : ι} (hd : ‖q i - q j‖ = diameter q) (hs : 0 ≤ ⟪q i - q j, e⟫) :
    ‖(q i - q j) - diameter q • e‖ ≤ (4 * δ) * diameter q := by
  have hoff : ‖offLine e (q i - q j)‖ ≤ δ * diameter q + δ * diameter q := by
    rw [← central_sub_central m, offLine_sub]
    exact (norm_sub_le ..).trans (add_le_add (h i) (h j))
  unfold offLine at hoff
  generalize q i - q j = x at hs hd hoff ⊢
  have hgap := abs_norm_sub_norm_le x (⟪x, e⟫ • e)
  rw [hd, norm_smul, he, Real.norm_of_nonneg hs, mul_one] at hgap
  rw [← sub_add_cancel (diameter q) ⟪x, e⟫, add_comm, add_smul, ← sub_sub]
  est [hoff, hgap, he]

private lemma CloseTo.neg {δ : ℝ} {z : Config ι d} (h : CloseTo m δ e z) :
    CloseTo m δ (-e) z := by
  intro i
  rw [offLine_neg]
  exact h i

private lemma CloseTo.orient [Nonempty ι] {δ δ' : ℝ} {f : V d} {z : Config ι d}
    (hz : 0 < diameter z) (ge : CloseTo m δ e z) (gf : CloseTo m δ' f z)
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1) :
    min (dist e f) (dist e (-f)) ≤ 4 * δ + 4 * δ' := by
  obtain ⟨i, j, hij, hi⟩ := diameter_chord z e
  have ce := ge.chord he hij hi
  have aux (f) (gf : CloseTo m δ' f z) (hf : ‖f‖ = 1) (hj : 0 ≤ ⟪z i - z j, f⟫) :
      dist e f ≤ 4 * δ + 4 * δ' := by
    have cf := gf.chord hf hij hj
    apply (mul_le_mul_iff_left₀ hz).mp
    rw [mul_comm (dist ..), dist_eq_norm, ← Real.norm_of_nonneg hz.le, ← norm_smul,
      Real.norm_of_nonneg hz.le, smul_sub, add_mul]
    rw [norm_sub_rev] at ce
    exact (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add ce cf)
  rcases le_total 0 ⟪z i - z j, f⟫ with hj|hj
  · exact min_le_of_left_le (aux f gf hf hj)
  · exact min_le_of_right_le (aux _ gf.neg ((norm_neg _).trans hf)
      (by rwa [inner_neg_right, neg_nonneg]))

/-- With at least two bodies a limiting line is unique. -/
public lemma lineAt_unique [Nontrivial ι] (hx : x ∈ ordinary) {f : V d}
    (he : m.LineAt s x e) (hf : m.LineAt s x f) :
    e = f ∨ e = -f := by
  suffices min (dist e f) (dist e (-f)) ≤ 0 by
    rcases min_le_iff.mp this with h|h
    · exact .inl (dist_eq_zero.mp (le_antisymm h dist_nonneg))
    · exact .inr (dist_eq_zero.mp (le_antisymm h dist_nonneg))
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hd : 0 < δ / 8 := by est [hδ]
  obtain ⟨_, ⟨_, ht⟩, ge, gf⟩ := (((m.vf d).eventually_time_mem_times s hx).and
    ((he.2 _ hd).and (hf.2 _ hd))).exists
  exact (CloseTo.orient (diameter_pos ((m.vf d).flow_mem ht)) ge gf he.1 hf.1).trans (by est)

private lemma exists_chain {α : Type} (P : ℕ → α → Prop) (R : ℕ → α → α → Prop)
    (h : ∃ x, P 0 x) (step : ∀ n x, P n x → ∃ y, P (n + 1) y ∧ R n x y) :
    ∃ x : ℕ → α, (∀ n, P n (x n)) ∧ ∀ n, R n (x n) (x (n + 1)) := by
  choose f hf using step
  let x (n : ℕ) : {a // P n a} := Nat.rec ⟨_, h.choose_spec⟩
    (fun k a => ⟨_, (hf k a.1 a.2).1⟩) n
  exact ⟨_, fun n => (x n).2, fun n => (hf n (x n).1 (x n).2).2⟩

/-- Successive segments each roughly aligned with a line, with summable error, have a
fixed limiting line. The diameter chord at the common endpoint orients the new line. -/
public lemma limiting_line [Nonempty ι] (hm : m.Pos) {q : ℝ → Config ι d} {t : ℕ → ℝ}
    (ht : Monotone t) {δ : ℕ → ℝ} (hs : Summable δ) (hd : ∀ n, 0 < diameter (q (t n)))
    (hl : ∀ n, ∃ e : V d, ‖e‖ = 1 ∧ ∀ u ∈ Icc (t n) (t (n + 1)), ∀ i,
      ‖offLine e (q u i - m.cm (q u))‖ ≤ δ n * diameter (q u)) :
    ∃ e : V d, ‖e‖ = 1 ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u ∈ Icc (t n) (t (n + 1)), ∀ i,
      ‖offLine e (q u i - m.cm (q u))‖ ≤ ε * diameter (q u) := by
  let P (n : ℕ) (e : V d) := ‖e‖ = 1 ∧
    ∀ u ∈ Icc (t n) (t (n + 1)), CloseTo m (δ n) e (q u)
  let R (n : ℕ) (e f : V d) := dist e f ≤ 4 * δ n + 4 * δ (n + 1)
  have step : ∀ n e, P n e → ∃ f, P (n + 1) f ∧ R n e f := by
    rintro n e ⟨he, ge⟩
    obtain ⟨f, hf, gf⟩ : ∃ f, P (n + 1) f := hl (n + 1)
    have h := CloseTo.orient (hd (n + 1))
      (ge _ ⟨ht (Nat.le_succ _), le_rfl⟩) (gf _ ⟨le_rfl, ht (Nat.le_succ _)⟩) he hf
    rcases min_le_iff.mp h with h|h
    · exact ⟨f, ⟨hf, gf⟩, h⟩
    · exact ⟨-f, ⟨(norm_neg _).trans hf, fun u hu => (gf u hu).neg⟩, h⟩
  obtain ⟨e, ge, he⟩ := exists_chain P R (hl _) step
  have hc : CauchySeq e := cauchySeq_of_dist_le_of_summable _ he
    ((hs.mul_left 4).add (((summable_nat_add_iff 1).mpr hs).mul_left 4))
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hc
  have hf1 := tendsto_nhds_unique hf.norm
    (tendsto_const_nhds.congr fun n => (ge n).1.symm)
  refine ⟨f, hf1, fun ε hε => ?_⟩
  have hlim := hs.tendsto_atTop_zero.add
    ((hf.dist tendsto_const_nhds (b := f)).const_mul 2)
  rw [dist_self, mul_zero, add_zero] at hlim
  exact (hlim.eventually (ge_mem_nhds hε)).mono fun n hn u hu =>
    ((ge n).2 u hu).replace hm (ge n).1 hf1 hn

/-! ### Measurability

Existential quantification over candidate limiting lines here still gives a Borel set.
At each precision use eventual approximate witnesses from a dense sequence on the unit
sphere; a limit point then works at all precisions.
-/

private lemma line_iff {K : Set (V d)} (hk : IsCompact K)
    (hk1 : ∀ e ∈ K, ‖e‖ = 1) {S : Set K} (hS : Dense S)
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hlim : Tendsto δ atTop (𝓝 0))
    (hm : m.Pos) :
    (∃ e ∈ K, m.LineAt s x e) ↔
    ∀ n, ∃ e : S, ∀ᶠ t in (m.vf d).endFilter s x, CloseTo m (δ n) e.1.1 (q m s x t) := by
  have := isCompact_iff_compactSpace.mp hk
  have norm (e : K) : ‖e.1‖ = 1 := hk1 _ e.2
  constructor
  · rintro ⟨e, he', he, h⟩ n
    obtain ⟨f, hf, hd⟩ := hS.exists_dist_lt ⟨e, he'⟩ (show 0 < δ n / 4 by est [hδ n])
    change dist e f.1 < _ at hd
    exact ⟨⟨f, hf⟩, (h _ (half_pos (hδ n))).mono fun t ht =>
      CloseTo.replace ht hm he (norm f) (by est [hd])⟩
  · intro h
    choose e he using h
    obtain ⟨f, p, hp, hf⟩ := CompactSpace.tendsto_subseq (fun n => (e n).1)
    refine ⟨_, f.2, norm f, fun ε hε => ?_⟩
    have hlim' := (hlim.comp hp.tendsto_atTop).add
      ((hf.dist tendsto_const_nhds (b := f)).const_mul 2)
    rw [dist_self, mul_zero, add_zero] at hlim'
    obtain ⟨n, hn⟩ := (hlim'.eventually (ge_mem_nhds hε)).exists
    exact (he (p n)).mono fun t ht => ht.replace hm (norm _) (norm f) hn

private lemma closed_close (m : Mass ι) (ε : ℝ) (e : V d) :
    IsClosed {q | CloseTo m ε e q} := by
  unfold CloseTo
  rw [ofPred_forall]
  refine isClosed_iInter fun i => isClosed_le (Continuous.norm ?_)
    (continuous_const.mul continuous_diameter)
  have c := (continuous_apply i).sub (m.cm (d := d)).continuous
  have ce : Continuous (fun _ : Config ι d => e) := continuous_const
  exact c.sub ((c.inner (𝕜 := ℝ) ce).smul ce)

private lemma meas_ev (m : Mass ι) (s : Side) {P : Config ι d → Prop}
    (h : IsClosed {q | P q}) :
    MeasurableSet {x | ∀ᶠ t in (m.vf d).endFilter s x, P (q m s x t)} := by
  refine measurableSet_eventually_end (f := q m s) ((m.vf d).measurable_life s)
    (fun t => ((m.vf d).measurable_flow_const (s.time t)).fst) (fun x => ?_) h
  exact (m.end_cont s x).mono fun _ h => h.2

private lemma meas_line (hm : m.Pos) (s : Side) {K : Set (V d)}
    (hk : IsCompact K) (hk1 : ∀ e ∈ K, ‖e‖ = 1) :
    MeasurableSet {x | ∃ e ∈ K, m.LineAt s x e} := by
  obtain ⟨δ, _, hδ, hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨S, hs, hd⟩ := TopologicalSpace.exists_countable_dense K
  have := hs.to_subtype
  simp_rw [line_iff hk hk1 hd hδ hlim hm, ofPred_forall, ofPred_exists]
  exact MeasurableSet.iInter fun _ =>
    MeasurableSet.iUnion fun _ => meas_ev m s (closed_close m _ _)

private lemma sphere (e : V d) : e ∈ Metric.sphere (0 : V d) 1 ↔ ‖e‖ = 1 := by simp

public lemma measurableSet_hasLine (hm : m.Pos) (s : Side) :
    MeasurableSet {x : Phase ι d | m.HasLine s x} := by
  refine (meas_line hm s (isCompact_sphere (0 : V d) 1) (fun e => (sphere e).mp)).congr
    (Set.ext fun x => ?_)
  exact exists_congr fun e => and_iff_right_of_imp fun h => (sphere e).mpr h.1

private lemma meas_visits (m : Mass ι) (s : Side) (i j : ι) :
    MeasurableSet {x : Phase ι d | ∀ k : Stations i j, ∀ r : ℝ, 0 < r → ∀ R,
      ∃ᶠ t in (m.vf d).endFilter s x, CallsAt i j k r R (q m s x t)} := by
  have rat : MeasurableSet {x : Phase ι d | ∀ k : Stations i j,
      ∀ r : ℚ, 0 < (r : ℝ) → ∀ R : ℚ,
      ∃ᶠ t in (m.vf d).endFilter s x, CallsAt i j k r R (q m s x t)} := by
    simp only [ofPred_forall]
    refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun r =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun R => ?_
    have ho : IsOpen {q : Config ι d | CallsAt i j k r R q} := by
      have c (a b : ι) : Continuous (fun q : Config ι d => ‖q a - q b‖) :=
        ((continuous_apply a).sub (continuous_apply b)).norm
      simp only [CallsAt, ofPred_and, ofPred_forall]
      exact (isOpen_lt (c _ _) continuous_const).inter
        (isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite fun l' =>
          isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (c _ _))
    exact (meas_ev m s (P := fun q => ¬ CallsAt i j k r R q) ho.isClosed_compl).compl
  refine rat.congr (Set.ext fun _ => ⟨fun h k r hr R => ?_, fun h k r hr R => h k r hr R⟩)
  obtain ⟨p, hp, hp'⟩ := exists_rat_btwn hr
  obtain ⟨P, hP⟩ := exists_rat_gt R
  exact (h k p hp P).mono fun _ ht => ht.mono hp'.le hP.le

public theorem measurableSet_recedes (hm : m.Pos) (s : Side) (hε : ε < 1)
    (ij : ShrinkingPair ι) :
    MeasurableSet {x : Phase ι d | Recedes m s ε ij x} := by
  let F := (m.vf d).endFilter s
  let far (q : Config ι d) := ∀ i, diameter q ^ (1 - ε) ≤ ‖q i - m.cm q‖
  have mfar : MeasurableSet {x | ∀ᶠ t in F x, far (q m s x t)} := by
    refine meas_ev m s ?_
    unfold far
    rw [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le
      (continuous_diameter.rpow_const fun _ => .inr (sub_pos.mpr hε).le)
      (((continuous_apply i).sub m.cm.continuous).norm)
  let dist (q : Config ι d) := ‖q ij.1.1 - q ij.1.2‖
  have mpair : MeasurableSet {x | Tendsto (fun t => dist (q m s x t)) (F x) (𝓝 0)} := by
    have c : Continuous dist :=
      (show Continuous (fun q : Config ι d => q ij.1.1 - q ij.1.2) from
        Continuous.sub (continuous_apply _) (continuous_apply _)).norm
    simp only [Metric.nhds_basis_closedBall_inv_nat_succ.tendsto_right_iff, forall_true_left]
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun _ =>
      meas_ev m s (P := fun q => dist q ∈ Metric.closedBall 0 _) (Metric.isClosed_closedBall.preimage c)
  refine (mfar.inter (mpair.inter ((measurableSet_hasLine hm s).inter
    (meas_visits m s ij.1.1 ij.1.2)))).congr (Set.ext fun x => ?_)
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, fun h => ⟨h.far, h.pair, h.line, h.visits⟩⟩

/-- On the unit sphere, the orthogonal projector matrix. -/
@[expose] public def projector (e : V d) : Fin d → Fin d → ℝ :=
  fun i j => e i * e j

public lemma continuous_projector : Continuous (projector (d := d)) := by
  unfold projector; fun_prop

public lemma projector_neg (e : V d) : projector (-e) = projector e :=
  funext fun _ => funext fun _ => neg_mul_neg ..

open Classical in
/-- The limiting projective direction, extended by zero. (Use with at least two bodies.) -/
public noncomputable def _root_.OAI.MathematicalPhysics.NewtonianGravity.Mass.direction (m : Mass ι)
    (s : Side) (x : Phase ι d) :
    Fin d → Fin d → ℝ :=
  if h : x ∈ ordinary ∧ m.HasLine s x then projector h.2.choose else 0

variable [Nontrivial ι]

public lemma direction_eq (hx : x ∈ ordinary) (he : m.LineAt s x e) :
    m.direction s x = projector e := by
  have h : m.HasLine s x := ⟨e, he⟩
  rw [Mass.direction, dite_eq_left ⟨hx, h⟩]
  rcases lineAt_unique hx h.choose_spec he with h|h
  · rw [h]
  · rw [h, projector_neg]

public lemma measurable_direction (hm : m.Pos) (s : Side) :
    Measurable (m.direction (d := d) s) := by
  refine measurable_of_isClosed fun A hA => ?_
  let K := Metric.sphere (0 : V d) 1 ∩ projector ⁻¹' A
  have hk : IsCompact K :=
    (isCompact_sphere ..).inter_right (hA.preimage continuous_projector)
  have ml := meas_line hm s hk (fun e he => (sphere e).mp he.1)
  have mg := isOpen_ordinary.measurableSet.inter (measurableSet_hasLine (d := d) hm s)
  have mz : MeasurableSet {_x : Phase ι d | 0 ∈ A} := measurable_const hA.measurableSet
  refine ((mg.inter ml).union (mg.compl.inter mz)).congr (Set.ext fun x => ?_)
  change (((x ∈ ordinary ∧ m.HasLine s x) ∧ _) ∨
    (¬ (x ∈ ordinary ∧ m.HasLine s x) ∧ _)) ↔ m.direction s x ∈ A
  by_cases h : x ∈ ordinary ∧ m.HasLine s x
  · rw [and_iff_right h, or_iff_left (fun H => H.1 h)]
    constructor
    · rintro ⟨e, he, ge⟩
      rw [direction_eq h.1 ge]
      exact he.2
    · obtain ⟨e, ge⟩ := hasLine_iff.mp h.2
      rw [direction_eq h.1 ge]
      exact fun ha => ⟨e, ⟨(sphere e).mpr ge.1, ha⟩, ge⟩
  · rw [Mass.direction, dite_eq_right h, and_iff_right h, or_iff_right (fun H => h H.1)]
    rfl

end

end OAI.MathematicalPhysics.NewtonianGravity.One
