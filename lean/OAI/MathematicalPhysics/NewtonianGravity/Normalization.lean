module

public import OAI.MathematicalPhysics.NewtonianGravity.EndLawDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Four.Prescribed
public import OAI.MathematicalPhysics.NewtonianGravity.MainBasic
public import OAI.MathematicalPhysics.NewtonianGravity.RecedesOps
public import OAI.MathematicalPhysics.NewtonianGravity.One.Dilation
import Mathlib.MeasureTheory.Function.Floor
import OAI.MathematicalPhysics.NewtonianGravity.LevelLab
import OAI.MathematicalPhysics.NewtonianGravity.LevelInvariance
import OAI.MathematicalPhysics.NewtonianGravity.Transfer
import OAI.MathematicalPhysics.NewtonianGravity.Geometry
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Dynamics
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Symmetry

/-!
# Intrinsic coordinates and oracles

Geometric and computability-theoretic facts used in the laws at the ends.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Four

open Set

noncomputable section

variable {o p A B C : Oracle}

/-! ### Turing degrees -/

public lemma Comp.join (h : Comp o A) (i : Comp o B) : Comp o (ojoin A B) :=
  (ojoin_op.app h).app i

public lemma Comp.bits_iff {s : ℕ → Prop} :
    Comp o (bits s) ↔ Comp o (fun i => ans (s i)) := by
  refine ⟨fun h => ?_, fun h => by unfold bits; effective⟩
  have hc : Comp o (fun i => decide (bits s i = 1)) := by effective
  exact hc.congr fun i => by unfold bits; cases ans (s i) <;> rfl

public lemma SameDegree.symm (h : SameDegree o A B) : SameDegree o B A := And.symm h

public lemma SameDegree.trans (h : SameDegree o A B) (i : SameDegree o B C) :
    SameDegree o A C :=
  ⟨i.1.mono (Comp.ojoin_left.join h.1), h.2.mono (Comp.ojoin_left.join i.2)⟩

public lemma SameDegree.mono (h : SameDegree o A B) (hp : Comp p o) :
    SameDegree p A B :=
  ⟨h.1.mono ((hp.mono Comp.ojoin_left).join Comp.ojoin_right),
    h.2.mono ((hp.mono Comp.ojoin_left).join Comp.ojoin_right)⟩

public lemma Ce.mono (h : Ce o C) (hp : Comp p o) : Ce p C :=
  let ⟨s, hs, hd⟩ := h
  ⟨s, hs.mono hp, hd.mono hp⟩

public lemma Deg.mono {t : ℝ} (h : Deg o t C) (hp : Comp p o) : Deg p t C :=
  SameDegree.mono h hp

/-! #### Coding c.e. degrees by left-c.e. reals

We can use plain binary fractions here. Even at dyadic endpoints,
if we know the true bits are c.e. (as a set) the value lets us detect
a false bit via strict increase after setting the bit
(compact search: all extensions of the set having the bit give strictly
larger values).
-/

open Filter Topology

def valueOf (s : ℕ → Prop) := fraction (fun i => ans (s i))

lemma extension {s : ℕ → Prop} {t : ℕ → Bool}
    (hn : ¬ ∃ i, s i ∧ t i = false) : (fun i => ans (s i)) ≤ t := by
  push Not at hn
  exact fun i => Bool.le_iff_imp.mpr fun hi => by simpa using hn i ((ans_eq_true _).mp hi)

lemma valueOf_lower : Comp o (fun s => lower (valueOf s)) := by
  refine Comp.lower_tape Comp.comp_fraction strictMono_fraction.monotone ?_
  simp only [ans_eq_true]; effective

lemma bits_of_value {s : ℕ → Prop} (h : Comp o s) (hx : Comp o (realCode (valueOf s))) :
    Comp o (bits s) := by
  have hv := Comp.realCode_iff'.mp hx
  refine Comp.bits_iff.mpr (h.ans_of_both (Comp.of_iff (q := fun i =>
    ∀ t : ℕ → Bool, t i = true →
      valueOf s < fraction t ∨ ∃ j, s j ∧ t j = false) ?_ (by effective)))
  exact fun i => ⟨fun hi t ht => or_iff_not_imp_right.mpr fun hn =>
    strictMono_fraction ((extension hn).lt_of_ne (by rintro rfl; simp [hi] at ht)),
    fun h hi => by simpa [valueOf] using h (fun i => ans (s i)) ((ans_eq_true _).mpr hi)⟩

/-- A c.e. degree has a left-c.e. real representative. -/
public lemma Ce.real (h : Ce o C) :
    ∃ x ∈ Icc (0:ℝ) 1, Comp o (lower x) ∧ SameDegree o (realCode x) C := by
  obtain ⟨s, hs, hd⟩ := h
  refine ⟨valueOf s, fraction_mem _, valueOf_lower.app hs, SameDegree.trans ?_ hd⟩
  refine ⟨bits_of_value (hs.mono Comp.ojoin_left) Comp.ojoin_right, ?_⟩
  exact (Comp.comp_fraction.app (Comp.bits_iff.mp Comp.ojoin_right)).realCode_of_real

variable {x y : ℝ}

/-- A left-c.e. real has c.e. degree, using the lower cut as representative. -/
public lemma Deg.ce (hd : Deg o x C) (hx : Comp o (lower x)) : Ce o C := by
  obtain ⟨d, cd, sd⟩ := Comp.disc_surjection ℚ
  let s i := lower x (d i)
  refine ⟨s, hx.comp cd.lift, SameDegree.trans ?_ hd⟩
  constructor
  · -- decisions give both cuts
    have ca : Comp (ojoin o (bits s)) (fun i => ans (s i)) := Comp.bits_iff.mp Comp.ojoin_right
    have cn : Comp (ojoin o (bits s)) (fun i => ¬ s i) := by effective
    refine Comp.realCode_of_real (Comp.of_cuts' (hx.mono Comp.ojoin_left) ?_)
    exact Comp.of_iff (fun q => upper_iff_exists_not_lower.trans (sd.exists :
      _ ↔ ∃ i, d i < q ∧ ¬ s i)) (by effective)
  · -- value gives decisions (nonuniformly at rationals)
    have cx : Comp (ojoin o (realCode x)) x := Comp.realCode_iff'.mp Comp.ojoin_right
    have hn : Comp (ojoin o (realCode x)) (fun q => ¬ lower x q) := by
      by_cases hr : ∃ r : ℚ, x = r
      · obtain ⟨r, rfl⟩ := hr
        simp only [real_lower, Rat.cast_lt]
        effective
      · push Not at hr
        simp only [real_lower, not_lt, le_iff_lt_or_eq, hr, or_false]
        effective
    exact Comp.bits_iff.mpr
      (((hx.mono Comp.ojoin_left).ans_of_both hn).comp cd.lift)

/-! ### Solovay reductions -/

public lemma SolLE.mono (h : SolLE o x y) (hp : Comp p o) : SolLE p x y :=
  let ⟨k, f, cf, hf⟩ := h
  ⟨k, f, cf.mono hp, hf⟩

public lemma Sol.mono (h : Sol o x y) (hp : Comp p o) : Sol p x y :=
  ⟨h.1.mono hp, h.2.mono hp⟩

/-- Approximations with coordinated errors. -/
public lemma SolLE.approx (h : SolLE o x y) (hy : Comp o (lower y)) :
    ∃ (a b : ℕ → ℝ) (k : ℕ), Comp o a ∧ Comp o b ∧
      Tendsto a atTop (𝓝 x) ∧ Tendsto b atTop (𝓝 y) ∧ 0 < k ∧
      (∀ i, a i < x) ∧ (∀ i, x - a i ≤ k * (y - b i)) := by
  obtain ⟨q, cq, -, hq, tq⟩ := hy.approx_lower'
  obtain ⟨k, f, cf, hf⟩ := h
  let a i := (f ⟨q i, hq i⟩ : ℝ)
  have ha (i) : a i < x := (hf _).1
  have gap (i) : x - a i ≤ k * (y - q i) := (hf _).2
  have hk : (0 : ℝ) < k :=
    pos_of_mul_pos_left ((sub_pos.mpr (ha 0)).trans_le (gap 0))
      (sub_nonneg.mpr (hq 0).le)
  refine ⟨a, _, k, by unfold a; effective, by effective, ?_, tq, Nat.cast_pos.mp hk, ha, gap⟩
  have t := ((tq.const_sub y).const_mul (k:ℝ)).const_sub x
  rw [sub_self, mul_zero, sub_zero] at t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le t tendsto_const_nhds
    (fun i => sub_le_comm.mpr (gap i)) (fun i => (ha i).le)

public lemma SolLE.left (h : SolLE o x y) (hy : Comp o (lower y)) :
    Comp o (lower x) := by
  obtain ⟨a, _, _, ca, -, ta, -, -, ha, -⟩ := h.approx hy
  exact (Comp.lower_of_tendsto (s := fun _ => a) (f := fun _ => x)
    (by effective) (fun _ i => (ha i).le) (fun _ => ta)).app (Disc.comp ())

public lemma SolLE.comp (h : SolLE o x y) (hy : Comp o y) :
    Comp o x := by
  obtain ⟨a, b, k, ca, cb, -, tb, -, ha, hb⟩ := h.approx (by effective)
  refine (Comp.of_error (f := fun _ => x) (e := fun _ i => k * (y - b i))
    ca.const (by effective) ?_ ?_).app (Disc.comp ())
  · intro _ i
    rw [abs_of_pos (sub_pos.mpr (ha _))]
    exact hb i
  · intro _ ε hε
    have t := (tb.const_sub y).const_mul (k:ℝ)
    rw [sub_self, mul_zero] at t
    exact (t.eventually (gt_mem_nhds hε)).exists

lemma SolLE.code (h : SolLE o x y) : Comp (ojoin o (realCode y)) (realCode x) :=
  ((h.mono Comp.ojoin_left).comp (Comp.realCode_iff'.mp Comp.ojoin_right)).realCode_of_real

public lemma Sol.sameDegree (h : Sol o x y) : SameDegree o (realCode x) (realCode y) :=
  ⟨h.2.code, h.1.code⟩

/-! ### Measurability -/

variable {T : Type} [MeasurableSpace T]

/-- Measurability of "a program can solve the task," even for promise problems.
The task (which queries, which answers) and oracle vary measurably with a parameter. -/
lemma measurable_exists_solver {α β : Type} [Countable α] [Countable β]
    [Rep α] [Disc α] [Rep β] [Disc β]
    {A : T → Oracle} {P : T → α → Prop} {Q : T → α → β → Prop} (hA : Measurable A)
    (hP : ∀ i, Measurable (fun t => P t i))
    (hQ : ∀ i j, Measurable (fun t => Q t i j)) :
    Measurable (fun t => ∃ f : Subtype (P t) → β, Comp (A t) f ∧ ∀ i : Subtype (P t),
      Q t i (f i)) := by
  let : Based (α × β) := Based.ofDisc
  obtain ⟨e, ce, he⟩ := Comp.universal (α × β)
  have equivalence (t) :
      (∃ f : Subtype (P t) → β, Comp (A t) f ∧ ∀ i : Subtype (P t), Q t i (f i)) ↔
      ∃ n, ∀ i, P t i →
        (∃ j, e (A t) n (i, j)) ∧
        (∀ j, e (A t) n (i, j) → Q t i j) := by
    constructor
    · rintro ⟨f, cf, hf⟩
      have h : Comp (A t) (fun p : {p : α × β // P t p.1} =>
          f ⟨p.val.1, p.2⟩ = p.val.2) := by effective
      obtain ⟨u, cu, hu⟩ := h.extend
      obtain ⟨n, rfl⟩ := he (A t) _ cu
      refine ⟨n, fun i hi => ⟨⟨_, (hu ⟨(i, f ⟨i, hi⟩), hi⟩).mp rfl⟩, fun j hj => ?_⟩⟩
      have eq : f ⟨i, hi⟩ = j := (hu ⟨(i, j), hi⟩).mpr hj
      exact eq ▸ hf ⟨i, hi⟩
    · rintro ⟨n, hn⟩
      have h : Comp (A t) (fun (i : Subtype (P t)) j => e (A t) n (i, j)) := by effective
      obtain ⟨f, cf, hf⟩ := h.search (fun i => (hn i i.2).1)
      exact ⟨f, cf, fun i => (hn i i.2).2 _ (hf i)⟩
  simp only [equivalence]
  refine Measurable.exists (fun n => Measurable.forall fun i => (hP i).imp ?_)
  have hp (j) : Measurable (fun t => e (A t) n (i, j)) := by
    have h : Comp 0 (fun o => e o n (i, j)) := by effective
    exact (measurableSet_setOfPred.mp h.isOpen.measurableSet).comp hA
  exact (Measurable.exists hp).and (Measurable.forall fun j => (hp j).imp (hQ i j))

lemma measurable_solLE {A : T → Oracle} {f g : T → ℝ}
    (hA : Measurable A) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun t => SolLE (A t) (f t) (g t)) :=
  Measurable.exists fun k => measurable_exists_solver
    (P := fun t (i : ℚ) => i < g t)
    (Q := fun t i (j : ℚ) => j < f t ∧ f t - j ≤ k * (g t - i)) hA
    (fun _ => measurable_const.lt hg)
    (fun _ _ => (measurable_const.lt hf).and
      (measurableSet_setOfPred.mp (measurableSet_le (hf.sub_const _)
        (measurable_const.mul (hg.sub_const _)))))

public lemma measurableSet_sol :
    MeasurableSet {v : Oracle × ℝ × ℝ | Sol v.1 v.2.1 v.2.2} :=
  measurableSet_setOfPred.mpr ((measurable_solLE measurable_fst
    (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)).and
      (measurable_solLE measurable_fst
        (measurable_snd.comp measurable_snd) (measurable_fst.comp measurable_snd)))

lemma measurable_comp {A B : T → Oracle} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun t => Comp (A t) (B t)) := by
  have he (t) : Comp (A t) (B t) ↔ ∃ f : {i : ℕ // True} → ℕ,
      Comp (A t) f ∧ ∀ i, f i = B t i :=
    ⟨fun _ => ⟨_, by effective, fun _ => rfl⟩, fun ⟨f, cf, hf⟩ =>
      (show Comp (A t) (fun i => f ⟨i, trivial⟩) by effective).congr fun i => hf ⟨i, trivial⟩⟩
  simp only [he]
  exact measurable_exists_solver (Q := fun t i j => j = B t i) hA (fun _ => measurable_const)
    (fun i _ => measurable_const.eq ((measurable_pi_apply i).comp hB))

lemma measurable_realCode : Measurable realCode := by
  apply Measurable.of_eval
  intro k
  rcases k with _|_|k
  · exact (measurable_of_countable Int.toNat).comp Int.measurable_floor
  · exact (measurable_of_countable (fun z : ℤ => (-z).toNat)).comp Int.measurable_floor
  · unfold realCode binary
    let f (z : ℤ) := (decide (z % 2 = 1)).toNat
    exact (measurable_of_countable f).comp ((measurable_id.mul_const _).floor)

lemma measurable_ojoin {A B : T → Oracle} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun t => ojoin (A t) (B t)) :=
  (Comp.ojoin_op (o := 0)).uncurry.continuous.measurable.comp (hA.prodMk hB)

public lemma measurableSet_deg :
    MeasurableSet {v : Oracle × ℝ × Oracle | Deg v.1 v.2.1 v.2.2} := by
  have hm : Measurable (fun v : Oracle × ℝ × Oracle => realCode v.2.1) :=
    measurable_realCode.comp (measurable_fst.comp measurable_snd)
  exact measurableSet_setOfPred.mpr
    ((measurable_comp (measurable_ojoin measurable_fst hm)
      (measurable_snd.comp measurable_snd)).and
        (measurable_comp (measurable_ojoin measurable_fst
          (measurable_snd.comp measurable_snd)) hm))

/-! ### Launch oracle -/

variable {N d : ℕ} {z : Phase (Fin N) d}

public lemma Comp.launch_base : Comp (launchOracle B z) B := Comp.ojoin_left

@[local effective] public lemma comp_flatten :
    Comp o (@flattenConfig N d) := by
  change Comp o (fun (q : Config (Fin N) d) (k : Fin (N*d)) =>
    (WithLp.ofLp (q (finProdFinEquiv.symm k).1) : Fin d → ℝ) (finProdFinEquiv.symm k).2)
  effective

lemma comp_unflatten {q : Config (Fin N) d} (h : Comp o (massOracle (flattenConfig q))) :
    Comp o q := by
  let f := flattenConfig q
  have cf : Comp o f := Comp.massOracle_iff.mp h
  have eq : q = fun i => WithLp.toLp 2 (fun j => f (finProdFinEquiv (i,j))) := by
    ext i j
    simp [f, flattenConfig]
  rw [eq]
  effective

public lemma Comp.launch_state : Comp (launchOracle B z) z := by
  have : Comp (launchOracle B z)
      (ojoin (massOracle (flattenConfig z.1)) (massOracle (flattenConfig z.2))) :=
    Comp.ojoin_right
  exact Comp.pair (comp_unflatten (Comp.ojoin_left.mono this))
    (comp_unflatten (Comp.ojoin_right.mono this))

public lemma Comp.launchOracle_iff : Comp o (launchOracle B z) ↔ Comp o B ∧ Comp o z :=
  ⟨fun h => ⟨Comp.launch_base.mono h, Comp.launch_state.mono h⟩,
   fun ⟨hb, hz⟩ => hb.join (Comp.join (Comp.massOracle_iff.mpr (by effective))
     (Comp.massOracle_iff.mpr (by effective)))⟩

lemma measurable_massOracle : Measurable (@massOracle N) := by
  apply Measurable.of_eval
  intro k
  unfold massOracle
  split
  · exact (measurable_pi_apply _).comp (measurable_realCode.comp (measurable_pi_apply _))
  · exact measurable_const

public lemma measurable_launchOracle (B : Oracle) :
    Measurable (launchOracle (N := N) (d := d) B) := by
  have mq := measurable_massOracle.comp
    (comp_flatten (o := 0) (N := N) (d := d)).continuous.measurable
  exact measurable_ojoin measurable_const
    (measurable_ojoin (mq.comp measurable_fst) (mq.comp measurable_snd))

end
end OAI.MathematicalPhysics.NewtonianGravity.Four

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

open Set Filter MeasureTheory
open scoped ENNReal Topology

variable {d n : ℕ}

namespace Level

private lemma energyFactor_pos (E : ℝ) : 0 < energyFactor E := by
  unfold energyFactor
  split
  · exact one_pos
  · exact Real.sqrt_pos.mpr (abs_pos.mpr ‹_›)

lemma factor_pos (l : Level d) : 0 < l.factor := by
  cases l with
  | energy E => exact energyFactor_pos E
  | joint E J =>
    rw [factor]
    split
    · exact energyFactor_pos E
    · exact inv_pos.mpr (lt_of_le_of_ne' (norm_nonneg _) ‹_›)
  | _ => exact one_pos

private lemma energy_scaled (E : ℝ) : E / energyFactor E ^ 2 = Real.sign E := by
  unfold energyFactor
  split
  · subst E; simp
  · rw [Real.sq_sqrt (abs_nonneg _)]
    rcases lt_or_gt_of_ne ‹E ≠ 0› with h | h
    · rw [Real.sign_of_neg h, abs_of_neg h, div_neg, div_self h.ne]
    · rw [Real.sign_of_pos h, abs_of_pos h, div_self h.ne']

private lemma norm_north (hd : d = 2 ∨ d = 3) : ‖north d‖ = 1 := by
  let i : Fin (bivDim d) := ⟨bivDim d - 1, by rcases hd with rfl | rfl <;> decide⟩
  have he : i.val + 1 = bivDim d := by dsimp [i]; rcases hd with rfl | rfl <;> rfl
  have eq : north d = EuclideanSpace.single i 1 := by
    ext j
    simp [north, Fin.ext_iff, ← he]
  rw [eq]; simp

lemma exists_normal_joint (hd : d = 2 ∨ d = 3) (E : ℝ) (J : Biv d) :
    ∃ e j, (joint E J).normal = .joint e j ∧ e * ‖j‖ ^ 2 = E * ‖J‖ ^ 2 := by
  rw [normal]
  split
  · exact ⟨_, _, rfl, by simp [‹‖J‖ = 0›]⟩
  · exact ⟨_, _, rfl, by rw [norm_north hd, one_pow, mul_one]⟩

lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.Four.Normalization.nonempty (hd : d = 2 ∨ d = 3)
    (l : Level d) :
    Nonempty (Four.Normalization l) := by
  cases l with
  | centered => exact ⟨⟨1, fun _ => rfl, fun _ => rfl⟩⟩
  | energy E => exact ⟨⟨1, fun _ => rfl, fun _ => congrArg energy (energy_scaled E)⟩⟩
  | joint E J =>
    by_cases h : ‖J‖ = 0
    · refine ⟨⟨1, fun _ => rfl, fun _ => ?_⟩⟩
      rw [factor, scale, rotate, normal, ite_eq_left h, ite_eq_left h, norm_eq_zero.mp h,
        energy_scaled, smul_zero, map_zero]
    have hx : ‖‖J‖⁻¹ • J‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ h]
    obtain ⟨L, hL, w⟩ := exists_orth_wedgeMap hd hx (norm_north hd)
    let f : V d →ₗᵢ[ℝ] V d := ⟨L.toLinearMap, hL⟩
    let R : V d ≃ₗᵢ[ℝ] V d := .ofSurjective f
      ((LinearMap.injective_iff_surjective (f := f.toLinearMap)).mp f.injective)
    refine ⟨⟨R, fun h => by rcases h with h | h <;> contradiction, fun _ => ?_⟩⟩
    rw [factor, scale, rotate, normal, ite_eq_right h, ite_eq_right h, inv_pow, div_inv_eq_mul]
    exact congrArg _ w
  | _ => exact ⟨⟨1, fun _ => rfl, fun h => (h rfl).elim⟩⟩

end Level

open OAI.MathematicalPhysics.NewtonianGravity.One One.Dilation

/-! ### Dynamics of normalized launches -/

local notation "L(" R ")" =>
  ContinuousLinearEquiv.toContinuousLinearMap (LinearIsometryEquiv.toContinuousLinearEquiv R)

namespace Mass

variable (R : V d ≃ₗᵢ[ℝ] V d) (m : Mass (Fin n)) (s : Side) (x : Phase (Fin n) d)

-- We need reflections too (cf. `normal_rotatePhase`).
private lemma mean_rotate {v : Config (Fin n) d}
    (h : Tendsto (fun t => t⁻¹ • ((m.vf d).flow (s.time t) x).1) atTop (𝓝 v)) :
    Tendsto (fun t => t⁻¹ • ((m.vf d).flow (s.time t) (rotatePhase L(R) x)).1)
      atTop (𝓝 (rotateConfig L(R) v)) := by
  refine (((rotateConfig L(R)).continuous.tendsto v).comp h).congr fun t => ?_
  rw [m.flow_rotatePhase (R := L(R)) R.norm_map, rotatePhase_fst, Function.comp_apply, map_smul]

lemma sameEnd_rotate : m.SameEnd s (rotatePhase L(R) x) s x := by
  have hr : ∀ v, ‖L(R) v‖ = ‖v‖ := R.norm_map
  have hmem := rotatePhase_mem hr (z := x)
  have life := m.life_rotatePhase hr s x
  have D (t : ℝ) : diameter ((m.vf d).flow t (rotatePhase L(R) x)).1 =
      diameter ((m.vf d).flow t x).1 := by
    rw [m.flow_rotatePhase hr, rotatePhase_fst, diameter_rotateConfig hr]
  refine ⟨life, funext (fun t => D _), ?_, ?_, ?_⟩
  · rw [Normal, Normal, hmem, life]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    have e : L(R.symm) * L(R) = 1 := ContinuousLinearMap.ext fun _ => R.symm_apply_apply _
    constructor
    · rintro ⟨v, h⟩
      have := mean_rotate R.symm m s _ h
      rw [rotatePhase_rotatePhase, e, rotatePhase_one] at this
      exact ⟨_, this⟩
    · rintro ⟨v, h⟩
      exact ⟨_, mean_rotate R m s x h⟩
  · simp only [Super, hmem, life, D]
  · simp only [Explosive, VF.endFilter, hmem, life, D]

lemma sameEnd_central : m.SameEnd s (m.centralPhase x) s x := by
  rw [m.centralPhase_eq]
  exact m.sameEnd_galilean ..

end Mass

namespace Four.Normalization

variable {l : Level d} (N : Normalization l) (m : Mass (Fin n)) (s : Side)
    (x : Phase (Fin n) d)

lemma measurable_state : Measurable (N.state m) :=
  (rotatePhase _).continuous.measurable.comp
    ((similarity _).continuous.measurable.comp m.centralPhase.continuous.measurable)

lemma life_state : (m.vf d).life s (N.state m x) =
    ENNReal.ofReal (l.factor ^ 3) * (m.vf d).life s x := by
  rw [state, (m.sameEnd_rotate N.R s _).life, m.life_similarity l.factor_pos,
    (m.sameEnd_central s x).life]

lemma normal_state : m.Normal s (N.state m x) ↔ m.Normal s x := by
  rw [state, (m.sameEnd_rotate N.R s _).normal, Mass.normal_similarity l.factor_pos,
    (m.sameEnd_central s x).normal]

lemma super_state : m.Super s (N.state m x) ↔ m.Super s x := by
  rw [state, (m.sameEnd_rotate N.R s _).super, Mass.super_similarity l.factor_pos,
    (m.sameEnd_central s x).super]

lemma explosive_state : m.Explosive s (N.state m x) ↔ m.Explosive s x := by
  rw [state, (m.sameEnd_rotate N.R s _).explosive, Mass.explosive_similarity l.factor_pos,
    (m.sameEnd_central s x).explosive]

lemma rescaled_state : Rescaled m s (N.state m x) x := by
  have he := m.sameEnd_rotate N.R s (similarity l.factor (m.centralPhase x))
  have hc := m.sameEnd_central s x
  rw [state, Rescaled, he.endDiam, he.endScale, VF.endFilter, he.life,
    ← hc.endDiam, ← hc.endScale]
  rw [VF.endFilter, ← hc.life]
  exact rescaled_similarity l.factor_pos

lemma has_state {k : Kind} : k.Has m s (N.state m x) ↔ k.Has m s x := by
  cases k
  · exact N.explosive_state ..
  · exact N.super_state ..

lemma powers_state {k : Kind} {u v : EReal} :
    k.Powers u v m s (N.state m x) ↔ k.Powers u v m s x := by
  rw [Kind.Powers, Kind.Powers, has_state]
  refine and_congr_right fun h => ?_
  obtain ⟨hl, hu⟩ := (N.rescaled_state m s x).powers h.anomalous
  rw [hl, hu]

lemma hasLine_state {m : Mass (Fin n)} (hm : m.Pos) (s : Side) (x : Phase (Fin n) d) :
    m.HasLine s (N.state m x) ↔ m.HasLine s x := by
  rw [state, hasLine_rotatePhase, hasLine_similarity l.factor_pos, m.centralPhase_eq,
    hasLine_galilean hm]

/-! ### Transferring events -/

lemma state_lab (hl : l.isLab) : N.state m = m.centralPhase := by
  have h : l.factor = 1 := by cases l <;> first | rfl | contradiction
  funext x
  rw [state, h, similarity_one, N.axes (.inl hl)]
  rfl

private lemma normal_lab (hl : l.isLab) : l.normal = .centered := by
  cases l <;> first | rfl | contradiction

private lemma centered_normal (l : Level d) : ¬ l.normal.isLab := by
  cases l with
  | joint => rw [Level.normal]; split <;> intro h <;> contradiction
  | _ => intro h; contradiction

variable {m}

private lemma ae_center (h : Setup m d) (hl : ¬ l.isLab) :
    ∀ᵐ x ∂m.vol l, m.centralPhase x = x := by
  have := h.nontrivial
  refine (m.ae_mem_locus l).mono fun z hz => h.pos.centralPhase_of_com_zero ?_
  cases l with
  | centered => exact (h.pos.mem_locus_centered.mp hz).2
  | energy => exact (h.pos.mem_locus_energy.mp hz).2.1
  | joint => exact (m.mem_locus_joint.mp hz).2.1
  | _ => exact (hl rfl).elim

private lemma vol_center (h : Setup m d) (hl : ¬ l.isLab) (s : Set (Phase (Fin n) d)) :
    m.vol l (m.centralPhase ⁻¹' s) = m.vol l s :=
  measure_congr ((ae_center h hl).mono fun x hx =>
    propext (show m.centralPhase x ∈ s ↔ x ∈ s by rw [hx]))

/-- On a centered level, event volumes before and after normalization
are proportional by a finite positive factor. -/
lemma vol_state (h : Setup m d) (hl : ¬ l.isLab) :
    ∃ c : ℝ, 0 < c ∧ ∀ s, m.vol l.normal s =
      ENNReal.ofReal c * m.vol l (N.state m ⁻¹' s) := by
  have hs := m.transform_similarity l l.factor_pos
  have hr := m.transform_rotate (l.scale l.factor) (R := L(N.R)) N.R.norm_map
  rw [N.level hl] at hr
  refine ⟨_, hs.pos, fun s => ?_⟩
  let t := rotatePhase L(N.R) ⁻¹' s
  change _ = _ * m.vol l (m.centralPhase ⁻¹' similarity l.factor ⁻¹' t)
  rw [vol_center h hl, ← hs.vol_image, image_preimage_eq _ hs.bijective.2]
  simpa only [t, image_preimage_eq _ hr.bijective.2, ENNReal.ofReal_one, one_mul]
    using hr.vol_image t

lemma map_state_ac (h : Setup m d) :
    (m.vol l).map (N.state m) ≪ m.vol l.normal := by
  by_cases hl : l.isLab
  · have := h.nontrivial
    rw [N.state_lab m hl, h.pos.map_central_lab h.dim l hl, normal_lab hl]
    exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left _
  · obtain ⟨c, hc, e⟩ := N.vol_state h hl
    refine Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_
    rw [e] at hs0
    rw [Measure.map_apply (N.measurable_state m) hs]
    exact (mul_eq_zero.mp hs0).resolve_left (ENNReal.ofReal_pos.mpr hc).ne'

variable {S : Set (Phase (Fin n) d)}

/-- To realize an event of normalized data in infinite volume, it suffices
to realize the event in infinite volume at each centered joint (for a
centered joint level, just at its normalization). -/
lemma vol_state_top (h : Setup m d) (hs : MeasurableSet S)
    (high : ∀ E J, (∀ E' J', l.normal = .joint E' J' → E = E' ∧ J = J') →
      m.vol (.joint E J) S = ∞) :
    m.vol l (N.state m ⁻¹' S) = ∞ := by
  have := h.nontrivial
  have hall (hn : ¬∃ E J, l.normal = .joint E J) (l' : Level d) :
      m.vol l' (m.centralPhase ⁻¹' S) = ∞ := by
    refine h.pos.vol_eq_top h.dim l' (m.centralPhase.continuous.measurable hs)
      (fun w z _ => ?_) fun E J => ?_
    · simp only [mem_preimage, h.pos.centralPhase_galilean]
    · rw [vol_center h (by simp [Level.isLab])]
      exact high E J (fun _ _ he => (hn ⟨_, _, he⟩).elim)
  by_cases hl : l.isLab
  · rw [N.state_lab m hl]
    exact hall (by rw [normal_lab hl]; simp) l
  have hi : m.vol l.normal S = ∞ := by
    by_cases hn : ∃ E J, l.normal = .joint E J
    · obtain ⟨E, J, e⟩ := hn
      rw [e]
      exact high E J (fun _ _ eq => Level.joint.inj (e.symm.trans eq))
    · rw [← vol_center h (centered_normal l)]
      exact hall hn _
  obtain ⟨_, _, e⟩ := N.vol_state h hl
  rw [e] at hi
  by_contra hn
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hn hi

end Four.Normalization

namespace Four

/-- Testing whether an invariant event has positive volume. On a lab joint
this discards prescribed angular momentum; we also reduce prescribed energy to
its sign. -/
lemma vol_pos_alt {m : Mass (Fin n)} (h : Setup m d) (l : Level d)
    {S : Set (Phase (Fin n) d)} (hs : MeasurableSet S)
    (inv : ∀ y x, (∀ s, Rescaled m s y x ∧
      (m.Explosive s y ↔ m.Explosive s x) ∧ (m.Super s y ↔ m.Super s x)) →
      (y ∈ S ↔ x ∈ S)) :
    0 < m.vol l S ↔ 0 < m.vol l.alt S := by
  obtain ⟨N⟩ := Normalization.nonempty h.dim l
  have hi : N.state m ⁻¹' S = S := Set.ext fun x => inv _ x fun s =>
    ⟨N.rescaled_state m s x, N.explosive_state m s x, N.super_state m s x⟩
  by_cases hl : ¬ l.isLab
  · obtain ⟨c, hc, e⟩ := N.vol_state h hl
    have he : l.alt = l.normal := by cases l <;> first | rfl | exact (hl rfl).elim
    rw [he, e, hi, ENNReal.mul_pos_iff, and_iff_right (ENNReal.ofReal_pos.mpr hc)]
  have hl := not_not.mp hl
  rw [N.state_lab m hl] at hi
  have E (E : ℝ) :
      0 < m.vol (.labEnergy E) S ↔ 0 < m.vol (.labEnergy (Real.sign E)) S := by
    have hp := Level.energyFactor_pos E
    have hi : similarity (Level.energyFactor E) ⁻¹' S = S :=
      Set.ext fun x => inv _ x fun _ =>
        ⟨rescaled_similarity hp, Mass.explosive_similarity hp, Mass.super_similarity hp⟩
    have e := (m.transform_similarity (.labEnergy E) hp).vol_preimage_null S
    rw [hi, Level.scale, Level.energy_scaled] at e
    simpa only [← not_le, nonpos_iff_eq_zero] using not_congr e
  cases l with
  | lab => exact .rfl
  | labEnergy _ => exact E _
  | labJoint e j =>
    have := h.nontrivial
    have eq : (m.vol (.labJoint e j)).map m.centralPhase =
        (m.vol (.labEnergy e)).map m.centralPhase := by
      rw [h.pos.map_central_lab h.dim _ hl,
        h.pos.map_central_lab h.dim (.labEnergy e) rfl]
      rfl
    have eq' := congr($(eq) S)
    rw [Measure.map_apply m.centralPhase.continuous.measurable hs,
      Measure.map_apply m.centralPhase.continuous.measurable hs, hi] at eq'
    rw [eq']
    exact E _
  | _ => contradiction

/-! ### Intrinsic oracle -/

variable (m : Mass (Fin n))

lemma volumeOracle_normal (hd : d = 2 ∨ d = 3) (l : Level d) :
    volumeOracle m l.normal = volumeOracle m l := by
  cases l with
  | joint E J =>
    obtain ⟨_, _, e, h⟩ := Level.exists_normal_joint hd E J
    rw [e, volumeOracle, volumeOracle, h]
  | _ => rfl

lemma volumeOracle_alt (hd : d = 2 ∨ d = 3) (l : Level d) :
    volumeOracle m l.alt = volumeOracle m l := by
  cases l with
  | joint E J => exact volumeOracle_normal m hd (.joint E J)
  | _ => rfl

private lemma comp_sign (o : Oracle) (E : ℝ) : Comp o (Real.sign E) := by
  rcases lt_trichotomy E 0 with h | h | h
  · rw [Real.sign_of_neg h]; effective
  · rw [h, Real.sign_zero]; effective
  · rw [Real.sign_of_pos h]; effective

private lemma comp_center (o : Oracle) : Comp o (Level.centered (d := d)).value := by
  show Comp o (0 : V d × V d)
  effective

private lemma comp_joint {o : Oracle} {E : ℝ} {J : Biv d}
    (h : Comp o E) (h' : Comp o J) : Comp o (Level.joint E J).value := by
  show Comp o ((0 : V d × V d), E, J)
  effective

lemma comp_normal_value (l : Level d) : Comp (volumeOracle m l) l.normal.value := by
  cases l with
  | energy E =>
    let o := volumeOracle m (.energy (d := d) E)
    have := comp_sign o E
    show Comp o ((0 : V d × V d), Real.sign E)
    effective
  | joint E J =>
    rw [Level.normal]
    by_cases h : ‖J‖ = 0
    · rw [ite_eq_left h]
      apply comp_joint (comp_sign ..)
      effective
    · rw [ite_eq_right h]
      apply comp_joint (Comp.volumeOracle_Z ..)
      unfold Level.north
      effective
  | _ => exact comp_center _

lemma comp_alt_value (l : Level d) : Comp (volumeOracle m l) l.alt.value := by
  by_cases hl : ¬ l.isLab
  · rw [show l.alt = l.normal from by cases l <;> first | rfl | exact (hl rfl).elim]
    exact comp_normal_value ..
  have := not_not.mp hl
  cases l with
  | labEnergy E => exact comp_sign _ E
  | labJoint E _ => exact comp_sign _ E
  | lab =>
    show Comp (volumeOracle m (.lab (d := d))) (0 : Fin 0 → ℝ)
    effective
  | _ => contradiction

end Four

end OAI.MathematicalPhysics.NewtonianGravity
