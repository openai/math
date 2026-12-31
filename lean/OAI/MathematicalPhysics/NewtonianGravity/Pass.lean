module

public import OAI.MathematicalPhysics.NewtonianGravity.PassDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Mass.Defs
public import OAI.MathematicalPhysics.NewtonianGravity.Mass.NBodyDefs
public import OAI.MathematicalPhysics.NewtonianGravity.RegSys.RegNCDefs
public import OAI.MathematicalPhysics.NewtonianGravity.FastCoord

import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.RegSys.FlowPhys
import OAI.MathematicalPhysics.NewtonianGravity.JacobiBasic
import OAI.MathematicalPhysics.NewtonianGravity.RegSys.RegMap
import OAI.MathematicalPhysics.NewtonianGravity.Geometry
import OAI.MathematicalPhysics.NewtonianGravity.NBodyNC
import OAI.MathematicalPhysics.NewtonianGravity.NC.Elementary
import OAI.MathematicalPhysics.NewtonianGravity.NC.Symplectic
import OAI.MathematicalPhysics.NewtonianGravity.Mass.NBody

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

open Filter Set Symp
open scoped Topology RealInnerProductSpace FastNormed FastBox FastBoxCLM FastCoord

variable {ι : Type} [Fintype ι] {d : ℕ}

namespace LabelPair

/-- Canonical ordering of two different labels. -/
def of (i j : ι) (h : i ≠ j) : LabelPair ι :=
  if hl : Fintype.equivFin ι i < Fintype.equivFin ι j then ⟨(i, j), hl⟩
  else ⟨(j, i), (lt_or_gt_of_ne ((Fintype.equivFin ι).injective.ne h)).resolve_left hl⟩

lemma of_spec (i j : ι) (h : i ≠ j) :
    ((of i j h).left = i ∧ (of i j h).right = j) ∨
    ((of i j h).left = j ∧ (of i j h).right = i) := by
  unfold of
  split
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩

lemma sum {G : Type*} [AddCommMonoid G] (f : ι → ι → G) (hf : ∀ i, f i i = 0) :
    ∑ i, ∑ j, f i j = ∑ p : LabelPair ι, (f p.left p.right + f p.right p.left) := by
  let e := Fintype.equivFin ι
  have half (g : ι → ι → G) :
      ∑ p : LabelPair ι, g p.left p.right =
        ∑ i, ∑ j, if e i < e j then g i j else 0 := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    symm
    exact Finset.sum_subtype (p := fun x : ι × ι => e x.1 < e x.2) _
      (by simp) (fun x => g x.1 x.2)
  rw [Finset.sum_add_distrib, half f, half (fun i j => f j i)]
  conv_rhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy (e i) (e j) with h|h|h
  · rw [ite_eq_left h, ite_eq_right h.not_gt, add_zero]
  · cases e.injective h
    simp [hf]
  · rw [ite_eq_right h.not_gt, ite_eq_left h, zero_add]

end LabelPair

namespace Mass

namespace Pos

variable {m : Mass ι} (hm : m.Pos)
include hm

lemma reg_valid (d : ℕ) : (m.reg d).Valid := by
  have hs := hm.isSymp d
  refine ⟨hs.inverse_skew, fun p => p.mode.readPair_writePair hm,
    ?_, ?_, ?_, isOpen_univ, fun _ _ _ _ => mem_univ _, ?_, ?_⟩
  · intro p x
    exact hs.inverse_eq_iff.mpr (ContinuousLinearMap.ext <| p.mode.symp_writePair m x)
  · intro p q v
    change p.mode.read m (q.mode.write m 0) = 0
    rw [map_zero, map_zero]
  · intro p
    exact mul_pos (mul_pos (hm _) (hm _)) (Real.sqrt_pos_of_pos (p.mode.red_pos hm))
  · intro z _
    exact (m.contDiff_K.comp contDiff_snd).contDiffAt.analyticAt
  · intro p z v _
    change m.K (z.2 + p.mode.write m v) =
      m.K z.2 + ⟪p.mode.read m z.2, v⟫ + ‖v‖ ^ 2 / 2
    simp only [K, inertia, map_add, add_apply]
    rw [Mode.pairing_write_right, Mode.pairing_write_left, Mode.pairing_write_right,
      Mode.read_write _ hm, real_inner_self_eq_norm_sq, real_inner_comm v]
    ring

lemma reg_compatible (d : ℕ) : (m.reg d).Compatible (m.symp d) := ⟨hm.isSymp d, rfl⟩

lemma reg_q (p : LabelPair ι) (z : Phase ι d) :
    (m.reg d).q p z = √(p.mode.red m) • (z.1 p.right - z.1 p.left) :=
  Mode.read_pair hm _ _ p.ne _

lemma reg_q_ne_zero (p : LabelPair ι) (z : Phase ι d) :
    (m.reg d).q p z ≠ 0 ↔ z.1 p.left ≠ z.1 p.right := by
  rw [hm.reg_q, smul_ne_zero_iff,
    and_iff_right (Real.sqrt_pos_of_pos (p.mode.red_pos hm)).ne', sub_ne_zero]
  exact ne_comm

lemma reg_ordinary (d : ℕ) : (m.reg d).ordinary = ordinary := by
  ext x
  change (_ ∧ _) ↔ x.1 ∈ regularConfig
  simp only [hm.reg_q_ne_zero, mem_regularConfig]
  refine ⟨fun hx i j hij => ?_, fun hx => ⟨mem_univ _, fun p => hx p.ne⟩⟩
  have h := hx.2 (LabelPair.of i j hij)
  rcases LabelPair.of_spec i j hij with ⟨a, b⟩|⟨a, b⟩ <;> rw [a, b] at h
  · exact h
  · exact h.symm

lemma reg_H (d : ℕ) : (m.reg d).H = m.H := by
  funext x
  unfold RegSys.H H U
  refine congrArg (m.K x.2 - ·) ?_
  rw [LabelPair.sum _ (by simp), Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hp := Real.sqrt_pos_of_pos (p.mode.red_pos hm)
  change m p.left * m p.right * √(p.mode.red m) / _ = _
  rw [hm.reg_q, norm_smul_of_nonneg hp.le, mul_comm _ √(_), mul_div_mul_left _ _ hp.ne',
    norm_sub_rev (x.1 p.left), mul_comm (m p.right), add_self_div_two]

lemma reg_vec {x : Phase ι d} (hx : x ∈ ordinary) :
    (m.reg d).vec x = (m.vf d).vec x := by
  rw [RegSys.vec, hm.reg_H, (m.hasFDerivAt_H hx).fderiv]
  exact (hm.isSymp d).inverse_apply _

end Pos

open NC in
lemma reg_ncFamilyOn (ι : Type) [Fintype ι] (d : ℕ) :
    RegSys.NCFamilyOn (fun m : Mass ι => m.reg d) {m | m.Pos} := by
  refine ⟨isOpen_pos, fun _ hm => Pos.reg_valid hm d,
    fun _ hm p => p.mode.ncAt_readPair hm d,
    fun _ hm p => p.mode.ncAt_writePair hm d, ?_, ?_, ?_, ?_⟩
  · intro m hm p
    exact ((NCAt.id.apply p.left).mul (NCAt.id.apply p.right)).mul
      ((p.mode.ncAt_red hm).sqrt (p.mode.red_pos hm).ne')
  · intro m hm
    exact NCAt.id.mass_pairing.ofPairing.inverse (Pos.isSymp hm d).isInvertible
  · exact isOpen_pos.prod isOpen_univ
  · exact fun _ _ _ _ => NCAt.id.fst.mass_K NCAt.id.snd.snd

lemma reg_familyOn (ι : Type) [Fintype ι] (d : ℕ) :
    RegSys.FamilyOn (fun m : Mass ι => m.reg d) {m | m.Pos} :=
  (reg_ncFamilyOn ι d).familyOn

variable {m : Mass ι} {x y z : Phase ι d} {t u : ℝ}

namespace Pass

lemma passOrd (hp : m.Pass t x y) : (m.reg d).PassOrd x y t := hp

lemma left_mem (hp : m.Pass t x y) (hm : m.Pos) : x ∈ ordinary := by
  rw [← hm.reg_ordinary]
  exact hp.passOrd.left_mem

lemma right_mem (hp : m.Pass t x y) (hm : m.Pos) : y ∈ ordinary := by
  rw [← hm.reg_ordinary]
  exact hp.passOrd.right_mem

lemma refl (hm : m.Pos) (hx : x ∈ ordinary) : m.Pass 0 x x := by
  rw [← hm.reg_ordinary] at hx
  exact RegSys.PassOrd.refl hx

lemma symm (hp : m.Pass t x y) (hm : m.Pos) : m.Pass (-t) y x :=
  hp.passOrd.symm (hm.reg_valid d)

lemma trans (hp : m.Pass t x y) (hq : m.Pass u y z) (hm : m.Pos) :
    m.Pass (t + u) x z :=
  hp.passOrd.trans hq (hm.reg_valid d)

lemma unique (hp : m.Pass t x y) (hq : m.Pass t x z) (hm : m.Pos) : y = z :=
  hp.passOrd.unique hq (hm.reg_valid d)

lemma energy (hp : m.Pass t x y) (hm : m.Pos) : m.H y = m.H x := by
  rw [← hm.reg_H]
  exact hp.passOrd.energy (hm.reg_valid d)

/-! ### Conserved quantities

Angular momentum and uniform motion of the center. The expression in physical variables
is invariant under chart changes; hence these observables extend continuously across
contacts. Along ordinary trajectories the derivative vanishes (for the center,
after accounting for free motion). -/

lemma angular (hp : m.Pass t x y) (hm : m.Pos) : m.J y = m.J x := by
  let R := m.reg d
  have hR : R.Valid := hm.reg_valid d
  rw [← RegSys.phys_ofOrd hp.passOrd.right_mem, ← RegSys.phys_ofOrd hp.passOrd.left_mem]
  refine hp.passOrd.pass.invariant hR ?_ (m.contDiff_J.differentiable one_ne_zero) ?_
  · intro i z
    let w := R.rest i z
    have hw := hR.proj_rest i z
    have hw₁ : i.mode.read m w.1 = 0 := congrArg Prod.fst hw
    have hw₂ : i.mode.read m w.2 = 0 := congrArg Prod.snd hw
    have eq u : m.J (R.put i z u) = m.J w + wedge u.1 u.2 := by
      change m.form wedge (w.1 + i.mode.write m u.1) (w.2 + i.mode.write m u.2) = _
      simp only [map_add, add_apply]
      rw [Mode.form_write_right, Mode.form_write_left, Mode.form_write_left,
        Mode.read_write _ hm, hw₁, hw₂, map_zero, map_zero, zero_apply, add_zero, zero_add]
      rfl
    rw [RegSys.invert, eq, RegSys.wedge_invert, ← eq, RegSys.put_proj]
  · intro z hz
    rw [hm.reg_ordinary] at hz
    rw [hm.reg_vec hz, fderiv_J_vec]

lemma com (hp : m.Pass t x y) (hm : m.Pos) :
    m.com y = ((m.com x).1 + t • (m.com x).2, (m.com x).2) := by
  let R := m.reg d
  have hR : R.Valid := hm.reg_valid d
  obtain ⟨f, ha, hl, hr⟩ := hp.passOrd.pass
  let g s := m.com (R.phys (f s))
  have hc : ContinuousOn g (uIcc 0 t) := by
    refine ha.continuousOn_phys hR ?_ m.com.continuous.continuousOn
    intro i z v
    rw [map_add, show m.com ((m.reg d).inj i (0, v)) = 0 from i.mode.com_writePair hm _, add_zero]
  have hg₀ : g 0 = m.com x := by unfold g R; rw [hl, RegSys.phys_ofOrd hp.passOrd.left_mem]
  have hgt : g t = m.com y := by unfold g R; rw [hr, RegSys.phys_ofOrd hp.passOrd.right_mem]

  let D := (ContinuousLinearMap.snd ℝ (V d) (V d)).prod (0 : _ →L[ℝ] V d)
  let k s := g s + (t - s) • D (g s)
  have eq : k t = k 0 := by
    refine ha.eq_of_deriv_zero ordConnected_uIcc
      (hc.add ((continuousOn_const.sub continuousOn_id).smul
        (D.continuous.comp_continuousOn hc))) ?_ right_mem_uIcc left_mem_uIcc
    intro s hs ho
    have h := m.com.hasFDerivAt.comp_hasDerivWithinAt s (ha.hasDerivWithinAt_phys hs ho)
    have hz := ((ha.good hs).ordinary_phys hR).mpr ho
    rw [hm.reg_ordinary] at hz
    rw [hm.reg_vec hz, com_vec] at h
    change HasDerivWithinAt g (D (g s)) _ _ at h
    have h' := D.hasFDerivAt.comp_hasDerivWithinAt s h
    rw [show D (D (g s)) = 0 from rfl] at h'
    simpa only [smul_zero, neg_smul, one_smul, Function.comp_apply, zero_add,
      add_neg_cancel] using! h.add (((hasDerivWithinAt_id s _).const_sub t).smul h')
  unfold k at eq
  rw [hgt, hg₀, sub_self, zero_smul, add_zero, sub_zero] at eq
  rw [eq]
  refine Prod.ext rfl ?_
  change _ + t • (0 : V d) = _
  rw [smul_zero, add_zero]

end Pass

/-! ### Symmetries -/

namespace Pos

variable (hm : m.Pos)
include hm

lemma pass_similarity_iff {R : V d →L[ℝ] V d} (hR : ∀ v, ‖R v‖ = ‖v‖) {a : ℝ} (ha : a ≠ 0) :
    m.Pass (a ^ 3 * t) (similarity a (rotatePhase R x)) (similarity a (rotatePhase R y)) ↔
      m.Pass t x y := by
  let f := (similarity a (ι := ι)).comp (rotatePhase R)
  have hinj : Function.Injective f := by
    have hr : Isometry (rotatePhase R (ι := ι)) :=
      AddMonoidHomClass.isometry_of_norm (rotatePhase R) (norm_rotatePhase hR)
    have hl : Function.LeftInverse (similarity a⁻¹) (similarity a (ι := ι) (d := d)) := by
      intro z
      rw [similarity_similarity, inv_mul_cancel₀ ha, similarity_one]
    exact hl.injective.comp hr.injective
  have hc : a ^ 2 / a⁻¹ = a ^ 3 := by rw [div_inv_eq_mul]; rfl
  suffices hf : (m.reg d).Morphism (m.reg d) id (a ^ 2) a⁻¹ f by
    rw [← hc]
    exact hf.passOrd_iff Function.surjective_id hinj (fun _ _ => mem_univ _)
  have mode : (m.reg d).ModeMap (m.reg d) id (a ^ 2) a⁻¹ f := by
    refine ⟨hm.reg_valid d, hm.reg_valid d, Function.injective_id, sq_pos_of_ne_zero ha,
      inv_ne_zero ha, ?_, ?_⟩
    · intro i
      have rd (b : ℝ) q : i.mode.read m (b • rotateConfig R q) =
          b • R (i.mode.read m q) :=
        (map_smul ..).trans (congrArg (b • ·) (i.mode.read_map m R q))
      have wr (b : ℝ) v : b • rotateConfig R (i.mode.write m v) =
          i.mode.write m (b • R v) := by
        rw [map_smul]
        exact congrArg (b • ·) (funext (i.mode.write_map m R v)).symm
      exact ⟨R, hR, RegSys.put_map_of_linear
        (fun z => Prod.ext (rd _ z.1) (rd _ z.2))
        (fun q p => Prod.ext (wr _ q) (wr _ p))⟩
    · intro i
      rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ ha), one_mul]; rfl
  have clear z : (m.reg d).ClearFor id (f z) :=
    ⟨mem_univ _, fun j h => (h ⟨j, rfl⟩).elim⟩
  refine ⟨mode, fun z _ => clear z, ?_, ?_⟩
  · intro z _
    rw [hm.reg_H]
    exact (m.H_similarity a (rotatePhase R z)).trans (by rw [m.H_rotatePhase hR, inv_pow])
  · intro z hz
    have hw := mode.ordinary hz (clear z)
    rw [hm.reg_ordinary] at hz hw
    rw [hm.reg_vec hz, hm.reg_vec hw, hc]
    change _ = _ • (m.vf d).vec (similarity a (rotatePhase R z))
    rw [m.vec_similarity, m.vec_rotatePhase hR, smul_inv_smul₀ (pow_ne_zero _ ha)]
    rfl

lemma pass_scale_iff {a : ℝ} (ha : a ≠ 0) :
    m.Pass (a ^ 3 * t) (similarity a x) (similarity a y) ↔ m.Pass t x y :=
  hm.pass_similarity_iff (R := 1) (fun _ => rfl) ha

lemma pass_rotate_iff {R : V d →L[ℝ] V d} (hR : ∀ v, ‖R v‖ = ‖v‖) :
    m.Pass t (rotatePhase R x) (rotatePhase R y) ↔ m.Pass t x y := by
  simpa only [one_pow, one_mul, similarity_one] using
    hm.pass_similarity_iff (t := t) (x := x) (y := y) hR one_ne_zero

lemma pass_reverse_iff :
    m.Pass (-t) (reversePhase x) (reversePhase y) ↔ m.Pass t x y := by
  have rev (z : Phase ι d) : similarity (-1) z = reversePhase z :=
    Prod.ext (by simp) (by simp)
  simpa only [show (-1 : ℝ) ^ 3 = -1 by norm_num, neg_one_mul, rev] using
    hm.pass_scale_iff (t := t) (x := x) (y := y) (neg_ne_zero.mpr one_ne_zero)

end Pos

namespace Pass

lemma reverse (hp : m.Pass t x y) (hm : m.Pos) :
    m.Pass (-t) (reversePhase x) (reversePhase y) :=
  hm.pass_reverse_iff.mpr hp

lemma rotate (hp : m.Pass t x y) (hm : m.Pos) {R : V d →L[ℝ] V d} (hR : ∀ v, ‖R v‖ = ‖v‖) :
    m.Pass t (rotatePhase R x) (rotatePhase R y) :=
  (hm.pass_rotate_iff hR).mpr hp

lemma neg (hp : m.Pass t x y) (hm : m.Pos) :
    m.Pass t (-x) (-y) :=
  hp.rotate hm (R := -1) (fun v => norm_neg v)

lemma scale (hp : m.Pass t x y) (hm : m.Pos) {a : ℝ} (ha : a ≠ 0) :
    m.Pass (a ^ 3 * t) (similarity a x) (similarity a y) :=
  (hm.pass_scale_iff ha).mpr hp

end Pass

/-! ### Comparison with ordinary flow -/

lemma Pos.pass_flow (hm : m.Pos) (ht : t ∈ (m.vf d).times x) :
    m.Pass t x ((m.vf d).flow t x) := by
  let X := m.vf d
  have h₀ := X.zero_mem_times.mpr (X.mem_dom ht)
  have hp := (hm.reg_valid d).passOrd_of_deriv (g := fun s => X.flow s x)
    (X.ordConnected_times x)
    (fun s hs => by rw [hm.reg_ordinary]; exact X.flow_mem hs)
    (fun s hs => by
      rw [hm.reg_vec (X.flow_mem hs)]
      exact (X.hasDerivAt_flow hs).hasDerivWithinAt)
    h₀ ht
  rw [sub_zero, X.flow_zero] at hp
  exact hp

namespace Pass

lemma flow_eq (hp : m.Pass t x y) (hm : m.Pos) (ht : t ∈ (m.vf d).times x) :
    (m.vf d).flow t x = y :=
  (hm.pass_flow ht).unique hp hm

-- The ordinary orbit near such an endpoint would continue by ordinary flow.
private lemma of_closure (hp : m.Pass t x y) (hm : m.Pos)
    (ht : t ∈ closure ((m.vf d).times x)) : t ∈ (m.vf d).times x := by
  let X := m.vf d
  have he : {s | s - t ∈ X.times y} ∈ 𝓝 t :=
    ((X.isOpen_times y).preimage (continuous_id.sub continuous_const)).mem_nhds (by
      change t - t ∈ X.times y
      rw [sub_self, X.zero_mem_times]
      exact hp.right_mem hm)
  obtain ⟨s, hy, hx⟩ := mem_closure_iff_nhds.mp ht _ he
  change s - t ∈ X.times y at hy
  have hq := hp.trans (hm.pass_flow hy) hm
  rw [add_sub_cancel] at hq
  have hb : t - s ∈ X.times (X.flow s x) := by
    rw [hq.flow_eq hm hx, ← neg_sub s t]
    exact (X.neg_pair hy).1
  simpa only [sub_add_cancel] using (X.flow_add_pair hx hb).1

lemma collision {s : Side} (hp : m.Pass (s.time t) x y) (hm : m.Pos) (ht : 0 ≤ t)
    (hn : s.time t ∉ (m.vf d).times x) :
    m.Collision s x ∧ (m.vf d).life s x < ENNReal.ofReal t := by
  let X := m.vf d
  let R := m.reg d
  have hR := hm.reg_valid d
  have hx := hp.left_mem hm
  have hl : X.life s x ≤ ENNReal.ofReal t :=
    not_lt.mp (mt (X.time_mem_times s ht).mpr hn)
  have he := (hl.trans_lt ENNReal.ofReal_lt_top).ne
  let τ := (X.life s x).toReal
  have hb : τ ≤ t := ENNReal.toReal_le_of_le_ofReal ht hl
  have seg {u} (hu : 0 ≤ u) (hle : u ≤ t) : s.time u ∈ uIcc 0 (s.time t) := by
    cases s
    · exact mem_uIcc_of_le hu hle
    · exact mem_uIcc_of_ge (neg_le_neg hle) (neg_nonpos.mpr hu)
  have hseg := seg ENNReal.toReal_nonneg hb
  have hev := X.eventually_time_mem_times s hx
  have hlim : Tendsto s.time (X.endFilter s x) (𝓝 (s.time τ)) := by
    rw [VF.endFilter, endFilter_of_ne_top he]
    exact s.continuous_time.continuousWithinAt
  have hcl : s.time τ ∈ closure (X.times x) :=
    mem_closure_of_tendsto hlim (hev.mono fun _ hu => hu.2)

  -- The physical position stays continuous all the way to the lifetime.
  have hc : ContinuousOn (fun u => (R.flowPhys u x).1) (uIcc 0 (s.time t)) := by
    refine hp.passOrd.continuousOn_flowPhys (g := Prod.fst) hR ?_ continuous_fst.continuousOn
    intro i z v
    change z.1 + i.mode.write m 0 = z.1
    rw [map_zero, add_zero]

  refine ⟨⟨hx, he, (R.flowPhys (s.time τ) x).1, ?_, ?_⟩, ?_⟩
  · intro ho
    have hp' : m.Pass (s.time τ) x (R.flowPhys (s.time τ) x) :=
      hp.passOrd.flowPhys_of_mem hR hseg (by rw [hm.reg_ordinary]; exact ho)
    exact X.time_endpoint_notMem he (hp'.of_closure hm hcl)
  · have hlim' := tendsto_nhdsWithin_iff.mpr ⟨hlim, hev.mono fun u hu =>
      seg hu.1.le (((X.time_mem_times_of_finite he hu.1.le).mp hu.2).le.trans hb)⟩
    exact ((hc _ hseg).tendsto.comp hlim').congr' (hev.mono fun _ hu =>
      congrArg Prod.fst ((hm.pass_flow hu.2).passOrd.flowPhys_eq hR))
  · refine hl.lt_of_ne fun h => hn (hp.of_closure hm ?_)
    have heq : τ = t := by unfold τ; rw [h, ENNReal.toReal_ofReal ht]
    rwa [heq] at hcl

lemma mem_times {s : Side} (hp : m.Pass (s.time t) x y) (hm : m.Pos) (ht : 0 ≤ t)
    (hn : ¬m.Collision s x) :
    s.time t ∈ (m.vf d).times x :=
  by_contra fun h => hn (hp.collision hm ht h).1

lemma mem_times_future (hp : m.Pass t x y) (hm : m.Pos) (ht : 0 ≤ t)
    (hn : ¬m.Collision .future x) :
    t ∈ (m.vf d).times x :=
  hp.mem_times (s := .future) hm ht hn

lemma mem_times_past (hp : m.Pass t x y) (hm : m.Pos) (ht : t ≤ 0)
    (hn : ¬m.Collision .past x) :
    t ∈ (m.vf d).times x := by
  have he : Side.past.time (-t) = t := neg_neg t
  rw [← he] at hp ⊢
  exact hp.mem_times hm (neg_nonneg.mpr ht) hn

end Pass
end Mass
end OAI.MathematicalPhysics.NewtonianGravity
