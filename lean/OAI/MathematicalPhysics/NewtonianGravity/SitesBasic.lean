module
public import OAI.MathematicalPhysics.NewtonianGravity.SitesDefs
import OAI.MathematicalPhysics.NewtonianGravity.NBodyBasic

/-!
# Elementary site coordinates

Reading sites, reference displacements and the full centered phase point.
Free evolution. Basic naturality identities. Also defines the
Hamiltonian dynamics `Y.vf`.
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity
open ContinuousLinearMap

variable {κ : Type} {d e f : ℕ}

namespace SiteRow
variable [Fintype κ]

lemma scale_apply (a b : ℝ) (x : SiteRow κ) :
    scale a b x = (a • x.1, b • x.2) :=
  rfl

lemma scale_scale (a b c d : ℝ) (x : SiteRow κ) :
    scale a b (scale c d x) = scale (a*c) (b*d) x := by
  simp only [scale_apply, mul_smul]

lemma rev_apply (x : SiteRow κ) : rev x = (x.1, -x.2) := by
  rw [rev, scale_apply, one_smul, neg_one_smul]

@[simp] lemma rev_rev (x : SiteRow κ) : rev (rev x) = x := by
  simp only [rev_apply, neg_neg]

end SiteRow

namespace Y

lemma delta_apply (i j : κ) (x : Config κ d) : delta i j x = x i - x j := rfl

@[simp] lemma gap_none (y : Y κ d) : gap none y = 0 := rfl

lemma gap_some_apply (i : κ) (y : Y κ d) (a : Fin d) :
    gap (some i) y a = (y a).1 i := rfl

section

variable [Fintype κ]

lemma scale_row (b c : ℝ) (y : Y κ d) (a : Fin d) :
    scale b c y a = SiteRow.scale b c (y a) := rfl

lemma rev_row (y : Y κ d) (a : Fin d) :
    rev y a = SiteRow.rev (y a) := rfl

lemma scale_scale (a b c d' : ℝ) (y : Y κ d) :
    scale a b (scale c d' y) = scale (a*c) (b*d') y :=
  funext fun i => SiteRow.scale_scale a b c d' (y i)

lemma scale_same (a : ℝ) (y : Y κ d) :
    scale a a y = a • y := rfl

@[simp] lemma rev_rev (y : Y κ d) : rev (rev y) = y :=
  funext fun i => SiteRow.rev_rev (y i)

lemma mom_some_apply (i : κ) (y : Y κ d) (a : Fin d) :
    mom (some i) y a = (y a).2 i := rfl

lemma mom_none (y : Y κ d) :
    mom none y = -∑ i, mom (some i) y := by
  simp only [mom, neg_apply, sum_apply]

lemma sum_mom (y : Y κ d) : ∑ i, mom i y = 0 := by
  rw [Fintype.sum_option, mom_none, neg_add_cancel]

lemma ext_leaf {x y : Y κ d}
    (g : ∀ i, gap (some i) x = gap (some i) y)
    (p : ∀ i, mom (some i) x = mom (some i) y) :
    x = y := by
  funext a
  apply Prod.ext
  · ext i
    exact congrArg (fun v : V d => v a) (g i)
  · ext i
    exact congrArg (fun v : V d => v a) (p i)

lemma ext {x y : Y κ d}
    (g : ∀ i, gap i x = gap i y) (p : ∀ i, mom i x = mom i y) :
    x = y :=
  ext_leaf (fun i => g (some i)) (fun i => p (some i))

lemma gap_scale (a b : ℝ) (y : Y κ d) (i : Option κ) :
    gap i (scale a b y) = a • gap i y := by
  cases i
  · rw [gap_none, gap_none, smul_zero]
  · rfl

lemma mom_scale (a b : ℝ) (y : Y κ d) (i : Option κ) :
    mom i (scale a b y) = b • mom i y := by
  cases i
  · rw [mom_none, mom_none, smul_neg, Finset.smul_sum]
    rfl
  · rfl

lemma gap_rev (y : Y κ d) (i : Option κ) : gap i (rev y) = gap i y :=
  (gap_scale ..).trans (one_smul _ _)

lemma mom_rev (y : Y κ d) (i : Option κ) : mom i (rev y) = -mom i y :=
  (mom_scale ..).trans (neg_one_smul _ _)

end

section Rows
variable {E : Type} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]

lemma euc_apply (q : κ → E →L[ℝ] ℝ) (x : E) (i : κ) :
    euc q x i = q i x := rfl

lemma gap_rows (q p : κ → E →L[ℝ] V d) (x : E) (i : κ) :
    gap (some i) (rows q p x) = q i x := rfl

lemma mom_rows [Fintype κ] (q p : κ → E →L[ℝ] V d) (x : E) (i : κ) :
    mom (some i) (rows q p x) = p i x := rfl

end Rows

/-! ### Spatial maps -/

section

variable (R : V d →L[ℝ] V e)

lemma gap_act (y : Y κ d) (i : Option κ) :
    gap i (act R y) = R (gap i y) := by
  cases i
  · rw [gap_none, gap_none, map_zero]
  · rfl

variable [Fintype κ]

lemma mom_act (y : Y κ d) (i : Option κ) :
    mom i (act R y) = R (mom i y) := by
  cases i
  · rw [mom_none, mom_none, map_neg, map_sum]
    rfl
  · rfl

lemma act_scale (a b : ℝ) (y : Y κ d) :
    act R (scale a b y) = scale a b (act R y) := by
  apply Y.ext <;> intro i
  · rw [gap_act, gap_scale, gap_scale, gap_act, map_smul]
  · rw [mom_act, mom_scale, mom_scale, mom_act, map_smul]

lemma act_rev (y : Y κ d) : act R (rev y) = rev (act R y) :=
  act_scale ..

end

lemma act_act (R : V e →L[ℝ] V f) (S : V d →L[ℝ] V e) (y : Y κ d) :
    act R (act S y) = act (R.comp S) y := rfl

lemma act_one (y : Y κ d) : act 1 y = y := rfl

/-! ### Centered phase space -/

section

variable [Fintype κ]

lemma central_map (m : Mass κ) (R : V d →L[ℝ] V e) (q : Config κ d) (i : κ) :
    m.central (fun j => R (q j)) i = R (m.central q i) := by
  simp only [m.central_apply, m.cm_apply, map_sub, map_smul, map_sum]

lemma central_sub_const [Nonempty κ] {m : Mass κ} (hm : m.Pos)
    (q : Config κ d) (v : V d) :
    m.central (fun i => q i - v) = m.central q := by
  funext i
  rw [show (fun i => q i - v) = q - (fun _ => v) from rfl]
  rw [m.central_apply, map_sub, hm.cm_const, Pi.sub_apply, sub_sub_sub_cancel_right,
    m.central_apply]

variable (m : Mass (Option κ))

lemma pos_eq (y : Y κ d) :
    pos m y = m.central (fun i => gap i y) := rfl

lemma vel_apply (y : Y κ d) (i : Option κ) :
    vel m y i = (m i)⁻¹ • mom i y := rfl

lemma phase_apply (y : Y κ d) :
    phase m y = (pos m y, vel m y) := rfl

@[simp] lemma phase_fst (y : Y κ d) : (phase m y).1 = pos m y := rfl

@[simp] lemma phase_snd (y : Y κ d) : (phase m y).2 = vel m y := rfl

lemma pos_sub (y : Y κ d) (i j : Option κ) :
    pos m y i - pos m y j = gap i y - gap j y :=
  m.central_sub _ i j

lemma pos_sub_none (y : Y κ d) (i : Option κ) :
    pos m y i - pos m y none = gap i y := by
  rw [pos_sub, gap_none, sub_zero]

lemma gap_ofPhase (z : Phase (Option κ) d) (i : Option κ) :
    gap i (ofPhase m z) = z.1 i - z.1 none := by
  cases i
  · rw [gap_none, sub_self]
  · rfl

lemma mom_some_ofPhase (z : Phase (Option κ) d) (i : κ) :
    mom (some i) (ofPhase m z) = m (some i) • m.central z.2 (some i) := rfl

lemma pos_act (R : V d →L[ℝ] V e) (y : Y κ d) (i : Option κ) :
    pos m (act R y) i = R (pos m y i) := by
  simp only [pos_eq, gap_act]
  exact central_map ..

lemma vel_act (R : V d →L[ℝ] V e) (y : Y κ d) (i : Option κ) :
    vel m (act R y) i = R (vel m y i) := by
  rw [vel_apply, mom_act, vel_apply, map_smul]

lemma pos_scale (a b : ℝ) (y : Y κ d) :
    pos m (scale a b y) = a • pos m y := by
  simp only [pos_eq, gap_scale]
  exact map_smul _ a _

lemma vel_scale (a b : ℝ) (y : Y κ d) :
    vel m (scale a b y) = b • vel m y := by
  funext i
  rw [vel_apply, mom_scale, smul_comm, Pi.smul_apply, vel_apply]

lemma pos_rev (y : Y κ d) : pos m (rev y) = pos m y :=
  (pos_scale ..).trans (one_smul _ _)

lemma vel_rev (y : Y κ d) : vel m (rev y) = -vel m y :=
  (vel_scale ..).trans (neg_one_smul _ _)

variable {m} (hm : m.Pos)
include hm

lemma smul_vel (y : Y κ d) (i : Option κ) :
    m i • vel m y i = mom i y :=
  smul_inv_smul₀ (hm i).ne' _

lemma cm_pos (y : Y κ d) : m.cm (pos m y) = 0 :=
  hm.cm_central _

lemma cm_vel (y : Y κ d) : m.cm (vel m y) = 0 := by
  simp only [m.cm_apply, smul_vel hm, sum_mom, smul_zero]

lemma com_phase (y : Y κ d) : m.com (phase m y) = 0 :=
  hm.com_eq_zero.mpr ⟨cm_pos hm y, cm_vel hm y⟩

lemma mom_ofPhase (z : Phase (Option κ) d) (i : Option κ) :
    mom i (ofPhase m z) = m i • m.central z.2 i := by
  cases i
  · have h := (hm.smul_cm (m.central z.2)).symm
    rw [hm.cm_central, smul_zero, Fintype.sum_option] at h
    rw [mom_none]
    simp only [mom_some_ofPhase]
    exact (eq_neg_of_add_eq_zero_left h).symm
  · exact mom_some_ofPhase ..

lemma pos_ofPhase (z : Phase (Option κ) d) :
    pos m (ofPhase m z) = m.central z.1 := by
  simp only [pos_eq, gap_ofPhase]
  exact central_sub_const hm ..

lemma vel_ofPhase (z : Phase (Option κ) d) :
    vel m (ofPhase m z) = m.central z.2 := by
  funext i
  rw [vel_apply, mom_ofPhase hm, inv_smul_smul₀ (hm i).ne']

lemma phase_ofPhase (z : Phase (Option κ) d) :
    phase m (ofPhase m z) = m.centralPhase z :=
  Prod.ext (pos_ofPhase hm z) (vel_ofPhase hm z)

lemma ofPhase_phase (y : Y κ d) : ofPhase m (phase m y) = y := by
  apply Y.ext <;> intro i
  · exact (gap_ofPhase ..).trans (pos_sub_none ..)
  · rw [mom_ofPhase hm, phase_snd, m.central_of_cm_zero (cm_vel hm y), smul_vel hm]

lemma phase_injective : Function.Injective (phase (d := d) m) :=
  Function.LeftInverse.injective (ofPhase_phase hm)

lemma ext_phase {x y : Y κ d} (hp : pos m x = pos m y) (hv : vel m x = vel m y) : x = y :=
  phase_injective hm (Prod.ext hp hv)

lemma ofPhase_centralPhase (z : Phase (Option κ) d) :
    ofPhase m (m.centralPhase z) = ofPhase m z :=
  (congrArg (ofPhase m) (phase_ofPhase hm z).symm).trans (ofPhase_phase hm _)

lemma ofPhase_sub_const (y : Y κ d) (b c : V d) :
    ofPhase m ((fun i => pos m y i - b), (fun i => vel m y i - c)) = y :=
  ext_phase hm
    ((pos_ofPhase hm _).trans ((central_sub_const hm _ b).trans
      (m.central_of_cm_zero (cm_pos hm y))))
    ((vel_ofPhase hm _).trans ((central_sub_const hm _ c).trans
      (m.central_of_cm_zero (cm_vel hm y))))

end

/-! ### Relative coordinates and collision-free domain -/

section
variable (i : Option κ)

lemma swap_none : swap i none = i := by
  classical
  exact Equiv.swap_apply_right i none

lemma swap_some (j : κ) : swap i (some j) = other i j := rfl

lemma other_injective : Function.Injective (other i) :=
  (swap i).injective.comp (fun _ _ => Option.some.inj)

lemma other_ne (j : κ) : other i j ≠ i :=
  fun h => Option.some_ne_none _ ((swap i).injective (h.trans (swap_none i).symm))

lemma exists_other {j : Option κ} (h : j ≠ i) : ∃ k, other i k = j := by
  obtain ⟨k, rfl⟩ := (swap i).surjective j
  cases k with
  | none => exact (h (swap_none i)).elim
  | some k => exact ⟨k, rfl⟩

lemma cases_other {P : Option κ → Prop} (hi : P i) (ho : ∀ j, P (other i j))
    (j : Option κ) : P j := by
  by_cases h : j = i
  · exact h ▸ hi
  · obtain ⟨k, rfl⟩ := exists_other i h
    exact ho k

@[simp] lemma other_none (j : κ) : other none j = some j := by
  classical
  simp only [other, swap, Equiv.swap_self, Equiv.refl_apply]

private lemma insertZero_apply (q : Config κ d) (j : Option κ) :
    insertZero i q (swap i j) = j.elim 0 (fun k => q k) := by
  simp only [insertZero, pi_apply, Equiv.symm_apply_apply]
  cases j <;> rfl

lemma insertZero_same (q : Config κ d) : insertZero i q i = 0 := by
  simpa only [swap_none, Option.elim_none] using insertZero_apply i q none

lemma insertZero_other (q : Config κ d) (j : κ) : insertZero i q (other i j) = q j :=
  insertZero_apply i q (some j)

lemma relPos_apply (y : Y κ d) (j : κ) :
    relPos i y j = gap (other i j) y - gap i y := rfl

lemma relPos_act (R : V d →L[ℝ] V e) (y : Y κ d) (j : κ) :
    relPos i (act R y) j = R (relPos i y j) := by
  rw [relPos_apply, gap_act, gap_act, relPos_apply, map_sub]

lemma mem_dom_iff {y : Y κ d} :
    y ∈ dom κ d ↔ Function.Injective (fun j => gap j y) := Iff.rfl

lemma mem_dom_iff_relPos {y : Y κ d} :
    y ∈ dom κ d ↔ Function.Injective (relPos i y) ∧ ∀ j, relPos i y j ≠ 0 := by
  refine mem_dom_iff.trans ⟨fun h =>
    ⟨fun _ _ he => other_injective i (h (sub_left_inj.mp he)),
     fun j he => other_ne i j (h (sub_eq_zero.mp he))⟩, ?_⟩
  rintro ⟨h₁, h₂⟩
  intro j k
  induction j using cases_other i <;> induction k using cases_other i
  · exact fun _ => rfl
  · exact fun h => (h₂ _ (sub_eq_zero.mpr h.symm)).elim
  · exact fun h => (h₂ _ (sub_eq_zero.mpr h)).elim
  · exact fun h => congrArg (other i) (h₁ (sub_left_inj.mpr h))

lemma isOpen_dom [Finite κ] : IsOpen (dom κ d) :=
  isOpen_regularConfig.preimage
    ((pi gap : Y κ d →L[ℝ] Config (Option κ) d).continuous)

end

variable [Fintype κ]

section

variable (m : Mass (Option κ)) (i : Option κ)

lemma relPos_scale (a b : ℝ) (y : Y κ d) : relPos i (scale a b y) = a • relPos i y := by
  funext j
  rw [Pi.smul_apply, relPos_apply, gap_scale, gap_scale, relPos_apply, smul_sub]

lemma relPos_eq (y : Y κ d) (j : κ) :
    relPos i y j = pos m y (other i j) - pos m y i :=
  (pos_sub ..).symm

lemma relVel_apply (y : Y κ d) (j : κ) :
    relVel m i y j = vel m y (other i j) - vel m y i := rfl

lemma relVel_act (R : V d →L[ℝ] V e) (y : Y κ d) (j : κ) :
    relVel m i (act R y) j = R (relVel m i y j) := by
  rw [relVel_apply, vel_act, vel_act, relVel_apply, map_sub]

lemma relVel_scale (a b : ℝ) (y : Y κ d) : relVel m i (scale a b y) = b • relVel m i y := by
  funext j
  rw [relVel_apply, vel_scale, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, relVel_apply, smul_sub]

lemma relPos_ofPhase (z : Phase (Option κ) d) (j : κ) :
    relPos i (ofPhase m z) j = z.1 (other i j) - z.1 i := by
  rw [relPos_apply, gap_ofPhase, gap_ofPhase, sub_sub_sub_cancel_right]

lemma rel_apply (y : Y κ d) : rel m i y = (relPos i y, relVel m i y) := rfl

lemma ofRel_apply (z : Phase κ d) :
    ofRel m i z = ofPhase m (insertZero i z.1, insertZero i z.2) := rfl

lemma relPos_ofRel (z : Phase κ d) : relPos i (ofRel m i z) = z.1 := by
  funext j
  simp only [ofRel_apply, relPos_ofPhase, insertZero_other, insertZero_same, sub_zero]

lemma insertZero_relPos (y : Y κ d) (j : Option κ) :
    insertZero i (relPos i y) j = pos m y j - pos m y i := by
  induction j using cases_other i
  · rw [insertZero_same, sub_self]
  · rw [insertZero_other, relPos_eq m]

lemma insertZero_relVel (y : Y κ d) (j : Option κ) :
    insertZero i (relVel m i y) j = vel m y j - vel m y i := by
  induction j using cases_other i
  · rw [insertZero_same, sub_self]
  · rw [insertZero_other, relVel_apply]

end

section

variable {m : Mass (Option κ)} (hm : m.Pos) (i : Option κ)
include hm

lemma relVel_ofPhase (z : Phase (Option κ) d) (j : κ) :
    relVel m i (ofPhase m z) j = z.2 (other i j) - z.2 i := by
  rw [relVel_apply, vel_ofPhase hm, m.central_sub]

lemma relVel_ofRel (z : Phase κ d) : relVel m i (ofRel m i z) = z.2 := by
  funext j
  simp only [ofRel_apply, relVel_ofPhase hm, insertZero_other, insertZero_same, sub_zero]

lemma rel_ofRel (z : Phase κ d) : rel m i (ofRel m i z) = z :=
  Prod.ext (relPos_ofRel m i z) (relVel_ofRel hm i z)

lemma ofRel_rel (y : Y κ d) : ofRel m i (rel m i y) = y := by
  change ofPhase m (insertZero i (relPos i y), insertZero i (relVel m i y)) = _
  rw [funext (insertZero_relPos m i y), funext (insertZero_relVel m i y), ofPhase_sub_const hm]

end

/-! ### Free motion -/

section

variable (m : Mass (Option κ))

lemma gap_drift (y : Y κ d) (i : Option κ) :
    gap i (drift m y) = vel m y i - vel m y none := by
  cases i
  · rw [gap_none, sub_self]
  · rfl

lemma mom_drift (y : Y κ d) (i : Option κ) :
    mom i (drift m y) = 0 := by
  cases i
  · rw [mom_none]
    change -∑ _i : κ, (0 : V d) = _
    rw [Finset.sum_const_zero, neg_zero]
  · rfl

lemma vel_drift (y : Y κ d) : vel m (drift m y) = 0 := by
  funext i
  rw [vel_apply, mom_drift, smul_zero, Pi.zero_apply]

lemma drift_act (R : V d →L[ℝ] V e) (y : Y κ d) :
    drift m (act R y) = act R (drift m y) := by
  apply Y.ext <;> intro i
  · rw [gap_drift, gap_act, gap_drift, map_sub, vel_act, vel_act]
  · rw [mom_drift, mom_act, mom_drift, map_zero]

lemma drift_drift (y : Y κ d) : drift m (drift m y) = 0 := by
  apply Y.ext <;> intro i
  · rw [gap_drift, vel_drift, Pi.zero_apply, Pi.zero_apply, sub_self, map_zero]
  · rw [mom_drift, map_zero]

lemma free_apply (t : ℝ) (y : Y κ d) : free m t y = y + t • drift m y := rfl

lemma drift_free (t : ℝ) (y : Y κ d) : drift m (free m t y) = drift m y := by
  rw [free_apply, map_add, map_smul, drift_drift, smul_zero, add_zero]

@[simp] lemma free_zero (y : Y κ d) : free m 0 y = y := by
  rw [free_apply, zero_smul, add_zero]

lemma free_free (s t : ℝ) (y : Y κ d) : free m s (free m t y) = free m (s+t) y := by
  rw [free_apply, drift_free, free_apply, free_apply, add_assoc, ← add_smul, add_comm t s]

lemma gap_free (t : ℝ) (y : Y κ d) (i : Option κ) :
    gap i (free m t y) = gap i y + t • (vel m y i - vel m y none) := by
  rw [free_apply, map_add, map_smul, gap_drift]

lemma mom_free (t : ℝ) (y : Y κ d) (i : Option κ) :
    mom i (free m t y) = mom i y := by
  rw [free_apply, map_add, map_smul, mom_drift, smul_zero, add_zero]

lemma vel_free (t : ℝ) (y : Y κ d) :
    vel m (free m t y) = vel m y := by
  rw [free_apply, map_add, map_smul, vel_drift, smul_zero, add_zero]

lemma free_act (R : V d →L[ℝ] V e) (t : ℝ) (y : Y κ d) :
    free m t (act R y) = act R (free m t y) := by
  rw [free_apply, drift_act, free_apply, map_add, map_smul]

lemma free_scale {a b s t : ℝ} (h : s * b = a * t) (y : Y κ d) :
    free m s (scale a b y) = scale a b (free m t y) := by
  apply Y.ext <;> intro i
  · simp only [gap_free, gap_scale, vel_scale, Pi.smul_apply]
    rw [← smul_sub, smul_add, smul_smul, smul_smul, h]
  · rw [mom_free, mom_scale, mom_scale, mom_free]

lemma free_rev (t : ℝ) (y : Y κ d) :
    free m t (rev y) = rev (free m (-t) y) :=
  free_scale _ (by rw [one_mul, mul_neg_one]) _

lemma relPos_drift (i : Option κ) (y : Y κ d) :
    relPos i (drift m y) = relVel m i y := by
  funext j
  rw [relPos_apply, gap_drift, gap_drift, sub_sub_sub_cancel_right, relVel_apply]

lemma relPos_free (i : Option κ) (t : ℝ) (y : Y κ d) :
    relPos i (free m t y) = relPos i y + t • relVel m i y := by
  rw [free_apply, map_add, map_smul, relPos_drift]

lemma relVel_free (i : Option κ) (t : ℝ) (y : Y κ d) :
    relVel m i (free m t y) = relVel m i y := by
  funext j
  rw [relVel_apply, vel_free, relVel_apply]

variable {m} (hm : m.Pos)
include hm

lemma pos_drift (y : Y κ d) : pos m (drift m y) = vel m y := by
  simp only [pos_eq, gap_drift]
  exact (central_sub_const hm ..).trans (m.central_of_cm_zero (cm_vel hm y))

lemma pos_free (t : ℝ) (y : Y κ d) : pos m (free m t y) = pos m y + t • vel m y := by
  rw [free_apply, map_add, map_smul, pos_drift hm]

end

/-! ### Hamiltonian dynamics -/

section

variable {n : WithTop ℕ∞} (m : Mass (Option κ)) (ε : ℝ)

lemma contDiff_kinetic : ContDiff ℝ n (kinetic (d := d) m) :=
  m.contDiff_K.comp (vel m).contDiff

lemma contDiffAt_potential {y : Y κ d} (hy : y ∈ dom κ d) :
    ContDiffAt ℝ n (potential m) y :=
  (m.contDiffAt_U (q := pi gap y) hy).comp y
    (pi gap : Y κ d →L[ℝ] Config (Option κ) d).contDiff.contDiffAt

lemma contDiffAt_H {y : Y κ d} (hy : y ∈ dom κ d) :
    ContDiffAt ℝ n (H m ε) y :=
  (contDiff_kinetic m).contDiffAt.sub (contDiffAt_const.mul (contDiffAt_potential m hy))

lemma contDiffAt_ham_H {y : Y κ d} (hy : y ∈ dom κ d) :
    ContDiffAt ℝ n (Symp.ham (fun _ => omega κ d) (H m ε)) y :=
  (omega κ d).inverse.contDiff.contDiffAt.comp y
    ((contDiffAt_H m ε hy).fderiv_right le_rfl)

/-- Site Hamiltonian vector field on the collision-free domain.
The parameter ε multiplies potential, not kinetic energy. -/
@[expose] noncomputable def vf : VF (Y κ d) where
  dom := dom κ d
  vec := Symp.ham (fun _ => omega κ d) (H m ε)
  isOpen := isOpen_dom
  contDiff := fun _ hy => (contDiffAt_ham_H m ε hy).contDiffWithinAt

lemma contDiffAt_vf {y : Y κ d} (hy : y ∈ dom κ d) :
    ContDiffAt ℝ n (vf m ε).vec y :=
  contDiffAt_ham_H m ε hy

end

end Y
end OAI.MathematicalPhysics.NewtonianGravity
