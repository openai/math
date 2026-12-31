module

public import OAI.MathematicalPhysics.NewtonianGravity.TripleDefs
public import OAI.MathematicalPhysics.NewtonianGravity.NBodyDefs
import OAI.MathematicalPhysics.NewtonianGravity.JacobiBasic
import OAI.MathematicalPhysics.NewtonianGravity.NBodyBasic
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Triple

open scoped FastNormed FastBox FastBoxCLM

open scoped RealInnerProductSpace

variable {d d' d'' : ℕ}

/-! ### Abstract triple phase coordinates -/

lemma pairing_apply (q p : Q d) :
    pairing d q p = ⟪q.1, p.1⟫ + ⟪q.2, p.2⟫ :=
  Symp.prodForm_apply (innerSL ℝ) (innerSL ℝ) q p

lemma form_apply (z w : Pt d) :
    form d z w = pairing d z.1 w.2 - pairing d w.1 z.2 :=
  Symp.ofPairing_apply _ _ _

lemma eq_zero_of_pairing_self_eq_zero {q : Q d} (h : pairing d q q = 0) : q = 0 := by
  rw [pairing_apply, add_eq_zero_iff_of_nonneg
    real_inner_self_nonneg real_inner_self_nonneg, inner_self_eq_zero, inner_self_eq_zero] at h
  exact Prod.ext h.1 h.2

lemma isSymp_form (d : ℕ) : Symp.IsSymp (form d) :=
  Symp.isSymp_ofPairing
    (fun q h => eq_zero_of_pairing_self_eq_zero (h q))
    (fun q h => eq_zero_of_pairing_self_eq_zero (h q))

lemma pairing_comm (q p : Q d) : pairing d q p = pairing d p q := by
  rw [pairing_apply, pairing_apply, real_inner_comm q.1, real_inner_comm q.2]

lemma K_eq (p : Q d) : K p = pairing d p p / 2 := by
  simp only [K, pairing_apply, real_inner_self_eq_norm_sq]

lemma mapQ_apply (R : V d →L[ℝ] V d') (q : Q d) :
    mapQ R q = (R q.1, R q.2) := rfl

lemma mapPt_apply (R : V d →L[ℝ] V d') (z : Pt d) :
    mapPt R z = (mapQ R z.1, mapQ R z.2) := rfl

lemma rev_apply (z : Pt d) : rev d z = (z.1, -z.2) := rfl

lemma scale_apply (a b : ℝ) (z : Pt d) :
    scale a b z = (a • z.1, b • z.2) := rfl

lemma outer_apply (z : Pt d) : outer d z = (z.1.1, z.2.1) := rfl

lemma binary_apply (z : Pt d) : binary d z = (z.1.2, z.2.2) := rfl

lemma form_outer_binary (z w : Pt d) :
    form d z w = Symp.canon (V d) (outer d z) (outer d w) +
      Symp.canon (V d) (binary d z) (binary d w) := by
  simp only [form_apply, pairing_apply, Symp.canon_apply, outer_apply, binary_apply]
  exact add_sub_add_comm ..

lemma mapPt_mapPt (R : V d →L[ℝ] V d') (S : V d' →L[ℝ] V d'') (z : Pt d) :
    mapPt S (mapPt R z) = mapPt (S.comp R) z := rfl

lemma J_mapPt (R : V d →L[ℝ] V d) (z : Pt d) :
    J (mapPt R z) = wedgeMap R (J z) := by
  simp only [J, mapPt_apply, mapQ_apply, map_add, wedgeMap_wedge]

lemma rev_rev (z : Pt d) : rev d (rev d z) = z := by
  simp only [rev_apply, neg_neg]

lemma rev_mapPt (R : V d →L[ℝ] V d') (z : Pt d) :
    rev d' (mapPt R z) = mapPt R (rev d z) := by
  simp only [rev_apply, mapPt_apply, map_neg]

lemma J_rev (z : Pt d) : J (rev d z) = -J z := by
  simp only [J, rev_apply]
  vector

lemma form_rev (z w : Pt d) : form d (rev d z) (rev d w) = -form d z w := by
  simp only [form_apply, rev_apply]
  vector

lemma J_scale (a b : ℝ) (z : Pt d) :
    J (scale a b z) = (a * b) • J z := by
  simp only [scale_apply, J]
  vector

lemma form_scale (a b : ℝ) (z w : Pt d) :
    form d (scale a b z) (scale a b w) = a * b * form d z w := by
  simp only [scale_apply, form_apply]
  vector

section embedding
variable {R : V d →L[ℝ] V d'} (hR : ∀ x, ‖R x‖ = ‖x‖)
include hR

lemma pairing_mapQ (q p : Q d) :
    pairing d' (mapQ R q) (mapQ R p) = pairing d q p := by
  have hi : ∀ x y, ⟪R x, R y⟫ = ⟪x, y⟫ :=
    (LinearIsometry.inner_map_map ⟨R.toLinearMap, hR⟩)
  simp only [pairing_apply, mapQ_apply, hi]

lemma K_mapQ (p : Q d) : K (mapQ R p) = K p := by
  rw [K_eq, pairing_mapQ hR, K_eq]

lemma form_mapPt (z w : Pt d) :
    form d' (mapPt R z) (mapPt R w) = form d z w := by
  simp only [form_apply, mapPt_apply, pairing_mapQ hR]

lemma norm_mapQ (q : Q d) : ‖mapQ R q‖ = ‖q‖ := by
  simp only [mapQ_apply, Prod.norm_def, hR]

lemma norm_mapPt (z : Pt d) : ‖mapPt R z‖ = ‖z‖ := by
  rw [Prod.norm_def, mapPt_apply]
  simp only [norm_mapQ hR]
  rfl

end embedding

namespace Split

variable (s t u : Split)

/-! ### Labels and coordinate formulas -/

lemma a_lt_b : s.a < s.b := by cases s <;> decide

lemma a_ne_b : s.a ≠ s.b := s.a_lt_b.ne

lemma a_ne_c : s.a ≠ s.c := by cases s <;> decide

lemma b_ne_c : s.b ≠ s.c := by cases s <;> decide

lemma labels (i : Fin 3) : i = s.a ∨ i = s.b ∨ i = s.c := by
  revert s i
  decide

lemma pair_unique {i j : Fin 3} (h : i < j) :
    ∃! s : Split, s.a = i ∧ s.b = j := by
  unfold ExistsUnique
  revert i j; decide

lemma sign_sq : s.sign ^ 2 = 1 := by cases s <;> simp [sign]

lemma abs_sign : |s.sign| = 1 := by cases s <;> simp [sign]

section
variable (m : M)

lemma sum_labels {G : Type*} [AddCommMonoid G] (f : Fin 3 → G) :
    ∑ i, f i = f s.a + f s.b + f s.c := by
  have e : Finset.univ = {s.a, s.b, s.c} := by revert s; decide
  simp [e, s.a_ne_b, s.a_ne_c, s.b_ne_c, add_assoc]

lemma total_eq : m.total = m s.a + m s.b + m s.c :=
  sum_labels s m

lemma yMode_red :
    s.yMode.red m = m s.a * m s.b / (m s.a + m s.b) := Mode.red_pair ..

lemma red_forwardMode : s.forwardMode.red m = s.xMode.red m := by
  unfold xMode
  split
  · exact (Mode.red_flip ..).symm
  · rfl

private lemma sign_eq_ite : s.sign = if s = B then -1 else 1 := by cases s <;> rfl

lemma read_xMode (x : Config (Fin 3) d) :
    s.xMode.read m x = s.sign • s.forwardMode.read m x := by
  rw [xMode, sign_eq_ite]
  split <;> simp only [Mode.read_flip, neg_apply, neg_smul, one_smul]

lemma write_xMode (x : V d) :
    s.xMode.write m x = s.sign • s.forwardMode.write m x := by
  rw [xMode, sign_eq_ite]
  split <;> simp only [Mode.write_flip, neg_apply, neg_smul, one_smul]

lemma weight_ab : m.weight {s.a, s.b} = m s.a + m s.b := by
  simp [Mass.weight, s.a_ne_b]

lemma xMode_red :
    s.xMode.red m = (m s.a + m s.b) * m s.c / m.total := by
  rw [← red_forwardMode, Mode.red, total_eq s m]
  simp [forwardMode, weight_ab]

lemma readQ_apply (x : Config (Fin 3) d) :
    s.readQ m x = (s.xMode.read m x, s.yMode.read m x) := rfl

private lemma xMode_write_pair (x : V d) {i : Fin 3} (hi : i ∈ s.forwardMode.left) :
    s.xMode.write m x i =
      (-s.sign * Real.sqrt (s.xMode.red m) / (m s.a + m s.b)) • x := by
  rw [write_xMode, Pi.smul_apply, Mode.write_apply,
    Mode.coeff_left _ _ hi, red_forwardMode, forwardMode, weight_ab]
  vector

lemma writeQ_apply (q : Q d) :
    s.writeQ m q = s.xMode.write m q.1 + s.yMode.write m q.2 := rfl

lemma writeQ_a (q : Q d) :
    s.writeQ m q s.a =
      (-s.sign * Real.sqrt (s.xMode.red m) / (m s.a + m s.b)) • q.1 +
      (-Real.sqrt (s.yMode.red m) / m s.a) • q.2 := by
  rw [writeQ_apply, Pi.add_apply, xMode_write_pair _ _ _ (by simp [forwardMode]),
    Mode.write_apply, Mode.coeff_left _ _ (Finset.mem_singleton_self _)]
  simp [yMode, Mode.pair]

lemma writeQ_b (q : Q d) :
    s.writeQ m q s.b =
      (-s.sign * Real.sqrt (s.xMode.red m) / (m s.a + m s.b)) • q.1 +
      (Real.sqrt (s.yMode.red m) / m s.b) • q.2 := by
  rw [writeQ_apply, Pi.add_apply, xMode_write_pair _ _ _ (by simp [forwardMode]),
    Mode.write_apply, Mode.coeff_right _ _ (Finset.mem_singleton_self _)]
  simp [yMode, Mode.pair]

lemma writeQ_c (q : Q d) :
    s.writeQ m q s.c = (s.sign * Real.sqrt (s.xMode.red m) / m s.c) • q.1 := by
  have hc : s.c ∉ s.yMode.support := by
    simp [Mode.support, yMode, Mode.pair, s.a_ne_c.symm, s.b_ne_c.symm]
  rw [writeQ_apply, Pi.add_apply, Mode.write_apply s.yMode, Mode.coeff_of_notMem _ _ hc,
    zero_smul, add_zero, write_xMode, Pi.smul_apply,
    Mode.write_apply, Mode.coeff_right _ _ (Finset.mem_singleton_self _), red_forwardMode]
  simp [forwardMode, ← mul_smul, ← mul_div_assoc]

lemma changeQ_apply (q : Q d) :
    s.changeQ t m q = t.readQ m (s.writeQ m q) := rfl

lemma read_apply (x : Phase (Fin 3) d) :
    s.read m x = (s.readQ m x.1, s.readQ m x.2) := rfl

lemma write_apply (z : Pt d) :
    s.write m z = (s.writeQ m z.1, s.writeQ m z.2) := rfl

lemma change_apply (z : Pt d) :
    s.change t m z = (s.changeQ t m z.1, s.changeQ t m z.2) := rfl

lemma read_write_eq_change (z : Pt d) :
    t.read m (s.write m z) = s.change t m z := rfl

lemma mem_dom {z : Pt d} : z ∈ s.dom m ↔ z.1 ∈ s.domQ m := Iff.rfl

lemma mem_domQ {q : Q d} :
    q ∈ s.domQ m ↔ ∀ t, (s.changeQ t m q).2 ≠ 0 := Iff.rfl

/-! ### Covariance and reversal -/

lemma writeQ_mapQ (R : V d →L[ℝ] V d') (q : Q d) (i : Fin 3) :
    s.writeQ m (mapQ R q) i = R (s.writeQ m q i) := by
  simp only [writeQ_apply, Pi.add_apply, mapQ_apply, Mode.write_map, map_add]

lemma changeQ_mapQ (R : V d →L[ℝ] V d') (q : Q d) :
    s.changeQ t m (mapQ R q) = mapQ R (s.changeQ t m q) := by
  have h : s.writeQ m (mapQ R q) = _ := funext (writeQ_mapQ s m R q)
  simp only [changeQ_apply, h, readQ_apply, Mode.read_map]
  rfl

lemma change_mapPt (R : V d →L[ℝ] V d') (z : Pt d) :
    s.change t m (mapPt R z) = mapPt R (s.change t m z) := by
  simp only [change_apply, mapPt_apply, changeQ_mapQ]

lemma change_scale (a b : ℝ) (z : Pt d) :
    s.change t m (scale a b z) = scale a b (s.change t m z) := by
  simp only [change_apply, scale_apply, map_smul]

lemma change_rev (z : Pt d) :
    s.change t m (rev d z) = rev d (s.change t m z) := by
  simp only [change_apply, rev_apply, map_neg]

lemma H_rev (z : Pt d) :
    s.H m (rev d z) = s.H m z := by
  simp only [H, K, rev_apply, Prod.fst_neg, Prod.snd_neg, norm_neg]

lemma rev_mem_dom {z : Pt d} : rev d z ∈ s.dom m ↔ z ∈ s.dom m := Iff.rfl

lemma vec_rev (z : Pt d) :
    s.vec m (rev d z) = -rev d (s.vec m z) := by
  simp only [vec, rev_apply]
  vector

variable {R : V d →L[ℝ] V d'} (hR : ∀ x, ‖R x‖ = ‖x‖)
include hR

lemma U_mapQ (q : Q d) : s.U m (mapQ R q) = s.U m q := by
  simp only [U, changeQ_mapQ]
  simp only [mapQ_apply, hR]

lemma H_mapPt (z : Pt d) : s.H m (mapPt R z) = s.H m z := by
  simp only [H, mapPt_apply, U_mapQ _ _ hR, K_mapQ hR]

lemma mapQ_mem_domQ {q : Q d} :
    mapQ R q ∈ s.domQ m ↔ q ∈ s.domQ m := by
  simp only [mem_domQ, changeQ_mapQ]
  have h (v) : R v ≠ 0 ↔ v ≠ 0 := by rw [← norm_ne_zero_iff, hR, norm_ne_zero_iff]
  simp only [mapQ_apply, h]

lemma mapPt_mem_dom {z : Pt d} :
    mapPt R z ∈ s.dom m ↔ z ∈ s.dom m := s.mapQ_mem_domQ m hR

lemma accel_mapQ (q : Q d) :
    s.accel m (mapQ R q) = mapQ R (s.accel m q) := by
  rw [accel, accel, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [changeQ_mapQ, ← changeQ_mapQ t s]
  simp only [mapQ_apply, map_zero, map_smul, hR]

lemma vec_mapPt (z : Pt d) :
    s.vec m (mapPt R z) = mapPt R (s.vec m z) := by
  simp only [vec, mapPt_apply, accel_mapQ _ _ hR]

end

/-! ### Inverse and transition formulas (positive masses) -/

lemma compat_modes : s.xMode.Compat s.yMode := by cases s <;> decide

private def axes : Jacobi (Fin 3) Bool where
  mode
    | true => s.xMode
    | false => s.yMode
  pairwise := by
    intro k l h
    cases k <;> cases l
    · exact (h rfl).elim
    · exact s.compat_modes.symm
    · exact s.compat_modes
    · exact (h rfl).elim
  card := by simp

variable {m : M} (hm : m.Pos)
include hm

lemma xMode_red_pos : 0 < s.xMode.red m := Mode.red_pos _ hm

lemma yMode_red_pos : 0 < s.yMode.red m := Mode.red_pos _ hm

lemma k_pos : 0 < s.k m :=
  mul_pos (mul_pos (hm _) (hm _)) (Real.sqrt_pos_of_pos (s.yMode_red_pos hm))

lemma kappa_pos : 0 < s.kappa m :=
  mul_pos (mul_pos (add_pos (hm _) (hm _)) (hm _)) (Real.sqrt_pos_of_pos (s.xMode_red_pos hm))

lemma readQ_fst (x : Config (Fin 3) d) :
    (s.readQ m x).1 =
      (s.sign * Real.sqrt (s.xMode.red m)) •
        (x s.c - (m s.a + m s.b)⁻¹ • (m s.a • x s.a + m s.b • x s.b)) := by
  simp only [readQ_apply, read_xMode]
  simp only [Mode.read_apply, red_forwardMode, Mode.disp_apply]
  simp only [forwardMode, hm.center_singleton]
  simp [Mass.center_apply, weight_ab, s.a_ne_b, mul_smul]

lemma readQ_snd (x : Config (Fin 3) d) :
    (s.readQ m x).2 = Real.sqrt (s.yMode.red m) • (x s.b - x s.a) := Mode.read_pair hm ..

lemma cm_writeQ (q : Q d) : m.cm (s.writeQ m q) = 0 := by
  simp only [writeQ_apply, map_add, Mode.cm_write _ hm, add_zero]

lemma com_write (z : Pt d) : m.com (s.write m z) = 0 := by
  simp only [Mass.com_apply, write_apply, cm_writeQ _ hm, smul_zero, Prod.mk_zero_zero]

lemma readQ_writeQ (q : Q d) : s.readQ m (s.writeQ m q) = q := by
  rw [readQ_apply]
  simp only [writeQ_apply, map_add, Mode.read_write _ hm, s.compat_modes.read_write hm,
    s.compat_modes.symm.read_write hm, add_zero, zero_add]

lemma writeQ_readQ (x : Config (Fin 3) d) :
    s.writeQ m (s.readQ m x) = m.central x := by
  have h := s.axes.write_read hm (x, x)
  rw [Jacobi.write_apply, Fintype.sum_bool] at h
  exact congrArg Prod.fst h

lemma read_write (z : Pt d) : s.read m (s.write m z) = z := by
  simp only [read_apply, write_apply, readQ_writeQ _ hm]

lemma write_read (x : Phase (Fin 3) d) :
    s.write m (s.read m x) = m.centralPhase x := by
  simp only [read_apply, write_apply, writeQ_readQ _ hm, Mass.centralPhase_apply]

lemma changeQ_self (q : Q d) : s.changeQ s m q = q := s.readQ_writeQ hm q

lemma change_self (z : Pt d) : s.change s m z = z := s.read_write hm z

lemma writeQ_changeQ (q : Q d) :
    t.writeQ m (s.changeQ t m q) = s.writeQ m q := by
  rw [changeQ_apply, writeQ_readQ _ hm, m.central_of_cm_zero (s.cm_writeQ hm q)]

lemma changeQ_readQ (x : Config (Fin 3) d) :
    s.changeQ t m (s.readQ m x) = t.readQ m x := by
  rw [changeQ_apply, writeQ_readQ _ hm]
  simp only [readQ_apply, Mode.read_central _ hm]

lemma changeQ_changeQ (q : Q d) :
    t.changeQ u m (s.changeQ t m q) = s.changeQ u m q := by
  rw [changeQ_apply, writeQ_changeQ _ _ hm, changeQ_apply]

lemma write_change (z : Pt d) :
    t.write m (s.change t m z) = s.write m z := by
  simp only [write_apply, change_apply, writeQ_changeQ _ _ hm]

lemma change_read (x : Phase (Fin 3) d) :
    s.change t m (s.read m x) = t.read m x := by
  simp only [read_apply, change_apply, changeQ_readQ _ _ hm]

lemma change_change (z : Pt d) :
    t.change u m (s.change t m z) = s.change u m z := by
  simp only [change_apply, changeQ_changeQ _ _ _ hm]

/-! ### Quadratic forms -/

lemma mass_form_writeQ {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : V d →L[ℝ] V d →L[ℝ] G) (q p : Q d) :
    m.form B (s.writeQ m q) (s.writeQ m p) = B q.1 p.1 + B q.2 p.2 := by
  rw [writeQ_apply, map_add, add_apply, Mode.form_write_left, Mode.form_write_left]
  change B q.1 (s.readQ m (s.writeQ m p)).1 + B q.2 (s.readQ m (s.writeQ m p)).2 = _
  rw [s.readQ_writeQ hm]

lemma pairing_writeQ (q p : Q d) :
    m.pairing (s.writeQ m q) (s.writeQ m p) = pairing d q p := by
  rw [pairing_apply]
  exact s.mass_form_writeQ hm (innerSL ℝ) q p

lemma K_writeQ (p : Q d) : m.K (s.writeQ m p) = K p := by
  rw [Mass.K, Mass.inertia, pairing_writeQ _ hm, K_eq]

lemma J_write (z : Pt d) : m.J (s.write m z) = J z := s.mass_form_writeQ hm wedge z.1 z.2

lemma form_write (z w : Pt d) :
    Symp.ofPairing m.pairing (s.write m z) (s.write m w) = form d z w := by
  simp only [Symp.ofPairing_apply, form_apply, write_apply, pairing_writeQ _ hm]

/-! ### Potential and domain -/

lemma readQ_mem_domQ {x : Config (Fin 3) d} :
    s.readQ m x ∈ s.domQ m ↔ x ∈ regularConfig := by
  have hs (t : Split) := (Real.sqrt_pos_of_pos (t.yMode_red_pos hm)).ne'
  simp only [mem_domQ, changeQ_readQ _ _ hm, readQ_snd _ hm, smul_ne_zero_iff,
    sub_ne_zero]
  refine ⟨fun h => ?_, fun (h : Function.Injective x) t => ⟨hs t, h.ne t.a_ne_b.symm⟩⟩
  have hh {i j : Fin 3} (hij : i < j) : x i ≠ x j := by
    obtain ⟨t, rfl, rfl⟩ := (pair_unique hij).exists
    exact (h t).2.symm
  exact fun i j e => by_contra fun (h : i ≠ j) => h.lt_or_gt.elim (hh · e) (hh · e.symm)

lemma writeQ_mem_regularConfig {q : Q d} :
    s.writeQ m q ∈ regularConfig ↔ q ∈ s.domQ m := by
  rw [← s.readQ_mem_domQ hm, s.readQ_writeQ hm]

lemma write_mem_ordinary {z : Pt d} :
    s.write m z ∈ ordinary ↔ z ∈ s.dom m := s.writeQ_mem_regularConfig hm

lemma snd_ne_zero {q : Q d} (hq : q ∈ s.domQ m) : q.2 ≠ 0 := by
  simpa only [s.changeQ_self hm] using hq s

lemma U_pos {q : Q d} (hq : q ∈ s.domQ m) : 0 < s.U m q := by
  exact Finset.sum_pos (fun t _ => div_pos (t.k_pos hm) (norm_pos_iff.mpr (hq t)))
    ⟨s, Finset.mem_univ _⟩

lemma U_readQ (x : Config (Fin 3) d) : s.U m (s.readQ m x) = m.U x := by
  rw [U, m.U_eq_sum, Finset.sum_sigma']
  refine Finset.sum_bij (fun t _ => ⟨t.a, t.b⟩) ?_ ?_ ?_ ?_
  · simp [a_lt_b]
  · intro t _ r _ h
    exact (pair_unique r.a_lt_b).unique
      ⟨congrArg Sigma.fst h, congrArg (fun p => p.2) h⟩ ⟨rfl, rfl⟩
  · rintro ⟨i, j⟩ h
    have hij : i < j := by simpa using h
    obtain ⟨t, rfl, rfl⟩ := (pair_unique hij).exists
    exact ⟨t, Finset.mem_univ _, rfl⟩
  · intro t _
    have hy := Real.sqrt_pos_of_pos (t.yMode_red_pos hm)
    rw [s.changeQ_readQ _ hm, t.readQ_snd hm, norm_smul, Real.norm_of_nonneg hy.le,
      norm_sub_rev, k]
    change _ = m t.a * m t.b / ‖x t.a - x t.b‖
    vector [hy]

lemma U_writeQ (q : Q d) : m.U (s.writeQ m q) = s.U m q := by
  rw [← s.U_readQ hm, s.readQ_writeQ hm]

lemma H_write (z : Pt d) : m.H (s.write m z) = s.H m z := by
  simp only [Mass.H, write_apply, K_writeQ _ hm, U_writeQ _ hm, H]

lemma H_eq (z : Pt d) :
    s.H m z = K z.2 - s.k m / ‖z.1.2‖ - s.kappa m / ‖z.1.1‖ + s.tide m z.1 := by
  rw [H, U, ← Finset.add_sum_erase _ _ (Finset.mem_univ s), s.changeQ_self hm, tide]
  vector

/-! ### Invariance under change of split -/

lemma changeQ_mem_domQ {q : Q d} :
    s.changeQ t m q ∈ t.domQ m ↔ q ∈ s.domQ m := by
  simp only [mem_domQ, changeQ_changeQ _ _ _ hm]

lemma change_mem_dom {z : Pt d} :
    s.change t m z ∈ t.dom m ↔ z ∈ s.dom m := s.changeQ_mem_domQ t hm

lemma pairing_changeQ (q p : Q d) :
    pairing d (s.changeQ t m q) (s.changeQ t m p) = pairing d q p := by
  rw [← t.pairing_writeQ hm, writeQ_changeQ _ _ hm, writeQ_changeQ _ _ hm, pairing_writeQ _ hm]

lemma K_changeQ (p : Q d) : K (s.changeQ t m p) = K p := by
  rw [K_eq, pairing_changeQ _ _ hm, K_eq]

lemma J_change (z : Pt d) : J (s.change t m z) = J z := by
  rw [← t.J_write hm, write_change _ _ hm, J_write _ hm]

lemma U_changeQ (q : Q d) : t.U m (s.changeQ t m q) = s.U m q := by
  simp only [U, changeQ_changeQ _ _ _ hm]

lemma H_change (z : Pt d) : t.H m (s.change t m z) = s.H m z := by
  rw [← t.H_write hm, write_change _ _ hm, H_write _ hm]

lemma form_change (z w : Pt d) :
    form d (s.change t m z) (s.change t m w) = form d z w := by
  simp only [form_apply, change_apply, pairing_changeQ _ _ hm]

lemma accel_changeQ (q : Q d) :
    t.accel m (s.changeQ t m q) = s.changeQ t m (s.accel m q) := by
  simp only [accel, map_sum, changeQ_changeQ _ _ _ hm]

lemma vec_change (z : Pt d) :
    t.vec m (s.change t m z) = s.change t m (s.vec m z) := by
  simp only [vec, change_apply, accel_changeQ _ _ hm]

end Split
end OAI.MathematicalPhysics.NewtonianGravity.Triple
