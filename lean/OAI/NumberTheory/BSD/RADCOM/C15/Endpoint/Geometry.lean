module
public import OAI.NumberTheory.BSD.RADCOM.C15.Align
public import OAI.NumberTheory.BSD.RADCOM.Mix.Width
public import OAI.NumberTheory.BSD.RADCOM.Mix.Energy
import OAI.NumberTheory.BSD.RADCOM.Mix.Incidence
import OAI.NumberTheory.BSD.RADCOM.HMat.CS

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C15.Endpoint
open Mix Filter
open scoped RealInnerProductSpace

variable {a : ℕ}

def depth (a : ℕ) := 8*a

def mass (v : Fin a → ℤ) := ∑ i, (v i).natAbs ^ 2

def scale (v : Fin a → ℤ) := 10 * depth a * mass v

lemma depth_pos (ha : 0 < a) : 0 < depth a := by unfold depth; omega

lemma mass_pos {v : Fin a → ℤ} (hne : v ≠ 0) : 0 < mass v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  unfold mass
  exact Finset.sum_pos' (fun _ _ => by positivity)
    ⟨i, Finset.mem_univ _, pow_pos (Int.natAbs_pos.mpr hi) _⟩

lemma mass_cast {K : Type*} [CommRing K] (v : Fin a → ℤ) :
    (mass v : K) = ∑ i, (v i : K) ^ 2 := by
  simp [mass, ← Int.cast_pow]

lemma mass_mul (n : ℕ) (v : Fin a → ℤ) :
    mass (fun i => n * v i) = n ^ 2 * mass v := by
  simp [mass, Int.natAbs_mul, mul_pow, Finset.mul_sum]

lemma fresh {G : Type*} [AddCommGroup G]
    {p : Fin a → G} {v : Fin a → ℤ} (ha : 0 < a) (hne : v ≠ 0)
    (hr : ∑ i, v i • p i = 0) {P : ℕ → Prop} (hp : ∀ᶠ n in atTop, P n) :
    ∃ w : Fin a → ℤ, ∑ i, w i • p i = 0 ∧ P (scale w) := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp hp
  refine ⟨fun i => (n:ℤ) * v i, ?_, hn _ ?_⟩
  · simp only [mul_smul, ← Finset.smul_sum, hr, smul_zero]
  · rw [scale, mass_mul]
    exact le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
      ((Nat.le_mul_of_pos_right _ (mass_pos hne)).trans
        (Nat.le_mul_of_pos_left _ (mul_pos (by decide) (depth_pos ha))))

def fr (a : ℕ) : Frame a :=
  Finset.univ.sup fun i : Fin a => (startPost i).fr

def row (v : Fin a → ℤ) : QRow ℕ :=
  ∑ i, (v i : ℚ) • QMat.unitRow (startPost i).z

def S (v : Fin a → ℤ) : HMat ℕ :=
  (depth a : ℚ) • (row v).sq

def yi (m : Fin a → ℕ) (c : Fin a → ℚ) (i : Fin a) : HMat ℕ :=
  (m i : ℚ) • (startPost i).ray (c i)

def Q (m : Fin a → ℕ) (c : Fin a → ℚ) : HMat ℕ :=
  ∑ i, yi m c i

lemma apart {i j : Fin a} (hne : i ≠ j) :
    (startPost i).fr.Apart (startPost j).fr := by
  rw [← Post.Apart, Post.apart_iff]
  exact ⟨fun e => hne (Fin.ext e), fun e => hne (congrArg Prod.fst e)⟩

lemma z_inj : Function.Injective (fun i : Fin a => (startPost i).z) :=
  fun _ _ h => Fin.ext (ξ_inj.mp h)

lemma fr_le (i : Fin a) : (startPost i).fr ≤ fr a :=
  Finset.le_sup (f := fun j => (startPost j).fr) (Finset.mem_univ i)

lemma row_int (v : Fin a → ℤ) (g : Prop) :
    (row v).Integral g (fun _ => .E) color := by
  refine QMat.Graded.sum fun i _ => ?_
  rw [Int.cast_smul_eq_zsmul]
  exact QMat.Graded.zsmul ((startPost i).color_z ▸ QMat.Graded.unitRow _) _

private lemma colsCombo (t : Finset ℕ) (k : Fin a → ℚ) (p : Fin a → ℕ)
    (hp : ∀ i, p i ∈ t) :
    (∑ i, k i • QMat.unitRow (p i)).Cols t := by
  rw [← QMat.mul_diagId_eq_self, QMat.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Rat.cast_smul_eq_qsmul ℝ, QMat.smul_mul,
    (QMat.cols_unitRow (hp i)).mul_diagId]

lemma row_cols (v : Fin a → ℤ) : (row v).Cols (fr a).mark :=
  colsCombo _ _ _ (fun i => (fr_le i).1 (startPost i).z_mem)

lemma step_S (v : Fin a → ℤ) : (S v).Step :=
  (HMat.Step.sq (row_int v True).coeff).rat_smul (by positivity)

lemma width_S (v : Fin a → ℤ) : (S v).Width (fr a).mark :=
  ((HMat.Step.sq (row_int v True).coeff).width (row_cols v).sq).rat_smul _

variable {m : Fin a → ℕ} {c : Fin a → ℚ} {v : Fin a → ℤ}

lemma ok_yi {i} (hi : 0 < m i) :
    (startPost i).OK (yi m c i) (m i) :=
  (startPost i).ok_ray (c i) (by positivity)

lemma ok_Q (hm : ∀ i, 0 < m i) : (fr a).OK (Q m c) :=
  Frame.OK.sum (fun i _ => (ok_yi (hm i)).ok)
    (fun _ _ _ _ h => apart h)

lemma mark_Q (hm : ∀ i, 0 < m i) :
    (Q m c).onSet (fr a).mark =
      ∑ i, (m i : ℚ) • (startPost i).sq := by
  unfold Q fr
  rw [Frame.OK.mark_finset_sup (fun i _ => (ok_yi (hm i)).ok)
    (fun _ _ _ _ h => apart h)]
  exact Finset.sum_congr rfl (fun i _ => (ok_yi (hm i)).mark)

/-- Cauchy-Schwarz estimate, used for marker positivity and for
the energy lower bound. -/
private lemma weighted_bound (hl : ∀ i, scale v ≤ m i)
    {r : ℚ} (h0 : 0 ≤ r) (hr : r ≤ 10) (w : Fin a → QRow ℕ) :
    r • (depth a : ℚ) • (∑ i, (v i : ℚ) • w i).sq ≤
      ∑ i, (m i : ℚ) • (w i).sq := by
  rw [smul_smul]
  refine (smul_le_smul_of_nonneg_left (QMat.sq_sum_rat_le _ _ w)
    (mul_nonneg h0 (Nat.cast_nonneg (depth a)))).trans ?_
  rw [← mass_cast, smul_smul, Finset.smul_sum]
  refine Finset.sum_le_sum fun i _ =>
    smul_le_smul_of_nonneg_right ?_ (QMat.sq_nonneg _)
  refine le_trans ?_ (show (scale v : ℚ) ≤ _ by exact_mod_cast hl i)
  simp only [scale, Nat.cast_mul, Nat.cast_ofNat]
  gcongr

lemma fits_four (hm : ∀ i, 0 < m i) (hl : ∀ i, scale v ≤ m i) :
    (fr a).Fits (Q m c) ((4 : ℚ) • S v) := by
  have hq := ok_Q (c := c) hm
  have hw := (width_S v).rat_smul 4
  refine ⟨hq, ?_, hw.on⟩
  refine (hq.rat_smul (by norm_num : (0 : ℚ) < 1/2)).of_mark_le
    (hq.width.sub (hw.mono (fr a).mark_sub)) ?_
  rw [HMat.onSet_rat_smul, HMat.onSet_sub, (HMat.onSet_eq_self_coe ..).mpr hw.on]
  have h8 : (8:ℚ) • S v ≤ (Q m c).onSet (fr a).mark := by
    rw [mark_Q hm]
    exact weighted_bound hl (by norm_num) (by norm_num)
      (fun i => QMat.unitRow (startPost i).z)
  rw [le_sub_comm,
    show ∀ x : HMat ℕ, x - (1/2:ℚ) • x = (1/2:ℚ) • x from fun _ => by module]
  rw [show (4:ℚ)=1/2*8 by norm_num, mul_smul]
  exact smul_le_smul_of_nonneg_left h8 (by norm_num)

private def ca (c : Fin a → ℚ) (v : Fin a → ℤ) : QRow ℕ :=
  ∑ i, ((v i : ℚ) * c i) • QMat.unitRow (startPost i).u

private lemma ca_cols (c : Fin a → ℚ) (v : Fin a → ℤ) :
    (ca c v).Cols (fr a).aux := by
  refine colsCombo _ _ _ fun i => ?_
  exact Frame.aux_mono (fr_le i) (startPost i).u_mem

private lemma le_Q_add_S (hl : ∀ i, scale v ≤ m i) :
    ((depth a : ℚ)/2) • (ca c v).sq ≤ Q m c + S v := by
  let x := row v - ca c v
  have hx : (depth a : ℚ) • x.sq ≤ Q m c := by
    dsimp [x, row, ca]
    simp only [← Finset.sum_sub_distrib, mul_smul, ← smul_sub]
    simpa only [Q, yi, Post.ray, one_smul] using weighted_bound hl
      (show (0:ℚ) ≤ 1 by norm_num) (by norm_num)
      (fun i => QMat.unitRow (startPost i).z - c i • QMat.unitRow (startPost i).u)
  have ha : ca c v = row v - x := by dsimp only [x]; rw [sub_sub_cancel]
  rw [ha]
  refine le_trans (smul_le_smul_of_nonneg_left (QMat.sq_sub_le _ _) (by positivity)) ?_
  rw [smul_smul, div_mul_cancel₀ _ (by norm_num), smul_add, add_comm (Q m c)]
  exact add_le_add le_rfl hx

lemma ok_gain (hm : ∀ i, 0 < m i) : (fr a).OK (Q m c + S v) :=
  (ok_Q hm).add_nonneg ((width_S v).mono (fr a).mark_sub) (step_S v).nonneg

lemma gain (hl : ∀ i, scale v ≤ m i) (R : ℝ)
    (hc : ∀ i, 200*(a:ℝ)*R ≤ (c i : ℝ)^2) :
    ∃ G : HMat ℕ, G.On (fr a).aux ∧ G ≤ Q m c + S v ∧
      10*(a:ℝ)*R * scale v ≤ ⟪G, (fr a).gram⟫ := by
  refine ⟨_, ?_, le_Q_add_S hl, ?_⟩
  · exact (ca_cols c v).sq.rat_smul _
  rw [← Rat.cast_smul_eq_qsmul ℝ, real_inner_smul_left, Frame.inner_sq_gram]
  have hx : ca c v * (fr a).incidence =
      ∑ i, ((v i : ℝ) * c i) • QMat.unitRow (i,(0:Fin 4)) := by
    rw [ca, QMat.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : QMat.unitRow (startPost i).u * (fr a).incidence =
        QMat.unitRow (i,(0:Fin 4)) :=
      (fr a).unitRow_mul_incidence (l := (startPost i).lane)
        ((fr_le i).2 (by simp)) 0
    rw [← Rat.cast_smul_eq_qsmul ℝ, QMat.smul_mul, h]
    push_cast
    rfl
  rw [hx, QMat.norm_sq_sum_unitRow _ _ _ (fun _ _ h => congrArg Prod.fst h)]

  have hz : (mass v : ℝ) * (200*(a:ℝ)*R)
      ≤ ∑ i, ((v i : ℝ) * c i)^2 := by
    rw [mass_cast, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (hc i) (sq_nonneg _)
  push_cast
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (show (0 : ℝ) ≤ (depth a)/2 by positivity))
  rw [scale]
  push_cast
  exact le_of_eq (by ring)

end OAI.NumberTheory.BSD.RADCOM.C15.Endpoint
