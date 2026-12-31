module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Orbit.Orbit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI

/-!
# Periodization preserves the model at zoom

If a metric symbol has lattice symmetries and is realized by certain
raw representatives, applying the periodization and averaging operators
to those representatives preserves realization. The average may have
superstandard length.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Orbit

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open Ultra

open scoped Matrix Matrix.Norms.Elementwise
local notation "Raw" => V 4 → Mat 4 4
local notation "Symb" => KV 4 → KMat 4 4
variable [Zoom]

theorem read_between {a b : K} {u v z : Hy ℝ} (hu : Reads a u) (hv : Reads b v)
    (l : Ev (u ≤ z)) (r : Ev (z ≤ v)) : ∃ c : K, Reads c z := by
  have hm : Moderate (z - u) := (hv.moderate.sub hu.moderate).of_bound (.of_le
    (l.mono fun h => sub_nonneg.mpr h) (r.mono fun h => sub_le_sub_right h _))
  have hz : Moderate z := by simpa only [sub_add_cancel] using hm.add hu.moderate
  exact ⟨_, hz.reads⟩

def RepeatsK (f : K) (g : Symb) : Prop :=
  ∀ t, IntK (f * t / (2 * K.pi)) → ∀ x, g (AxK.shiftT t x) = g x

def AxesK (m : K) (g : Symb) : Prop :=
  ∀ z, IntK (m * z / (2 * K.pi)) → ∀ x, g (AxK.rot z x) = AxK.rotM z * g x * (AxK.rotM z)ᵀ

lemma readsT : Reads (2 * K.pi) (2 * Real.pi) := (Reads.ofNat 2).mul Reads.pi_const

lemma twoPi_ne : 2 * K.pi ≠ 0 := mul_ne_zero (by norm_num) K.pi_ne_zero
variable {g : Symb} {G : Hy (V 4 → Mat 4 4)} [AxK.Theory]

theorem models_wrap {f : K} {fr : Hy ℝ} (hf : 0 < f) (hr : Reads f fr)
    (m : Models g G) (h : RepeatsK f g) : Models g (wrap fr G) := by
  intro x _ y hy
  let z := f * x 0 / (2 * K.pi)
  let zr : Hy ℝ := fr * y 0 / (2 * Real.pi)
  have hz : Reads z zr := (hr.mul (hy.apply 0)).div readsT twoPi_ne
  obtain ⟨r, rd⟩ := read_between (z := Int.fract zr) Reads.zero Reads.one
    (.of_forall (Int.fract_nonneg _)) (.of_forall (Int.fract_lt_one _).le)
  have iz : IntK (z - r) :=
    ⟨⌊zr⌋, (hz.sub rd).congr (.of_forall (by intro; simp only [Int.fract, sub_sub_cancel]))⟩
  have k {u : K} {ur : Hy ℝ} (hu : Reads u ur) (i : IntK (u - z)) :
      Reads (g x) (G (Ax.shiftT (ur * (2 * Real.pi / fr) - y 0) y)) := by
    let t := u * (2 * K.pi / f) - x 0
    have hi : IntK (f * t / (2 * K.pi)) := by
      rw [show f * t / (2 * K.pi) = u - z by unfold z t; field_simp [hf.ne', K.pi_ne_zero]]
      exact i
    rw [← h t hi x]
    have sh := AxK.model_shiftT (a := (t, x)) (Set.mem_univ _)
      (((hu.mul (readsT.div hr hf.ne')).sub (hy.apply 0)).pair hy)
    exact m (Set.mem_univ _) sh
  have i : IntK (r - z) := by simpa only [neg_sub] using iz.neg
  have i' : IntK (r - 1 - z) := by
    rw [sub_right_comm]
    exact i.sub (by simp)
  rw [show g x = (1 - r) • g x + r • g x by rw [← add_smul, sub_add_cancel, one_smul]]
  exact ((Reads.one.sub rd).smul (k rd i)).add (rd.smul (k (rd.sub Reads.one) i'))

omit [Zoom] [AxK.Theory] in
private lemma bounds {m : ℝ} (hm : 0 < m) (hn : ∃ n : ℕ, m = n) (F : ℕ → Mat 4 4) (i j : Fin 4) :
    ∃ a b : ℕ, (a : ℝ) ≤ m ∧ (b : ℝ) ≤ m ∧
     (m⁻¹ • ∑ k ∈ Finset.range ⌊m⌋₊, F k) i j ∈ Set.Icc (F a i j) (F b i j) := by
  have n : (⌊m⌋₊ : ℝ) = m := by obtain ⟨_, rfl⟩ := hn; simp
  have e : (Finset.range ⌊m⌋₊).Nonempty :=
    ⟨0, Finset.mem_range.mpr (by exact_mod_cast (show (0 : ℝ) < ⌊m⌋₊ by rwa [n]))⟩
  obtain ⟨a, ha, l⟩ := Finset.exists_min_image _ (fun k => F k i j) e
  obtain ⟨b, hb, r⟩ := Finset.exists_max_image _ (fun k => F k i j) e
  refine ⟨a, b, ?_, ?_, ?_⟩
  · rw [← n]; exact_mod_cast (Finset.mem_range.mp ha).le
  · rw [← n]; exact_mod_cast (Finset.mem_range.mp hb).le
  rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  constructor
  · rw [le_inv_mul_iff₀ hm]
    simpa [n] using Finset.sum_le_sum l
  · rw [inv_mul_le_iff₀ hm]
    simpa [n] using Finset.sum_le_sum r

theorem models_average {m : K} {mr : Hy ℝ} (hm : 0 < m) (hr : Reads m mr)
    (hn : Ev (∃ n : ℕ, (mr : ℝ) = n)) (hg : Models g G) (h : AxesK m g) :
    Models g (average mr G) := by
  intro x hx y hy i j
  let F : Hy (ℕ → Mat 4 4) := fun k => pull G y (k * (2 * Real.pi / mr))
  have term (k : Hy ℕ) (hk : Ev ((k : ℝ) ≤ mr)) : Reads (g x) (F k) := by
    obtain ⟨v, hv⟩ := read_between Reads.zero hr (.of_forall (Nat.cast_nonneg _)) hk
    have iv : IntK v := ⟨↑k, hv.congr (.of_forall (by simp))⟩
    let z := v * (2 * K.pi / m)
    have rz : Reads z (k * (2 * Real.pi / mr)) := hv.mul (readsT.div hr hm.ne')
    have iz : IntK (m * z / (2 * K.pi)) := by
      rw [show m * z / (2 * K.pi) = v by unfold z; field_simp [K.pi_ne_zero]]
      exact iv
    have e : (AxK.rotM z)ᵀ * AxK.rotM z = 1 := by
      rw [AxK.transpose_rotM, ← AxK.rotM_add, neg_add_cancel, AxK.rotM_zero]
    have eq : (AxK.rotM z)ᵀ * g (AxK.rot z x) * AxK.rotM z = g x := by
      rw [h z iz]
      simp only [mul_assoc, e, mul_one]
      rw [← mul_assoc, e, one_mul]
    have rot := AxK.model_rot (Set.mem_univ _) (rz.pair hy)
    have mat := AxK.model_rotM (Set.mem_univ _) rz
    have tr : Reads (AxK.rotM z)ᵀ (Ax.rotM (k * (2 * Real.pi / mr)))ᵀ := fun i j => mat j i
    rw [← eq]
    exact (tr.matMul (hg (Set.mem_univ _) rot)).matMul mat
  obtain ⟨a, ha⟩ := ev_exists.mp (((hr.ev_pos hm).and hn).mono fun d => bounds d.1 d.2 F i j)
  obtain ⟨b, hb⟩ := ev_exists.mp ha
  have l := (term a hb.left).entry i j
  have r := (term b hb.right.left).entry i j
  have le := hb.mono fun h => h.2.2.1
  have ge := hb.mono fun h => h.2.2.2
  obtain ⟨z, hz⟩ := read_between l r le ge
  rw [le_antisymm (l.le hz le) (hz.le r ge)]
  exact hz

omit [AxK.Theory] in
theorem period_read {f t : K} {fr : Hy ℝ} (hf : f ≠ 0) (hr : Reads f fr)
    (it : IntK (f * t / (2 * K.pi))) :
    ∃ tr : Hy ℝ, Reads t tr ∧ Ev (∃ n : ℤ, fr * tr / (2 * Real.pi) = n) := by
  obtain ⟨n, hn⟩ := it
  have r : Reads t (n * (2 * Real.pi / fr)) := by
    rw [show t = f * t / (2 * K.pi) * (2 * K.pi / f) by field_simp [K.pi_ne_zero]]
    exact hn.mul (readsT.div hr hf)
  refine ⟨_, r, ?_⟩
  refine ((hr.abs).ev_pos (abs_pos.mpr hf)).mono ?_
  intro i hi
  refine ⟨n, ?_⟩
  field_simp [abs_pos.mp hi]

theorem repeatsK_of_raw {f : K} {fr : Hy ℝ} (hf : f ≠ 0) (hr : Reads f fr)
    (hg : Models g G) (repG : Ev (Repeats fr G)) : RepeatsK f g := by
  intro t it x
  obtain ⟨tr, rt, e⟩ := period_read hf hr it
  have r := hg (Set.mem_univ _) (AxK.model_shiftT (Set.mem_univ _) (rt.pair (Reads.rep x)))
  exact (r.congr ((repG.and e).mono fun d => d.1 tr d.2 (rep x))).uniq
    (hg (Set.mem_univ _) (Reads.rep x))

theorem axesK_of_raw {m : K} {mr : Hy ℝ} (hm : m ≠ 0) (hr : Reads m mr)
    (hg : Models g G) (ax : Ev (Axes mr G)) : AxesK m g := by
  intro z iz x
  obtain ⟨zr, rz, e⟩ := period_read hm hr iz
  have r := hg (Set.mem_univ _) (AxK.model_rot (Set.mem_univ _) (rz.pair (Reads.rep x)))
  have mat := AxK.model_rotM (Set.mem_univ _) rz
  have tr : Reads (AxK.rotM z)ᵀ (Ax.rotM zr)ᵀ := fun i j => mat j i
  exact (r.congr ((ax.and e).mono fun d => d.1 zr d.2 (rep x))).uniq
    ((mat.matMul (hg (Set.mem_univ _) (Reads.rep x))).matMul tr)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Orbit
