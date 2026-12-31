module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpatAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGlideAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsCapSysAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectralJoint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsDyadLP
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameSpheres

/-!
# The spatial calculus

Construction of `Spat.RollOps` and `Spat.WaveOps`.
The main point is that exact support (frequency sizes comparable)
lets us insert enlarged cutoffs, identically one where they matter.
Then we can work in the single-scale calculus (`Snap`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.SpatBuild

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open Micro Ultra Set Filter
open scoped ComplexConjugate ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {I J L : Type} {b : Budget} {A B p r : Hy ℝ} {m m' : ℝ} {k n : ℕ}
variable {χ ψ : ℝ → ℝ}

/-! ## Support -/

theorem chain {X : MatOp I J} {Y : MatOp L I} {j l} (h : (X ⊚ Y).get j l ≠ 0) :
    ∃ i, X.get j i ≠ 0 ∧ Y.get i l ≠ 0 := by
  by_contra! e
  apply h
  rw [MatOp.mul_get]
  exact X.produces _ _ _ (hasSum_zero.congr_fun (fun i => mul_eq_zero.mpr (or_iff_not_imp_left.mpr (e i))))

section
variable {R D x y z : ℝ}

/-- Comparability with specified constant. -/
def Near (R x y : ℝ) := y ≤ R * x ∧ x ≤ R * y

theorem Near.symm (h : Near R x y) : Near R y x := ⟨h.2, h.1⟩

theorem Near.refl (x) : Near 1 x x := by simp [Near]

theorem Near.mono (h : Near R x y) (e : R ≤ D) (hx : 0 ≤ x) (hy : 0 ≤ y) : Near D x y :=
  ⟨h.1.trans (by gcongr), h.2.trans (by gcongr)⟩

theorem Near.trans (h : Near R x y) (g : Near D y z) (hR : 1 ≤ R) (hD : 1 ≤ D) :
    Near (R * D) x z :=
  ⟨g.1.trans (by rw [mul_comm R, mul_assoc]; gcongr; exact h.1),
    h.2.trans (by rw [mul_assoc]; gcongr; exact g.2)⟩

theorem near_iff (hR : 1 ≤ R) (hy : 0 < y) :
    Near R x y ↔ x / y ∈ Icc R⁻¹ R := by
  rw [mem_Icc, le_div_iff₀ hy, div_le_iff₀ hy, inv_mul_le_iff₀ (by positivity)]
  rfl

def Band (R : ℝ) (X : SOp I J) :=
  ∀ j i, X.get j i ≠ 0 → Near R (slam j.1) (slam i.1)

variable {X X' : SOp I J}

theorem Band.mono (h : Band R X) (e : R ≤ D) : Band D X :=
  fun _ _ a => (h _ _ a).mono e (slam_pos _).le (slam_pos _).le

theorem Band.dag (h : Band R X) : Band R X† := by
  intro i j e; apply Near.symm; apply h j i
  simpa [MatOp.dag_get] using e

theorem Band.mul (h : Band R X) {Y : SOp L I} (g : Band D Y) (hR : 1 ≤ R) (hD : 1 ≤ D) :
    Band (R * D) (X ⊚ Y) := by
  intro j l e
  obtain ⟨i, a, b⟩ := chain e
  exact (h j i a).trans (g i l b) hR hD

theorem Band.colFin [BaseAPI] [Finite J] (h : Band R X) : X.ColFin :=
  fun _ => (finite_spat_le _).subset (fun _ a => (h _ _ a).2)

end

/-! ## Cutoffs -/

def rise (l u x : ℝ) := Real.smoothTransition ((x-l)/(u-l))

theorem rise_smooth (l u : ℝ) : ContDiff ℝ ∞ (rise l u) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem rise_one {l u x : ℝ} (h : l < u) (hx : u ≤ x) : rise l u x = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr h)).mpr (by linarith))

theorem rise_zero {l u x : ℝ} (h : l < u) (hx : x ≤ l) : rise l u x = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem mk_cut (hc : ContDiff ℝ ∞ χ) {l u} (hl : 0 < l)
    (hs : ∀ x, χ x ≠ 0 → x ∈ Icc l u) : RingCut χ := by
  refine ⟨hc, max 1 (max l⁻¹ u), le_max_left .., fun x e => ?_⟩
  obtain ⟨lo, hi⟩ := hs x e
  constructor
  · refine le_trans ?_ lo
    rw [inv_le_comm₀ (by positivity) hl]; exact le_max_of_le_right (le_max_left ..)
  · exact le_max_of_le_right (le_max_of_le_right hi)

theorem plateau_between {a l u b : ℝ} (ha : 0 < a) (hl : a < l) (hu : u < b) :
    ∃ χ, RingCut χ ∧ (∀ x ∈ Icc l u, χ x = 1) ∧ ∀ x, χ x ≠ 0 → x ∈ Icc a b := by
  let χ x := rise a l x * (1 - rise u b x)
  have hs x (e : χ x ≠ 0) : x ∈ Icc a b :=
    ⟨le_of_not_gt fun h => e (by simp [χ, rise_zero hl h.le]),
     le_of_not_gt fun h => e (by simp [χ, rise_one hu h.le])⟩
  refine ⟨χ, mk_cut ((rise_smooth ..).mul (contDiff_const.sub (rise_smooth ..))) ha hs, ?_, hs⟩
  intro x hx
  simp [χ, rise_one hl hx.1, rise_zero hu hx.2]

theorem plateau {R : ℝ} (hR : 1 ≤ R) :
    ∃ χ, RingCut χ ∧ ∀ x ∈ Icc R⁻¹ R, χ x = 1 := by
  obtain ⟨χ, h, e, _⟩ := plateau_between (by positivity) (half_lt_self (show 0 < R⁻¹ by positivity))
    (lt_add_one R)
  exact ⟨χ, h, e⟩

theorem enlarge {R D : ℝ} (hR : 1 ≤ R) (hD : 1 ≤ D) :
    Icc R⁻¹ R ⊆ Icc (D * R)⁻¹ (D * R) :=
  have e := le_mul_of_one_le_left (by positivity : 0 ≤ R) hD
  Icc_subset_Icc (by gcongr) e

section
variable (p : ℝ) {Z : SOp I J}

theorem ring_keep_left (h : ∀ j i, Z.get j i ≠ 0 → χ (slam j.1 / p) = 1) :
    ringOp χ p ⊚ Z = Z := by
  refine MatOp.ext fun j i => ?_
  rw [ringOp, MatOp.diag_mul_get]
  by_cases e : Z.get j i = 0
  · simp [e]
  · simp [h j i e]

theorem ring_keep_right (h : ∀ j i, Z.get j i ≠ 0 → χ (slam i.1 / p) = 1) :
    Z ⊚ ringOp χ p = Z := by
  refine MatOp.ext fun j i => ?_
  rw [ringOp, MatOp.mul_diag_get]
  by_cases e : Z.get j i = 0
  · simp [e]
  · simp [h j i e]
end

/-! ## Localization, and multiplication -/

theorem one_small (hp : Ev (1 ≤ p)) : 1 ≲[b] p :=
  .of_le (.of_forall zero_le_one) hp

theorem basic_range (hp : Ev (1 ≤ p)) : SnapRange b p 1 :=
  ⟨hp, .of_forall le_rfl, one_small hp⟩

variable [HPeriod] [Fintype I] [Fintype J] [Fintype L]
  {X X' : Hy (SOp I J)} {a a' : Hy (Page.space.Sym I J)}

theorem band (h : Roll b A m k X a) : ∃ R : ℝ, 1 ≤ R ∧ Ev (Band R X) := by
  obtain ⟨R, hr⟩ := h.supp
  exact ⟨_, le_max_left 1 R, hr.mono fun h => Band.mono h (le_max_right ..)⟩

section
variable [SnapAPI]

/-- Localized on the output of Y: insert a plateau on the output of X. -/
theorem compose {Y : Hy (SOp L I)} {f : Hy (Page.space.Sym L I)} (h : Roll b A m k X a)
    (g : Snap .space b B p r (n+96) k Y f)
    (hs : SnapRange b p r)
    (R : ℝ) (hR : 1 ≤ R)
    (hout : Ev (∀ j i, Y.get j i ≠ 0 → slam j.1 / p ∈ Icc R⁻¹ R))
    (hf : Ev (∀ q ξ, f q ξ ≠ 0 → rad ξ ∈ Icc R⁻¹ R)) :
    Snap .space b ((A * p^m) * B) p r n k (X ⊚ Y) (fun q ξ => a q (p • ξ) * f q ξ) := by
  obtain ⟨D, hD, hd⟩ := band h
  obtain ⟨χ, hχ, e⟩ := plateau (one_le_mul_of_one_le_of_one_le hD hR)
  have s := (h.left hχ hs.hp (n+64)).adjust hs.hp .rfl (one_small hs.hr) le_rfl le_rfl
  refine (s.mul (g.lower hs.hp (by omega)) hs).congr ?_ ?_
  · filter_upwards [hd, hout, hs.hp] with _ hd hout hp
    rw [ringOp, MatOp.diag_mul_assoc]
    refine ring_keep_left _ fun j l t => ?_
    obtain ⟨i, x, y⟩ := chain t
    exact e _ ((near_iff (by bound) (by positivity)).mp
      ((hd _ _ x).trans ((near_iff hR (by positivity)).mpr (hout _ _ y)) hD hR))
  · filter_upwards [hf] with _ hf
    funext q ξ
    by_cases z : f q ξ = 0
    · simp [z]
    · rw [ringSym, e _ (enlarge hR hD (hf q ξ z)), one_smul]

/-- Localized on the input of Y: insert a plateau between. -/
theorem compose' {Y : Hy (SOp J L)} {f : Hy (Page.space.Sym J L)} (h : Roll b A m k X a)
    (g : Snap .space b B p r (n+96) k Y f)
    (hs : SnapRange b p r)
    (R : ℝ) (hR : 1 ≤ R)
    (hin : Ev (∀ j i, Y.get j i ≠ 0 → slam i.1 / p ∈ Icc R⁻¹ R))
    (hf : Ev (∀ q ξ, f q ξ ≠ 0 → rad ξ ∈ Icc R⁻¹ R)) :
    Snap .space b (B * (A * p^m)) p r n k (Y ⊚ X) (fun q ξ => f q ξ * a q (p • ξ)) := by
  obtain ⟨χ, hχ, e⟩ := plateau hR
  have s := (h.left hχ hs.hp (n+64)).adjust hs.hp .rfl (one_small hs.hr) le_rfl le_rfl
  refine ((g.lower hs.hp (by omega)).mul s hs).congr ?_ ?_
  · filter_upwards [hin] with _ hin
    rw [ringOp, ← MatOp.mul_diag_assoc, ← ringOp,
      ring_keep_right _ (fun _ _ t => e _ (hin _ _ t))]
  · filter_upwards [hf] with _ hf
    funext q ξ
    by_cases z : f q ξ = 0
    · simp [z]
    · rw [ringSym, e _ (hf q ξ z), one_smul]

theorem mul {Y : Hy (SOp L I)} {f : Hy (Page.space.Sym L I)}
    (h : Roll b A m k X a) (g : Roll b B m' k Y f) :
    Roll b (A * B) (m + m') k (X ⊚ Y) (fun q ξ => a q ξ * f q ξ) := by
  obtain ⟨D, hD, hd⟩ := band h
  constructor
  · obtain ⟨R, hR, hr⟩ := band g
    refine ⟨D * R, ?_⟩
    filter_upwards [hd, hr] with _ hd hr using hd.mul hr hD hR
  intro χ hχ p hp n
  obtain ⟨R, hR, hr⟩ := hχ.supp
  refine ((compose' g (h.left hχ hp _) (basic_range hp) (D*R) (by bound) ?_ ?_).mono ?_).congr
    (.of_forall (MatOp.diag_mul_assoc ..))
    (.of_forall (by intro; funext q ξ; rw [ringSym, ringSym, Matrix.smul_mul]))
  · filter_upwards [hd, hp] with _ hd hp
    intro j i e
    rw [ringOp, MatOp.diag_mul_get, mul_ne_zero_iff, Complex.ofReal_ne_zero] at e
    exact (near_iff (by bound) (by positivity)).mp
      ((hd j i e.2).symm.trans ((near_iff hR (by positivity)).mpr (hr _ e.1)) hD hR)
  · refine .of_forall (fun q ξ e => enlarge hR hD (hr _ (fun t => e ?_)))
    rw [ringSym,t,zero_smul]
  · refine .of_ev_eq ?_
    filter_upwards [hp] with _ hp
    rw [Real.rpow_add (by positivity)]; ring

end

/-- A single cutoff with scalar profile. Used also for the wave tests. -/
structure Test (b : Budget) (χ : ℝ → ℝ) (p : Hy ℝ) [DecidableEq I] (T : Hy (SOp I I)) : Prop where
  snap (n k : ℕ) : Snap .space b 1 p 1 n k T (fun _ ξ => χ (rad ξ) • 1)
  loc : ∃ R : ℝ, 1 ≤ R ∧ (∀ x, χ x ≠ 0 → x ∈ Icc R⁻¹ R) ∧
    Ev (∀ j i, T.get j i ≠ 0 → slam j.1 / p ∈ Icc R⁻¹ R ∧ slam i.1 / p ∈ Icc R⁻¹ R)

theorem test [GlideAPI] [DecidableEq I] (hc : RingCut χ) (hp : Ev (1 ≤ p)) :
    Test b χ p (ringOp (I := I) χ p) where
  snap n _ := Glide.SpatialTheory.snap_ring hc hp n
  loc := by
    obtain ⟨R, hR, hr⟩ := hc.supp
    refine ⟨R, hR, hr, .of_forall ?_⟩
    intro _ j i e
    rw [ringOp, MatOp.diag_get, mul_ne_zero_iff, Complex.ofReal_ne_zero, unit_apply] at e
    split at e
    · subst j; exact ⟨hr _ e.1, hr _ e.1⟩
    · exact (e.2 rfl).elim

section
variable [SnapAPI]

theorem Test.right [DecidableEq I] {T : Hy (SOp I I)} (t : Test b χ p T)
    (h : Roll b A m k X a) (hp : Ev (1 ≤ p)) (n) :
    Snap .space b (A * p^m) p 1 n k (X ⊚ T) (ringSym χ p a) := by
  obtain ⟨R, hR, hr, ht⟩ := t.loc
  refine ((compose h (t.snap ..) (basic_range hp) R hR
    (ht.mono fun h j i e => (h j i e).1) (.of_forall ?_)).mono ?_).congr (.of_forall rfl) (.of_forall ?_)
  · exact fun _ _ e => hr _ (fun z => e (by rw [z, zero_smul]))
  · simpa only [mul_one] using Budget.Bound.rfl
  · intro; funext q ξ; simp [ringSym]

theorem Test.left [DecidableEq J] {T : Hy (SOp J J)} (t : Test b χ p T)
    (h : Roll b A m k X a) (hp : Ev (1 ≤ p)) (n) :
    Snap .space b (A * p^m) p 1 n k (T ⊚ X) (ringSym χ p a) := by
  obtain ⟨R, hR, hr, ht⟩ := t.loc
  refine ((compose' h (t.snap ..) (basic_range hp) R hR
    (ht.mono fun h j i e => (h j i e).2) (.of_forall ?_)).mono ?_).congr (.of_forall rfl) (.of_forall ?_)
  · exact fun _ _ e => hr _ (fun z => e (by rw [z, zero_smul]))
  · simpa only [one_mul] using Budget.Bound.rfl
  · intro; funext q ξ; simp [ringSym]

theorem test_comm [KernelAPI] [DecidableEq I] [DecidableEq J] {S : Hy (SOp J J)} {T : Hy (SOp I I)}
    (s : Test b χ p S) (t : Test b χ p T) (h : Roll b A m k X a) (hp : Ev (1 ≤ p)) :
    OMB b 1 1 (S ⊚ X - X ⊚ T) (A * p^(m-1)) := by
  have e := (s.left h hp (5+16)).sub (t.right h hp _) (by decide)
  simp only [sub_self] at e
  refine ((e.gain (basic_range hp)).mono (.of_ev_eq ?_)).omb
    (hp.mono fun h => by positivity) le_rfl
  filter_upwards [hp] with _ hp
  rw [Real.rpow_sub (by positivity), Real.rpow_one]; ring

theorem dag_of_right (hb : ∃ D, Ev (Band D X))
    (hs : ∀ {χ}, RingCut χ → ∀ {p : Hy ℝ}, Ev (1 ≤ p) → ∀ n,
      Snap .space b (A * p^m) p 1 n k (X ⊚ ringOp χ p) (ringSym χ p a)) :
    Roll b A m k X† (fun q ξ => (a q ξ)ᴴ) where
  supp := hb.imp fun _ h => h.mono fun h => h.dag
  left := by
    intro χ hc p hp n
    refine ((hs hc hp _).dag (basic_range hp)).congr (.of_forall ?_) (.of_forall ?_)
    · intro; rw [ringOp, MatOp.dag_mul, MatOp.dag_diag]
      congr 2; funext; simp
    · intro; funext; simp [ringSym]

variable [GlideAPI]

theorem right (h : Roll b A m k X a) (hc : RingCut χ) (hp : Ev (1 ≤ p)) (n) :
    Snap .space b (A * p^m) p 1 n k (X ⊚ ringOp χ p) (ringSym χ p a) := by
  classical exact (test hc hp).right h hp n

theorem dag (h : Roll b A m k X a) :
    Roll b A m k X† (fun q ξ => (a q ξ)ᴴ) :=
  dag_of_right h.supp (fun hc => right h hc)

theorem sandwich (h : Roll b A m k X a) (hc : RingCut χ) (hd : RingCut ψ) (hp : Ev (1 ≤ p)) (n) :
    Snap .space b (A * p^m) p 1 n k (ringOp χ p ⊚ X ⊚ ringOp ψ p) (ringSym (χ*ψ) p a) := by
  classical
  refine ((((test hc hp).snap ..).mul (right h hd hp _) (basic_range hp)).mono
    (by simpa only [one_mul] using Budget.Bound.rfl)).congr (.of_forall rfl) (.of_forall ?_)
  intro; funext q ξ
  rw [ringSym, ringSym, Matrix.smul_mul, Matrix.one_mul, smul_smul, Pi.mul_apply]

end

/-! ## Linear operations -/

section
variable [SnapAPI]

theorem adjust {b' k'} (h : Roll b A m k X a) (hb : b ≤ b') (hc : A ≲[b'] B)
    (hm : m ≤ m') (hk : k' ≤ k) : Roll b' B m' k' X a where
  supp := h.supp
  left hχ _ hp n := ((h.left hχ hp n).mono_budget hb).adjust hp (hc.mul
    (.of_le (hp.mono fun h => by positivity) (hp.mono fun h =>
      Real.rpow_le_rpow_of_exponent_le h hm))) .rfl le_rfl hk

/-- Congruence; the symbols need only agree away from zero (on each
standard exterior). -/
theorem congr (h : Roll b A m k X a) (e : Ev (X = X'))
    (ha : ∀ c : ℝ, 0 < c → Ev (∀ q ξ, c ≤ rad ξ → a q ξ = a' q ξ)) :
    Roll b A m k X' a' where
  supp := h.supp.imp fun D h => by
    filter_upwards [h,e] with _ h e; rwa [← e]
  left := by
    intro χ hc p hp n
    obtain ⟨D, hD, hd⟩ := hc.supp
    refine (h.left hc hp n).congr (e.mono fun e => by rw [e]) ?_
    filter_upwards [hp,ha D⁻¹ (by positivity)] with _ hp ha
    funext q ξ
    rw [ringSym, ringSym]
    by_cases z : χ (rad ξ) = 0
    · simp [z]
    rw [ha]
    rw [rad_smul, abs_of_pos (by positivity)]
    exact (hd _ z).1.trans (le_mul_of_one_le_left (rad_nonneg _) hp)

theorem zero : Roll b A m k (I := I) (J := J) 0 0 where
  supp := ⟨1, .of_forall (fun _ _ e => (e rfl).elim)⟩
  left _ _ _ _ := Snap.zero.congr (.of_forall (MatOp.mul_zero _).symm)
    (.of_forall (by intro; funext; simp [ringSym]))

theorem add (h : Roll b A m k X a) (g : Roll b A m k X' a') :
    Roll b A m k (X + X') (a + a') where
  supp := by
    obtain ⟨R, hr⟩ := h.supp
    obtain ⟨D, hd⟩ := g.supp
    refine ⟨max R D, ?_⟩
    filter_upwards [hr, hd] with _ hr hd
    intro j i e
    by_cases z : X.get j i = 0
    · rw [MatOp.add_get, z, zero_add] at e; exact Band.mono hd (le_max_right ..) j i e
    · exact Band.mono hr (le_max_left ..) j i z
  left hc _ hp n :=
    (((h.left hc hp (n+5)).add (g.left hc hp _) (by omega)).lower hp (by omega)).congr
      (.of_forall (MatOp.mul_add ..).symm)
      (.of_forall (by intro; funext q ξ; simp [ringSym, smul_add]))

theorem neg (h : Roll b A m k X a) : Roll b A m k (-X) (-a) where
  supp := h.supp.imp fun _ h => h.mono (fun h j i e => h j i (by simpa [MatOp.neg_get] using e))
  left hc _ hp n := (h.left hc hp n).neg.congr (.of_forall (MatOp.mul_neg ..).symm)
    (.of_forall (by intro; funext q ξ; simp [ringSym]))

theorem smul (h : Roll b A m k X a) (c : Hy ℂ) :
    Roll b (‖c‖ * A) m k (c • X) (c • a) where
  supp := h.supp.imp fun _ h => h.mono (fun h j i e => h j i (fun z => e (by
    rw [MatOp.smul_get,z,smul_zero])))
  left hc _ hp n := by
    simp only [mul_assoc]
    refine ((h.left hc hp n).smul .rfl).congr (.of_forall ?_) (.of_forall ?_)
    · intro; rw [MatOp.mul_smul]
    · intro; funext q ξ; simp only [Pi.smul_apply, ringSym]; rw [smul_comm]

omit [SnapAPI] in
theorem one [GlideAPI] [DecidableEq I] :
    Roll b 1 0 k (I := I) (J := I) 1 (fun _ _ => 1) where
  supp := by
    refine ⟨1, .of_forall ?_⟩
    intro _ j i e
    rw [MatOp.one_get, unit_apply] at e
    split at e
    · subst j; exact Near.refl _
    · exact (e rfl).elim
  left hc _ hp n := by
    simp only [MatOp.mul_one, Real.rpow_zero, mul_one]
    exact (test hc hp).snap _ _

end

/-! ## Symmetries -/

theorem bar [SnapAPI] (h : Roll b A m k X a) :
    Roll b A m k (sbarMat X) (fun q ξ => (a q (-ξ)).map conj) where
  supp := by
    refine h.supp.imp fun _ h => h.mono (fun h j i e => ?_)
    rw [sbarMat, Signed.bars_get, mul_ne_zero_iff, map_ne_zero_iff _ (starRingEnd ℂ).injective] at e
    exact h (sbarSigned.idx j) (sbarSigned.idx i) e.2
  left hc p hp n := by
    refine (((h.left hc hp (n+5)).sbar (by omega)).lower hp (by omega)).congr
      (.of_forall ?_) (.of_forall ?_)
    · refine MatOp.ext fun j i => ?_
      rw [sbarMat, ringOp, MatOp.diag_mul_get, Signed.bars_get, Signed.bars_get,
        MatOp.diag_mul_get, map_mul, Complex.conj_ofReal, mul_left_comm]
      rfl
    · intro; ext; simp [ringSym, rad_neg]

theorem cbar [SnapAPI] [Swap I] [Swap J] (h : Roll b A m k X a) :
    Roll b A m k (scbarMat X)
      (fun q ξ => .of fun j i => conj (a q (-ξ) (Swap.rev j) (Swap.rev i))) where
  supp := (bar h).supp.imp fun _ h => h.mono (fun h j i e => by
    rw [scbarMat_get] at e; specialize h _ _ e; exact h)
  left hc p hp n := by
    have e : 5 ≤ n+5 := by omega
    refine ((Snap.cell_iff e).mpr fun j i =>
      ((Snap.cell_iff e).mp ((bar h).left hc hp _) (Swap.rev j) (Swap.rev i)).congr
        (.of_forall ?_) (.of_forall rfl)).lower hp (by omega)
    intro; refine MatOp.ext ?_
    rintro ⟨l, _⟩ ⟨s, _⟩
    change (_ ⊚ _).get _ _ = (_ ⊚ _).get _ _
    simp only [ringOp, MatOp.diag_mul_get, scbarMat_get]

section
omit [HPeriod] [Fintype I]

theorem reflect_supp (r : Reflection) (j i : S3.Freq × I)
    (h : (sreflectOp r).get j i ≠ 0) : slam j.1 = slam i.1 := by
  have m : smirrorOp.get j i ≠ 0 := by
    cases r
    · exact h
    · rw [sreflectOp, soppositeOp, MatOp.diag_mul_get, mul_ne_zero_iff] at h
      exact h.2
  classical
  rw [smirror_signed, Signed.op_get, mul_ne_zero_iff, unit_apply] at m
  split at m
  · subst i; rfl
  · exact (m.2 rfl).elim

theorem reflect_band (r : Reflection) : Band 1 (sreflectOp (I := I) r) :=
  fun _ _ e => by rw [reflect_supp r _ _ e]; exact Near.refl _

theorem reflect_ring (r : Reflection) (χ : ℝ → ℝ) (p : ℝ) :
    sreflectOp r ⊚ ringOp χ p = ringOp (I := I) χ p ⊚ sreflectOp r := by
  refine MatOp.ext fun j i => ?_
  rw [ringOp, MatOp.mul_diag_get, MatOp.diag_mul_get]
  by_cases e : (sreflectOp r).get j i = 0
  · simp [e]
  · rw [reflect_supp r j i e, mul_comm]
end

theorem reflect [SnapAPI] (h : Roll b A m k X a) (r : Reflection) :
    Roll b A m k (sreflectOp r ⊚ X ⊚ sreflectOp r)
      (fun q ξ => a (r.space q) (Reflection.rot q *ᵥ ξ)) where
  supp := by
    obtain ⟨D, hD, hd⟩ := band h
    exact ⟨_, hd.mono fun hd => (reflect_band r).mul
      (hd.mul (reflect_band r) hD le_rfl) le_rfl (by simpa)⟩
  left hc p hp n := by
    refine ((h.left hc hp _).reflect (basic_range hp) r).congr (.of_forall ?_) (.of_forall ?_)
    · intro
      rw [ringOp, MatOp.diag_mul_assoc, ← MatOp.mul_diag_assoc, ← MatOp.diag_mul_assoc,
        ← ringOp, reflect_ring]
    · intro; funext q ξ
      rw [ringSym, ringSym, show Reflection.rot q = -(S3.rotate q⁻¹) from rfl,
        Matrix.mulVec_smul, Matrix.neg_mulVec, rad_neg, S3.rotate_rad]

/-! ## Sobolev estimate

Projecting sharply on the output into shells, we have an L² bound on
each term by inserting a smooth cutoff first. Both ends of the term are
localized. Thus we can vary the weights on both sides paying exactly
the expected powers; now use the square-summation criterion.
-/

section
omit [HPeriod] [Fintype I] [Fintype J]

theorem near_power {D : ℝ} (hD : 1 ≤ D) {x y : Hy ℝ}
    (h : Ev (Near D x y)) (hy : Ev (0 < y)) (s : ℝ) :
    x ^ s ≲[b] y ^ s := by
  have inv : 0 < D⁻¹ := by positivity
  have cont : ContinuousOn (fun t : ℝ => t ^ s) (Icc D⁻¹ D) :=
    continuousOn_id.rpow_const fun _ ht => Or.inl (inv.trans_le ht.1).ne'
  obtain ⟨C, hc⟩ := isCompact_Icc.exists_bound_of_continuousOn cont
  refine b.of_at (b.const C) ?_
  filter_upwards [h,hy] with _ h hy
  have e := (near_iff hD hy).mp h
  have hx := (div_pos_iff_of_pos_right hy).mp (inv.trans_le e.1)
  specialize hc _ e
  rw [Real.div_rpow hx.le hy.le, Real.norm_eq_abs, abs_div, div_le_iff₀ (by positivity)] at hc
  exact hc

def shell (q : S3.Freq) : ℕ :=
  (exists_nat_pow_near (one_le_slam q) one_lt_two).choose

theorem shell_ok (q : S3.Freq) : Near 2 (slam q) (2 ^ shell q) := by
  obtain ⟨h, g⟩ := (exists_nat_pow_near (one_le_slam q) one_lt_two).choose_spec
  rw [pow_succ'] at g
  exact ⟨h.trans (by linarith [one_le_slam q]), g.le⟩

def piece (Z : SOp I J) (n : ℕ) : SOp I J :=
  MatOp.proj {j | shell j.1 = n} ⊚ Z

theorem piece_get (Z : SOp I J) (n) (j i) :
    (piece Z n).get j i = if shell j.1 = n then Z.get j i else 0 := by
  classical simp [piece, MatOp.proj_mul_get]

theorem piece_sum (Z : SOp I J) : HasSum (piece Z) Z :=
  MatOp.hasSum_iff.mpr fun j i => by
    simp only [piece_get, eq_comm (a := shell _)]
    exact hasSum_ite_eq ..

end

section
variable [KernelAPI]

theorem piece_l2 (h : Roll b A m k X a) (i : Hy ℕ) :
    OMB b 1 1 (piece X i) (A * (2 ^ i : ℝ) ^ m) := by
  obtain ⟨χ, hχ, e⟩ := plateau one_le_two
  have hp : Ev (1 ≤ (2 : ℝ)^i) := .of_forall (one_le_pow₀ one_le_two)
  have s := (h.left hχ hp 5).swift.omb (.of_forall (pow_pos zero_lt_two _)) le_rfl
  have t := (RMB.proj 1 {j | shell j.1 = i}).mul s
  simp only [one_mul] at t
  refine t.congr (.of_forall (MatOp.ext fun j l => ?_))
  rw [← piece, piece_get, piece_get]
  split_ifs with he
  · rw [ringOp, MatOp.diag_mul_get, e, Complex.ofReal_one, one_mul]
    rw [← he]
    exact (near_iff one_le_two (by positivity)).mp (shell_ok j.1)
  · rfl

theorem omb (h : Roll b A m k X a) (s : ℝ) : OMB b (spat (s+m)) (spat s) X A := by
  have t : RMSeries b.Bound (spat (s+m)) (spat s) (piece X) A := by
    refine RMSeries.dyad one_lt_two (fun k u _ v _ => ?_)
    let p : Hy ℝ := 2 ^ k
    have hp : Ev (0 < p) := .of_forall (pow_pos zero_lt_two _)
    let r := s + v - (s+m+u)
    refine RMB.trans ((piece_l2 h k).change (d := p ^ r) (fun j i e => ?_)) ?_
    · simp only [Wt.one_apply, div_one, spat_apply]
      obtain ⟨D, hD, hd⟩ := band h
      have hj : Ev (Near 2 (slam j.1) p) := e.mono fun e => by
        rw [piece_get] at e
        split at e
        · unfold p; rw [← ‹_ = k›]; exact shell_ok _
        · exact (e rfl).elim
      have hi : Ev (Near (2*D) p (slam i.1)) := by
        filter_upwards [hj, hd, e] with _ hj hd e
        refine hj.symm.trans (hd j i ?_) one_le_two hD
        rw [piece_get] at e
        split at e
        · exact e
        · exact (e rfl).elim
      refine (near_power one_le_two hj hp _).trans (.trans (.of_ev_eq ?_)
        (.mul .rfl (near_power (by bound) hi (.of_forall (slam_pos _)) _)))
      filter_upwards [hp] with _ hp
      rw [← Real.rpow_add hp, show r + _ = s + v from sub_add_cancel ..]
    · refine .of_ev_eq (.of_forall ?_)
      intro
      rw [mul_assoc, ← Real.rpow_add (pow_pos zero_lt_two _)]
      rw [show m + r = v-u by dsimp [r]; ring]
  exact t.tsum.congr (.of_forall (piece_sum _).tsum_eq)

end

omit [HPeriod] in
theorem rollOps [BaseAPI] [GlideAPI] [KernelAPI] [SnapAPI] : Spat.RollOps where
  adjust := adjust
  mono h e := adjust h le_rfl e le_rfl le_rfl
  congr h e g := congr h e (fun _ hc => g.mono fun g q ξ h => g q ξ (by
    rintro rfl; rw [rad_zero] at h; exact hc.not_ge h))
  zero := zero
  add := add
  neg := neg
  sub h g := by simpa only [sub_eq_add_neg] using add h (neg g)
  smul := smul
  sum := by
    intro _ I J _ _ b A m k α s F g h
    classical
    induction s using Finset.induction_on with
    | empty => simpa using zero
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact add (h i (by simp)) (ih fun j e => h j (Finset.mem_insert_of_mem e))
  one := one
  mul := mul
  dag := dag
  rowFin h := by obtain ⟨_, _, d⟩ := band h; exact d.mono fun d => d.dag.colFin
  colFin h := by obtain ⟨_, _, d⟩ := band h; exact d.mono fun d => d.colFin
  omb := omb
  right := right
  sandwich := sandwich
  comm_ring h hc hp := by classical exact test_comm (test hc hp) (test hc hp) h hp
  bar := bar
  snap := Glide.SpatialTheory.snap_ring
  cbar := cbar
  reflect := reflect
  snap_mul h g hp hr e := compose h g ⟨hp, hr, e⟩
  snap_mul' h g hp hr e := compose' h g ⟨hp, hr, e⟩

/-! ## Spatial wave operators

The wave frequency is comparable to the scalar frequency (degree plus one).
We can check the ring test using wave cutoffs instead.
-/

section
local notation "W" => WaveIx

def waveCut (χ : ℝ → ℝ) (p : ℝ) := sp fun _ l => χ (l / p)

section
omit [HPeriod]

theorem sense_const (r : ℝ) : senseDiag (fun _ => r) = r • 1 := by
  ext i j; simp [senseDiag, Matrix.diagonal_apply, Matrix.one_apply]

theorem tt_smul (ξ : V 3) (s : ℝ) (hs : 0 < s) : ttMat (s • ξ) = ttMat ξ := by
  have e : (rad (s • ξ))⁻¹ • (s • ξ) = (rad ξ)⁻¹ • ξ := by
    rw [rad_smul, abs_of_pos hs, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hs.ne', mul_one]
  unfold rad at e
  simp only [ttMat, helMat, helVecMat, e]

theorem wave_near {i j : ℕ} (h : degreeOK i j) :
    Near 3 (i + 1) (waveFreq i j) := by
  obtain ⟨_, f, g⟩ := degreeOK_waveFreq h
  have e := one_le_waveFreq i j
  constructor <;> norm_cast <;> omega

theorem joint_band [JointAPI] (f) : Band 1 (jointDegree f) := by
  intro j i e
  rw [slam, slam, (jointDegree_support _ e).2.1]
  exact Near.refl _

theorem insert_wave [JointAPI] {R : ℝ} (hR : 1 ≤ R)
    (hc : ∀ x, χ x ≠ 0 → x ∈ Icc R⁻¹ R)
    (he : ∀ x ∈ Icc (3*R)⁻¹ (3*R), ψ x = 1)
    (p : ℝ) (hp : 0 < p) :
    ringOp χ p ⊚ waveCut ψ p = ringOp χ p := by
  have rr : ringOp (I := W) χ p = jointDegree (fun _ i _ => χ ((i+1)/p)) :=
    (jointDegree_right (fun _ i => χ ((i+1)/p))).symm
  rw [rr, waveCut, sp_eq, jointDegree_mul]
  refine jointDegree_congr fun s i j h => ?_
  by_cases z : χ ((i+1)/p) = 0
  · simp [z]
  · rw [he, Complex.ofReal_one, mul_one]
    exact (near_iff (by bound) hp).mp
      ((wave_near h).symm.trans ((near_iff hR hp).mpr (hc _ z)) (by norm_num) hR)

end

variable [GlideAPI] [JointAPI]

omit [JointAPI] in
theorem snap_wave (hc : RingCut χ) (hp : Ev (1 ≤ p)) (n) :
    Snap .space b 1 p 1 n k (waveCut χ p) (fun _ ξ => χ (rad ξ) • 1) ∧
    Snap .space b 1 p 1 n k (sprojectTT ⊚ waveCut χ p) (fun _ ξ => χ (rad ξ) • ttMat ξ) := by
  obtain ⟨R, hR, hr⟩ := hc.supp
  simpa only [sense_const, Matrix.mul_smul, Matrix.mul_one, waveCut] using
    (snap_sp (f := fun _ x => χ x) (fun _ => Complex.ofRealCLM.contDiff.comp hc.smooth)
      ⟨R, hR, fun _ _ e => hr _ (Complex.ofReal_ne_zero.mp e)⟩ hp n)

theorem wave_test (hc : RingCut χ) (hp : Ev (1 ≤ p)) : Test b χ p (waveCut χ p) where
  snap n _ := (snap_wave hc hp n).1
  loc := by
    obtain ⟨R, hR, hr⟩ := hc.supp
    have h3 : (1 : ℝ) ≤ 3 := by norm_num
    refine ⟨3*R, by bound, fun x e => enlarge hR h3 (hr _ e), ?_⟩
    filter_upwards [hp] with _ hp
    intro j i e
    rw [waveCut, sp_eq] at e
    obtain ⟨_, he, l, ho, h⟩ := jointDegree_support _ e
    rw [slam, slam, he]
    exact and_self_iff.mpr ((near_iff (by bound) (by positivity)).mp
      ((wave_near ho).trans ((near_iff hR (by positivity)).mpr
        (hr _ (Complex.ofReal_ne_zero.mp h))) h3 hR))

variable [SnapAPI]

theorem joint_roll (f) (a : Page.space.Sym W W)
    (h : ∀ {χ}, RingCut χ → ∀ {p : Hy ℝ}, Ev (1 ≤ p) → ∀ n,
      Snap .space b (p ^ m) p 1 n k (waveCut χ p ⊚ jointDegree f) (ringSym χ p a)) :
    Roll b 1 m k (jointDegree f) a where
  supp := ⟨1, .of_forall (joint_band _)⟩
  left := by
    intro χ hc p hp n
    obtain ⟨R, hR, hr⟩ := hc.supp
    obtain ⟨ψ, hψ, e⟩ := plateau (show 1 ≤ 3*R by bound)
    refine (((test hc hp).snap ..).mul (h hψ hp _) (basic_range hp)).congr ?_ (.of_forall ?_)
    · filter_upwards [hp] with _ hp
      rw [ringOp, ← MatOp.diag_mul_assoc, ← ringOp, insert_wave hR hr e p (by positivity)]
    · intro; funext q ξ
      rw [ringSym, ringSym, Matrix.smul_mul, Matrix.one_mul]
      by_cases z : χ (rad ξ) = 0
      · simp [z]
      rw [e _ (enlarge hR (by norm_num) (hr _ z)), one_smul]

theorem roll_tt :
    Roll b 1 0 k sprojectTT (fun _ => ttMat) := by
  refine joint_roll _ _ ?_
  intro χ hc p hp n
  simp only [Real.rpow_zero]
  refine (snap_wave hc hp n).2.congr (.of_forall ?_) ?_
  · intro; rw [sprojectTT, waveCut, sp_eq, jointDegree_mul, jointDegree_mul]
    exact jointDegree_congr fun _ _ _ _ => mul_comm ..
  · filter_upwards [hp] with _ hp
    funext q ξ; rw [ringSym, tt_smul _ p (by positivity)]

theorem roll_sense (s : Sense) :
    Roll b 1 0 k (sp fun u _ => if u = s then 1 else 0) (fun _ _ => senseMat s) := by
  simp only [sp_eq]
  refine joint_roll _ _ ?_
  intro χ hc p hp n
  simp only [Real.rpow_zero]
  obtain ⟨R, hR, hr⟩ := hc.supp
  refine (snap_sp (f := fun u x => ↑(χ x) * if u = s then 1 else 0)
    (fun _ => (Complex.ofRealCLM.contDiff.comp hc.smooth).mul contDiff_const)
    ⟨R, hR, fun _ _ h => hr _ (Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul h))⟩ hp n).1.congr
    (.of_forall ?_) (.of_forall ?_)
  · intro; rw [waveCut, sp_eq, sp_eq, jointDegree_mul]
  · intro; ext; simp [ringSym, senseMat, senseDiag, Matrix.diagonal_apply]

theorem roll_freq :
    Roll b 1 1 k (sp fun _ n => n) (fun _ ξ => rad ξ • 1) := by
  simp only [sp_eq]
  refine joint_roll _ _ ?_
  intro χ hc p hp n
  obtain ⟨R, hR, hr⟩ := hc.supp
  have c : ‖(p : ℂ)‖ ≲[b] p := by simpa using Budget.Bound.abs Budget.Bound.rfl
  simp only [Real.rpow_one]
  refine (((snap_sp (f := fun _ x => ↑(χ x * x))
    (fun _ => Complex.ofRealCLM.contDiff.comp (hc.smooth.mul contDiff_id))
    ⟨R, hR, fun _ _ h => hr _ (left_ne_zero_of_mul (Complex.ofReal_ne_zero.mp h))⟩ hp n).1.smul c).mono
      (by simpa only [mul_one] using Budget.Bound.rfl)).congr ?_ ?_
  · filter_upwards [hp] with _ hp
    rw [waveCut, sp_eq, sp_eq, jointDegree_smul, jointDegree_mul]
    refine jointDegree_congr fun _ _ _ _ => ?_
    have : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    push_cast; field_simp
  · filter_upwards [hp] with _ hp
    funext q ξ
    rw [ringSym, Pi.smul_apply, Pi.smul_apply, sense_const, rad_smul, abs_of_pos (by positivity),
      Complex.coe_smul, smul_smul, smul_smul, mul_left_comm]

/-! ### Tensor reflection -/

omit [HPeriod] [GlideAPI] [JointAPI] [SnapAPI] in
theorem cm_viaWave : Cm S3 2 viaWave := by
  have h : Cm S3 2 Reflection.rot := (S3.cm_rotate.comp S3.cd_inv).neg
  have c (i j) : Cm S3 2 (fun q => (Reflection.rotT q i j : ℂ)) := by
    simpa [Reflection.rotT] using (h.matrix_elem j i).smul (cm_const (y := (1 : ℂ)))
  change Cm S3 2 (fun q => (viaWave q : W → W → ℂ))
  refine cm_pi.mpr fun i => cm_pi.mpr fun j => ?_
  simp only [viaWave, Matrix.of_apply]
  by_cases e : i.1 = j.1
  · simp only [ite_eq_left e]
    exact (c _ _).mul (c _ _)
  · simp only [ite_eq_right e]
    exact cm_const

variable [BaseAPI]

omit [HPeriod] [GlideAPI] [SnapAPI] in
theorem via_band : Band 5 (smatrixOp viaWave) := by
  have h : Band 5 (sreflectWave .wall) := by
    intro j i e
    obtain ⟨_, a, b, _⟩ := sreflectWave_support .wall e
    unfold slam
    constructor <;> norm_cast <;> omega
  have g := h.mul (reflect_band .wall) (by norm_num) le_rfl
  rw [sreflectWave, sreflectOp, MatOp.ColFin.mul_assoc colFin_smirrorOp,
    smirrorOp_mul_self, MatOp.mul_one, mul_one] at g
  exact g

theorem via_roll :
    Roll b 1 0 k (smatrixOp viaWave) (fun q _ => viaWave q) := by
  suffices h : Roll b 1 0 k (smatrixOp viaWave)† (fun q _ => (viaWave q)ᴴ) by
    simpa only [MatOp.dag_dag, Matrix.conjTranspose_conjTranspose] using dag h
  refine dag_of_right ⟨_, .of_forall via_band⟩ ?_
  intro χ hc p hp n
  simp only [Real.rpow_zero, mul_one]
  refine ((((test hc hp).snap (n+5) k).smatrix_mul (basic_range hp) cm_viaWave
    (by omega)).lower hp (by omega)).congr (.of_forall rfl) (.of_forall ?_)
  intro; funext q ξ; simp [ringSym]

theorem tensor_reflect {Z : Hy (SOp W W)} {f : Hy (Page.space.Sym W W)}
    (h : Roll b A m k Z f) (r : Reflection) :
    Roll b A m k (sreflectWave r ⊚ Z ⊚ sreflectWave r)
      (fun q ξ => viaWave q * f (r.space q) (Reflection.rot q *ᵥ ξ) * viaWave (r.space q)) := by
  have g := mul via_roll (reflect (mul h via_roll) r)
  simp only [mul_one, one_mul, add_zero, zero_add, ← Matrix.mul_assoc] at g
  refine congr g (.of_forall ?_) (fun _ _ => .of_forall (fun _ _ _ => rfl))
  intro
  rw [sreflectWave, (reflect_band r).colFin.mul_assoc,
    MatOp.RowFin.mul_assoc via_band.dag.colFin]

end

omit [HPeriod] in
theorem waveOps [BaseAPI] [SnapAPI] [GlideAPI] [KernelAPI] [JointAPI] : Spat.WaveOps where
  roll_sp_sense := roll_sense
  roll_sp_n := roll_freq
  roll_sprojectTT := roll_tt
  reflectWave := tensor_reflect
  left_wave h hc hp := (wave_test hc hp).left h hp
  right_wave h hc hp := (wave_test hc hp).right h hp
  comm_wave h hc hp := test_comm (wave_test hc hp) (wave_test hc hp) h hp
  snap_wave hc hp n := (snap_wave hc hp n).1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.SpatBuild
