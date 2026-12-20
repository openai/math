module

public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.Box

set_option autoImplicit false
noncomputable section
@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Witt
open Tape Filter Set Topology

variable {p : Nat.Primes}

section Shift
variable {I J : Band} {r : ℝ} {j : ℤ}

lemma prime_pos (p : Nat.Primes) : 0 < (p.val : ℝ) := by exact_mod_cast p.prop.pos

lemma ell_lt_lg (I : Band) (p : Nat.Primes) : I.ell < lg p :=
  calc
    _ ≤ 0.54 := I.ell_le
    _ < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    _ ≤ _ := Real.log_le_log (by norm_num) (by exact_mod_cast p.prop.two_le)

lemma active_iff_log (hr : 0 < r) :
    Active p I r j ↔ -Real.log r - j * lg p ∈ I.oc := by
  rw [Active, Real.log_mul (zpow_pos (prime_pos p) j).ne' hr.ne', Real.log_zpow, lg,
    neg_add_rev, sub_eq_add_neg]

lemma active_iff (hr : 0 < r) :
    Active p I r j ↔ (p.val : ℝ)^j * r ∈ Ico I.nuHi⁻¹ I.nuLo⁻¹ := by
  have hp := mul_pos (zpow_pos (prime_pos p) j) hr
  rw [Active, Band.oc, mem_Ioc, and_comm, neg_le, lt_neg, ← Real.exp_le_exp,
    ← Real.exp_lt_exp, Real.exp_log hp, Real.exp_neg, Real.exp_neg]
  rfl

lemma Active.mono (h : Active p I r j) (hIJ : I ≤ J) :
    Active p J r j := ⟨hIJ.1.trans_lt h.1, h.2.trans hIJ.2⟩

lemma Active.translate (h : Active p I r j) (hr : 0 < r) (k : ℤ) :
    Active p (I.translate (-(k:ℝ) * lg p)) r (j+k) := by
  rw [active_iff_log hr] at h ⊢
  simpa [Band.oc, add_mul, sub_add_eq_sub_sub] using h

lemma Active.eq (h : Active p I r j) (hr : 0 < r) {k : ℤ} (h' : Active p I r k) :
    j = k := by
  have hup : I.hi ≤ I.lo + lg p := by
    rw [add_comm, ← sub_le_iff_le_add]
    exact (ell_lt_lg I p).le
  have imp (l : ℤ) (hl : Active p I r l) :
      -Real.log r - l • lg p ∈ Ioc I.lo (I.lo + lg p) := by
    rw [active_iff_log hr] at hl
    rw [zsmul_eq_mul]
    exact ⟨hl.1,hl.2.trans hup⟩
  exact (existsUnique_sub_zsmul_mem_Ioc (lg_pos p) _ _).unique (imp _ h) (imp _ h')

/-- At least one active pair for a period partition. -/
lemma active_period (hr : 0 < r) {a : ℝ} {ι : Type*} {f : ι → Band}
    (hf : Band.Partition a (a + lg p) f) :
    ∃ i j, Active p (f i) r j := by
  obtain ⟨j,hj⟩ := (existsUnique_sub_zsmul_mem_Ioc (lg_pos p) (-Real.log r) a).exists
  rw [zsmul_eq_mul, ← hf.union_oc, mem_iUnion] at hj
  obtain ⟨i,hi⟩ := hj
  exact ⟨i,j,(active_iff_log hr).mpr hi⟩

/-- Finite set of shifts covering one shell. -/
def shifts (p : Nat.Primes) (I : Band) : Finset ℤ :=
  Finset.Icc ⌊(-I.hi-lg p) / lg p⌋ ⌈-I.lo / lg p⌉

lemma Active.mem_shifts (h : Active p I r j) (hr : r ∈ Icc 1 (p.val : ℝ)) :
    j ∈ shifts p I := by
  have hp : 0 < r := one_pos.trans_le hr.1
  have hlo := Real.log_nonneg hr.1
  have hhi : Real.log r ≤ lg p := Real.log_le_log hp hr.2
  obtain ⟨h₁,h₂⟩ := (active_iff_log hp).mp h
  rw [shifts, Finset.mem_Icc]
  constructor
  · rw [← Int.cast_le (R := ℝ)]
    exact (Int.floor_le _).trans ((div_le_iff₀ (lg_pos p)).mpr (by linarith))
  · rw [← Int.cast_le (R := ℝ)]
    refine le_trans ?_ (Int.le_ceil _)
    rw [le_div_iff₀ (lg_pos p)]
    linarith

/-- Box kernel at an active sample. -/
lemma boxCoord_active {F : Type} [Field F] (σ : F →+* OAI.NumberTheory.RankCircuits.Cp p)
    {B : Box} (t : ℝ) {i : ℕ} {m : Mesh p i} (h : Active p B.band m.r j) :
    boxCoord σ B t m = jet σ j (layers B i) (m.depth t) :=
  le_antisymm (iInf₂_le j h) (le_iInf₂ fun _ hk => (h.eq m.r_pos hk) ▸ le_rfl)

lemma boxCoord_inactive {F : Type} [Field F] (σ : F →+* OAI.NumberTheory.RankCircuits.Cp p)
    {B : Box} (t : ℝ) {i : ℕ} {m : Mesh p i} (h : ¬ ∃ j, Active p B.band m.r j) :
    boxCoord σ B t m = ⊤ :=
  top_unique (le_iInf₂ fun j hj => (h ⟨j,hj⟩).elim)

end Shift

/-- For almost every point of the shell, snap eventually has the same
activity (all shifts). -/
lemma ae_active_snap (p : Nat.Primes) (I : Band) :
    ∀ᵐ x ∂(MeasureTheory.volume.restrict (Ico 1 (p.val : ℝ))),
      ∀ᶠ i in atTop, ∀ j, Active p I (Mesh.snap p i x).r j ↔ Active p I x j := by
  have hae (j : ℤ) : ∀ᵐ x : ℝ ∂MeasureTheory.volume,
      (p.val : ℝ)^j*x ≠ I.nuHi⁻¹ ∧ (p.val : ℝ)^j*x ≠ I.nuLo⁻¹ := by
    have aux (a : ℝ) : ∀ᵐ x : ℝ ∂MeasureTheory.volume, (p.val : ℝ)^j*x ≠ a := by
      rw [MeasureTheory.ae_iff]
      simp_rw [not_not, mul_comm ((p.val : ℝ)^j),
        ← eq_div_iff (zpow_pos (prime_pos p) j).ne']
      simp
    exact (aux _).and (aux _)
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ico,
      MeasureTheory.ae_restrict_of_ae (MeasureTheory.ae_all_iff.mpr hae)] with x hx h
  have hxp : 0 < x := one_pos.trans_le hx.1
  have ev (j : ℤ) : ∀ᶠ i in atTop, Active p I (Mesh.snap p i x).r j ↔ Active p I x j := by
    simp only [active_iff (Mesh.r_pos _), active_iff hxp, mem_Ico]
    have t := (Mesh.tendsto_snap hx).const_mul ((p.val : ℝ)^j)
    rcases lt_or_gt_of_ne (h j).1 with hlo|hlo
    · exact (t.eventually (gt_mem_nhds hlo)).mono fun i hi => by
        simp [not_le.mpr hlo,not_le.mpr hi]
    rcases lt_or_gt_of_ne (h j).2 with hhi|hhi
    · filter_upwards [t.eventually (le_mem_nhds hlo),t.eventually (gt_mem_nhds hhi)] with i hi hi'
      simp [hi,hi',hlo.le,hhi]
    · exact (t.eventually (le_mem_nhds hhi)).mono fun i hi => by
        simp [not_lt.mpr hhi.le,not_lt.mpr hi]
  filter_upwards [(eventually_all_finset (shifts p I)).mpr (fun j _ => ev j)] with i hi j
  constructor
  · intro h'
    exact (hi j (h'.mem_shifts (Ico_subset_Icc_self (Mesh.r_mem _)))).mp h'
  · intro h'
    exact (hi j (h'.mem_shifts (Ico_subset_Icc_self hx))).mpr h'

section Precision
variable {s t : ℝ}

/-- Nominal depth, before multiplying by mesh sample r. -/
def nominal (p : Nat.Primes) (t : ℝ) (i : ℕ) : ℝ := lg p * radixExp p t i

lemma nominal_nonneg (p : Nat.Primes) (t : ℝ) (i : ℕ) : 0 ≤ nominal p t i :=
  mul_nonneg (lg_pos p).le (Nat.cast_nonneg _)

lemma tendsto_nominal (p : Nat.Primes) (ht : 0 ≤ t) :
    Tendsto (fun i => nominal p t i / n i) limFilter (𝓝 t) := by
  simpa only [mul_div_assoc, nominal, mul_div_cancel₀ _ (lg_pos p).ne']
    using (tendsto_radixExp p ht).const_mul (lg p)

lemma Mesh.depth_eq {i : ℕ} (m : Mesh p i) (t : ℝ) :
    m.depth t = m.r * nominal p t i := rfl

lemma Mesh.depth_nonneg {i : ℕ} (m : Mesh p i) (t : ℝ) : 0 ≤ m.depth t :=
  mul_nonneg m.r_pos.le (nominal_nonneg ..)

lemma Mesh.depth_zero {i : ℕ} (m : Mesh p i) : m.depth 0 = 0 := by
  simp [Mesh.depth,radixExp_zero]

lemma eventually_depth_add (p : Nat.Primes) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∀ᶠ i in limFilter, ∀ m : Mesh p i, m.depth (s+t) = m.depth s + m.depth t := by
  filter_upwards [eventually_radixExp_add p hs ht] with i hi m
  simp [Mesh.depth,hi,mul_add]

lemma eventually_depth_mono (p : Nat.Primes) (hst : s ≤ t) :
    ∀ᶠ i in limFilter, ∀ m : Mesh p i, m.depth s ≤ m.depth t := by
  rcases le_total 0 s with hs|hs
  · filter_upwards [eventually_depth_add p hs (sub_nonneg.mpr hst)] with i hi m
    exact (by simpa only [add_sub_cancel] using hi m :
      m.depth t = m.depth s + m.depth (t-s)) ▸ le_add_of_nonneg_right (m.depth_nonneg _)
  · refine Eventually.of_forall fun i m => ?_
    have : m.depth s = m.depth 0 := by simp [Mesh.depth,radixExp,hs]
    rw [this,m.depth_zero]
    exact m.depth_nonneg _

lemma layers_mono {A B : Box} (h : A.h ≤ B.h) (i : ℕ) : layers A i ≤ layers B i :=
  Nat.ceil_mono (mul_le_mul_of_nonneg_left h (n_pos_real i).le)

lemma tendsto_layers (B : Box) :
    Tendsto (fun i => layers B i / (n i : ℝ)) limFilter (𝓝 B.h) := by
  have hi : Tendsto (fun i => B.h + 1 / (n i : ℝ)) limFilter (𝓝 B.h) := by
    simpa using (tendsto_const_div_n 1).const_add B.h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi (fun i => ?_) (fun i => ?_)
  · rw [le_div_iff₀ (n_pos_real i), mul_comm]
    exact Nat.le_ceil _
  rw [div_le_iff₀ (n_pos_real i), add_mul, div_mul_cancel₀ _ (n_pos_real i).ne',mul_comm]
  exact (Nat.ceil_lt_add_one (by positivity)).le

lemma Active.depth_le {I : Band} {i : ℕ} {m : Mesh p i} {j : ℤ}
    (h : Active p I m.r j) (t : ℝ) :
    (p.val : ℝ)^j * m.depth t ≤ nominal p t i / I.nuLo := by
  rw [Mesh.depth_eq, ← mul_assoc, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right ((active_iff m.r_pos).mp h).2.le (nominal_nonneg ..)

lemma Active.depth_ge {I : Band} {i : ℕ} {m : Mesh p i} {j : ℤ}
    (h : Active p I m.r j) (t : ℝ) :
    nominal p t i / I.nuHi ≤ (p.val : ℝ)^j * m.depth t := by
  rw [Mesh.depth_eq, ← mul_assoc, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right ((active_iff m.r_pos).mp h).1 (nominal_nonneg ..)

namespace Precise
variable {A B : Box} {w : ℝ}

lemma width_pos (hw : Precise p w B t) (ht : 0 ≤ t) : 0 < w :=
  lt_of_le_of_lt
    (add_nonneg (mul_nonneg B.h_nonneg (lg_pos p).le) (div_nonneg ht B.nuLo_pos.le)) hw

lemma of_le (hw : Precise p w B t) (hst : s ≤ t) : Precise p w B s :=
  lt_of_le_of_lt (by gcongr) hw

lemma mono (hw : Precise p w B t) {w' : ℝ} (hle : w ≤ w') : Precise p w' B t :=
  lt_of_lt_of_le hw hle

lemma box_le (hw : Precise p w B t) (ht : 0 ≤ t) (h : A ≤ B) : Precise p w A t :=
  lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_right h.2 (lg_pos p).le)
    (div_le_div_of_nonneg_left ht B.nuLo_pos (Real.exp_le_exp.mpr h.1.1))) hw

/-- Precision covers the layer count and permits both test-depth choices:
the nominal mesh-depth base, and the affine scale n*t before rounding. -/
lemma eventually (hw : Precise p w B t) (ht : 0 ≤ t) :
    ∀ᶠ i in limFilter,
      layers B i ≤ radixExp p w i ∧
      max (nominal p t i) ((n i : ℝ)*t) / B.nuLo ≤
        ((radixExp p w i : ℝ) - layers B i) * lg p := by
  have lhs : Tendsto (fun i => max (nominal p t i) ((n i : ℝ)*t) / B.nuLo / n i)
      limFilter (𝓝 (t / B.nuLo)) := by
    have h := ((tendsto_nominal p ht).max (tendsto_const_nhds (x := t))).div_const B.nuLo
    rw [max_self] at h
    refine h.congr (fun i => ?_)
    rw [div_right_comm _ B.nuLo, ← max_div_div_right (n_pos_real i).le,
      mul_div_cancel_left₀ _ (n_pos_real i).ne']
  have rhs : Tendsto (fun i => ((radixExp p w i : ℝ) - layers B i) * lg p / n i)
      limFilter (𝓝 (w - B.h * lg p)) := by
    simpa [nominal, mul_sub, sub_mul, sub_div, mul_comm _ (lg p), mul_div_assoc] using
      (tendsto_nominal p (width_pos hw ht).le).sub ((tendsto_layers B).const_mul (lg p))
  filter_upwards [lhs.eventually_lt rhs (lt_sub_iff_add_lt'.mpr hw)] with i hi
  rw [div_lt_div_iff_of_pos_right (n_pos_real i)] at hi
  refine ⟨?_,hi.le⟩
  rw [← Nat.cast_le (α := ℝ), ← sub_nonneg]
  exact nonneg_of_mul_nonneg_left
    ((div_nonneg (le_max_of_le_right (by positivity)) B.nuLo_pos.le).trans hi.le)
    (lg_pos p)

lemma eventually_depth_le (hw : Precise p w B t) (ht : 0 ≤ t) :
    ∀ᶠ i in limFilter,
      layers B i ≤ radixExp p w i ∧ ∀ (m : Mesh p i) (j : ℤ), Active p B.band m.r j →
        (p.val : ℝ)^j * m.depth t ≤ ((radixExp p w i : ℝ) - layers B i) * lg p := by
  filter_upwards [hw.eventually ht] with i hi
  exact ⟨hi.1, fun m j h => (h.depth_le t).trans
    ((div_le_div_of_nonneg_right (le_max_left ..) B.nuLo_pos.le).trans hi.2)⟩

end Precise
end Precision
end OAI.NumberTheory.BSD.RADCOM.Witt
