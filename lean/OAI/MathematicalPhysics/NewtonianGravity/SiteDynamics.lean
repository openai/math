module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Sites
import OAI.MathematicalPhysics.NewtonianGravity.Trop.VectorRules.TropVector
import OAI.MathematicalPhysics.NewtonianGravity.Cluster
import OAI.MathematicalPhysics.NewtonianGravity.NBodyBasic
import OAI.MathematicalPhysics.NewtonianGravity.One.Variation

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

open Ul OAI.MathematicalPhysics.NewtonianGravity.One
open scoped Gauge

variable [World]
variable {ι κ : Type} {m : Mass ι} {d : ℕ}

/-! ### General coarse estimates -/
section Bounds

variable [Fintype ι]

/-- Shortest particle-pair distance. -/
@[expose, ultra] def uminSep (q : Ul (Config ι d)) := std minSep q

/-- Cluster diameter. -/
@[expose, ultra] def ucDiam (s : Finset ι) (q : Ul (Config ι d)) := std (cDiam s) q

theorem exists_uminSep [Nontrivial ι] (q : Ul (Config ι d)) :
    ∃ i j, i ≠ j ∧ uminSep q = un (q.at i - q.at j) := by
  transfer
  exact exists_minSep _

omit [Fintype ι] in
theorem uminSep_le (q : Ul (Config ι d)) {i j : ι} (h : i ≠ j) :
    uminSep q ≤ un (q.at i - q.at j) := by
  transfer
  exact minSep_le _ h

theorem uminSep_nonneg (q : Ul (Config ι d)) : 0 ≤ uminSep q := by
  transfer
  exact minSep_nonneg _

theorem uminSep_pos_iff [Nontrivial ι] (q : Ul (Config ι d)) :
    0 < uminSep q ↔ q ∈ std regularConfig := by
  transfer
  exact minSep_pos_iff

theorem exists_ucDiam (q : Ul (Config ι d)) {s : Finset ι} (hs : s.Nonempty) :
    ∃ i ∈ s, ∃ j ∈ s, un (q.at i - q.at j) = ucDiam s q := by
  transfer
  exact exists_eq_cDiam _ hs

omit [Fintype ι] in
theorem le_ucDiam (q : Ul (Config ι d)) {s : Finset ι} {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) : un (q.at i - q.at j) ≤ ucDiam s q := by
  transfer
  exact norm_sub_le_cDiam _ hi hj

omit [Fintype ι] in
theorem ucDiam_nonneg (s : Finset ι) (q : Ul (Config ι d)) : 0 ≤ ucDiam s q := by
  transfer
  exact cDiam_nonneg _ _

theorem Ul.un_at_le {E : Type*} [SeminormedAddCommGroup E]
    (q : Ul (ι → E)) (i : ι) : un (q.at i) ≤ un q := by
  transfer
  exact norm_le_pi_norm _ _

theorem Ul.exists_un_at {E : Type*} [SeminormedAddCommGroup E] [Nonempty ι]
    (q : Ul (ι → E)) : ∃ i, un q = un (q.at i) := by
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => un (q.at i)
  refine ⟨i, le_antisymm ?_ (un_at_le ..)⟩
  transfer [hi]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr

theorem ucDiam_le (s : Finset ι) (q : Ul (Config ι d)) : ucDiam s q ≤ 2 * un q := by
  transfer
  apply (cDiam_mono _ (Finset.subset_univ _)).trans
  rw [cDiam_univ]
  exact diameter_le_norm _

theorem Mass.uR_nonneg (m : Mass ι) (q : Ul (Config ι d)) : 0 ≤ m.uR q := by
  transfer
  exact m.radius_nonneg _

namespace Mass.Pos
variable (hm : m.Pos)
include hm

theorem uc_bound (s : Finset ι) (q : Ul (Config ι d)) :
    un (m.uc s q) ≤ un q := by
  transfer
  exact hm.norm_center_le_norm s _

omit [Fintype ι] in
theorem uc_close (q : Ul (Config ι d)) {s : Finset ι} {i : ι} (hi : i ∈ s) :
    un (q.at i - m.uc s q) ≤ ucDiam s q := by
  transfer
  rename_i k
  exact hm.norm_rel_le hi (q.rep k)

omit [Fintype ι] in
/-- Center separation is bounded by a cross-pair distance. -/
theorem uc_dist (q : Ul (Config ι d)) {s t : Finset ι} (hs : s.Nonempty) (ht : t.Nonempty) :
    ∃ i ∈ s, ∃ j ∈ t, un (m.uc s q - m.uc t q) ≤ un (q.at i - q.at j) := by
  have : Nonempty ↥s := hs.to_subtype
  have : Nonempty ↥t := ht.to_subtype
  obtain ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, h⟩ :=
    Finite.exists_max fun p : ↥s × ↥t => un (q.at p.1 - q.at p.2)
  refine ⟨i, hi, j, hj, ?_⟩
  transfer [h]
  exact fun h => hm.norm_center_sub_center_le hs ht (fun i hi j hj => h (⟨i, hi⟩, ⟨j, hj⟩))

theorem uc_accel_exact (s : Finset ι) {q : Ul (Config ι d)} {r : Ul ℝ}
    (hr : 0 < r) (h : ∀ i ∈ s, ∀ j ∉ s, r ≤ un (q.at i - q.at j)) :
    un (m.uc s (m.ua q)) ≤ std m.total / r ^ 2 := by
  transfer [hr, h]
  exact fun hr h => hm.norm_center_accel_le hr h

theorem uc_accel_bound {s : Finset ι} {q : Ul (Config ι d)}
    {g : Gauge (Ul ℝ)} {r : Ul ℝ}
    (hr : 0 < r) (h : ∀ i ∈ s, ∀ j ∉ s, r ≼⟦g⟧ un (q.at i - q.at j)) :
    un (m.uc s (m.ua q)) ≼⟦g⟧ 1 / r ^ 2 := by
  let α := {e : ι × ι // e.1 ∈ s ∧ e.2 ∉ s}
  by_cases hne : Nonempty α
  · obtain ⟨⟨⟨i, j⟩, hi, hj⟩, hi'⟩ := Finite.exists_min fun p : α =>
      un (q.at p.val.1 - q.at p.val.2)
    have hij := h i hi j hj
    have hp : 0 < un (q.at i - q.at j) := by trop [hr, hij]
    trop [hm.uc_accel_exact (q := q) s hp (fun i hi j hj => hi' ⟨(i, j), hi, hj⟩), hr, hij]
  · trop [hm.uc_accel_exact (q := q) s hr (fun i hi j hj => (hne ⟨⟨(i, j), hi, hj⟩⟩).elim)]

theorem uR_asymp (q : Ul (Config ι d)) : m.uR q ≍₀ un q := by
  have upper : m.uR q ≤ std (Real.sqrt m.total) * un q := by
    transfer
    exact hm.radius_le _
  have lower : un q ≤ std ((Real.sqrt m.minMass)⁻¹) * m.uR q := by
    transfer
    cases isEmpty_or_nonempty ι
    · rename_i k _
      have e : q.rep k = 0 := Subsingleton.elim _ _
      rw [e, norm_zero]
      exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (m.radius_nonneg _)
    · exact hm.norm_le_radius _
  trop [m.uR_nonneg q, upper, lower]

theorem uR_centered {q : Ul (Config ι d)} (h : m.uc Finset.univ q = 0) :
    m.uR q ≍₀ ucDiam Finset.univ q := by
  have lower : un q ≤ ucDiam Finset.univ q := by
    have each := fun i => hm.uc_close q (Finset.mem_univ i)
    simp only [h, sub_zero] at each
    transfer [each]
    exact (pi_norm_le_iff_of_nonneg (cDiam_nonneg _ _)).mpr
  trop [hm.uR_asymp q, lower, ucDiam_le Finset.univ q]

theorem uK_nonneg (v : Ul (Config ι d)) : 0 ≤ m.uK v := by
  transfer
  exact hm.K_nonneg _

theorem uK_asymp (v : Ul (Config ι d)) : m.uK v ≍₀ un v ^ 2 := by
  have h : m.uK v = m.uR v ^ 2 / 2 := by
    transfer
    rw [hm.radius_sq]; rfl
  trop [h, hm.uR_asymp v]

theorem uU_nonneg (q : Ul (Config ι d)) : 0 ≤ m.uU q := by
  transfer
  exact hm.U_nonneg _

variable [Nontrivial ι]

theorem uU_asymp {q : Ul (Config ι d)} (hq : q ∈ std regularConfig) :
    m.uU q ≍₀ 1 / uminSep q := by
  have lo : std m.minMass ^ 2 / uminSep q ≤ m.uU q := by
    transfer
    exact hm.le_U_minSep
  have hi : m.uU q ≤ std m.total ^ 2 / (2 * uminSep q) := by
    transfer [hq]
    exact hm.U_le
  have hp : 0 < std m.minMass := by transfer; exact hm.minMass_pos
  trop [lo, hi, uminSep_nonneg q, hp]

theorem speed_bound {z : Ul (Phase ι d)} (hz : z.fst ∈ std regularConfig) :
    un z.snd ^ 2 ≼₀ |m.uH z| + 1 / uminSep z.fst := by
  have h : m.uK z.snd = m.uH z + m.uU z.fst := by
    transfer
    exact m.K_eq_H_add_U _
  trop [hm.uK_asymp z.snd, hm.uU_asymp hz, h, uminSep_nonneg z.fst]

end Mass.Pos

namespace One.UArc
variable (T : UArc m d) {t : Ul ℝ}

theorem regular (ht : t ∈ T.I) : T.q t ∈ std regularConfig := by
  transfer [T.ordinary ht]
  exact id

theorem R_nonneg (t) : 0 ≤ T.R t := m.uR_nonneg _

theorem R_asymp (t) : T.R t ≍₀ un (T.q t) := T.pos.uR_asymp _

theorem R_centered (h : T.Centered) (ht : t ∈ T.I) :
    T.R t ≍₀ ucDiam Finset.univ (T.q t) :=
  T.pos.uR_centered (h _ ht).1

variable [Nontrivial ι]

theorem R_pos (ht : t ∈ T.I) : 0 < T.R t := by
  transfer [T.regular ht]
  exact T.pos.radius_pos_of_mem

theorem sep_pos (ht : t ∈ T.I) : 0 < uminSep (T.q t) :=
  (uminSep_pos_iff _).mpr (T.regular ht)

theorem speed_bound (ht : t ∈ T.I) :
    un (T.v t) ^ 2 ≼₀ |T.energy| + 1 / uminSep (T.q t) := by
  rw [← T.H_eq ht]
  exact T.pos.speed_bound (z := T.z t) (T.regular ht)

end One.UArc
end Bounds

namespace UDeriv
variable [Fintype ι] {f : Ul ℝ → Ul (Config ι d)} {v : Ul (Config ι d)} {t : Ul ℝ}

theorem upos (h : UDeriv f v t) (s : Sites m κ) (i) :
    UDeriv (fun t => s.upos i (f t)) (s.upos i v) t :=
  h.uc m _

theorem uedge (h : UDeriv f v t) (s : Sites m κ) (i j) :
    UDeriv (fun t => s.uedge i j (f t)) (s.uedge i j v) t :=
  (h.upos s j).sub (h.upos s i)

theorem ux (h : UDeriv f v t) (s : Sites m κ) :
    UDeriv (fun t => s.ux (f t)) (s.ux v) t :=
  (h.at _).sub (h.at _)

theorem uY (h : UDeriv f v t) (s : Sites m κ) :
    UDeriv (fun t => s.uY (f t)) (s.uY v) t :=
  h.uedge s ..

theorem ubase (h : UDeriv f v t) (s : Sites m κ) :
    UDeriv (fun t => s.ubase (f t)) (s.ubase v) t :=
  h.uc m _

end UDeriv

namespace One.Sites

open Site
variable (s : Sites m κ) {q : Ul (Config ι d)}
variable {i j : Site κ} {p r : ι}

/-! ### Geometry -/

omit [World] in
theorem part_diam (q : Config ι d) (i) : cDiam (s.part i) q ≤ ‖s.x q‖ := by
  classical
  by_cases h : i = s.bin
  · rw [h, s.part_bin, cDiam_pair, norm_sub_rev, x_eq]
  · obtain ⟨p, hp⟩ := s.exists_singleton h
    rw [hp, cDiam_singleton]
    exact norm_nonneg _

theorem particle_close (q : Ul (Config ι d)) (hp : p ∈ s.part i) :
    un (q.at p - s.upos i q) ≤ un (s.ux q) := by
  transfer
  rename_i k
  exact (s.hm.norm_rel_le hp (q.rep k)).trans (s.part_diam _ i)

theorem offset (hp : p ∈ s.part i) (hr : r ∈ s.part j) :
    |un (q.at r - q.at p) - un (s.uedge i j q)| ≤ 2 * un (s.ux q) := by
  unfold uedge
  transfer [s.particle_close q hp, s.particle_close q hr]
  intro h1 h2
  apply (abs_norm_sub_norm_le _ _).trans
  rw [sub_sub_sub_comm, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add h2 h1)

theorem edge_lower (hp : p ∈ s.part i) (hr : r ∈ s.part j)
    (h : 4 * un (s.ux q) ≤ un (s.uedge i j q)) :
    un (s.uedge i j q) / 2 ≤ un (q.at p - q.at r) := by
  rw [← neg_sub, un_neg]
  linarith only [h, (abs_le.mp (s.offset (q := q) hp hr)).1]

/-- Binary is small compared to other sites' separations. -/
structure Clear (q : Ul (Config ι d)) : Prop where
  pos : 0 < un (s.ux q)
  far : ∀ ⦃i j⦄, i ≠ j → 4 * un (s.ux q) ≤ un (s.uedge i j q)

theorem ux_pos [Fintype ι] (T : UArc m d) {t} (ht : t ∈ T.I) :
    0 < un (s.ux (T.q t)) :=
  un_pos_iff.mpr (sub_ne_zero.mpr (T.sep ht s.ne.symm))

variable {s}

theorem Clear.edge_pos (hq : s.Clear q) (h : i ≠ j) :
    0 < un (s.uedge i j q) :=
  lt_of_lt_of_le (mul_pos (by norm_num) hq.pos) (hq.far h)

theorem Clear.lower (hq : s.Clear q) (hp : p ∈ s.part i)
    (hr : r ∈ s.part j) (h : i ≠ j) :
    un (s.uedge i j q) / 2 ≤ un (q.at p - q.at r) :=
  s.edge_lower hp hr (hq.far h)

theorem Clear.closest (hq : s.Clear q) (hpr : p ≠ r) :
    un (s.ux q) ≤ un (q.at p - q.at r) := by
  obtain ⟨i, hp⟩ := s.cover p
  obtain ⟨j, hr⟩ := s.cover r
  by_cases h : i = j
  · subst j
    by_cases hi : i = s.bin
    · subst i
      rcases s.mem_bin.mp hp with rfl | rfl <;> rcases s.mem_bin.mp hr with rfl | rfl
      · exact absurd rfl hpr
      · rw [ux, ← neg_sub, un_neg]
      · exact le_rfl
      · exact absurd rfl hpr
    rw [s.part_singleton hi hp, Finset.mem_singleton] at hr
    exact absurd hr.symm hpr
  trop [hq.lower hp hr h, hq.far h]

/-! ### Adjacent edges -/

section
omit [World]

variable (s)

open Classical in
/-- Two sites considered as one cluster; for A, B, this is `sib`. -/
@[expose] def duo (i j) := s.part i ∪ s.part j

theorem mem_duo : p ∈ s.duo i j ↔ p ∈ s.part i ∨ p ∈ s.part j := by
  classical
  exact Finset.mem_union

theorem duo_eq [DecidableEq ι] (i j) :
    s.duo i j = s.part i ∪ s.part j :=
  Finset.ext fun _ => s.mem_duo.trans Finset.mem_union.symm

theorem duo_self (i) : s.duo i i = s.part i :=
  Finset.ext fun _ => s.mem_duo.trans or_self_iff

private theorem exists_other [Nonempty κ] (i j : Site κ) : ∃ k, i ≠ k ∧ j ≠ k := by
  let k : κ := Classical.ofNonempty
  cases i using Site.cases <;> cases j using Site.cases
  · exact ⟨B, nofun, nofun⟩
  · exact ⟨out k, nofun, nofun⟩
  · exact ⟨B, nofun, nofun⟩
  · exact ⟨out k, nofun, nofun⟩
  · exact ⟨A, nofun, nofun⟩
  · exact ⟨A, nofun, nofun⟩
  · exact ⟨B, nofun, nofun⟩
  · exact ⟨A, nofun, nofun⟩
  · exact ⟨A, nofun, nofun⟩

end

private theorem exterior [Finite κ] (hq : s.Clear q) (hn : ∃ k, i ≠ k ∧ j ≠ k) :
    ∃ a k, (a = i ∨ a = j) ∧ i ≠ k ∧ j ≠ k ∧ 0 < un (s.uedge a k q) ∧
      ∀ p ∈ s.duo i j, ∀ r ∉ s.duo i j, un (s.uedge a k q) / 2 ≤ un (q.at p - q.at r) := by
  let α := {e : Site κ × Site κ // (e.1 = i ∨ e.1 = j) ∧ i ≠ e.2 ∧ j ≠ e.2}
  have : Nonempty α := by
    obtain ⟨k, h⟩ := hn
    exact ⟨⟨(i, k), .inl rfl, h⟩⟩
  obtain ⟨⟨⟨a, k⟩, ha, hi, hj⟩, hmin⟩ :=
    Finite.exists_min fun e : α => un (s.uedge e.val.1 e.val.2 q) / 2
  change a = i ∨ a = j at ha
  have hne : a ≠ k := ha.elim (fun h => h ▸ hi) (fun h => h ▸ hj)
  refine ⟨a, k, ha, hi, hj, hq.edge_pos hne, fun p hp r hr => ?_⟩
  obtain ⟨b, hb⟩ := s.cover r
  have hib : i ≠ b := fun h => hr (s.mem_duo.mpr (.inl (h ▸ hb)))
  have hjb : j ≠ b := fun h => hr (s.mem_duo.mpr (.inr (h ▸ hb)))
  rcases s.mem_duo.mp hp with h | h
  · exact (hmin ⟨(i, b), .inl rfl, hib, hjb⟩).trans (hq.lower h hb hib)
  · exact (hmin ⟨(j, b), .inr rfl, hib, hjb⟩).trans (hq.lower h hb hjb)

/-! ### Acceleration -/

variable [Fintype ι]

private theorem Clear.acc_duo_aux [Finite κ]
    (hq : s.Clear q) (hn : ∃ k, i ≠ k ∧ j ≠ k) :
    ∃ a k, (a = i ∨ a = j) ∧ i ≠ k ∧ j ≠ k ∧
      un (m.uc (s.duo i j) (m.ua q)) ≼₀ 1 / un (s.uedge a k q) ^ 2 := by
  obtain ⟨a, k, ha, hi, hj, hpos, h⟩ := exterior hq hn
  exact ⟨a, k, ha, hi, hj, by trop [s.hm.uc_accel_exact _ (half_pos hpos) h]⟩

theorem Clear.acc_duo [Finite κ] [Nonempty κ]
    (hq : s.Clear q) (i j) :
    ∃ a k, (a = i ∨ a = j) ∧ i ≠ k ∧ j ≠ k ∧
      un (m.uc (s.duo i j) (m.ua q)) ≼₀ 1 / un (s.uedge a k q) ^ 2 :=
  hq.acc_duo_aux (exists_other ..)

theorem Clear.acc [Finite κ] (hq : s.Clear q) (i) :
    ∃ k, i ≠ k ∧ un (s.upos i (m.ua q)) ≼₀ 1 / un (s.uedge i k q) ^ 2 := by
  have : Nontrivial (Site κ) := ⟨A, B, A_ne_B⟩
  obtain ⟨b, hb⟩ := exists_ne i
  obtain ⟨a, k, ha, hne, _, h⟩ := hq.acc_duo_aux ⟨b, hb.symm, hb.symm⟩
  rw [s.duo_self, or_self_iff.mp ha] at h
  exact ⟨k, hne, h⟩

/-! ### Angular momentum -/

variable (s)

/-- Reduced mass of the site pair `i`, `j`. -/
@[expose] def reduced (i j) := s.wt i * s.wt j / (s.wt i + s.wt j)

/-- Internal angular momentum of the site pair `i`, `j`, divided by reduced mass. -/
@[expose, ultra]
def moment (i j) (z : Ul (Phase ι d)) :=
  std ((s.reduced i j)⁻¹) • std (m.cJ (s.duo i j)) z

/-- Torque on the site pair, divided by reduced mass. -/
@[expose, ultra]
def torque (i j) (q : Ul (Config ι d)) :=
  std ((s.reduced i j)⁻¹) • std (m.torque (s.duo i j)) q

omit [World] [Fintype ι] in
theorem reduced_pos (i j) : 0 < s.reduced i j :=
  div_pos (mul_pos (s.wt_pos _) (s.wt_pos _)) (add_pos (s.wt_pos _) (s.wt_pos _))

theorem deriv_moment (T : UArc m d) {t} (ht : t ∈ T.I) (i j) :
    UDeriv (fun u => s.moment i j (T.z u)) (s.torque i j (T.q t)) t := by
  unfold moment torque
  apply UDeriv.const_smul
  transfer [T.derivAt ht]
  exact fun h => ⟨trivial, s.hm.hasDerivAt_cJ _ h⟩

theorem site_spin (z : Ul (Phase ι d)) (i) :
    un (std (m.cJ (s.part i)) z) ≼₀ un (s.ux z.fst) * un (s.ux z.snd) := by
  classical
  by_cases hi : i = s.bin
  · subst i
    rw [s.part_bin]
    have h : std (m.cJ {s.fst, s.snd}) z =
        std (m s.fst * m s.snd / (m s.fst + m s.snd)) • uwedge (s.ux z.fst) (s.ux z.snd) := by
      transfer
      exact s.hm.cJ_pair s.ne _
    rw [h]
    trop
  obtain ⟨p, hp⟩ := s.exists_singleton hi
  have h : std (m.cJ {p}) z = 0 := by
    transfer
    exact s.hm.cJ_singleton _ _
  rw [hp, h]
  trop

/-- Correction to orbital angular momentum. -/
theorem moment_sub (hij : i ≠ j) (z : Ul (Phase ι d)) :
    un (s.moment i j z - uwedge (s.uedge i j z.fst) (s.uedge i j z.snd))
      ≼₀ un (s.ux z.fst) * un (s.ux z.snd) := by
  classical
  have h : s.moment i j z - uwedge (s.uedge i j z.fst) (s.uedge i j z.snd) =
      std ((s.reduced i j)⁻¹) • (std (m.cJ (s.part i)) z + std (m.cJ (s.part j)) z) := by
    transfer
    rw [s.duo_eq, s.hm.cJ_union (s.disj hij), smul_add]
    rw [sub_eq_iff_eq_add, add_right_inj]
    exact inv_smul_smul₀ (s.reduced_pos i j).ne' _
  rw [h]
  trop [s.site_spin z i, s.site_spin z j]

variable {s}

theorem Clear.diam (hq : s.Clear q) (hij : i ≠ j) :
    ucDiam (s.duo i j) q ≼₀ un (s.uedge i j q) := by
  obtain ⟨r, hr⟩ := s.nonempty i
  obtain ⟨a, ha, b, hb, he⟩ := exists_ucDiam q ⟨r, s.mem_duo.mpr (.inl hr)⟩
  have h (p) (hp : p ∈ s.duo i j) :
      un (q.at p - s.upos i q) ≼₀ un (s.uedge i j q) := by
    rcases s.mem_duo.mp hp with hp | hp
    · trop [s.particle_close q hp, hq.far hij]
    have e : q.at p - s.upos i q = q.at p - s.upos j q + s.uedge i j q := (sub_add_sub_cancel ..).symm
    rw [e]
    trop [s.particle_close q hp, hq.far hij]
  rw [← he, ← sub_sub_sub_cancel_right _ _ (s.upos i q)]
  trop [h a ha, h b hb]

/-- Full moment transfer rate: only adjacent edges matter. -/
theorem Clear.torque_bound [Finite κ] [Nonempty κ] (hq : s.Clear q) (hij : i ≠ j) :
    ∃ a k, (a = i ∨ a = j) ∧ i ≠ k ∧ j ≠ k ∧
      un (s.torque i j q) ≼₀ un (s.uedge i j q) / un (s.uedge a k q) ^ 2 := by
  obtain ⟨a, k, ha, hi, hj, hpos, h⟩ := exterior hq (exists_other i j)
  refine ⟨a, k, ha, hi, hj, ?_⟩
  have bound : un (std (m.torque (s.duo i j)) q) ≤
      std (m.weight (s.duo i j)) * ucDiam (s.duo i j) q *
        (std m.total / (un (s.uedge a k q) / 2) ^ 2) := by
    transfer [half_pos hpos, h]
    exact fun hr hh => s.hm.norm_torque_le hr hh
  unfold torque
  trop [bound, hq.diam hij]

end One.Sites

namespace One

/-! ### Velocity variation -/

open Set

variable [Fintype ι]

/-- Hyperreal version of `velocity_change_bound` for an arbitrary clustering. -/
theorem uvelocity_change_bound [Finite κ] (T : UArc m d)
    (c : κ → Finset ι) (hne : ∀ i, (c i).Nonempty)
    (hd : Pairwise (Function.onFun Disjoint c))
    (hc : ∀ p, ∃ i, p ∈ c i)
    {a b : Ul ℝ} (ha : a ∈ T.I) (hb : b ∈ T.I)
    {R : Ul ℝ} (hR : 0 < R)
    (hdia : ∀ t ∈ uIcc a b, ∀ i, ucDiam (c i) (T.q t) ≤ R)
    (hsep : ∀ t ∈ uIcc a b, ∀ i j, i ≠ j →
      ∀ p ∈ c i, ∀ r ∈ c j, R ≤ un ((T.q t).at p - (T.q t).at r))
    (i : κ) :
    un (m.uc (c i) (T.v b) - m.uc (c i) (T.v a)) ≼₀ 1 / sqrt R := by
  let := Fintype.ofFinite κ
  obtain ⟨C, _, hC⟩ := velocity_change_bound (d := d) T.pos c hne hd hc
  have eqn := fun t (ht : t ∈ uIcc a b) => T.derivAt (uIcc_subset_Icc ha hb ht)
  have bound : un (m.uc (c i) (T.v b) - m.uc (c i) (T.v a)) ≤ std C / sqrt R := by
    rw [show uIcc a b = Icc (min a b) (max a b) from rfl] at eqn hdia hsep
    transfer [hR, eqn, hdia, hsep]
    exact fun h₁ h₂ h₃ h₄ => hC _ h₁ _ _ _ h₂ h₃ h₄ i
  trop [bound]

namespace Sites

/-- Bootstrap inequality: `R` separates binary size times four and
all edge lengths, with strict or weak comparison. -/
@[expose] def Margin (s : Sites m κ) (R : Ul ℝ) (q : Ul (Config ι d))
    (rel : Ul ℝ → Ul ℝ → Prop) : Prop :=
  rel (4 * un (s.ux q)) R ∧ ∀ i j, i ≠ j → rel R (un (s.uedge i j q))

theorem fence [Finite κ] (s : Sites m κ) (T : UArc m d)
    {a b} (h : Icc a b ⊆ T.I) (R : Ul ℝ) :
    Fence a b (fun t => s.Margin R (T.q t) (· ≤ ·)) (fun t => s.Margin R (T.q t) (· < ·)) :=
  .and (.le (fun _ ht => .mul (.const _) ((T.deriv_q (h ht)).ux s).continuous.un)
    (fun _ _ => .const R))
    (.all fun i => .all fun j => .all fun _ => .le (fun _ _ => .const R)
      (fun _ ht => ((T.deriv_q (h ht)).uedge s i j).continuous.un))

theorem Margin.clear {s : Sites m κ} (T : UArc m d)
    {R t} (h : t ∈ T.I) (p : s.Margin R (T.q t) (· ≤ ·)) : s.Clear (T.q t) :=
  ⟨s.ux_pos T h, fun i j hij => p.1.trans (p.2 i j hij)⟩

/-- Site velocity change up to a first contact threshold `R`. -/
theorem variation [Finite κ] (s : Sites m κ) (T : UArc m d)
    {a b : Ul ℝ} (ha : a ∈ T.I) (hb : b ∈ T.I)
    {R : Ul ℝ} (hR : 0 < R)
    (sep : ∀ t ∈ uIcc a b, s.Margin R (T.q t) (· ≤ ·))
    (i) :
    un (s.upos i (T.v b) - s.upos i (T.v a)) ≼₀ 1 / sqrt R := by
  have hdia : ∀ t ∈ uIcc a b, ∀ j,
      ucDiam (s.part j) (T.q t) ≤ R / 2 := by
    intro t ht j
    apply le_trans (b := un (s.ux (T.q t)))
    · transfer
      exact s.part_diam _ _
    trop [(sep t ht).1]
  have hcross := fun t (ht : t ∈ uIcc a b) j k (hjk : j ≠ k)
      p (hp : p ∈ s.part j) r (hr : r ∈ s.part k) =>
    (div_le_div_of_nonneg_right ((sep t ht).2 _ _ hjk) zero_le_two).trans
      (s.edge_lower hp hr (((sep t ht).1).trans ((sep t ht).2 _ _ hjk)))
  unfold upos
  trop [uvelocity_change_bound T s.part s.nonempty s.disj s.cover ha hb
    (half_pos hR) hdia hcross i]

end Sites
end One

namespace One.Sites

/-! ### Site energy -/

variable [Fintype ι] (s : Sites m κ)

theorem upos_bound (i) (q : Ul (Config ι d)) :
    un (s.upos i q) ≤ un q :=
  s.hm.uc_bound _ _

theorem uedge_bound (i j) (q : Ul (Config ι d)) :
    un (s.uedge i j q) ≤ 2 * un q := by
  rw [two_mul]
  exact (un_sub_le ..).trans (add_le_add (s.upos_bound j q) (s.upos_bound i q))

theorem uY_bound (q : Ul (Config ι d)) :
    un (s.uY q) ≤ 2 * un q := s.uedge_bound ..

theorem ux_bound (q : Ul (Config ι d)) :
    un (s.ux q) ≤ 2 * un q := by
  rw [two_mul]
  exact (un_sub_le ..).trans (add_le_add (un_at_le q s.snd) (un_at_le q s.fst))

variable {s}

theorem Clear.minSep_eq {q : Ul (Config ι d)} (hq : s.Clear q) :
    uminSep q = un (s.ux q) := by
  let : Nontrivial ι := ⟨_, _, s.ne⟩
  obtain ⟨p, r, h, e⟩ := exists_uminSep q
  exact le_antisymm (uminSep_le _ s.ne.symm) ((hq.closest h).trans_eq e.symm)

theorem Clear.regular {q : Ul (Config ι d)} (hq : s.Clear q) :
    q ∈ std regularConfig := by
  let : Nontrivial ι := ⟨_, _, s.ne⟩
  rw [← uminSep_pos_iff, hq.minSep_eq]
  exact hq.pos

theorem Clear.speed {z : Ul (Phase ι d)} (hq : s.Clear z.fst) :
    un z.snd ^ 2 ≼₀ |m.uH z| + 1 / un (s.ux z.fst) := by
  let : Nontrivial ι := ⟨_, _, s.ne⟩
  rw [← hq.minSep_eq]
  exact s.hm.speed_bound hq.regular

theorem Clear.speed_arc (T : UArc m d) {t} (ht : t ∈ T.I) (hq : s.Clear (T.q t)) :
    un (T.v t) ^ 2 ≼₀ |T.energy| + 1 / un (s.ux (T.q t)) := by
  rw [← T.H_eq ht]
  exact hq.speed (z := T.z t)

/-- If some site pair's kinetic energy dominates total energy,
the binary separation is bounded in terms of that speed. -/
theorem Clear.binary_bound_of_fast (T : UArc m d) {t} (ht : t ∈ T.I) (hq : s.Clear (T.q t))
    {i j} (h : T.energy ≺₀ un (s.uedge i j (T.v t)) ^ 2) :
    un (s.ux (T.q t)) * un (s.uedge i j (T.v t)) ^ 2 ≼₀ 1 := by
  trop [h, Clear.speed_arc T ht hq, s.uedge_bound i j (T.v t)]

end One.Sites
end OAI.MathematicalPhysics.NewtonianGravity
