module

public import OAI.ArithmeticGeometry.Langlands.Sen.CC.Dynamics

/-!
# Integral eigenvalues and eigenvectors

When the compatible operators are semisimple integral, every eigenvector
mod t lifts to a vector transforming by a character power on an open group.
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Sen.CC

open NumberTheory.Langlands

open FF Filter Topology

variable {p : ℕ} [Fact p.Prime]

lemma bin_ev_int {z : ℚ_[p]} (hz : ‖z‖ < Bin.rad p (1 : ℚ_[p])) (hne : 1 + z ≠ 0)
    (k : ℤ) :
    HasSum (fun n ↦ z ^ n • bin p (k : ℚ_[p]) n) ((1 + z) ^ k) := by
  have hc (j : ℤ) : Controlled (Bin.rad p (1 : ℚ_[p])) (bin p (j : ℚ_[p])) :=
    Bin.control_le p (by rw [norm_one]; exact Padic.norm_int_le_one _)
  have hzero : ev (bin p (0 : ℚ_[p])) z = 1 := by
    rw [ev, tsum_eq_single 0]
    · simp [bin]
    · rintro (_|n) h
      · exact (h rfl).elim
      rw [bin_eq, Ring.choose_zero_succ, smul_zero]
  have hone : ev (bin p (1 : ℚ_[p])) z = 1+z := by
    rw [ev, tsum_eq_sum (s := Finset.range 2)]
    · simp [Finset.sum_range_succ, bin]
    · intro n hn
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le'
        (show 2 ≤ n by simpa only [Finset.mem_range, not_lt] using hn)
      rw [bin_eq, ← zero_add (1 : ℚ_[p]), Ring.choose_succ_succ,
        Ring.choose_zero_succ, Ring.choose_zero_succ, add_zero, smul_zero]
  suffices ev (bin p (k : ℚ_[p])) z = (1+z) ^ k by
    rw [← this]; exact (hc k).hasSum hz
  have step (j : ℤ) : ev (bin p (↑(j+1) : ℚ_[p])) z = ev (bin p (j : ℚ_[p])) z * (1+z) := by
    rw [Int.cast_add, Int.cast_one, bin_add p (Commute.one_right _),
      (hc j).ev_mul (Bin.control p _) hz, hone]
  induction k using Int.induction_on with
  | zero => simpa using hzero
  | succ j ih => rw [step, ih, zpow_add₀ hne, zpow_one]
  | pred j ih =>
    apply mul_right_cancel₀ hne
    rw [← step, sub_add_cancel, ih, zpow_sub₀ hne, zpow_one, div_mul_cancel₀ _ hne]

namespace Dynamics

variable [PeriodRings] {d : Type} (D : Dynamics p d)

abbrev eig (J : ℕ) (k : ℤ) := (D.D J).eigenspace (k : D.K)

lemma binom_eig {J k x} (hx : x ∈ D.eig J k) (n : ℕ) :
    D.binom J n x = bin p (k : ℚ_[p]) n • x := by
  have he := Module.End.mem_eigenspace_iff.mp hx
  induction n with
  | zero => rw [binom_zero, bin, one_smul]; rfl
  | succ n ih =>
    rw [D.binom_step, he, map_sub, map_smul, map_nsmul, ih, bin,
      smul_eq_mul, ← smul_smul, mul_sub, sub_smul]
    rw [mul_comm _ (k : ℚ_[p]), mul_comm (bin ..) (n : ℚ_[p]), ← smul_smul, ← smul_smul]
    simp only [Int.cast_smul_eq_zsmul, Nat.cast_smul_eq_nsmul]

lemma lift_eig (hD : D.Semisimple) {I J : ℕ} (h : I ≤ J)
    {k : ℤ} {x} (hx : x ∈ D.eig I k) :
    ∃ y ∈ D.eig J k, Jet.res D.K h ∘ y = x := by
  let f : (d → Jet D.K J) →ₗ[D.K] (d → Jet D.K I) :=
    ⟨⟨fun y ↦ Jet.res D.K h ∘ y, fun _ _ ↦ funext fun _ ↦ map_add (Jet.res D.K h) ..⟩,
      fun _ _ ↦ funext fun _ ↦ map_smul (Jet.res D.K h) ..⟩
  have hmap (a y) (hy : y ∈ D.eig J a) : f y ∈ D.eig I a := by
    rw [Module.End.mem_eigenspace_iff, show D.D I (f y) = f _ from D.res h y,
      Module.End.mem_eigenspace_iff.mp hy, map_smul]
  let C := ⨆ a, ⨆ (_ : a ≠ k), D.eig I a
  have hd : Disjoint (D.eig I k) C :=
    ((D.D I).eigenspaces_iSupIndep.comp (Int.cast_injective (α := D.K))) k
  choose z hz using fun i ↦ Jet.res_surjective D.K h (x i)
  have htop : ⊤ ≤ D.eig J k ⊔ C.comap f := by
    rw [← hD J]
    refine iSup_le fun a ↦ ?_
    by_cases ha : a = k
    · rw [ha]; exact le_sup_left
    · exact le_sup_of_le_right (fun y hy ↦
        (show D.eig I a ≤ C from le_iSup₂_of_le a ha le_rfl) (hmap a y hy))
  obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.mp (htop (Submodule.mem_top (x := z)))
  have e : f y + f w = x := (map_add f y w).symm.trans (funext hz)
  have he : f w = 0 := Submodule.disjoint_def.mp hd (f w)
    (by
      rw [show f w = x - f y by rw [← e]; abel]
      exact Submodule.sub_mem _ hx (hmap _ _ hy))
    hw
  rw [he, add_zero] at e
  exact ⟨y, hy, e⟩

lemma path (hD : D.Semisimple) {k : ℤ} {x} (hx : x ∈ D.eig 1 k) :
    ∃ y : (n : ℕ) → (D.eig (n+1) k),
      (y 0).val = x ∧ ∀ n, Jet.res D.K (Nat.le_succ _) ∘ (y (n+1)).val = (y n).val := by
  choose f hf he using fun n (x : D.eig (n+1) k) ↦ D.lift_eig hD (Nat.le_succ _) x.property
  exact ⟨fun n ↦ Nat.rec (motive := fun m ↦ D.eig (m+1) k) ⟨x, hx⟩
    (fun m x ↦ ⟨f m x, hf m x⟩) n, rfl, fun n ↦ he n _⟩

end Dynamics

variable [PeriodRings] [PeriodRingModel]

namespace Trunc

lemma ext_period {x y : BdRPlus p}
    (h : ∀ n : ℕ, proj p (n+1) x = proj p (n+1) y) : x = y := by
  apply (BdRPlus.dvr p).sep_sub
  rintro (_|n)
  · simp
  · rw [← proj_eq_zero, map_sub, h n, sub_self]

lemma lift_period (x : (n : ℕ) → Trunc p (n+1))
    (h : ∀ n, res p (Nat.le_succ _) (x (n+1)) = x n) :
    ∃ y, ∀ n, proj p (n+1) y = x n := by
  choose a ha using fun n ↦ proj_surjective _ _ (x n)
  have hb (n : ℕ) : BdRPlus.t p ^ (n+1) ∣ a (n+1) - a n := by
    rw [← proj_eq_zero, map_sub, ha,
      ← res_proj _ (Nat.le_succ _) (a (n+1)), ha, h, sub_self]
  have hc {m n : ℕ} (le : m ≤ n) : BdRPlus.t p ^ m ∣ a n - a m := by
    induction n, le using Nat.le_induction with
    | base => simp
    | succ n le ih =>
      rw [← sub_add_sub_cancel _ (a n)]
      exact dvd_add ((pow_dvd_pow _ (le.trans (Nat.le_succ _))).trans (hb n)) ih
  obtain ⟨y, hy⟩ := (BdRPlus.dvr p).prec hc
  refine ⟨y, fun n ↦ ?_⟩
  rw [← ha, ← sub_eq_zero, ← map_sub, proj_eq_zero,
    ← sub_add_sub_cancel _ (a (n+1))]
  exact dvd_add (hy _) (hb n)

end Trunc

namespace Model

open Matrix

variable [Theory] [Theta] [TLaws] [Estimates] [PeriodRealization]
  {b : Band p} {d : Type} [Fintype d] [DecidableEq d] {v : Rep p d} (m : Model b v)

local notation "χ" => cycloQ ℚ_[p] p

lemma jv_ev_eig {J k} {x : m.M} (hx : m.jv J x ∈ m.dynamics.eig J k)
    {z : ℚ_[p]} (hne : 1+z ≠ 0) (hz : ‖z‖ < min m.orbitData.rad (Bin.rad p (1 : ℚ_[p]))) :
    m.jv J (m.orbitData.val z x) = (1+z)^k • m.jv J x := by
  obtain ⟨hd, hb⟩ := lt_min_iff.mp hz
  rw [← map_smul, ← sub_eq_zero, ← map_sub]
  refine (m.jv_closed J).mem_of_tendsto
    ((m.orbitData.hasSum hd x).sub ((bin_ev_int hb hne k).smul_const x))
    (Eventually.of_forall fun s ↦ ?_)
  simp only [Set.mem_ofPred_eq, map_sum]
  refine Finset.sum_eq_zero (fun n _ ↦ ?_)
  rw [map_sub, map_smul, m.jv_coeff, m.dynamics.binom_eig hx, smul_eq_mul,
    map_smul, smul_smul, sub_self]

lemma jet_transform :
    ∀ᶠ g : Gp p in 𝓝 1, ∀ J k x, x ∈ m.dynamics.eig J k →
      let y := Jet.val m.K J ∘ x
      (b.trunc J).mapMatrix (m.c.mat g) *ᵥ (Trunc.gal J g ∘ y) =
        χ g ^ k • y := by
  have ht : Tendsto param (𝓝 (1 : Gp p)) (𝓝 0) := by
    unfold param
    simpa using ((χ).continuous.tendsto 1).sub_const 1
  filter_upwards [ht.eventually m.jv_orbit, ht.norm.eventually (gt_mem_nhds
    (by rw [norm_zero]; exact lt_min m.orbitData.pos (Bin.rad_pos p (1 : ℚ_[p]))))] with g h hz
  intro J k x hx
  obtain ⟨x, rfl⟩ := m.jv_surjective J x
  have e : 1 + param g = χ g := add_sub_cancel ..
  dsimp only
  rw [← h g rfl, m.jv_ev_eig hx (by rw [e]; exact cycloQ_ne_zero _ _) hz, e]
  exact funext fun i ↦ map_smul ((Jet.val _ J).restrictScalars ℚ_[p]) _ (m.jv J x i)

def transforms (k : ℤ) (y : d → BdRPlus p) : Prop :=
  ∀ᶠ g : Gp p in 𝓝 1, b.period.mapMatrix (m.c.mat g) *ᵥ (g • y) = χ g ^ k • y

lemma lift_eig (hD : m.dynamics.Semisimple) {k : ℤ} {x}
    (hx : x ∈ m.dynamics.eig 1 k) :
    ∃ y, m.transforms k y ∧ Trunc.proj p 1 ∘ y = Jet.val m.K 1 ∘ x := by
  obtain ⟨u, hx, hu⟩ := m.dynamics.path hD hx
  let a (n : ℕ) := Jet.val m.K (n+1) ∘ (u n).val
  have ha (i n) : Trunc.res p (Nat.le_succ _) (a (n+1) i) = a n i :=
    (Jet.val_res _ _ _).symm.trans (congrArg _ (congrFun (hu n) i))
  choose y hy using fun i ↦ Trunc.lift_period (fun n ↦ a n i) (ha i)
  refine ⟨y, ?_, by rw [← hx]; exact funext fun i ↦ hy i 0⟩
  filter_upwards [m.jet_transform] with g hg
  funext i
  apply Trunc.ext_period
  intro n
  have e : Trunc.proj p (n+1) ∘ (g • y) = Trunc.gal (n+1) g ∘ a n :=
    funext fun j ↦ (Trunc.gal_proj _ g (y j)).symm.trans (congrArg _ (hy j n))
  refine ((Trunc.proj p (n+1)).map_mulVec ..).trans ?_
  change (_ *ᵥ (Trunc.proj p (n+1) ∘ (g • y))) i = Trunc.proj p _ (χ g ^ k • y i)
  rw [e, map_smul, hy]
  exact congrFun (hg _ k _ (u n).property) i

end Model
end OAI.ArithmeticGeometry.Langlands.Sen.CC
