module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Delta
public import OAI.NumberTheory.Langlands.GField.Restrict

/-!
# Armor coefficient fields
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor


variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
variable {ρ : AbsGal ℚ → Matrix I I ℤ_[p]} {S : Finset (Place ℚ)}


namespace Sound

open Filter Topology
variable (hr : Sound ρ S)

include hr in
lemma eventually_chip (m : ℕ) (x : AbsGal ℚ) :
    ∀ᶠ y in 𝓝 x, chip m (ρ y) = chip m (ρ x) := by
  simp only [← Matrix.ext_iff, eventually_all]
  intro i j
  have he : 0 < (p:ℝ)^(-(m:ℤ)) := zpow_pos (by exact_mod_cast NeZero.pos p) _
  filter_upwards [Metric.tendsto_nhds.mp ((hr.cont.matrix_elem i j).tendsto x) _ he]
    with y hy
  change PadicInt.toZModPow m (ρ y i j) = PadicInt.toZModPow m (ρ x i j)
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    ← PadicInt.norm_le_pow_iff_mem_span_pow, ← dist_eq_norm]
  exact hy.le

def reduced (hr : Sound ρ S) (m : ℕ) : AbsGal ℚ →* Matrix I I (ZMod (p^m)) where
  toFun g := chip m (ρ g)
  map_one' := by rw [hr.one, map_one]
  map_mul' _ _ := by rw [hr.mul, map_mul]

def cut (m : ℕ) : OpenSubgroup (AbsGal ℚ) :=
  GField.qi.U ⊓ ⟨(hr.reduced (m+1)).ker, by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    filter_upwards [hr.eventually_chip (m+1) x] with y hy
    exact hy.trans hx⟩


lemma mem_cut (m : ℕ) (g) : g ∈ hr.cut m ↔ g ∈ GField.qi.U ∧ chip (m+1) (ρ g) = 1 := Iff.rfl

lemma normal_cut (m : ℕ) : (hr.cut m).toSubgroup.Normal :=
  inferInstanceAs (GField.qi.U.toSubgroup ⊓ (hr.reduced (m+1)).ker : Subgroup _).Normal

/-- Coefficient field at precision m, with one digit of slack. -/
def banner (m : ℕ) : GField := GField.fixed (hr.cut m) (hr.normal_cut m)

lemma U_banner (m) : (hr.banner m).U = hr.cut m := GField.U_fixed _ _

lemma qi_banner (m) : GField.qi ≤ hr.banner m := by
  rw [← GField.toLField_le, ← LField.U_le, U_banner]
  exact fun g hg => (hr.mem_cut m g |>.mp hg).1

lemma down {m n : ℕ} {g} (hn : n ≤ m+1) (hg : g ∈ hr.cut m) : chip n (ρ g) = 1 := by
  rw [← map_one (chip n)]
  apply chip_down hn
  rw [map_one]
  exact (hr.mem_cut _ _ |>.mp hg).2

lemma cut_le {m n : ℕ} (h : n ≤ m) : hr.cut m ≤ hr.cut n := fun g hg =>
  (hr.mem_cut n g).mpr ⟨(hr.mem_cut m g |>.mp hg).1, hr.down (Nat.succ_le_succ h) hg⟩


lemma through (m : ℕ) {g h}
    (he : (hr.banner m).proj g = (hr.banner m).proj h) : chip m (ρ g) = chip m (ρ h) := by
  have hg : g/h ∈ hr.cut m := by
    rw [← U_banner, ← GField.proj_eq_one, map_div, he, div_eq_one]
  calc
    _ = chip m (ρ (g/h * h)) := by rw [div_mul_cancel]
    _ = _ := by rw [hr.mul, map_mul, hr.down m.le_succ hg, one_mul]

lemma rel_dvd (m : ℕ) :
    (hr.cut (m+1)).toSubgroup.relIndex (hr.cut m) ∣ p^(Fintype.card I ^ 2) := by
  obtain ⟨f,hf⟩ := hr.exists_delta (Nat.succ_pos m) (hr.cut m)
    (fun g hg => (hr.mem_cut m g |>.mp hg).2)
  have hle : f.ker ≤ (hr.cut (m+1)).toSubgroup.subgroupOf (hr.cut m) := by
    intro g hg
    exact (hr.mem_cut _ _).mpr ⟨(hr.mem_cut m g |>.mp g.prop).1, hf g hg⟩
  refine (Subgroup.index_dvd_of_le hle).trans ?_
  rw [Subgroup.index_ker]
  refine f.range.card_subgroup_dvd_card.trans (dvd_of_eq ?_)
  change Nat.card (I → I → ZMod (p^1)) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun, ZMod.card,
      pow_one, sq, pow_mul]


/-- Growth with prime-to-p part uniformly bounded. -/
lemma banner_dvd (m : ℕ) :
    (hr.banner m).d ∣ (hr.banner 0).d * p^(Fintype.card I ^ 2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, pow_add, ← mul_assoc, mul_comm _ (p^(Fintype.card I ^ 2))]
    have he : (hr.cut (m+1)).toSubgroup.relIndex (hr.cut m) * (hr.banner m).d =
        (hr.banner (m+1)).d := by
      rw [← LField.index_U, U_banner, ← LField.index_U, U_banner]
      exact Subgroup.relIndex_mul_index (hr.cut_le m.le_succ)
    rw [← he]
    exact mul_dvd_mul (hr.rel_dvd m) ih

