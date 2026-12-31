module

public import OAI.MathematicalPhysics.NewtonianGravity.One.TrainDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Y.Split
import OAI.MathematicalPhysics.NewtonianGravity.Triple
import OAI.MathematicalPhysics.NewtonianGravity.NBodyBasic
import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Train

open ContinuousLinearMap
open scoped RealInnerProductSpace OAI.MathematicalPhysics.NewtonianGravity.FastNormed

variable {ι κ : Type} {d : ℕ} (T : Train ι κ)

/-! ### Labels -/

@[elab_as_elim]
lemma cases_lab {P : ι → Prop} (hb : ∀ a, P (T.bin a)) (hs : ∀ i, P (T.sta i))
    (j : ι) : P j := by
  obtain ⟨a|i,rfl⟩ := T.lab.surjective j
  · exact hb a
  · exact hs i

lemma bin_injective : Function.Injective T.bin :=
  T.lab.injective.comp Sum.inl_injective

lemma sta_injective : Function.Injective T.sta :=
  T.lab.injective.comp Sum.inr_injective

lemma bin_ne_sta (a i) : T.bin a ≠ T.sta i := fun h => nomatch T.lab.injective h

lemma sum_lab [Fintype ι] [Fintype κ] {A : Type*} [AddCommMonoid A] (f : ι → A) :
    ∑ j, f j = f (T.bin 0) + f (T.bin 1) + ∑ i, f (T.sta i) := by
  rw [← T.lab.sum_comp f, Fintype.sum_sum_type, Fin.sum_univ_two]
  rfl

lemma bodies_bin {A} (b s) (a) : T.bodies (α := A) b s (T.bin a) = b a := by
  rw [bodies, bin, Equiv.symm_apply_apply]; rfl

lemma bodies_sta {A} (b s) (i) : T.bodies (α := A) b s (T.sta i) = s i := by
  rw [bodies, sta, Equiv.symm_apply_apply]; rfl

lemma site_bin (a) : T.site (T.bin a) = Y.traveler := T.bodies_bin ..

lemma site_sta (i) : T.site (T.sta i) = Y.station i := T.bodies_sta ..

lemma visit_dock (i) : (T.dock i).visit = i := rfl

lemma body_a (i) : (T.dock i).body (split i).a = T.bin 0 := by
  cases i <;> rfl

lemma body_b (i) : (T.dock i).body (split i).b = T.bin 1 := by
  cases i <;> rfl

lemma ext_dock (i j) : (T.dock i).ext j = T.sta (Y.other i j) := rfl

lemma body_c (i) : (T.dock i).body (split i).c = T.sta i := by
  calc
    _ = T.sta (Y.swap i none) := by cases i <;> rfl
    _ = T.sta i := congrArg _ (Y.swap_none _)

variable (m : Mass ι)

lemma triple_a (i) : (T.dock i).triple m (split i).a = m (T.bin 0) :=
  congrArg m (T.body_a i)

lemma triple_b (i) : (T.dock i).triple m (split i).b = m (T.bin 1) :=
  congrArg m (T.body_b i)

lemma triple_c (i) : (T.dock i).triple m (split i).c = m (T.sta i) :=
  congrArg m (T.body_c i)

lemma ordered (ha : m (T.sta none) ≤ m (T.bin 0))
    (hb : m (T.bin 0) ≤ m (T.bin 1)) (hc : ∀ j, m (T.bin 1) ≤ m (T.sta (some j))) :
    T.Ordered m := by
  intro i
  rw [Fin.monotone_iff_le_succ]
  have ha' := T.triple_a m i
  have hb' := T.triple_b m i
  have hc' := T.triple_c m i
  cases i with
  | none =>
    exact Fin.forall_fin_two.mpr ⟨hc'.trans_le (ha.trans_eq ha'.symm),
      ha'.trans_le (hb.trans_eq hb'.symm)⟩
  | some j =>
    exact Fin.forall_fin_two.mpr ⟨ha'.trans_le (hb.trans_eq hb'.symm),
      hb'.trans_le ((hc j).trans_eq hc'.symm)⟩

lemma exists_ordered [Fintype ι] [Fintype κ]
    (h : Fintype.card ι = Fintype.card κ + 3) :
    ∃ T : Train ι κ, T.Ordered m := by
  let n := 2 + Fintype.card κ + 1
  let slots : Fin 2 ⊕ Option κ ≃ Option (Fin 2 ⊕ κ) :=
    ((Equiv.sumCongr (.refl _) (Equiv.optionEquivSumPUnit.{0} _)).trans
      (Equiv.sumAssoc ..).symm).trans (Equiv.optionEquivSumPUnit.{0} _).symm
  let f := Fintype.equivFin κ
  let rank : Fin 2 ⊕ Option κ ≃ Fin n :=
    (slots.trans ((Equiv.sumCongr (.refl _) f).trans finSumFinEquiv).optionCongr).trans
      (finSuccEquiv _).symm
  let e : Fin n ≃ ι := (Fintype.equivFinOfCardEq (by omega)).symm
  refine ⟨⟨rank.trans ((Tuple.sort (m ∘ e)).trans e)⟩,
    ordered _ m ?_ ?_ (fun j => ?_)⟩
  · apply Tuple.monotone_sort (m ∘ e) (a := rank _) (b := rank _)
    exact Nat.zero_le _
  · apply Tuple.monotone_sort (m ∘ e) (a := rank _) (b := rank _)
    exact Nat.le_succ 1
  · apply Tuple.monotone_sort (m ∘ e) (a := rank _) (b := rank _)
    change 2 ≤ 2 + (f j).val + 1
    omega

/-! ### Masses -/

lemma sign_sq (i : Option κ) : sign i ^ 2 = 1 := by
  rw [sign, neg_sq, Triple.Split.sign_sq]

lemma abs_sign (i : Option κ) : |sign i| = 1 := by
  rw [sign, abs_neg, Triple.Split.abs_sign]

lemma sep_traveler : T.sep m Y.traveler = T.M m := rfl
lemma sep_station (i) : T.sep m (Y.station i) = m (T.sta i) :=
  Y.labelCases_station ..

lemma M_dock (i) : (T.dock i).M m = T.M m + m (T.sta i) := by
  rw [StickIdx.M, (split i).total_eq, triple_a, triple_b, triple_c, M]

lemma yMode_red (i) : (split i).yMode.red ((T.dock i).triple m) = T.μ m := by
  rw [Triple.Split.yMode_red, triple_a, triple_b, μ, M]

lemma k_dock (i) : (split i).k ((T.dock i).triple m) = T.k m := by
  rw [Triple.Split.k, triple_a, triple_b, yMode_red, k]

lemma xMode_red (i) :
    (split i).xMode.red ((T.dock i).triple m) = Y.red (T.sep m) i := by
  rw [Triple.Split.xMode_red, triple_a, triple_b, triple_c, ← StickIdx.M, M_dock,
    Y.red, sep_station, sep_traveler, ← M, mul_comm, add_comm]

lemma station_dock (i) : (T.dock i).station = Y.swap i := rfl

lemma M_dock_joined (i) : (T.dock i).M m = Y.joined (T.sep m) i i := by
  rw [M_dock, Y.joined_same, sep_station, sep_traveler, add_comm]

lemma site_dock (i) : (T.dock i).site m = Y.joined (T.sep m) i := by
  apply funext
  refine Y.cases_other i ?_ ?_
  · have h : (Y.swap i).symm i = none :=
      (Equiv.symm_apply_eq ..).mpr (Y.swap_none i).symm
    rw [StickIdx.site, StickIdx.stations, station_dock, h, Option.elim_none, M_dock_joined]
  · intro j
    rw [Y.joined_other _ _ (Y.other_ne _ _), sep_station,
      StickIdx.site, StickIdx.stations, station_dock, Y.other, Equiv.symm_apply_apply]
    rfl

lemma total_sep [Fintype ι] [Fintype κ] : (T.sep m).total = m.total := by
  rw [Mass.total, Mass.weight, Y.sum_split, sep_traveler, M, Mass.total, Mass.weight, T.sum_lab]
  simp only [sep_station]

section
variable {m} (hm : m.Pos)
include hm

lemma M_pos : 0 < T.M m := add_pos (hm _) (hm _)
lemma μ_pos : 0 < T.μ m := div_pos (mul_pos (hm _) (hm _)) (T.M_pos hm)
lemma sqrt_pos : 0 < Real.sqrt (T.μ m) := Real.sqrt_pos_of_pos (T.μ_pos hm)
lemma k_pos : 0 < T.k m := mul_pos (mul_pos (hm _) (hm _)) (T.sqrt_pos hm)
lemma sep_pos : (T.sep m).Pos :=
  Y.cases_split (T.M_pos hm) fun i => by rw [sep_station]; exact hm _
lemma triple_pos (i) : ((T.dock i).triple m).Pos := fun _ => hm _
lemma rel_ne (i) : T.rel m i ≠ 0 := div_ne_zero (abs_pos.mp (by rw [abs_sign]; exact zero_lt_one))
  (Real.sqrt_pos_of_pos (Y.red_pos (T.sep_pos hm) i)).ne'

lemma red_mul_rel_sq (i) : Y.red (T.sep m) i * T.rel m i ^ 2 = 1 := by
  have h := Y.red_pos (T.sep_pos hm) i
  rw [rel, div_pow, sign_sq, Real.sq_sqrt h.le, mul_one_div, div_self h.ne']

end

/-! ### Configuration reconstruction

`lay y q` is the configuration with binary vector y, site centers q. -/

def lay (y : V d) (q : Config (Option (Option κ)) d) : Config ι d :=
  T.insert m y + T.spread q

lemma lay_apply (y : V d) (q) (j) :
    T.lay m y q j = T.offset m j • y + q (T.site j) := rfl

lemma relBin_apply (q : Config ι d) :
    T.relBin m q = Real.sqrt (T.μ m) • (q (T.bin 1) - q (T.bin 0)) := rfl

lemma center_apply (q : Config ι d) :
    T.center m q = (T.M m)⁻¹ •
      (m (T.bin 0) • q (T.bin 0) + m (T.bin 1) • q (T.bin 1)) := rfl

lemma sites_traveler (q : Config ι d) :
    T.sites m q Y.traveler = T.center m q := rfl

lemma sites_station (q : Config ι d) (i) :
    T.sites m q (Y.station i) = q (T.sta i) := by cases i <;> rfl

lemma offset_sta (i) : T.offset m (T.sta i) = 0 := T.bodies_sta ..

lemma lay_sta (y : V d) (q i) :
    T.lay m y q (T.sta i) = q (Y.station i) := by
  rw [lay_apply, offset_sta, site_sta, zero_smul, zero_add]

section
variable {m} (hm : m.Pos)
include hm

omit hm in
private lemma offset_aux (a b M u : ℝ) (hu : 0 < u)
    (h : u ^ 2 = a * b / M) :
    a * (-b / M / u) = -u ∧ b * (a / M / u) = u := by
  constructor
  · rw [← mul_div_assoc, ← mul_div_assoc, mul_neg, neg_div, ← h, neg_div,
      sq, mul_div_cancel_right₀ _ hu.ne']
  · rw [← mul_div_assoc, ← mul_div_assoc, mul_comm b, ← h, sq,
      mul_div_cancel_right₀ _ hu.ne']

lemma offset_bin :
    m (T.bin 0) * T.offset m (T.bin 0) = -Real.sqrt (T.μ m) ∧
    m (T.bin 1) * T.offset m (T.bin 1) = Real.sqrt (T.μ m) := by
  simp only [offset, bodies_bin]
  exact offset_aux _ _ _ _ (T.sqrt_pos hm) (Real.sq_sqrt (T.μ_pos hm).le)

lemma offset_diff :
    T.offset m (T.bin 1) - T.offset m (T.bin 0) = (Real.sqrt (T.μ m))⁻¹ := by
  simp only [offset, bodies_bin, ↓reduceIte, ite_eq_right (one_ne_zero : (1 : Fin 2) ≠ 0)]
  rw [← sub_div, ← sub_div, sub_neg_eq_add, ← M, div_self (T.M_pos hm).ne', one_div]

lemma relBin_lay (y : V d) (q) : T.relBin m (T.lay m y q) = y := by
  rw [relBin_apply, lay_apply, lay_apply, site_bin, site_bin,
    add_sub_add_right_eq_sub, ← sub_smul, T.offset_diff hm]
  exact smul_inv_smul₀ (T.sqrt_pos hm).ne' _

lemma M_smul_center (x : Config ι d) :
    T.M m • T.center m x =
      m (T.bin 0) • x (T.bin 0) + m (T.bin 1) • x (T.bin 1) :=
  smul_inv_smul₀ (T.M_pos hm).ne' _

lemma sites_lay (y : V d) (q) : T.sites m (T.lay m y q) = q := by
  apply funext
  refine Y.cases_split ?_ (fun i => by rw [sites_station, lay_sta])
  apply smul_right_injective _ (T.M_pos hm).ne'
  beta_reduce
  rw [sites_traveler, T.M_smul_center hm, lay_apply, lay_apply, site_bin, site_bin,
    smul_add, smul_add, add_add_add_comm, smul_smul, smul_smul, (T.offset_bin hm).1,
    (T.offset_bin hm).2, neg_smul, neg_add_cancel, zero_add, ← add_smul, ← M]

lemma eq_zero {x : Config ι d} (hb : T.relBin m x = 0) (hs : T.sites m x = 0) :
    x = 0 := by
  rw [relBin_apply, smul_eq_zero, or_iff_right (T.sqrt_pos hm).ne', sub_eq_zero] at hb
  have h : T.center m x = 0 := congrFun hs Y.traveler
  rw [center_apply, hb, ← add_smul, ← M, inv_smul_smul₀ (T.M_pos hm).ne'] at h
  apply funext
  refine T.cases_lab (Fin.forall_fin_two.mpr ⟨h,hb.trans h⟩) fun i =>
    (T.sites_station ..).symm.trans (congrFun hs (Y.station i))

lemma ext_cfg {x y : Config ι d}
    (hb : T.relBin m x = T.relBin m y) (hs : T.sites m x = T.sites m y) :
    x = y :=
  sub_eq_zero.mp (T.eq_zero hm (by rw [map_sub, hb, sub_self]) (by rw [map_sub, hs, sub_self]))

lemma lay_sites (x : Config ι d) :
    T.lay m (T.relBin m x) (T.sites m x) = x :=
  T.ext_cfg hm (T.relBin_lay hm ..) (T.sites_lay hm ..)

variable [Fintype ι] [Fintype κ]

lemma cm_sites (x : Config ι d) : (T.sep m).cm (T.sites m x) = m.cm x := by
  rw [Mass.cm_apply, Mass.cm_apply, total_sep, Y.sum_split, sep_traveler, sites_traveler,
    T.M_smul_center hm, T.sum_lab]
  simp only [sep_station, sites_station]

lemma cm_lay (y : V d) (q) : m.cm (T.lay m y q) = (T.sep m).cm q := by
  rw [← T.cm_sites hm, T.sites_lay hm]

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  (B : V d →L[ℝ] V d →L[ℝ] G)

lemma form_lay_left (y : V d) (q) (v : Config ι d) :
    m.form B (T.lay m y q) v = B y (T.relBin m v) + (T.sep m).form B q (T.sites m v) := by
  rw [Mass.form_apply, T.sum_lab, Mass.form_apply, Y.sum_split, ← add_assoc]
  simp only [lay_sta, sep_station, sites_station]
  rw [lay_apply, lay_apply, site_bin, site_bin, sep_traveler, sites_traveler,
    map_add, map_add, add_apply, add_apply, smul_add, smul_add, add_add_add_comm]
  congr 2
  · rw [map_smul, map_smul, smul_apply, smul_apply, smul_smul, smul_smul,
      (T.offset_bin hm).1, (T.offset_bin hm).2, relBin_apply, map_smul, map_sub,
      smul_sub, neg_smul, neg_add_eq_sub]
  · rw [← map_smul, ← map_smul, ← map_smul, T.M_smul_center hm, map_add]

lemma form_lay (x y : V d) (q v) :
    m.form B (T.lay m x q) (T.lay m y v) = B x y + (T.sep m).form B q v := by
  rw [T.form_lay_left hm, T.relBin_lay hm, T.sites_lay hm]

lemma pairing_lay (x y : V d) (q v) :
    m.pairing (T.lay m x q) (T.lay m y v) = ⟪x, y⟫ + (T.sep m).pairing q v :=
  T.form_lay hm (innerSL ℝ) ..

lemma K_lay (x : V d) (q) :
    m.K (T.lay m x q) = ‖x‖ ^ 2 / 2 + (T.sep m).K q := by
  rw [Mass.K, Mass.K, Mass.inertia, Mass.inertia, T.pairing_lay hm,
    real_inner_self_eq_norm_sq, add_div]

end

/-! ### Phase identities -/

lemma binary_apply (z : Phase ι d) :
    T.binary m z = (T.relBin m z.1, T.relBin m z.2) := rfl

lemma radial {m} (hm : m.Pos) (z : Phase ι d) :
    ⟪(T.binary m z).1, (T.binary m z).2⟫ = T.μ m * T.rad z := by
  rw [binary_apply]
  dsimp only
  rw [relBin_apply, relBin_apply, real_inner_smul_left, real_inner_smul_right,
    ← mul_assoc, ← sq, Real.sq_sqrt (T.μ_pos hm).le, rad]

lemma rad_zero_iff {m} (hm : m.Pos) (z : Phase ι d) :
    T.rad z = 0 ↔ ⟪(T.binary m z).1, (T.binary m z).2⟫ = 0 := by
  rw [T.radial hm, mul_eq_zero, or_iff_right (T.μ_pos hm).ne']

include T in lemma nonempty : Nonempty ι := ⟨T.bin 0⟩

variable [Fintype κ] (ε : ℝ)
local notation "U" => Bin d × Y (Option κ) d

lemma read_apply (z : Phase ι d) :
    T.read m ε z =
      (T.binary m z, Y.ofPhase (T.sep m) (ε • T.sites m z.1, T.sites m z.2)) := rfl

lemma write_fst (u : U) :
    (T.write m ε u).1 = T.lay m u.1.1 (ε⁻¹ • Y.pos (T.sep m) u.2) := by
  rw [lay, map_smul]; rfl

lemma write_snd (u : U) :
    (T.write m ε u).2 = T.lay m u.1.2 (Y.vel (T.sep m) u.2) := rfl

variable {m}
lemma binary_write (hm : m.Pos) (ε : ℝ) (u : U) :
    T.binary m (T.write m ε u) = u.1 := by
  rw [binary_apply, write_fst, write_snd, T.relBin_lay hm, T.relBin_lay hm]

lemma read_write {ε : ℝ} (hm : m.Pos) (he : ε ≠ 0) (u : U) :
    T.read m ε (T.write m ε u) = u := by
  rw [read_apply, T.binary_write hm, write_fst, write_snd,
      T.sites_lay hm, T.sites_lay hm, smul_inv_smul₀ he]
  exact Prod.ext rfl (Y.ofPhase_phase (T.sep_pos hm) _)

variable [Fintype ι] {ε} (hm : m.Pos)
include hm

lemma pos_read (ε : ℝ) {z : Phase ι d} (hz : m.com z = 0) :
    Y.pos (T.sep m) (T.read m ε z).2 = ε • T.sites m z.1 := by
  have := T.nonempty
  rw [read_apply, Y.pos_ofPhase (T.sep_pos hm)]
  dsimp only
  exact (T.sep m).central_of_cm_zero (by
    rw [map_smul, T.cm_sites hm, (hm.com_eq_zero.mp hz).1, smul_zero])

lemma vel_read (ε : ℝ) {z : Phase ι d} (hz : m.com z = 0) :
    Y.vel (T.sep m) (T.read m ε z).2 = T.sites m z.2 := by
  have := T.nonempty
  rw [read_apply, Y.vel_ofPhase (T.sep_pos hm)]
  exact (T.sep m).central_of_cm_zero ((T.cm_sites hm _).trans (hm.com_eq_zero.mp hz).2)

lemma write_read (he : ε ≠ 0) {z : Phase ι d} (hz : m.com z = 0) :
    T.write m ε (T.read m ε z) = z := by
  apply Prod.ext
  · rw [write_fst, T.pos_read hm _ hz, inv_smul_smul₀ he]
    exact T.lay_sites hm _
  · rw [write_snd, T.vel_read hm _ hz]
    exact T.lay_sites hm _

lemma com_write (ε : ℝ) (u : U) :
    m.com (T.write m ε u) = 0 := by
  have := T.nonempty
  rw [hm.com_eq_zero, write_fst, write_snd, T.cm_lay hm, T.cm_lay hm,
    map_smul, Y.cm_pos (T.sep_pos hm), smul_zero]
  exact ⟨rfl, Y.cm_vel (T.sep_pos hm) _⟩

lemma pairing_write (ε : ℝ) (u v : U) :
    m.pairing (T.write m ε u).1 (T.write m ε v).2 =
      ⟪u.1.1, v.1.2⟫ + ε⁻¹ * Y.pairing _ _ u.2 v.2 := by
  rw [write_fst, write_snd, T.pairing_lay hm, map_smul, smul_apply,
    Y.pairing_eq (T.sep_pos hm), smul_eq_mul]

lemma symp_write (ε : ℝ) (u v : U) :
    Symp.ofPairing m.pairing (T.write m ε u) (T.write m ε v) =
      Symp.canon (V d) u.1 v.1 + ε⁻¹ * Y.omega _ _ u.2 v.2 := by
  rw [Symp.ofPairing_apply, T.pairing_write hm, T.pairing_write hm,
    add_sub_add_comm, Symp.canon_apply, Y.omega_pairing, mul_sub]

lemma K_write (ε : ℝ) (u : U) :
    m.K (T.write m ε u).2 = ‖u.1.2‖ ^ 2 / 2 + Y.kinetic (T.sep m) u.2 := by
  rw [write_snd, T.K_lay hm, Y.kinetic]

lemma J_write (ε : ℝ) (u : U) :
    m.J (T.write m ε u) = u.1.G + ε⁻¹ • Y.angular u.2 := by
  rw [Mass.J, write_fst, write_snd, T.form_lay hm, map_smul, smul_apply,
    Y.angular_eq, Y.form_eq _ (T.sep_pos hm), Bin.G]

end OAI.MathematicalPhysics.NewtonianGravity.One.Train
