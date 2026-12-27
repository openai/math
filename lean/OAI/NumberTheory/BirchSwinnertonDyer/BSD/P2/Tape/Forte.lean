module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Tail
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Gain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral

/-!
# Active-width amplification on a box

Two-prime epimorphisms and the digit rule freeze the defect of
a radial increment on the saturated quotient as the starting width
increases in the active range. Thus its full local cost is captured:
amplify a fixed step many times and apply the bisection estimate
on the long interval. In particular the corrected degree is increasing
in this range and hence has a finite asymptote.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped Topology

namespace BSD.P2.Tape
open H

variable {A : Arith} [Shifts A] (T : Tape A) [T.Good]
variable {B : FreqBox} {w v : ℝ} {r q : Nat.Primes}

omit [Shifts A] [T.Good] in
private lemma spec_radix_span [T.Base] (ne : r ≠ q) (hw : 0 ≤ w) (h : w ≤ v) (d : Depth A) :
    d.spec (T.cut v (w • Pole.atBase (.finite r))) ⊔
    d.spec (T.cut v ((v-w) • Pole.atBase (.finite q))) = ⊤ := by
  have a := Pole.radix_drop r (sub_le_self v hw)
  rw [sub_sub_cancel] at a
  have b := Pole.radix_drop q h
  rw [Depth.sup_spec_eq_top_iff, ← (T.clear_cut_pin _ a.nonneg a.isPin).sat_sup
    (T.clear_cut_pin _ b.nonneg b.isPin), T.sup_cut_disjoint a.nonneg b.nonneg, sat_top, top_sup_eq]
  · exact Pole.disjoint_smul_atBase hw (sub_nonneg.mpr h) (mt Place.finite.inj ne)
  · rw [a.width_eq, b.width_eq]
    linarith

variable (t : Tint)

private lemma defect_strict (ne : r ≠ q) (ha : B.h * logPeriod r < w)
    (h : w ≤ v) (D : ℝ) :
    (A.shiftP r D).defect (T.radial q w v (B.pole t)) = 0 := by
  have act : B.Active r w := ha.le
  have hw := (B.width_pole_le_μ t).trans act.μ_lt.le
  refine Depth.defect_zero_shift _ (T.radial_mass h (B.pole_nonneg t) hw) _
    (show 0 < B.digitDur r w from mul_pos (Real.exp_pos _) (sub_pos.mpr ha)) ?_ D
  rw [T.defect_radial_eq q _ h (B.pole_nonneg t) hw]
  refine (colen_eq_iff le_top).mpr ?_ |>.trans colen_top
  exact top_unique ((T.spec_radix_span ne act.pos.le h _).symm.trans_le
    (sup_le_sup (T.spec_digit_whole r B t h le_rfl) le_rfl))

theorem defect_radial_away (ne : r ≠ q) (act : B.Active r w)
    (h : w ≤ v) (D : ℝ) :
    (A.shiftP r D).defect (T.radial q w v (B.pole t)) = 0 := by
  rcases h.eq_or_lt with rfl | lt
  · rw [T.radial_self, Depth.defect_id_zero]
  have hw := (B.width_pole_le_μ t).trans act.μ_lt.le
  let d := A.shiftP r D
  have lim : Tendsto (fun u => (u-w) * d.cost) (𝓝[>] w) (𝓝 0) := by
    have hi : Tendsto id (𝓝[>] w) (𝓝 w) := nhdsWithin_le_nhds
    simpa using (hi.sub_const w).mul_const d.cost
  refine le_antisymm (ge_of_tendsto lim ?_) (Depth.defect_nonneg ..)
  filter_upwards [Ioc_mem_nhdsGT lt] with u ⟨hu,hv⟩
  rw [← T.radial_comp q hu.le hv (B.pole_nonneg t)]
  refine (d.defect_comp_bound ..).trans ?_
  rw [T.defect_strict t ne (lt_of_le_of_lt act hu) hv, add_zero,
    T.defect_radial_eq q _ hu.le (B.pole_nonneg t) hw]
  refine (colen_anti le_sup_right).trans ?_
  have hd := Pole.radix_drop q hu.le
  rw [T.colen_spec_cut _ hd.nonneg, hd.width_eq]
  rw [hd.width_eq]
  exact sub_le_self _ act.pos.le

omit [Shifts A] [T.Good] in
private lemma radial_comm [T.Base] (r q) {u w'} (h : w ≤ v) (k : v ≤ u) (e : v-w = u-w')
    {P : Pole} (hp : 0 ≤ P) :
    T.radial r w v P ≫ T.radial q v u P = T.radial q w w' P ≫ T.radial r w' u P := by
  rw [← cancel_epi (faceπ _), T.faceπ_radial_assoc r h hp, T.faceπ_radial q k hp,
    T.faceπ_radial_assoc q (show w ≤ w' by linarith) hp,
    T.faceπ_radial r (show w' ≤ u by linarith) hp, ← Category.assoc,
    T.radix_comm r q h k e, Category.assoc]

private lemma shift_anti (act : B.Active r w) (D : ℝ) {u w'} (h : w ≤ v) (k : v ≤ u)
    (e : v-w = u-w') :
    (A.shiftP r D).defect (T.radial r w' u (B.pole t)) ≤
    (A.shiftP r D).defect (T.radial r w v (B.pole t)) := by
  obtain ⟨q,ne⟩ := exists_ne r
  have hw := (B.width_pole_le_μ t).trans act.μ_lt.le
  have hk : w ≤ w' := by linarith
  refine le_trans (Depth.defect_slide _ (T.radial_comm r q h k e (B.pole_nonneg t)).symm
    (T.radial_mass hk (B.pole_nonneg t) hw)
    (T.radial_mass (by linarith) (B.pole_nonneg t) (hw.trans hk))) ?_
  rw [T.defect_radial_away t ne.symm (act.mono h) k, add_zero]

private lemma defect_amp (act : B.Active r w) (D : ℝ) (h : w ≤ v) (n : ℕ) :
    (A.shiftP r D).defect (T.radial r w (w + n*(v-w)) (B.pole t)) ≤
    n * (A.shiftP r D).defect (T.radial r w v (B.pole t)) := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, zero_mul, add_zero, T.radial_self, Depth.defect_id_zero]
  | succ n ih =>
    have hx : w ≤ w + n*(v-w) :=
      le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h))
    rw [Nat.cast_succ, ← T.radial_comp r hx (by linarith) (B.pole_nonneg t)]
    conv_rhs => rw [add_mul, one_mul]
    exact (Depth.defect_comp_bound ..).trans
      (add_le_add ih (T.shift_anti t act D h (by linarith) (by ring)))

theorem defect_radial_covers (act : B.Active r w) (h : w ≤ v) (ε : ℝ) (he : 0 < ε) :
    ∃ D, (v-w) * (B.ν / t.deg) ≤ (A.shiftP r D).defect (T.radial r w v (B.pole t)) + ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (B.h * logPeriod r * (B.ν / t.deg) / ε))
  obtain ⟨hn0,hn'⟩ := max_lt_iff.mp hn
  have hx : w ≤ w + n*(v-w) :=
    le_add_of_nonneg_right (mul_nonneg hn0.le (sub_nonneg.mpr h))
  have hc := (T.defect_radial_ge r t act.μ_lt.le hx).trans (T.defect_amp t act _ h n)
  unfold FreqBox.bound at hc
  use Real.exp B.y * (w + n*(v-w) - w - B.h * logPeriod r)
  refine le_of_mul_le_mul_left ?_ hn0
  linarith only [hc, (div_lt_iff₀ he).mp hn']

private theorem deg_radial_growth (act : B.Active r w) (h : w ≤ v) :
    (v-w) * (B.ν / t.deg) ≤
      deg (face (T.cut v (B.pole t))) - deg (face (T.cut w (B.pole t))) := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨D,hD⟩ := T.defect_radial_covers t act h ε he
  have := T.iso_generic_radial r h (B.pole_nonneg t) (B.isAnchor_pole t)
    ((B.width_pole_le_μ t).trans act.μ_lt.le)
  exact hD.trans (add_le_add (Depth.defect_le ..) le_rfl)

theorem asymptote_box (B : FreqBox) :
    ∃ ξ : ℝ, Tendsto (fun w => -cutDeg (T.cut w (B.pole t)) - w * (B.ν / t.deg))
      atTop (𝓝 ξ) := by
  let r : Nat.Primes := Classical.ofNonempty
  let a := B.h * logPeriod r
  let f (w) := deg (face (T.cut (max w a) (B.pole t))) - max w a * (B.ν / t.deg)
  have act (w) : B.Active r (max w a) := le_max_right ..
  have hm : Monotone f := by
    intro w v h
    unfold f
    linarith only [T.deg_radial_growth t (act w) (max_le_max h le_rfl)]
  have hb : BddAbove (Set.range f) := by
    refine ⟨B.bound t T.rates 0, Set.forall_mem_range.mpr fun w => ?_⟩
    refine sub_le_iff_le_add.mpr ((T.deg_face_le t (act w).μ_lt.le).trans ?_)
    unfold FreqBox.bound; exact le_of_eq (by ring)
  refine ⟨_, (tendsto_atTop_ciSup hm hb).congr' ?_⟩
  filter_upwards [eventually_ge_atTop a] with w hw
  unfold f
  rw [max_eq_left hw, deg_face]

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
