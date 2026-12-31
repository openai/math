module

public import OAI.MathematicalPhysics.NewtonianGravity.RegMoreDefs
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

open Set Filter Symp
open scoped RealInnerProductSpace Topology

variable {ι Z : Type} {d : ℕ}

namespace Kepler

variable {u : V d × V d}

theorem norm_invert_fst (u : V d × V d) :
    ‖(invert u).1‖ = ‖u.2‖ ^ 2 * ‖u.1‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (sq_nonneg _) (norm_nonneg _))).mp ?_
  rw [← real_inner_self_eq_norm_sq]
  unfold invert
  vector [real_inner_self_eq_norm_sq u.1, real_inner_self_eq_norm_sq u.2]

theorem norm_invert_snd (u : V d × V d) :
    ‖(invert u).2‖ = ‖u.2‖⁻¹ := by
  simp only [invert, norm_smul, Real.norm_eq_abs, abs_inv, abs_pow, abs_norm]
  vector

theorem inner_invert (u : V d × V d) :
    ⟪(invert u).1, (invert u).2⟫ = -⟪u.1, u.2⟫ := by
  by_cases h : u.2 = 0
  · simp [invert, h]
  unfold invert
  vector [real_inner_self_eq_norm_sq u.2, norm_ne_zero_iff.mpr h]

theorem invert_invert (h : u.2 ≠ 0) : invert (invert u) = u := by
  rw [invert, inner_invert, norm_invert_snd]
  unfold invert
  vector [norm_ne_zero_iff.mpr h]

end Kepler

namespace RegSys

variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {R : RegSys ι d Z} {h : ℝ}
variable {i j : ι} {c : Option ι} {x y : RegPoint ι Z} {z : Z}

theorem put_proj (R : RegSys ι d Z) (i : ι) (z : Z) : R.put i z (R.proj i z) = z := by
  exact sub_add_cancel _ _

theorem invert_of_zero (hp : R.p i z = 0) : R.invert i z = R.rest i z := by
  unfold p at hp
  simp [invert, put, Kepler.invert, hp, Prod.mk_zero_zero]

theorem invert_eq_base_add (R : RegSys ι d Z) (i : ι) (z : Z) :
    R.invert i z = R.base i z + R.inj i (0, (Kepler.invert (R.proj i z)).2) := by
  rw [invert, base, put, put, add_assoc, ← map_add]
  simp only [Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta]

theorem clock_nonneg (R : RegSys ι d Z) (c : Option ι) (z : Z) :
    0 ≤ R.clock c z := by
  cases c with
  | none => exact zero_le_one
  | some _ => exact mul_nonneg (sq_nonneg _) (norm_nonneg _)

theorem clock_pos_iff (hz : z ∈ R.chartDom (some i)) :
    0 < R.clock (some i) z ↔ R.p i z ≠ 0 := by
  rw [clock, mul_pos_iff_of_pos_right (norm_pos_iff.mpr hz.1), sq_pos_iff, norm_ne_zero_iff]

namespace Valid

variable (hR : R.Valid)
include hR

theorem proj_rest (i : ι) (z : Z) : R.proj i (R.rest i z) = 0 := by
  rw [rest, map_sub, hR.proj_inj, sub_self]

theorem proj_put (i : ι) (z : Z) (u : V d × V d) : R.proj i (R.put i z u) = u := by
  rw [put, map_add, hR.proj_rest, hR.proj_inj, zero_add]

theorem rest_put (i : ι) (z : Z) (u : V d × V d) : R.rest i (R.put i z u) = R.rest i z := by
  rw [rest, hR.proj_put, put, add_sub_cancel_right]

theorem put_put (i : ι) (z : Z) (u v : V d × V d) :
    R.put i (R.put i z u) v = R.put i z v := by
  rw [put, hR.rest_put]; rfl

theorem proj_invert (i : ι) (z : Z) :
    R.proj i (R.invert i z) = Kepler.invert (R.proj i z) :=
  hR.proj_put ..

theorem rest_invert (i : ι) (z : Z) : R.rest i (R.invert i z) = R.rest i z :=
  hR.rest_put ..

theorem q_add_inj (i j : ι) (z : Z) (v : V d) :
    R.q i (z + R.inj j (0, v)) = R.q i z := by
  rw [q, map_add, Prod.fst_add, ← q, ← q, hR.q_inj, add_zero]

theorem p_base (i : ι) (z : Z) : R.p i (R.base i z) = 0 := by
  rw [p, base, hR.proj_put]

theorem q_invert (j i : ι) (z : Z) : R.q j (R.invert i z) = R.q j (R.base i z) := by
  rw [invert_eq_base_add, hR.q_add_inj]

theorem p_invert (i : ι) (z : Z) :
    R.p i (R.invert i z) = (‖R.p i z‖ ^ 2)⁻¹ • R.p i z := by
  rw [p, hR.proj_invert]; rfl

theorem p_invert_ne (hp : R.p i z ≠ 0) : R.p i (R.invert i z) ≠ 0 := by
  rw [hR.p_invert]
  exact smul_ne_zero (inv_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr hp))) hp

theorem norm_q_invert (i : ι) (z : Z) :
    ‖R.q i (R.invert i z)‖ = R.clock (some i) z := by
  rw [q, hR.proj_invert, Kepler.norm_invert_fst]; rfl

theorem invert_invert (hp : R.p i z ≠ 0) : R.invert i (R.invert i z) = z := by
  rw [invert, hR.proj_invert, Kepler.invert_invert hp, invert, hR.put_put, put_proj]

theorem dom_add_iff (i : ι) (z : Z) (v : V d) :
    z + R.inj i (0, v) ∈ R.dom ↔ z ∈ R.dom := by
  refine ⟨fun hz => ?_, hR.dom_add i z v⟩
  have hd := hR.dom_add i _ (-v) hz
  have he : z + R.inj i (0, v) + R.inj i (0, -v) = z := by vector
  rwa [he] at hd

theorem dom_invert (i : ι) (z : Z) : R.invert i z ∈ R.dom ↔ R.base i z ∈ R.dom := by
  rw [invert_eq_base_add, hR.dom_add_iff]

theorem ordinary_invert (hz : z ∈ R.chartDom (some i)) (hp : R.p i z ≠ 0) :
    R.invert i z ∈ R.ordinary := by
  refine ⟨(hR.dom_invert i z).mpr hz.2.1, fun j => ?_⟩
  by_cases hji : j = i
  · rw [hji, ← norm_pos_iff, hR.norm_q_invert]
    exact (clock_pos_iff hz).mpr hp
  · rw [hR.q_invert]
    exact hz.2.2 j hji

theorem chartDom_invert (hz : z ∈ R.ordinary) (hp : R.p i z ≠ 0) :
    R.invert i z ∈ R.chartDom (some i) := by
  refine ⟨?_, ?_, fun j _ => ?_⟩
  · rw [← norm_pos_iff, hR.norm_q_invert]
    exact mul_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hp)) (norm_pos_iff.mpr (hz.2 i))
  · rw [← hR.dom_invert, hR.invert_invert hp]; exact hz.1
  · rw [← hR.q_invert, hR.invert_invert hp]; exact hz.2 j

end Valid

variable [Fintype ι]

theorem H_eq (R : RegSys ι d Z) (i : ι) (z : Z) :
    R.H z = R.Hrest i z - R.k i / ‖R.q i z‖ := by
  classical
  rw [H, Hrest, sub_sub, Finset.sum_erase_add _ _ (Finset.mem_univ i)]

theorem Valid.kinetic_Hrest (hR : R.Valid) (hz : z ∈ R.dom) (i : ι) (v : V d) :
    R.Hrest i (z + R.inj i (0, v)) = R.Hrest i z + ⟪R.p i z, v⟫ + ‖v‖ ^ 2 / 2 := by
  unfold Hrest
  rw [hR.kinetic i _ _ hz]
  simp only [hR.q_add_inj]
  vector

theorem Valid.kinetic_H (hR : R.Valid) (hz : z ∈ R.dom) (i : ι) (v : V d) :
    R.H (z + R.inj i (0, v)) = R.H z + ⟪R.p i z, v⟫ + ‖v‖ ^ 2 / 2 := by
  rw [H_eq R i, hR.kinetic_Hrest hz, hR.q_add_inj, H_eq R i]
  vector

theorem Valid.K_eq (hR : R.Valid) (hz : z ∈ R.chartDom (some i)) (hp : R.p i z ≠ 0)
    (h : ℝ) :
    R.K (some i) h z = R.clock (some i) z * (R.H (R.invert i z) - h) := by
  rw [K, H_eq R i, hR.norm_q_invert, invert_eq_base_add,
    hR.kinetic_Hrest hz.2.1, hR.p_base, inner_zero_left, add_zero, Kepler.norm_invert_snd,
    ← p, clock]
  vector [norm_ne_zero_iff.mpr hp, norm_ne_zero_iff.mpr hz.1]

theorem K_eq_of_zero (hp : R.p i z = 0) (h : ℝ) :
    R.K (some i) h z = ‖R.q i z‖ / 2 - R.k i := by
  simp [K, clock, hp]

/-! ### Embedding of charts -/

open RegPoint

omit [Fintype ι] in
private theorem read_eq (hx : x.Has c) {w : ℝ} (he : x c = (w, w • z)) :
    x.read c = z := by
  rw [Has, wt, he] at hx
  rw [RegPoint.read, wt, he]
  exact inv_smul_smul₀ hx.ne' z

open Classical in
private theorem prodRest_pos (hz : ∀ j, j ≠ i → R.q j z ≠ 0) : 0 < R.prodRest i z :=
  Finset.prod_pos fun j hj => norm_pos_iff.mpr (hz j (Finset.mem_erase.mp hj).1)

theorem ordinary_ofOrd (hz : z ∈ R.ordinary) : (R.ofOrd z).Ordinary := by
  rw [Ordinary, Has, wt, ofOrd_none]
  exact Finset.prod_pos fun i _ => norm_pos_iff.mpr (hz.2 i)

theorem read_ofOrd (hz : z ∈ R.ordinary) : (R.ofOrd z).read none = z :=
  read_eq (ordinary_ofOrd hz) (R.ofOrd_none z)

theorem has_ofOrd (hz : z ∈ R.ordinary) :
    (R.ofOrd z).Has (some i) ↔ R.p i z ≠ 0 := by
  simp only [Has, wt, ofOrd_some]
  rw [mul_pos_iff_of_pos_right (pow_pos (prodRest_pos fun j _ => hz.2 j) _),
    mul_pos_iff_of_pos_left (norm_pos_iff.mpr (hz.2 i)), sq_pos_iff, norm_ne_zero_iff]

theorem read_some_ofOrd (hz : z ∈ R.ordinary) (hp : R.p i z ≠ 0) :
    (R.ofOrd z).read (some i) = R.invert i z :=
  read_eq ((has_ofOrd hz).mpr hp) (R.ofOrd_some z i)

theorem good_write (hz : z ∈ R.chartDom c) (hk : R.K c h z = 0) :
    R.Good h (R.write c z) := ⟨c, z, hz, hk, rfl⟩

theorem good_ofOrd (hz : z ∈ R.ordinary) : R.Good (R.H z) (R.ofOrd z) :=
  good_write (c := none) hz (sub_self _)

omit [Fintype ι] in
theorem phys_of_ordinary (R : RegSys ι d Z) (hx : x.Ordinary) : R.phys x = x.read none := by
  rw [phys, dite_eq_right (by rintro ⟨i, hi⟩; exact hi.2 hx)]

theorem phys_ofOrd (hz : z ∈ R.ordinary) : R.phys (R.ofOrd z) = z := by
  rw [R.phys_of_ordinary (ordinary_ofOrd hz), read_ofOrd hz]

theorem has_write_of_zero (hp : R.p i z = 0) (hc : (R.write (some i) z).Has c) :
    c = some i := by
  by_contra hne
  rw [Has, wt, R.write_some_zero i z hp] at hc
  simp [hne] at hc

namespace Valid

variable (hR : R.Valid)
include hR

theorem write_invert (hp : R.p i z ≠ 0) :
    R.write (some i) (R.invert i z) = R.ofOrd z := by
  rw [R.write_some_ne i _ (hR.p_invert_ne hp), hR.invert_invert hp]

theorem write_self (i : ι) (z : Z) :
    R.write (some i) z (some i) =
      let w := ‖R.q i z‖ * R.prodRest i (R.base i z) ^ 5
      (w, w • z) := by
  by_cases hp : R.p i z = 0
  · simp only [R.write_some_zero i z hp, ↓reduceIte]
  · have he := hR.norm_q_invert i (R.invert i z)
    rw [hR.invert_invert hp, clock, mul_comm] at he
    rw [R.write_some_ne i z hp, ofOrd_some, hR.invert_invert hp, ← he]
    simp only [prodRest, hR.q_invert]

theorem has_write (hz : z ∈ R.chartDom c) : (R.write c z).Has c := by
  cases c with
  | none => exact ordinary_ofOrd hz
  | some i =>
    rw [Has, wt, hR.write_self]
    exact mul_pos (norm_pos_iff.mpr hz.1) (pow_pos (prodRest_pos hz.2.2) _)

theorem read_write (hz : z ∈ R.chartDom c) : (R.write c z).read c = z := by
  cases c with
  | none => exact read_ofOrd hz
  | some i => exact read_eq (hR.has_write hz) (hR.write_self i z)

theorem ordinary_write_iff (hz : z ∈ R.chartDom c) :
    (R.write c z).Ordinary ↔ 0 < R.clock c z := by
  cases c with
  | none => exact iff_of_true (ordinary_ofOrd hz) zero_lt_one
  | some i =>
    rw [clock_pos_iff hz]
    refine ⟨fun hx hp => (by cases has_write_of_zero hp hx), fun hp => ?_⟩
    rw [R.write_some_ne i z hp]
    exact ordinary_ofOrd (hR.ordinary_invert hz hp)

theorem contact_write_iff (hz : z ∈ R.chartDom (some i)) :
    (R.write (some i) z).Contact i ↔ R.p i z = 0 := by
  rw [Contact, and_iff_right (hR.has_write hz), hR.ordinary_write_iff hz,
    clock_pos_iff hz, not_ne_iff]

theorem phys_write (hz : z ∈ R.chartDom (some i)) :
    R.phys (R.write (some i) z) = R.invert i z := by
  by_cases hp : R.p i z = 0
  · have h : ∃ j, (R.write (some i) z).Contact j := ⟨i, (hR.contact_write_iff hz).mpr hp⟩
    have he := Option.some.inj (has_write_of_zero hp h.choose_spec.1)
    rw [phys, dite_eq_left h, he, hR.read_write hz, invert_of_zero hp]
  · rw [R.write_some_ne i z hp, phys_ofOrd (hR.ordinary_invert hz hp)]

end Valid

theorem slot_zero_write {c' : Option ι} (hc : ¬(R.write c' z).Has c) :
    R.write c' z c = 0 := by
  have slot {x : RegPoint ι Z} {c} {w : ℝ} {z : Z} (hx : ¬x.Has c)
      (he : x c = (w, w • z)) (hw : 0 ≤ w) : x c = 0 := by
    rw [Has, wt, he] at hx
    rw [he, (not_lt.mp hx : w ≤ 0).antisymm hw, zero_smul]; rfl
  have prod (i : ι) (z : Z) : 0 ≤ R.prodRest i z :=
    Finset.prod_nonneg fun _ _ => norm_nonneg _
  have ord {z : Z} (ho : ¬(R.ofOrd z).Has c) : R.ofOrd z c = 0 := by
    cases c with
    | none => exact slot ho (R.ofOrd_none z) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    | some i => exact slot ho (R.ofOrd_some z i) (mul_nonneg
        (mul_nonneg (norm_nonneg _) (sq_nonneg _)) (pow_nonneg (prod i z) _))
  cases c' with
  | none => exact ord hc
  | some i =>
    by_cases hp : R.p i z = 0
    · by_cases he : c = some i
      · refine slot (z := z) hc ?_ (mul_nonneg (norm_nonneg (R.q i z))
          (pow_nonneg (prod i (R.base i z)) 5))
        simp only [R.write_some_zero i z hp, ite_eq_left he]
      · simp only [R.write_some_zero i z hp, ite_eq_right he]
    · rw [R.write_some_ne i z hp] at hc ⊢
      exact ord hc

namespace Good

theorem slot_zero (hx : R.Good h x) (hc : ¬x.Has c) : x c = 0 := by
  obtain ⟨_, _, _, _, rfl⟩ := hx
  exact slot_zero_write hc

/-! The following recover the energy-shell and chart memberships from Good. -/

theorem exists_has (hx : R.Good h x) (hR : R.Valid) : ∃ c, x.Has c := by
  obtain ⟨_, _, hz, _, rfl⟩ := hx
  exact ⟨_, hR.has_write hz⟩

private theorem represented (hx : R.Good h x) (hR : R.Valid) (hc : x.Has c) :
    x.read c ∈ R.chartDom c ∧ R.K c h (x.read c) = 0 ∧ R.write c (x.read c) = x := by
  suffices ∃ z ∈ R.chartDom c, R.K c h z = 0 ∧ R.write c z = x by
    obtain ⟨_, hz, hk, rfl⟩ := this
    rw [hR.read_write hz]
    exact ⟨hz, hk, rfl⟩
  have ord {z} (hz : z ∈ R.ordinary) (hk : R.H z - h = 0) (he : R.ofOrd z = x) :
      ∃ w ∈ R.chartDom c, R.K c h w = 0 ∧ R.write c w = x := by
    cases c with
    | none => exact ⟨z, hz, hk, he⟩
    | some i =>
      rw [← he] at hc
      have hp := (has_ofOrd hz).mp hc
      have hw := hR.chartDom_invert hz hp
      refine ⟨_, hw, ?_, (hR.write_invert hp).trans he⟩
      rw [hR.K_eq hw (hR.p_invert_ne hp), hR.invert_invert hp, hk, mul_zero]
  obtain ⟨c', z, hz, hk, he⟩ := hx
  cases c' with
  | none => exact ord hz hk he
  | some i =>
    by_cases hp : R.p i z = 0
    · rw [← he] at hc
      rw [has_write_of_zero hp hc]
      exact ⟨z, hz, hk, he⟩
    rw [R.write_some_ne i z hp] at he
    refine ord (hR.ordinary_invert hz hp) ?_ he
    have hpos := (clock_pos_iff hz).mpr hp
    rwa [hR.K_eq hz hp, mul_eq_zero_iff_left hpos.ne'] at hk

theorem mem (hx : R.Good h x) (hR : R.Valid) (hc : x.Has c) :
    x.read c ∈ R.chartDom c :=
  (hx.represented hR hc).1

theorem zero (hx : R.Good h x) (hR : R.Valid) (hc : x.Has c) :
    R.K c h (x.read c) = 0 :=
  (hx.represented hR hc).2.1

theorem write_read (hx : R.Good h x) (hR : R.Valid) (hc : x.Has c) :
    R.write c (x.read c) = x :=
  (hx.represented hR hc).2.2

theorem clock_pos_iff (hx : R.Good h x) (hR : R.Valid) (hc : x.Has c) :
    0 < R.clock c (x.read c) ↔ x.Ordinary := by
  rw [← hR.ordinary_write_iff (hx.mem hR hc), hx.write_read hR hc]

theorem mem_ordinary (hx : R.Good h x) (hR : R.Valid) (ho : x.Ordinary) :
    x.read none ∈ R.ordinary :=
  hx.mem hR ho

theorem energy (hx : R.Good h x) (hR : R.Valid) (ho : x.Ordinary) :
    R.H (x.read none) = h :=
  sub_eq_zero.mp (hx.zero hR ho)

theorem ofOrd_read (hx : R.Good h x) (hR : R.Valid) (ho : x.Ordinary) :
    R.ofOrd (x.read none) = x :=
  hx.write_read hR ho

theorem phys_of_has (hx : R.Good h x) (hR : R.Valid) (hi : x.Has (some i)) :
    R.phys x = R.invert i (x.read (some i)) := by
  rw [← hR.phys_write (hx.mem hR hi), hx.write_read hR hi]

theorem mem_dom (hx : R.Good h x) (hR : R.Valid) : R.phys x ∈ R.dom := by
  obtain ⟨_ | i, hi⟩ := hx.exists_has hR
  · rw [R.phys_of_ordinary hi]
    exact (hx.mem_ordinary hR hi).1
  · rw [hx.phys_of_has hR hi, hR.dom_invert]
    exact (hx.mem hR hi).2.1

theorem ordinary_or_contact (hx : R.Good h x) (hR : R.Valid) :
    x.Ordinary ∨ ∃ i, x.Contact i := by
  by_cases ho : x.Ordinary
  · exact .inl ho
  obtain ⟨_ | i, hi⟩ := hx.exists_has hR
  · exact (ho hi).elim
  · exact .inr ⟨i, hi, ho⟩

theorem p_zero (hx : R.Good h x) (hR : R.Valid) (hi : x.Contact i) :
    R.p i (x.read (some i)) = 0 := by
  rw [← hR.contact_write_iff (hx.mem hR hi.1), hx.write_read hR hi.1]
  exact hi

theorem norm_q (hx : R.Good h x) (hR : R.Valid) (hi : x.Contact i) :
    ‖R.q i (x.read (some i))‖ = 2 * R.k i := by
  have hz := hx.zero hR hi.1
  rw [K_eq_of_zero (hx.p_zero hR hi)] at hz
  vector [hz]

theorem phys_of_contact (hx : R.Good h x) (hR : R.Valid) (hi : x.Contact i) :
    R.phys x = R.rest i (x.read (some i)) := by
  rw [hx.phys_of_has hR hi.1, invert_of_zero (hx.p_zero hR hi)]

theorem has_of_contact (hx : R.Good h x) (hR : R.Valid) (hi : x.Contact i)
    (hc : x.Has c) : c = some i := by
  rw [← hx.write_read hR hi.1] at hc
  exact has_write_of_zero (hx.p_zero hR hi) hc

theorem contact_iff (hx : R.Good h x) (hR : R.Valid) :
    x.Contact i ↔ R.q i (R.phys x) = 0 := by
  constructor
  · intro hi
    rw [hx.phys_of_contact hR hi, q, hR.proj_rest]; rfl
  · intro hq
    rcases hx.ordinary_or_contact hR with ho | ⟨j, hj⟩
    · rw [R.phys_of_ordinary ho] at hq
      exact ((hx.mem_ordinary hR ho).2 i hq).elim
    · by_cases hij : i = j
      · rwa [hij]
      · rw [hx.phys_of_has hR hj.1, hR.q_invert] at hq
        exact ((hx.mem hR hj.1).2.2 i hij hq).elim

end Good

theorem Valid.good_write_iff (hR : R.Valid) (hz : z ∈ R.chartDom c) :
    R.Good h (R.write c z) ↔ R.K c h z = 0 := by
  refine ⟨fun hx => ?_, good_write hz⟩
  have hk := hx.zero hR (hR.has_write hz)
  rwa [hR.read_write hz] at hk

theorem Valid.good_ofOrd_iff (hR : R.Valid) (hz : z ∈ R.ordinary) :
    R.Good h (R.ofOrd z) ↔ R.H z = h :=
  (hR.good_write_iff (c := none) hz).trans sub_eq_zero

/-! ### Formulas for analyticity of the ambient embedding

There are two ingredients:

* The ordinary slot of `write (some i) z` has an analytic formula:
  the weight cancels the pole in the physical momentum.
* Given ordinary data z, its i-slot can be recovered from its ordinary slot
  and i-radius alone, by a polynomial divided by the fourth power of that
  radius (homogenize the inversion formula after clearing its denominator).
  This lets us build the i-slot analytically anywhere away from i-contact.
-/

/-- Homogeneous formula for i-slot, from the ordinary slot, away from i-contact. -/
def homogenize (R : RegSys ι d Z) (i : ι) (r : ℝ) (W : ℝ × Z) : ℝ × Z :=
  let m := ‖R.p i W.2‖ ^ 2
  (r ^ 4)⁻¹ • (W.1 ^ 3 * m, (W.1 ^ 2 * m) • R.rest i W.2 +
    R.inj i (m • (Kepler.invert (R.proj i W.2)).1, W.1 ^ 4 • R.p i W.2))

variable (R)

omit [Fintype ι] in
private theorem scaled_invert (i : ι) (z : Z) :
    ‖R.p i z‖ ^ 2 • R.invert i z =
      ‖R.p i z‖ ^ 2 • R.base i z + R.inj i (0, R.p i z) := by
  rw [invert_eq_base_add, smul_add, ← map_smul]
  congr 2
  unfold p Kepler.invert
  by_cases hp : (R.proj i z).2 = 0
  · simp [hp, Prod.mk_zero_zero]
  vector [norm_ne_zero_iff.mpr hp]

omit [Fintype ι] in
private theorem homogenize_smul (i : ι) (r a : ℝ) (z : Z) :
    R.homogenize i r (a, a • z) =
      ((r ^ 4)⁻¹ * a ^ 5) • (‖R.p i z‖ ^ 2, ‖R.p i z‖ ^ 2 • R.invert i z) := by
  rw [scaled_invert]
  simp only [homogenize, p, base, put, rest, Kepler.invert, map_smul,
    Prod.smul_snd, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  vector

omit [Fintype ι] in
private theorem homogenize_zero (i : ι) (r : ℝ) : R.homogenize i r 0 = 0 := by
  simpa [Prod.mk_zero_zero] using R.homogenize_smul i r 0 0

private theorem prod_eq (i : ι) (z : Z) :
    ∏ j, ‖R.q j z‖ = ‖R.q i z‖ * R.prodRest i z := by
  classical
  exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

theorem ofOrd_homogenize (i : ι) (z : Z) :
    R.ofOrd z (some i) = R.homogenize i ‖R.q i z‖ (R.ofOrd z none) := by
  simp only [ofOrd_some, ofOrd_none, homogenize_smul, R.prod_eq i]
  vector

namespace Valid

variable {R} (hR : R.Valid)
include hR

theorem write_leading (i : ι) (z : Z) :
    R.write (some i) z none =
      (‖R.q i z‖ * R.prodRest i (R.base i z)) •
        (‖R.p i z‖ ^ 2, ‖R.p i z‖ ^ 2 • R.base i z + R.inj i (0, R.p i z)) := by
  rw [← scaled_invert]
  by_cases hp : R.p i z = 0
  · simp [R.write_some_zero i z hp, hp, Prod.mk_zero_zero]
  have he : R.prodRest i (R.invert i z) = R.prodRest i (R.base i z) := by
    simp only [prodRest, hR.q_invert]
  rw [R.write_some_ne i z hp, ofOrd_none, R.prod_eq i, hR.norm_q_invert, clock, he]
  vector

theorem write_homogenize (hji : j ≠ i) (z : Z) :
    R.write (some i) z (some j) =
      R.homogenize j ‖R.q j (R.base i z)‖ (R.write (some i) z none) := by
  by_cases hp : R.p i z = 0
  · simp [R.write_some_zero i z hp, hji, homogenize_zero]
  rw [R.write_some_ne i z hp, ofOrd_homogenize, hR.q_invert]

end Valid
end RegSys
end OAI.MathematicalPhysics.NewtonianGravity
