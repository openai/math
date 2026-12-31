module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Needle.Fits.Thread
public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Seeing
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing.Pair

/-!
# Cochain comparison: needle versus page

At the stamp with bill `B`, compare the following:

* a needle tail (raised to the bill), lifted through the jet, normalized
  by subtracting a root section;
* a class paired with a page section (at the page twist `pad`),
  lifted by the defining butterfly of the pairing.

Both lifts are cochains at twist zero, paying the classes (horizontal
liens). To compare the classes, then, it suffices to compare
the lifts modulo each cut `q v`, after raising to room + perch;
see `discharge`, by parallax. At that cut, the lifts read respectively
as (pivot minus root), and as the page section.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flagstaff

open Studio Scale

open Horizontal Gait

variable {R : Type} [Ring R]

section

variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F : Fabric R D}

private lemma discharge {B : D} {ι : Type} {S : Finset ι} {q rise : ι → D}
    (le : B ≤ 0) (fee : -B = ∑ v ∈ S, q v)
    (aux : ∀ v ∈ S, F.CRT (q v) (rise v))
    (apart : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → F.CRT (q v) (q w))
    {a} (z : (F.w 0).space)
    (lien : Lien (F.up ∅ le) ((F.rf ∅ _).f z) a)
    (low : ∀ v ∈ S, z.val ∈ (F.w (rise v - q v)).space) : a = 0 := by
  have p : Parallax F ∅ B 0 (fun c u => ∃ v ∈ S, c = q v ∧ u = rise v) := by
    apply parallax le (F.monic_empty (sub_nonneg.mpr le)) (fun v mv => (aux v mv).left)
    · intro v mv w mw h
      simpa using (apart v mv w mw h).symm.waive
    · rw [← fee, ← zero_sub]
      exact F.guard_mem (Set.mem_insert ..) (sub_nonneg.mpr le)
    · intro v mv
      refine ⟨rise v, ⟨v, mv, rfl, rfl⟩, (aux v mv).right, ?_⟩
      simpa using (aux v mv).symm.waive
  apply lien.release p.inj
  apply p.focus
  rintro _ _ ⟨v, mv, rfl, rfl⟩ _
  rw [F.up_rf, F.cut_rf, F.rf_zero]
  exact F.le_den (Set.mem_insert ..) (aux v mv).left _ (low v mv)

private lemma wing_lift {B start pad : D} (le : B ≤ 0) (st : start ≤ 0)
    {a} {y} (pairs : Wing.Pairs F B start pad a y) :
    ∃ z : (F.w 0).space, Lien (F.up ∅ le) ((F.rf ∅ _).f z) a ∧
      y.val - z.val ∈ (F.w (pad - (start - B))).space := by
  obtain ⟨box, t⟩ := pairs
  obtain ⟨u, v, x, dx, cls, du, -, e⟩ := t.witness
  have lien : Lien (F.up ∅ box.xa) u a := ⟨x, dx, du, cls⟩
  obtain ⟨u, rfl⟩ := F.rf_surj ∅ _ u
  obtain ⟨v, rfl⟩ := F.rf_surj ∅ _ v
  refine ⟨⟨u, F.mono st u.2⟩, lien.widen st, ?_⟩
  change (F.rf ∅ _).f ⟨y, y.property.1⟩ = (F.up ∅ box.az).f _ + (F.up ∅ box.bz).f _ at e
  rw [F.up_rf, F.up_rf, ← map_add] at e
  have eq : y.val = u.val + v.val := congrArg Subtype.val ((F.rf_empty_bij _).1 e)
  change y.val - u.val ∈ _
  rw [eq, add_sub_cancel_left]
  exact v.property

end

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {I : ℕ → Type} {F : Fabric R (HD I K)} {S : Finset (Place ℚ)}
  {aux : Place ℚ → Place ℚ} {x : ℕ} {n : Needle F S aux x} {h : HB I}

private lemma needle_lift (k : n.Fits) (hh : 1 ≤ h) (root : F.W 0) :
    ∃ z : (F.w 0).space,
      Lien (F.up ∅ (neg_nonpos.mpr (badge_nonneg (zero_le_one.trans hh))))
        ((F.rf ∅ _).f z) (n.tail h) ∧
      ∀ v ∈ S, z.val - ((n.pivot v h).val - root.val) ∈
        (F.w (perch x aux v h - pun x v h)).space := by
  obtain ⟨u, lien, read⟩ := k.thread ∅ hh le_rfl
  have id (d) : F.res (Set.empty_subset ∅) d = DC.id _ :=
    DC.Hom.ext_apply ((F.to_res (Set.empty_subset ∅) d).map_self)
  rw [id, DC.id_H, LinearMap.id_apply] at lien
  obtain ⟨u, rfl⟩ := F.rf_surj ∅ _ u
  refine ⟨u - ⟨root, root.property.1⟩, ?_, fun v mv => ?_⟩
  · rw [map_sub]
    exact sub_zero (n.tail h) ▸ lien.sub (.cycle (Wing.res_cycle F ∅ 0 root).2)
  · specialize read v mv (perch_nonneg hh)
    rw [F.up_rf, F.castZ_val, F.cut_rf, F.cut_rf, ← sub_eq_zero, ← map_sub, F.rf_zero,
      F.den_insert (pun_nonneg (zero_le_one.trans hh)), F.den_empty, sup_bot_eq] at read
    change u.val - root.val - _ ∈ _
    rw [sub_sub_sub_cancel_right]
    exact read

/-- Cochain comparison. -/
lemma compare_tail (k : n.Fits) (hh : 1 ≤ h) (root : F.W 0)
    {B start pad room : HD I K} (st : start ≤ 0)
    (room_eq : room = pad - start) (room_nn : 0 ≤ room)
    (q : Place ℚ → HD I K) (fee : -B = ∑ v ∈ S, q v) (shallow : ∀ v, q v ≤ pun x v h)
    (apart : ∀ v w, v ≠ w → F.CRT (q v) (q w))
    (crt : ∀ v ∈ S, F.CRT (q v) (room + perch x aux v h))
    {a} {y} (pairs : Wing.Pairs F B start pad a y)
    (read : ∀ v ∈ S, y.val - ((n.pivot v h).val - root.val) ∈
      F.W (room + perch x aux v h - q v))
    (le : -badge S x h ≤ B) :
    (F.up ∅ le).H 1 (n.tail h) = a := by
  have lo : B ≤ 0 := neg_nonneg.mp (fee ▸ Finset.sum_nonneg (fun v mv => (crt v mv).left))
  obtain ⟨u, lu, cu⟩ := needle_lift k hh root
  obtain ⟨z, lz, cz⟩ := wing_lift lo st pairs
  apply sub_eq_zero.mp
  apply discharge lo fee crt (fun v _ w _ => apart v w) (u - z)
  · rw [map_sub]
    exact (lu.shorten le lo).sub lz
  intro v mv
  have q_le : q v ≤ -B :=
    fee ▸ Finset.single_le_sum (fun w mw => (crt w mw).left) mv
  let g := (n.pivot v h).val - root.val
  change u.val - z.val ∈ _
  rw [show u.val - z.val = (u.val - g) - (y.val - g) + (y.val - z.val) by abel]
  apply Submodule.add_mem
  · exact Submodule.sub_mem _
      (F.mono (sub_le_sub (le_add_of_nonneg_left room_nn) (shallow v)) (cu v mv)) (read v mv).1
  · refine F.mono ?_ cz
    rw [show pad - (start - B) = room - -B by rw [room_eq]; abel]
    exact sub_le_sub (le_add_of_nonneg_right (perch_nonneg hh)) q_le

end OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flagstaff
