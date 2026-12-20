module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Part
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.WinSpec

/-!
# Charge of zonal parts

Specialized cuts have charge in any zone exactly proportional to
the zone's weight. Also, charge of any cut decomposes as a sum over
sectors (or any partition by zones).
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Ob Arr Cut OAI.NumberTheory.HeckeWeil.AR

variable (W : Coh) [W.Zonal] {r : RP} (S : Zone r)
  {A : W.C.Ob} {U V : W.C.Cut} {h : ℝ}

lemma project_via_tape (a : (W.place r).Killed h A) :
    W.project S A = W.project S ((W.place r).tape h) * A.id := by
  rw [← W.project_left S ((W.place r).killed_tape a.nonneg).isLocal,
      ← Place.red, a.red_eq]

lemma part_via_tape (a : (W.place r).Killed h A) (u : U ≤ A.full) :
    W.part S A U = (W.project S ((W.place r).tape h)).im * U := by
  rw [← W.part_full,
      ← W.part_mul_left S ((W.place r).killed_tape a.nonneg).isLocal le_rfl u,
      a.tape_mul u, ← Place.red, a.red_eq]

lemma part_shift (a : (W.place r).Local A) (v : W.Place) (t) (u : U ≤ A.full) :
    W.part S (v.shift t A) (v.shiftCut t U) = v.shiftCut t (W.part S A U) :=
  W.part_mul_right S a le_rfl u

lemma charge_part_shift (a : (W.place r).Local A) (v : W.Place) (t) (u : U ≤ A.full) :
    W.charge (W.part S (v.shift t A) (v.shiftCut t U)) =
      W.charge (W.part S A U) := by
  rw [W.part_shift S a v t u, a.tor.charge_shiftCut v t (by wt)]

variable {X : W.G.Cut}

lemma charge_part_spec (p : 0 ≤ h) (x : W.Host A X) :
    W.charge (W.part S ((W.place r).red h A) ((W.place r).spec h A X)) =
      S.weight * h * len X := by
  have d := (W.extended r).dom x
  rw [W.part_via_tape S ((W.place r).killed_red p A) (d.spec_le p),
      d.charge_mul' p W.bundle_one, W.charge_project_tape S p]
  rw [(W.place r).red_one]
  wt

lemma charge_part_winSpec {l u : ℝ} (p : l ≤ u) (x : W.Host A X) :
    W.charge (W.part S ((W.place r).win l u A) ((W.place r).winSpec l u A X)) =
      S.weight * (u-l) * len X := by
  have q := sub_nonneg.mpr p
  rw [Place.win, Place.winSpec,
      W.charge_part_shift S ((W.place r).local_red q A) _ _ ((W.extended r).spec_le q x)]
  exact W.charge_part_spec S q x

lemma charge_part_red (p : 0 ≤ h) (a : W.Bundle A) :
    W.charge (W.part S ((W.place r).red h A) ((W.place r).red h A).full) =
      S.weight * h * W.r A := by
  rw [← (W.place r).spec_full p a]
  exact W.charge_part_spec S p ⟨a, le_rfl⟩

lemma charge_part_win {l u : ℝ} (p : l ≤ u) (a : W.Bundle A) :
    W.charge (W.part S ((W.place r).win l u A) ((W.place r).win l u A).full) =
      S.weight * (u-l) * W.r A := by
  rw [← (W.place r).winSpec_full p a]
  exact W.charge_part_winSpec S p ⟨a, le_rfl⟩

lemma charge_part_nonneg (a : (W.place r).Local A) (U) :
    0 ≤ W.charge (W.part S A U) := by
  simpa using a.tor.strict.mono_le (W.part_le_full S A U) bot_le

lemma charge_part_mono (a : (W.place r).Local A) (h : U ≤ V) :
    W.charge (W.part S A U) ≤ W.charge (W.part S A V) :=
  a.tor.strict.mono_le (by wt) (W.part_mono S A h)

lemma charge_part_le (a : (W.place r).Local A) (u : U ≤ A.full) :
    W.charge (W.part S A U) ≤ W.charge U :=
  a.tor.strict.mono_le u (W.part_le S a U)

lemma charge_part_sup {S T : Zone r} (a : (W.place r).Local A) (U) (d : Disjoint S T) :
    W.charge (W.part (S ⊔ T) A U) = W.charge (W.part S A U) + W.charge (W.part T A U) := by
  rw [W.part_zone_sup _ _ a, W.charge.sup (W.part_disjoint a d U U)]

lemma charge_part_add_compl (a : (W.place r).Local A) (u : U ≤ A.full) :
    W.charge (W.part S A U) + W.charge (W.part Sᶜ A U) = W.charge U := by
  rw [← W.charge_part_sup a U disjoint_compl_right, sup_compl_eq_top, W.part_zone_top a u]

lemma charge_part_finset_sup {ι : Type*} (a : (W.place r).Local A)
    (s : Finset ι) (f : ι → Zone r) (d : (s : Set ι).PairwiseDisjoint f) (U) :
    W.charge (W.part (s.sup f) A U) = ∑ i ∈ s, W.charge (W.part (f i) A U) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [W.part_zone_bot a]
  | insert i s h ih =>
    rw [Finset.sup_insert, Finset.sum_insert h, W.charge_part_sup a U, ih]
    · exact fun j hj k hk => d (Finset.mem_insert_of_mem hj) (Finset.mem_insert_of_mem hk)
    · exact Finset.disjoint_sup_right.mpr fun j hj =>
        d (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hj) (ne_of_mem_of_not_mem hj h).symm

lemma sum_charge_part_sector (F : NF) (a : (W.place r).Local A) (u : U ≤ A.full) :
    (∑ s : Sector F r, W.charge (W.part s.zone A U)) = W.charge U := by
  rw [← W.charge_part_finset_sup a, AV.sup_zone, W.part_zone_top a u]
  exact fun _ _ _ _ h => AV.zone_disjoint h

end OAI.NumberTheory.BSD.RADCOM.Coh
