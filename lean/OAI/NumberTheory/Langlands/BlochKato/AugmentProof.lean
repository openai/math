module

public import OAI.NumberTheory.Langlands.BlochKato.ReplicaDegreeAPI
public import OAI.NumberTheory.Langlands.BlochKato.FlipAPI
import OAI.NumberTheory.Langlands.BlochKato.FamilyBasic
import OAI.NumberTheory.Langlands.BlochKato.Earn
import OAI.NumberTheory.Langlands.BlochKato.InteractionProof
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Recovery with moving references; projection

Stage domination persists as the replicated interaction dominates
its stages. If references are only given as a sequence, this introduces
a vanishing Lipschitz error. Split projection monotonicity follows
from the abstract asymptotic flip criterion.
-/

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab Filter Topology

variable {K : LabelKit} {G : Geo K} {A B : Lab K}
variable {d : PosReal}
variable {f : Family G} {g : Family (replica d G)}

section

variable [ReplicaAPI] [FlipAPI]

theorem flip_le (hr : f.Replicates g) (k) {x} (hx : x ∈ (g (prod A B)).dom) :
    repFlipLeft k x ∈ (g (prod A B)).dom ∧ g _ x ≤ g _ (repFlipLeft k x) := by
  obtain ⟨u, hu, hm, hl⟩ := (hr.recovers _).lift hx
  apply (hr.recovers _).upper (FlipAPI.repTo_flipLeft k hu) hl
  filter_upwards [hm] with n hn
  have p := hr.stageLaw.map_push (repFlipLeftGate k A B n) hn
  exact ⟨p.1, by rw [p.2]⟩

theorem flip_same (hr : f.Replicates g) (k) {x} (hx : x ∈ (g (prod A B)).dom) :
    repFlipLeft k x ∈ (g (prod A B)).dom ∧ g _ (repFlipLeft k x) = g _ x := by
  have p := flip_le hr k hx
  have p' := flip_le hr k p.1
  rw [FlipAPI.repFlipLeft_invol] at p'
  exact ⟨p.1, p'.2.antisymm p.2⟩

end

variable [ReplicaAPI] [ReplicaInteractionAPI] [IsCone G] {T : Test G} (hT : T.Law)

include hT

omit [ReplicaAPI] in
theorem test_law : (T.repl d).Law :=
  ⟨fun i => ReplicaInteractionAPI.repl_law (hT.law i), hT.nonneg⟩

omit [ReplicaAPI] in
theorem value_lim {u : ∀ n, T.Refs (rep n A)} {z : (T.repl d).Refs A} (hz : T.RepRefs u z)
    {v : RepSeq G A} {x} (hv : RepTo v x) :
    Tendsto (fun n => repScale d n ^ 2 * T.value (u n) (v n)) UFrame.omega.f
      (𝓝 ((T.repl d).value z x)) := by
  simp only [Test.value, Finset.mul_sum]
  refine tendsto_finsetSum _ (fun i _ => ?_)
  simp only [mul_left_comm (repScale d _ ^ 2) (T.w i)]
  exact (ReplicaInteractionAPI.repl_tendsto (hT.law i) hv (hz i)).const_mul (T.w i)

theorem admits (hr : f.Replicates g) (ha : f.Admits T) : g.Admits (T.repl d) := by
  intro A z
  refine ⟨(g A).concave.1, ?_⟩
  intro x hx y hy t lo hi
  have hz : T.RepRefs (T.refRealizer z) z := fun i => repTo_realizer _
  obtain ⟨u, hu, um, ul⟩ := (hr.recovers _).lift hx
  obtain ⟨v, hv, vm, vl⟩ := (hr.recovers _).lift hy
  have hs := hu.interp hv (tendsto_const_nhds (x := t))
  have hl := (((ul.add (value_lim hT hz hu)).const_mul (1-t)).add
    ((vl.add (value_lim hT hz hv)).const_mul t)).sub (value_lim hT hz hs)
  rw [← sub_le_iff_le_add]
  refine ((hr.recovers _).upper hs hl ?_).2
  filter_upwards [um, vm] with n un vn
  have q := (ha (T.refRealizer z n)).2 un vn lo hi
  refine ⟨(f _).concave.1 un vn lo hi, ?_⟩
  rw [sub_le_iff_le_add, ← mul_add, ← mul_add, ← mul_add,
    mul_left_comm (1-t), mul_left_comm t, ← mul_add]
  exact mul_le_mul_of_nonneg_left q (sq_nonneg _)

omit hT [ReplicaAPI] [ReplicaInteractionAPI] [IsCone G] in
theorem error_lim {ι} {l : Filter ι} {u : ι → T.Refs A} {z}
    (hu : ∀ i, Tendsto (fun n => u n i) l (𝓝 (z i))) :
    Tendsto (fun n => T.error (u n) z) l (𝓝 0) := by
  simpa [Test.error] using tendsto_finsetSum Finset.univ
    (fun i _ => ((hu i).dist (tendsto_const_nhds (x := z i))).const_mul (T.w i))

theorem recovers_aug (hr : f.Replicates g) (ha : f.Admits T)
    {u : ∀ n, T.Refs (rep n A)} {z : (T.repl d).Refs A} (hz : T.RepRefs u z) :
    RepRecovers (fun n => f.aug T (u n)) (g.aug (T.repl d) z) := by
  let R := T.repl d
  have hR : R.Law := test_law hT
  have hg : g.Admits R := admits hT hr ha
  let w n : R.Refs A := fun i => repEmbed d (u n i)
  have he : Tendsto (fun n => R.error (w n) z) UFrame.omega.f (𝓝 0) := error_lim fun i => hz i
  refine rep_recovery he (fun n => hR.error_nonneg _ _) ?_ ?_
  · intro n y hy
    have p := hr.stageLaw.dominates (hr.recovers _) hy
    refine ⟨p.1, ?_⟩
    change _ ≤ g.aug R z (repEmbed d y) + _
    rw [ha.aug_apply hT, hg.aug_apply hR, mul_add, add_assoc]

    have p' := le_of_abs_le (hR.lip_refs (w n) z (repEmbed d y))
    refine add_le_add p.2 (le_trans ?_ (sub_le_iff_le_add'.mp p'))
    unfold Test.value
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((hT.law i).repl_lower d y (u n i)) (hT.nonneg i)
  · intro y hy
    obtain ⟨v, hv, vm, vl⟩ := (hr.recovers _).lift hy
    change (y, g.aug R z y) ∈ _
    rw [hg.aug_apply hR]
    have h := vl.add (value_lim hT hz hv)
    rw [Concave.mem_relax]
    intro ε hε
    obtain ⟨c, cs, ch⟩ := exists_between (sub_lt_self (g A y + R.value z y) hε)
    refine ⟨y, c, ⟨v, repUR_realizes.mpr hv, ?_⟩, by simpa, cs⟩
    filter_upwards [vm, h.eventually (lt_mem_nhds ch)] with n vn hn
    refine ⟨vn, ?_⟩
    simpa only [UltraRealization.value, repUR_scale, Pi.zero_apply, sub_zero,
      ha.aug_apply hT, mul_add] using le_of_lt hn

variable [FlipAPI]

theorem flip_value (k) (z : (T.repl d).Refs (A.prod B)) (x) :
    (T.repl d).value (fun i => repFlipLeft k (z i)) (repFlipLeft k x) =
      (T.repl d).value z x := by
  have hz : T.RepRefs (T.refRealizer z) z := fun i => repTo_realizer _
  have hk : T.RepRefs (fun n => T.push (repFlipLeftGate k A B n) (T.refRealizer z n))
      (fun i => repFlipLeft k (z i)) :=
    fun i => FlipAPI.repTo_flipLeft k (hz i)
  apply tendsto_nhds_unique (value_lim hT hk (FlipAPI.repTo_flipLeft k (repTo_realizer x)))
  simp only [hT.value_push]
  exact value_lim hT hz (repTo_realizer x)

theorem projects (h : Swap G) (hr : f.Replicates g) (ha : g.Admits (T.repl d)) :
    g.Projects (T.repl d) := by
  let R := T.repl d
  have hR : (T.repl d).Law := test_law hT
  intro A B z w
  let u := R.tens z w
  apply FlipAPI.improved h
  intro x hx a ax
  let v k : R.Refs (prod A B) := fun i => repFlipLeft k (u i)
  have he : Tendsto (fun k => R.error (v k) u) atTop (𝓝 0) :=
    error_lim fun i => FlipAPI.tends_of_split ⟨z i, w i, rfl⟩

  have he' := he.mul_const (dist x 0)
  rw [zero_mul] at he'
  change a < g.aug (T.repl d) u x at ax
  rw [ha.aug_apply hR] at ax
  filter_upwards [he'.eventually (gt_mem_nhds (sub_pos.mpr ax))] with k hk
  have p := flip_same hr k hx
  refine ⟨p.1, ?_⟩
  change a ≤ g.aug (T.repl d) u (repFlipLeft k x)
  rw [ha.aug_apply hR, p.2, ← flip_value hT k, FlipAPI.repFlipLeft_invol]
  have q := lt_of_le_of_lt (hR.lip_refs (v k) u x) hk
  linarith [abs_lt.mp q]

omit hT [IsCone G] in
public theorem family_pf : ReplicaFamilyAPI where
  repl h := h.replicated _
  flip hr _ _ k _ hx := flip_same hr k hx
  admits hr _ hT ha := admits hT hr ha
  recovers_aug hr _ hT ha _ _ _ hz := recovers_aug hT hr ha hz
  projects h _ _ hr _ hT ha := projects hT h hr ha

end OAI.NumberTheory.Langlands.BlochKato
