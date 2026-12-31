module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.Session
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.Check

/-!
# Check on a leaf given a pair of test strips

The spanning and escape-from-gauge arguments are similar to
`Packet.ForgeTests`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular

open Langlands

open Cut Pt

open _root_.Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {S : Space} {ι α : Type} {A : Slots G ι S}


private lemma spans (h : A.MDS) (P : Chart G ι) (t : Strip G)
    (Z : ι → Prop) (hz : ∃ᶠ e in cofinite, Z e) :
    ∃ u : Finset ι, (∀ e ∈ u, Z e) ∧
      (A.obj P).hi ≤ (A.obj P).lo ⊔ u.sup (fun e => A.slot P (.single e t.profile)) := by
  classical
  let x (e : ι) := Finsupp.single e t.profile
  have eq (u : Finset ι) : A.slot P (∑ e ∈ u, x e) =
      (A.obj P).lo ⊔ u.sup (fun e => A.slot P (x e)) := by
    induction u using Finset.induction_on with
    | empty => simp
    | @insert i u hi ih =>
      have m : (∑ e ∈ u, x e) i = 0 := by
        rw [Finsupp.finsetSum_apply]
        exact Finset.sum_eq_zero fun e he =>
          Finsupp.single_eq_of_ne' (by rintro rfl; contradiction)
      have me : (∑ e ∈ u, x e) + x i = (∑ e ∈ u, x e) ⊔ x i := MP.add_single_sup m
      rw [Finset.sum_insert hi,add_comm,me,sup_comm,h.slot_sup,
        Finset.sup_insert,ih,sup_left_comm]
  obtain ⟨n,hn⟩ := exists_nat_gt (P.width / t.mass)
  obtain ⟨u,hu,e⟩ := (frequently_cofinite_iff_infinite.mp hz).exists_subset_card_eq n
  refine ⟨u,fun _ h => hu h,?_⟩
  rw [← eq u]
  apply ge_of_eq
  rw [h.slot_full]
  simpa [x,e] using (div_le_iff₀ t.mass_pos).mp hn.le

private lemma meet (h : A.MDS) (P : Chart G ι) (s : Strip G) (W : MP G ι)
    (hs : s.mass ≤ P.width - W.mass) :
    ∀ᶠ e in cofinite, A.slot P (.single e s.profile) ⊓ A.slot P W = (A.obj P).lo := by
  have ev : ∀ᶠ e in cofinite, e ∉ W.support :=
    (Finset.finite_toSet _).subset fun _ h => not_not.mp h
  filter_upwards [ev] with e he
  rw [Finsupp.notMem_support_iff] at he
  have eq : Finsupp.single e s.profile ⊓ W = 0 := by
    apply Finsupp.ext
    intro j
    rw [Finsupp.inf_apply,Finsupp.zero_apply]
    by_cases hj : j = e
    · rw [hj,he,inf_eq_right.mpr zero_le]
    · rw [Finsupp.single_eq_of_ne hj,inf_eq_left.mpr zero_le]
  rw [← h.slot_inf,eq,A.slot_zero]
  apply (MP.mass_sup_le_add ..).trans
  rw [MP.mass_single]
  exact le_sub_iff_add_le.mp hs

open scoped Pointwise

namespace Session

variable {h : A.Seams} {p : Leaf A} {g : Sym} {l : Filter α} {b : α → Strip G}
variable (s : Session h p g l b)

theorem check {c : ℝ}
    (test : ∀ᶠ i in l, ∃ r t : Strip G,
      Test (b i).profile r t ∧ c * (b i).mass ≤ r.mass ∧ r.mass ≤ (b i).mass) :
    ∀ᶠ i in l, Nonempty (Check (s.mirror i) c) := by
  filter_upwards [s.mass,s.gauge.residual,test] with i mi res ⟨r,t,te,low,high⟩
  have k : g • (p.palette h).base = A.obj (g • p.P) :=
    h.mobile.smul_obj _ _
  have hr := high.trans_eq res.symm
  refine ⟨{
    E := ι
    filt := cofinite ⊓ 𝓟 p.epochs
    ne := (frequently_iff_neBot (p := (· ∈ p.epochs))).mp
      (frequently_cofinite_iff_infinite.mpr p.many)
    x := fun e => A.slot p.P (.single e r.profile)
    y := fun e => A.slot (g • p.P) (.single e t.profile)
    test := ?_
    span := fun z hz => by rw [k]; exact spans h.mds _ t z (hz.filter_mono inf_le_left)
  }⟩
  rw [eventually_inf_principal]
  filter_upwards [meet h.mds _ _ _ hr] with e he ee
  have size : (p.palette h).base.size (A.slot p.P (.single e r.profile)) = r.mass := by
    change (A.obj p.P).size _ = _
    rw [h.mds.size_slot,MP.mass_single,max_eq_left p.pos.le,min_eq_right]
    · rfl
    exact hr.trans (sub_le_self _ (MP.mass_nonneg _))
  rw [mi,k,size,Set.smul_set_singleton]
  refine ⟨.seed (.inl ⟨_,?_,rfl⟩),low,high,he,h.mds.has_slot ..,
    h.mobile.supports_slot (g • p.P) _,A.tile_le_tri _ _ _ te⟩
  intro j hj
  rwa [Finset.mem_singleton.mp (Finsupp.support_single_subset hj)]

end Session
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular
