module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Models

/-! # Finite gluing of local matrices -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Mold.Mat
open Filter Budget

variable {X Y : Mold} {r : RP} {S : Zone r} {A : X.Mat Y} {c d h : ℝ}

lemma Local.mask (ha : A.Local S c) (le : d ≤ c) :
    ∃ B : X.Mat Y, B.Local (⊤ : Zone r) c ∧ (B-A).Local S d ∧ B.Local Sᶜ d := by
  obtain ⟨a,hx,hd,eq⟩ := Bill.exists_zero_deg_at ⊤ r d
  let b := a + (c-d) • S.bill
  have le' : a ≤ b :=
    le_add_of_nonneg_right (smul_nonneg (sub_nonneg.mpr le) S.bill_nonneg)
  have yes (v) (hv : v ∈ S) : b v = c := by simp [b,eq,Zone.bill_mem hv]
  have no (v) (hv : v ∉ S) : b v = d := by simp [b,eq,Zone.bill_notMem hv]
  obtain ⟨B,hb,hp,err⟩ := ha.toGood.crt hx hd.ge S.over_all le'
    (fun v hv => by rw [yes v hv]; exact ha.low v hv)
  refine ⟨B,hb.loc hp ?_,⟨hb.sub ha.toGood, ?_⟩,hb.loc hp (fun v hv => (no v hv).le)⟩
  · intro v _
    by_cases hv : v ∈ S
    · exact (yes v hv).le
    · exact (no v hv).trans_le le
  · intro v hv
    simpa [eq] using ent_neg (err v hv)

variable {ι : Type*} {s : Finset ι}

lemma glue {R : ι → Zone r} {A : ι → X.Mat Y}
    (hx : X.Good ⊤) (hy : Y.Good ⊤) (e : X.grade = Y.grade)
    (ha : ∀ i ∈ s, (A i).Local (R i) c)
    (dis : (s : Set ι).Pairwise (fun i j => Disjoint (R i) (R j))) (le : d ≤ c) :
    ∃ B : X.Mat Y, B.Local (⊤ : Zone r) c ∧ ∀ i ∈ s, (B-A i).Local (R i) d := by
  classical
  choose! B loc act zero using fun i hi => (ha i hi).mask le
  refine ⟨_,local_sum hx hy e loc, fun i hi => ?_⟩
  rw [← Finset.sum_erase_add _ _ hi, add_sub_assoc]
  refine Local.add (local_sum hx hy e ?_) (act i hi)
  intro j hj
  obtain ⟨ne,hj⟩ := Finset.mem_erase.mp hj
  exact (zero j hj).shrink (le_compl_iff_disjoint_right.mpr (dis hi hj ne.symm))

/-- Gluing principle for a stable predicate P on tuples of unknowns. -/
lemma glue_forall {F : NF} {X Y : ι → Mold} {c : ι → ℝ}
    (hs : S.Over F) (hh : 0 ≤ h)
    (hx : ∀ i ∈ s, (X i).Good ⊤) (hy : ∀ i ∈ s, (Y i).Good ⊤)
    (e : ∀ i ∈ s, (X i).grade = (Y i).grade)
    {P : Abs r → (∀ i, (X i).Mat (Y i)) → Prop}
    (pv : ∀ v ∈ S, ∃ A, (∀ i ∈ s, (A i).Local (v.restr F).zone (c i)) ∧
      ∀ w ∈ (v.restr F).zone, P w A)
    (stable : ∀ v ∈ S, ∀ A A', P v A →
      (∀ i ∈ s, Low v (c i - h) (entries (A' i - A i))) → P v A') :
    ∃ A, (∀ i ∈ s, (A i).Local S (c i)) ∧ ∀ v ∈ S, P v A := by
  obtain ⟨t,rfl⟩ := hs.eq_sup
  have pt (j) (hj : j ∈ t) : ∃ A, (∀ i ∈ s, (A i).Local j.zone (c i)) ∧
      ∀ w ∈ j.zone, P w A := by
    have mem := Zone.mem_finset_sup t AV.zone j.lift
    simpa using pv j.lift (mem.mpr ⟨j,hj,by simp⟩)
  choose! A loc ok using pt
  choose! B bloc err using fun i hi =>
    glue (A := fun j => A j i) (hx i hi) (hy i hi) (e i hi)
      (fun j hj => loc j hj i hi) (fun _ _ _ _ ne => AV.zone_disjoint ne) (sub_le_self _ hh)
  refine ⟨B,fun i hi => (bloc i hi).shrink le_top, fun v hv => ?_⟩
  obtain ⟨j,hj,mem⟩ := (Zone.mem_finset_sup ..).mp hv
  exact stable v hv _ _ (ok j hj v mem) fun i hi => (err i hi j hj).low v mem

end OAI.NumberTheory.BSD.RADCOM.Mold.Mat
