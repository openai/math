module

public import OAI.NumberTheory.Langlands.AG.StampChargeAPI.StampCharge
public import OAI.NumberTheory.Langlands.AG.EO.Leads
public import OAI.NumberTheory.Langlands.AG.ChargeWork
import OAI.NumberTheory.Langlands.AG.StampDesc
import OAI.NumberTheory.Langlands.AG.WK.KoszEqual
import OAI.NumberTheory.Langlands.AG.PairOct
import OAI.NumberTheory.Langlands.AG.EQC.Preadditive

/-!
# EO Euler operation
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace EO

open Space locus
variable {k : Type} [Field k]
variable {X Y Z : Space k}
variable {G : GD X} {H : GD Y} {I : GD Z}
variable {S T U : Space k}
variable {s : EStamp G} {u v : Set X.Pt}

namespace Profile

/-- Agreement of the pulled-back stamp with a stamp on the base of the profile. -/
def Sees (P : Profile G S) (s : EStamp G) (t : EStamp (GD.discrete S)) : Prop :=
  (t.pull (GD.pairToDiscrete P.cover)).Same (s.pull P.map)

lemma exists_sees (P : Profile G S) (s : EStamp G) : ∃ t, P.Sees s t :=
  EStamp.exists_desc _ _ (GD.pairToDiscrete_ff P.cover) P.surj.fpqc

variable {P : Profile G S} {t : EStamp (GD.discrete S)}

lemma Sees.cut (h : P.Sees s t) : P.Cut s.supp t.supp := by
  have e := EStamp.Same.supp h
  rw [EStamp.pull_supp,EStamp.pull_supp] at e
  exact e

lemma Sees.ewk_kosz [WK.StackAPI k] (h : P.Sees s t)
    (hu : s.supp ⊆ u) {w} (e : P.Cut u w) :
    P.ewk e (WK.koszE s hu) = WK.koszE t (h.cut.mono e hu) := by
  apply ewk_of_pull
  rw [WK.pull_koszE, WK.pull_koszE]
  exact WK.koszE_same h _ _

end Profile

variable [ChowBM k] [Biv (Space k)]
variable [ChowCharge k]

def euler (s : EStamp G) (h : s.supp ⊆ u) : EO G u :=
  part 1 (charge (WK.koszE s h))

lemma euler_same {t : EStamp G} (e : s.Same t) (hs : s.supp ⊆ u) (ht : t.supp ⊆ u) :
    euler s hs = euler t ht := by
  rw [euler,euler,WK.koszE_same e hs ht]

lemma euler_univ (s : EStamp G) :
    euler s (Set.subset_univ _) = part 1 (charge (1 - WK.LE s.L)) := by
  rw [euler,WK.koszE_univ]

variable [BMLaws (Space k)] [CycleAPI k]
variable [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]
lemma euler_degree (hu : IsClosed u) (h : s.supp ⊆ u) :
    HasDegree (euler s h) 1 := part_degree hu 1 _

variable [ChargeAPI k] [WK.StackAPI k]

lemma pull_euler (hu : IsClosed u) (h : s.supp ⊆ u) {f : Y ⟶ X} (m : GD.Map H G f)
    {w} (e : ptMap f ⁻¹' u = w) :
    pull m e (euler s h) =
      euler (s.pull m) (by rw [EStamp.pull_supp, ← e]; exact Set.preimage_mono h) := by
  rw [euler,euler,pull_part _ hu,pull_charge hu,WK.pull_koszE]

lemma enlarge_euler (hu : Support G u) (hv : Support G v) (h : s.supp ⊆ u) (i : u ⊆ v) :
    enlarge i (euler s h) = euler s (h.trans i) := by
  rw [euler,euler,enlarge_part hu hv, ← charge_enlarge hu hv]
  have : WK.enlarge i (WK.koszE s h) = WK.koszE s (h.trans i) := WK.enlarge_of ..
  rw [this]

variable [Orientation k] [StampChargeAPI k]

lemma op_euler (hu : IsClosed u) (h : s.supp ⊆ u) :
    op (euler s h) = eulerOn s.stamp.sec u := by
  rw [euler, ← act_identity, act_part hu, act_identity, op_charge hu]
  exact (StampChargeAPI.leads s hu h).part

lemma kosz_leads (hu : IsClosed u) (h : s.supp ⊆ u) :
    Leads (charge (WK.koszE s h)) 1 (euler s h) := by
  refine ⟨fun j hj => ext' fun P _ e => ?_, rfl⟩
  obtain ⟨t,l⟩ := P.exists_sees s
  rw [act_part hu, act_charge hu, Profile.wk, LinearMap.comp_apply, l.ewk_kosz, map_zero]
  exact (StampChargeAPI.leads t (e.closed hu) _).lower _ hj

lemma act_euler (hu : IsClosed u) (h : s.supp ⊆ u) (P : Profile G S) {z} (e : P.Cut u z)
    {t} (l : P.Sees s t) :
    P.act e (euler s h) = eulerOn t.stamp.sec z := by
  rw [euler, act_part hu, act_charge hu, Profile.wk, LinearMap.comp_apply, l.ewk_kosz]
  exact (StampChargeAPI.leads t (e.closed hu) _).part

lemma LE_leads (L : ELine G) :
    Leads (charge (WK.LE L)) 0 (charge 1) := by
  let s : EStamp G := ⟨L,0⟩
  have e : WK.LE L = 1 - WK.koszE s (Set.subset_univ _) := by
    rw [WK.koszE_univ, sub_sub_cancel]
  have h := kosz_leads (s := s) isClosed_univ (Set.subset_univ _)
  rw [e,map_sub]
  have i := (charge_one_degree G).leads isClosed_univ
  exact ⟨fun j hj => by rw [map_sub,i.lower j hj,h.lower _ (by omega), sub_zero],
    by rw [map_sub,i.part,h.lower _ (by decide),sub_zero]⟩


lemma euler_mul (hu : Support G u) (s t : EStamp G) (hs : s.supp ⊆ u) (ht : t.supp ⊆ u) :
    euler (s.mul t) (by rw [EStamp.mul_supp]; exact Set.union_subset hs ht)
      = euler s hs + euler t ht := by
  rw [euler, WK.koszE_mul s t hs ht, map_add, map_add, charge_mul hu (.univ G) hu]
  have h := ((kosz_leads hu.closed hs).mul (LE_leads t.L) hu hu (.univ G)
    Set.inter_subset_left).part
  rw [add_zero,mul_charge_one hu] at h
  rw [h]
  rfl

end EO
end OAI.NumberTheory.Langlands.AG
