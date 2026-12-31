module

public import OAI.Geometry.PlaneColoring.Pants.Mode.Response

@[expose] public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Pants

open Set Filter _root_.Topology Metric
open scoped ComplexConjugate

namespace Mode.Case
open Classical Finset

variable (X : Case)
variable {j k : X.A.J} {c : Color} {q : Finset Color}
variable {t u : X.P.Token} {L : Finset Color}

def ends (c : Color) := {t | X.P.color t = c ∧ ∃ u L, X.P.AA t u L}

/-- Profile in one color: bits tested at endpoints of AA steps. -/
def profile (c) (j) := fun t : X.ends c => X.bit j t

def joint (q : Finset Color) (j) := fun c : q => X.profile c j

def Good (q : Finset Color) (j) :=
  ∀ ⦃t u L⦄, X.P.color t ∈ q → X.P.AA t u L → X.bit j t = X.bit j u

lemma bit_joint (e : X.joint q j = X.joint q k)
    (ha : X.P.AA t u L) (hc : X.P.color t ∈ q) : X.bit j t = X.bit k t :=
  congrFun (congrFun e ⟨_,hc⟩) ⟨t,rfl,_,_,ha⟩

lemma good_joint (e : X.joint q j = X.joint q k) (h : X.Good q j) : X.Good q k := by
  intro t u L hc ha
  have hc' := X.P.aa_color ha ▸ hc
  rw [← X.bit_joint e ha hc, ← X.bit_joint e (X.P.aa_symm ha) hc', h hc ha]

lemma joint_cluster (hj : j ∈ X.s) (hk : k ∈ X.s) (e : X.m.cluster j = X.m.cluster k)
    (sub : q ⊆ X.T) : X.joint q j = X.joint q k := by
  funext c t
  obtain ⟨_,_,ha⟩ := t.2.2
  exact X.bit_cluster (t.2.1.symm ▸ sub c.2) (X.P.aa_firm ha) hj hk e

lemma joint_band (d : X.A.D) (e : pair X.A d = q) :
    X.joint q d.1 = X.joint q (X.A.back d).1 := by
  funext c t
  obtain ⟨_,_,ha⟩ := t.2.2
  refine congrArg val (X.m.profile_tile ?_ ha)
  rw [t.2.1]
  have hc : c.val ∈ pair X.A d := by rw [e]; exact c.2
  rw [pair,Finset.mem_insert,Finset.mem_singleton] at hc
  rcases hc with h|h
  · have h' : c.val = X.A.label (X.A.tgt (X.A.back d)) := by simpa
    rw [X.idx_eq h, X.idx_eq h']
    exact (X.A.tgt_back d).symm
  · have h' : c.val = X.A.label (X.A.src (X.A.back d)) := by simpa
    rw [X.idx_eq h, X.idx_eq h']
    exact (X.A.src_back d).symm

lemma good_band (d : X.A.D) (e : pair X.A d = q) (h : X.A.Through d) :
    X.Good q d.1 := by
  intro t u L hc ha
  rw [bit,bit,← X.P.aa_color ha]
  refine congrArg val (X.m.profile_active ?_ ha)
  rw [← e,pair,Finset.mem_insert,Finset.mem_singleton] at hc
  have l := X.A.through_link h
  rcases hc with ht|ht <;> rw [X.idx_eq ht]
  · exact X.A.link_active l
  · exact X.A.link_active (X.A.link_symm l)

/-- If an odd-weight class of probes is recognizable there from the pair of
profiles, it contains a good probe. Indeed the corresponding joint-profile
test on *all* junctions has odd total; some contributing junction has the
pair's through band. It needn't itself be a probe. -/
lemma select_pair (hq : q.card = 2) (sub : q ⊆ X.T) (r : X.A.J → Prop)
    [DecidablePred r] (odd : ∑ j ∈ X.s, (if r j then X.w j else 0) ≠ 0)
    (hr : ∀ j k, X.probe j → X.probe k → X.joint q j = X.joint q k → r k → r j) :
    ∃ j, X.probe j ∧ r j ∧ X.Good q j := by
  let p v := ∃ k, X.probe k ∧ r k ∧ v = X.joint q k
  let f : X.A.J → F := fun j => if p (X.joint q j) then 1 else 0
  have ne : ∑ j ∈ X.s, f j ≠ 0 := by
    rw [← weight_sum _ X.m.cluster]
    · refine mt (fun h => (sum_congr rfl ?_).trans h) odd
      intro j hj
      change _ = X.w j * f j
      by_cases w : X.w j = 0
      · simp [w]
      have hj' : X.probe j := ⟨hj,w⟩
      have eq : p (X.joint q j) ↔ r j :=
        ⟨by rintro ⟨k,hk,h,e⟩; exact hr j k hj' hk e h,
          fun h => ⟨j,hj',h,rfl⟩⟩
      by_cases h : r j <;> simp [f,eq,h]
    · intro j hj k hk e
      simp only [f,X.joint_cluster hj hk e sub]
  by_contra no
  apply ne
  refine cancel X.A q hq (fun j hj => by rw [X.triple hj]; exact sub) ?_
  intro d hd hn e
  constructor
  · have imp : ¬ X.A.Through d := by
      intro th
      apply no
      have h : p (X.joint q d.1) := by
        by_contra h; exact hn (ite_eq_right h)
      obtain ⟨k,hk,rk,g⟩ := h
      exact ⟨k,hk,rk,X.good_joint g (X.good_band d e th)⟩
    rw [X.mem,X.A.sys_back d imp]
    exact X.mem.mp hd
  · simpa only [f, X.joint_band d e] using hn

def Factors (f : X.A.J → F) (c) :=
  ∀ ⦃j k⦄, X.probe j → X.probe k → X.profile c j = X.profile c k → f j = f k

lemma factors_aa (ha : X.P.AA t u L) (hc : X.P.color t ∈ X.T) :
    X.Factors (X.resp t) (X.P.color t) := by
  intro j k hj hk e
  rw [X.resp_aa ha hc hj, X.resp_aa ha hc hk]
  exact congrFun e ⟨t,rfl,_,_,ha⟩

def Double (f) :=
  ∃ a ∈ X.T, ∃ b ∈ X.T, a ≠ b ∧ X.Factors f a ∧ X.Factors f b

/-- Group probes on which all doubly factoring functions agree. -/
def key (j) := fun f : {f // X.Double f} => f.1 j

lemma key_joint (c : Color) (hj : X.probe j) (hk : X.probe k)
    (e : X.joint (X.T.erase c) j = X.joint (X.T.erase c) k) :
    X.key j = X.key k := by
  funext f
  obtain ⟨a,ha,b,hb,n,fa,fb⟩ := f.2
  by_cases h : a=c
  · subst c
    exact fb hj hk (congrFun e ⟨b,mem_erase.mpr ⟨n.symm,hb⟩⟩)
  · exact fa hj hk (congrFun e ⟨a,mem_erase.mpr ⟨h,ha⟩⟩)

structure Pick where
  select : X.T → X.A.J
  probe c : X.probe (select c)
  good (c : X.T) : X.Good (X.T.erase c) (select c)
  const {f} : X.Double f → ∀ c d, f (select c) = f (select d)

lemma select : Nonempty X.Pick := by
  obtain ⟨y,hy⟩ := exists_weight_key X.s X.m.cluster X.key X.odd
  have h (c : X.T) : ∃ j, X.probe j ∧ X.key j = y ∧ X.Good (X.T.erase c) j := by
    refine X.select_pair (by rw [card_erase_of_mem c.2,X.card]) (erase_subset ..)
      (fun j => X.key j = y) hy ?_
    intro j k hj hk e h
    exact (X.key_joint _ hj hk e).trans h
  choose z p e g using h
  exact ⟨⟨z,p,g, fun {f} hf c d => congrFun ((e c).trans (e d).symm) ⟨f,hf⟩⟩⟩

end Mode.Case
end OAI.Geometry.PlaneColoring.Pants
