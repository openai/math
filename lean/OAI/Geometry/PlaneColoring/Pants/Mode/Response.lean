module

public import OAI.Geometry.PlaneColoring.Pants.Mode.Charge

@[expose] public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Pants

open Set Filter _root_.Topology Metric
open scoped ComplexConjugate

namespace Mode

open Classical Finset

/-- Data in the tame case: one charged system. -/
structure Case where
  P : Post
  tame : P.Tame
  C : Carrier P
  A : Atlas
  m : Sampling C A
  S : A.Sys
  odd : Odd (A.sysJunctions S).card

namespace Case
variable (X : Case)

def s := X.A.sysJunctions X.S
def T := X.A.triple X.S

lemma mem {j} : j ∈ X.s ↔ X.A.sys j = X.S := X.A.mem_sysJunctions

lemma triple {j} (h : j ∈ X.s) : X.A.triple (X.A.sys j) = X.T :=
  congrArg _ (X.mem.mp h)

lemma card : X.T.card = 3 := X.A.triple_card _

def cell (j) := X.s.filter fun k => X.m.cluster k = X.m.cluster j

def w := weight X.s X.m.cluster

def probe (j) := j ∈ X.s ∧ X.w j ≠ 0

def idx (j : X.A.J) : Color → Fin 3 :=
  Function.invFun fun i => X.A.label (X.A.corner j i)

lemma idx_eq {j i c} (h : c = X.A.label (X.A.corner j i)) : X.idx j c = i :=
  h ▸ Function.leftInverse_invFun (X.A.corner_inj j) i

lemma idx_spec {j c} (hj : j ∈ X.s) (hc : c ∈ X.T) :
    c = X.A.label (X.A.corner j (X.idx j c)) := by
  obtain ⟨i,rfl⟩ := (X.A.triple_spec j c).mp ((X.triple hj).symm ▸ hc)
  rw [X.idx_eq rfl]

def val (b : Bool) : F := if b then 1 else 0

def bit (j : X.A.J) (t : X.P.Token) : F :=
  val (X.m.comp.b (X.m.rep j (X.idx j (X.P.color t))) t)

/-- A response function; only its values on probes are relevant. -/
def resp (t : X.P.Token) (j : X.A.J) : F := ∑ k ∈ X.cell j, X.bit k t

variable {t u : X.P.Token} {j k : X.A.J} {a : Color} {L : Finset Color}

lemma resp_congr (hc : X.P.color t = X.P.color u) (hb : X.m.comp.b t = X.m.comp.b u) :
    X.resp t = X.resp u := by
  funext j
  exact sum_congr rfl fun _ _ => by
    rw [bit,bit,hc,X.m.comp.symm,hb,X.m.comp.symm]

lemma resp_eq (hp : X.probe j) (z : F) (h : ∀ k ∈ X.cell j, X.bit k t = z) :
    X.resp t j = z := by
  rw [resp,sum_congr rfl h,sum_const,nsmul_eq_mul]
  change X.w j * z = z
  rw [one_of_ne_zero hp.2,one_mul]

lemma bit_cluster (hc : X.P.color t ∈ X.T) (hf : X.P.Firm t)
    (hj : j ∈ X.s) (hk : k ∈ X.s) (e : X.m.cluster j = X.m.cluster k) :
    X.bit j t = X.bit k t :=
  congrArg _ (X.m.profile_cluster e ((X.idx_spec hj hc).symm.trans (X.idx_spec hk hc)) hf)

lemma resp_aa (ha : X.P.AA t u L) (hc : X.P.color t ∈ X.T) (hp : X.probe j) :
    X.resp t j = X.bit j t :=
  X.resp_eq hp _ fun _ hk =>
    X.bit_cluster hc (X.P.aa_firm ha) (mem_filter.mp hk).1 hp.1 (mem_filter.mp hk).2

private lemma conflict (d : X.A.D) (he : X.P.Edge t u)
    (ht : X.P.color t = X.A.label (X.A.src d))
    (hu : X.P.color u = X.A.label (X.A.tgt d))
    (hne : X.bit d.1 t ≠ X.bit d.1 u) :
    X.m.cluster d.1 = X.m.cluster (X.A.back d).1 ∧
      X.bit (X.A.back d).1 t ≠ X.bit (X.A.back d).1 u := by
  have ht' : X.P.color t = X.A.label (X.A.tgt (X.A.back d)) := by simpa
  have hu' : X.P.color u = X.A.label (X.A.src (X.A.back d)) := by simpa
  rw [bit,bit,X.idx_eq ht,X.idx_eq hu] at hne
  obtain ⟨et,eu⟩ := X.m.band_compare he ht hu
  refine ⟨X.m.mismatch X.tame he ht hu (fun e => hne (congrArg _ e)),?_⟩
  rwa [bit,bit,X.idx_eq ht',X.idx_eq hu',← et,← eu]

/-- Summing in each cluster makes across-color conflicts cancel. -/
lemma resp_edge (he : X.P.Edge t u) (ht : X.P.color t ∈ X.T) (hu : X.P.color u ∈ X.T)
    (hne : X.P.color t ≠ X.P.color u) : X.resp t = X.resp u := by
  funext j
  rw [resp,resp,← CharTwo.add_eq_zero,← sum_add_distrib]
  apply cancel X.A {X.P.color t, X.P.color u} (by simp [hne])
  · intro k hk
    rw [X.triple (mem_filter.mp hk).1]
    simp [Finset.insert_subset_iff, ht, hu]
  intro d hd hn eq
  rw [Ne,CharTwo.add_eq_zero] at hn ⊢
  obtain ⟨e,n⟩ : X.m.cluster d.1 = X.m.cluster (X.A.back d).1 ∧
      X.bit (X.A.back d).1 t ≠ X.bit (X.A.back d).1 u := by
    rcases pair_eq_pair eq.symm with ⟨h,k⟩|⟨h,k⟩
    · exact X.conflict d he h k hn
    · obtain ⟨e,n⟩ := X.conflict d (X.P.edge_symm he) k h (Ne.symm hn)
      exact ⟨e,n.symm⟩
  rw [cell,mem_filter,X.mem] at hd ⊢
  rw [← e, ← X.m.cluster_sys e]
  exact ⟨hd,n⟩

end Case
end Mode
end OAI.Geometry.PlaneColoring.Pants
