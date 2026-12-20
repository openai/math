module

public import OAI.NumberTheory.EllipticRank.LEX.Entropy
public import OAI.NumberTheory.EllipticRank.LEX.RenameChart

/-! Equivariance of prices and transactions. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

namespace Perm
variable (π ρ : E.Perm)

/-- Send a root set forward. -/
def push (s : Finset E.Root) : Finset E.Root := s.map π.root.toEmbedding

@[simp] lemma coe_push (s) : (π.push s : Set E.Root) = π.root '' s :=
  Finset.coe_map ..

@[simp] lemma mem_push {s r} : π.root r ∈ π.push s ↔ r ∈ s :=
  Finset.mem_map' π.root.toEmbedding

@[simp] lemma push_one (s) : (1 : E.Perm).push s = s := by
  ext r; simpa using (1 : E.Perm).mem_push (s := s) (r := r)

lemma push_mul (s) : (π * ρ).push s = π.push (ρ.push s) := by
  ext r; obtain ⟨r,rfl⟩ := (π * ρ).root.surjective r
  rw [mem_push,root_mul,mem_push,mem_push]

@[simp] lemma inv_push (s) : π⁻¹.push (π.push s) = s := by rw [← push_mul]; simp
@[simp] lemma push_inv (s) : π.push (π⁻¹.push s) = s := by rw [← push_mul]; simp

lemma push_congr {s : Finset E.Root} (h : Set.EqOn π.root ρ.root s) :
    π.push s = ρ.push s := by
  rw [← Finset.coe_inj, coe_push, coe_push, Set.EqOn.image_eq h]

lemma push_fixed {s : Finset E.Root} (h : Set.EqOn π.root id s) : π.push s = s :=
  (π.push_congr 1 h).trans (push_one _)

@[simp] lemma push_empty : π.push ∅ = ∅ := by simp [push]
@[simp] lemma push_singleton (r) : π.push {r} = {π.root r} := by simp [push]
@[simp] lemma push_union [DecidableEq E.Root] (s t) :
    π.push (s ∪ t) = π.push s ∪ π.push t := Finset.map_union ..

lemma rootsTest_pull (s : Finset E.Root) (d) :
    (rootsTest s d).pull π.act = rootsTest (π.push s) d := by
  simp [rootsTest,push]

lemma chart_q (c : E.Chart) (v u) (T : Test (E.port v) E.Ω) :
    (π.chart c).q v u (T.pull π.act) = c.q v u T := by
  rw [Chart.q,Test.pull_dil,Q_chart]; rfl

lemma chart_lead (c : E.Chart) (w z) :
    (c.lead w z).pull π.act = (π.chart c).lead w z := by
  rw [Chart.lead,Test.sum_pull,Chart.lead,chart,Finset.sum_map]
  refine Finset.sum_congr rfl ?_
  rintro (r|a) -
  · rfl
  · rw [Spot.lead,Test.exact_pull,res]; rfl

lemma chart_tax (c : E.Chart) (w z) : (π.chart c).tax w z = c.tax w z := by
  rw [Chart.tax,chart,Finset.sum_map]
  exact Finset.sum_congr rfl (by rintro (r|a) - <;> rfl)

lemma chart_inc (c : E.Chart) (v w z) (T : Test (E.port v) E.Ω) :
    (π.chart c).inc v w z (T.pull π.act) = c.inc v w z T := by
  rw [Chart.inc,← chart_lead,← Test.widen_pull,← Test.add_pull,chart_q,chart_tax]; rfl

def row (r : E.Row) : E.Row := ⟨r.taps.pull π.act,r.fee⟩

lemma tapsAt_pull (l : List E.Row) (κ) :
    (tapsAt l κ).pull π.act = tapsAt (l.map π.row) κ := by
  induction l generalizing κ with
  | nil => rfl
  | cons r l ih =>
    rw [tapsAt,Test.add_pull,ih,← Test.pull_dil]; rfl

lemma fees_map (l : List E.Row) (κ) : feesAt (l.map π.row) κ = feesAt l κ := by
  induction l generalizing κ with
  | nil => rfl
  | cons r l ih => rw [List.map_cons,feesAt,ih]; rfl

lemma pull_surj {P} : Function.Surjective (fun X : Test P E.Ω => X.pull π.act) :=
  fun X => ⟨X.pull π⁻¹.act, by simp⟩

end Perm

namespace Trace
variable (τ : E.Trace) (π ρ : E.Perm)

def perm : E.Trace := ⟨π.push τ.roots,τ.rows.map π.row,τ.earned⟩

@[simp] lemma roots_perm : (τ.perm π).roots = π.push τ.roots := rfl

@[simp] lemma perm_one : τ.perm 1 = τ := by
  unfold perm
  rw [show (1 : E.Perm).row = id by funext; simp [Perm.row]]
  simp

lemma perm_mul : τ.perm (π * ρ) = (τ.perm ρ).perm π := by
  refine ext (π.push_mul ..) ?_ rfl
  simp only [perm,List.map_map]
  congr 1
  funext r
  simp [Perm.row,Perm.act_mul]

@[simp] lemma inv_perm : (τ.perm π).perm π⁻¹ = τ := by rw [← perm_mul]; simp
@[simp] lemma perm_inv : (τ.perm π⁻¹).perm π = τ := by rw [← perm_mul]; simp

@[simp] lemma w_perm : (τ.perm π).w = τ.w := by funext; simp [perm, w]
@[simp] lemma z_perm : (τ.perm π).z = τ.z := by funext; simp [perm, z]
@[simp] lemma far_perm : (τ.perm π).far = τ.far := by simp [perm, far]

lemma fee_perm (κ) : (τ.perm π).fee κ = τ.fee κ := by
  simp only [fee,w,List.length_map,perm,Perm.push,Finset.sum_map,π.fees_map]
  rfl

lemma frozen_perm (κ) : (τ.perm π).frozen κ = (τ.frozen κ).pull π.act :=
  (π.tapsAt_pull _ _).symm

lemma bill_perm (c : E.Chart) (v) (T : Test (E.port v) E.Ω) :
    (τ.perm π).bill (π.chart c) v (T.pull π.act) = τ.bill c v T := by
  funext κ
  rw [bill,w_perm,z_perm,frozen_perm,fee_perm,← Test.widen_pull,
    ← Test.add_pull,Perm.chart_inc,bill]
  cases v <;> rfl

variable {v : E.Mode}

lemma limit_perm (T : Test (E.port v) E.Ω) :
    (τ.perm π).Limit v (T.pull π.act) = τ.Limit v T := by
  ext x
  rw [Limit,far_perm,← π.eventually_chart]
  simp only [bill_perm,Limit]

lemma q_perm (T : Test (E.port v) E.Ω) :
    (τ.perm π).q v (T.pull π.act) = τ.q v T := by rw [q, limit_perm]; rfl

lemma p_perm (A : Exact E.Ω) :
    (τ.perm π).p (A.pull π.act) = τ.p A := q_perm _ _ _

lemma H_perm (A : Exact E.Ω) {F : Type} (f : E.Ω → F) :
    (τ.perm π).H (A.pull π.act) (f ∘ π.act) = τ.H A f := by
  unfold H
  rw [← τ.p_perm π,Test.add_pull,Test.exact_pull,Test.pull_stamp]

lemma gain_perm (A : Exact E.Ω) :
    (τ.perm π).gain (A.pull π.act) = τ.gain A := by
  funext v
  simp only [gain,gap,Test.pull_dil,← Test.widen_pull,q_perm]

lemma perm_step (A B) :
    (τ.step A B).perm π = (τ.perm π).step (A.pull π.act) (B.pull π.act) := by
  rw [step,step]
  simp only [Test.pull_stamp,← Test.add_pull,gain_perm,p_perm]
  rfl

lemma perm_start (π : E.Perm) (s) :
    (start s).perm π = start (π.push s) := rfl

lemma perm_enlarge (s) :
    (τ.enlarge s).perm π = (τ.perm π).enlarge (π.push s) := by
  classical
  refine ext ?_ rfl rfl
  simp [roots_enlarge]

variable {τ} {X Y : Test (E.port v) E.Ω} {A B : Exact E.Ω}

lemma Supported.perm (h : τ.Supported) : (τ.perm π).Supported := by
  intro _ m
  obtain ⟨_,n,rfl⟩ := List.mem_map.mp m
  rw [roots_perm,Perm.coe_push]
  exact (h _ n).perm π

lemma Supported.congr (h : τ.Supported) (eq : Set.EqOn π.root ρ.root τ.roots) :
    τ.perm π = τ.perm ρ := by
  refine ext (π.push_congr ρ eq) (List.map_congr_left ?_) rfl
  intro r m
  unfold Perm.row
  rw [(h _ m).congr eq]

lemma Supported.fixed (h : τ.Supported) (eq : Set.EqOn π.root id τ.roots) :
    τ.perm π = τ :=
  (h.congr π 1 eq).trans (perm_one τ)

lemma Valid.perm (h : τ.Valid v X) : (τ.perm π).Valid v (X.pull π.act) where
  supported := h.supported.perm _
  based := by rw [roots_perm,Perm.coe_push]; exact h.based.perm _
  base := by rw [Test.pull_stamp,limit_perm]; exact h.base
  solid := by rw [Test.pull_solid,Test.pull_stamp,limit_perm]; exact h.solid

lemma Good.perm (h : τ.Good A) : (τ.perm π).Good (A.pull π.act) :=
  good_iff.mpr fun v => by rw [← Test.widen_pull]; exact (h.valid v).perm _

lemma Discount.perm {x} (h : τ.Discount v X Y x) :
    (τ.perm π).Discount v (X.pull π.act) (Y.pull π.act) x := by
  intro d l
  rw [far_perm, ← π.eventually_chart]
  filter_upwards [h d l] with c g
  filter_upwards [g] with κ k
  intro T
  obtain ⟨T,rfl⟩ := π.pull_surj T
  rw [← Test.add_pull, ← Test.add_pull, bill_perm,bill_perm]
  exact k T

lemma May.perm {x} (h : τ.May A B x) :
    (τ.perm π).May (A.pull π.act) (B.pull π.act) x :=
  of_discount fun _ => by
    rw [← Test.widen_pull, ← Test.widen_pull]
    exact (h.discount _).perm _

lemma Knows.perm (h : τ.Knows A B) :
    (τ.perm π).Knows (A.pull π.act) (B.pull π.act) := by
  refine mk' ?_ (fun d => by rw [Test.pull_stamp,Test.pull_stamp]; exact (h.may d).perm _)
  rw [roots_perm,Perm.coe_push]
  intro s l b
  have b' := b.perm π⁻¹
  rw [Test.pull_pull,Perm.act_inv_act,Test.pull_id] at b'
  have l' : (τ.roots : Set _) ⊆ π⁻¹.root '' s :=
    fun r m => ⟨_,l (Set.mem_image_of_mem _ m),π.root.symm_apply_apply r⟩
  have t := (h.based l' b').perm π
  rwa [Perm.root_inv, Equiv.image_symm_eq_preimage, Set.image_preimage_eq _ π.root.surjective] at t

end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
