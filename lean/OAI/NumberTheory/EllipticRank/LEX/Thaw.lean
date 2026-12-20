module

public import OAI.NumberTheory.EllipticRank.LEX.Entropy

/-! Thawing to root prices: cold entropy dominated by canonical starting entropy. -/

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

namespace Trace

def pre : ℕ → Clock → Clock
  | 0, κ => κ
  | n+1, κ => Clock.cons 0 (pre n κ)

private lemma pre_now (n κ) : pre n κ n = κ 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private lemma pre_z (n κ) : pre n κ (n+1) = κ 1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private lemma pre_fee (l : List E.Row) (κ) :
    feesAt l (pre l.length κ) = 0 := by
  induction l <;> simp_all [feesAt, pre]

def screen (l : List E.Row) := (l.map Row.taps).sum

private lemma screen_based (s : Set E.Root) (l : List E.Row) (h : ∀ r ∈ l, Based s r.taps) :
    Based s (screen l) := by
  induction l with
  | nil => simp [screen]
  | cons _ _ ih =>
    exact (h _ (List.mem_cons_self ..)).add (ih (fun _ m => h _ (List.mem_cons_of_mem _ m)))

private lemma pre_taps (l : List E.Row) (κ) :
    tapsAt l (pre l.length κ) = (screen l).stamp 0 := by
  induction l with
  | nil => simp [tapsAt, screen]
  | cons _ _ ih =>
    simp [pre, tapsAt, ih]
    simp [screen, add_comm]

lemma bill_pre (τ : E.Trace) (c κ) (T : Exact E.Ω) :
    τ.bill c none T (pre τ.rows.length κ) =
      (start τ.roots).bill c none ((screen τ.rows).stamp 0 + T) κ := by
  rw [bill_start]
  simp [bill, w, z, fee, frozen, pre_taps, pre_fee, pre_now, pre_z, start, credit]

variable {τ : E.Trace} {A : Exact E.Ω} {F : Type} {f : E.Ω → F}

lemma Good.thaw (g : τ.Good A) (x)
    (h : (start τ.roots).Bid none (rootsTest τ.roots 0 + A) x) :
    τ.p A ≤ x := by
  have b := h.furnish (A := rootsTest τ.roots 0) (by rw [rootsTest_stamp]; exact Test.fst_le)
    (knows_based _ (screen_based _ _ g.supported) 0)
  replace b := b.down (E := E) (v := none) (U := (screen τ.rows).stamp 0 + A)
    (Test.add_le.mpr ⟨Test.snd_le,Test.snd_le.trans Test.fst_le⟩)
  refine le_of_forall_gt_imp_ge_of_dense fun y xy => ?_
  obtain ⟨c,⟨gc,t⟩,j⟩ := ((g.supported.charts.and g.based.charts).and (b y xy)).exists
  obtain ⟨κ,p⟩ := j.exists
  rw [← bill_pre] at p
  exact (g.cold.le_bill gc t _).trans p

lemma Good.H_start (g : τ.Good A) (l : τ.Live A f) :
    τ.H A f ≤ (start τ.roots).H (rootsTest τ.roots 0) f := by
  have b := (good_roots τ.roots 0).H_bid (knows_based _ (l.based le_rfl g.based) 0)
  have b := b.furnish Test.fst_le (knows_based _ g.based 0)
  apply (g.read l 1).thaw
  simpa [add_assoc, add_comm, add_left_comm] using b

lemma Good.H_origin (g : τ.Good A) (l : τ.Live A f) {s : Finset E.Root}
    (sub : s ⊆ τ.roots) (m : (start s).Live (rootsTest s 0) f) :
    τ.H A f ≤ (start s).H (rootsTest s 0) f := by
  classical
  let t := τ.roots \ s
  have eq : τ.roots = s ∪ t := (Finset.union_sdiff_of_subset sub).symm
  have d : Disjoint s t := Finset.disjoint_sdiff
  calc
    _ ≤ _ := g.H_start l
    _ = _ := by rw [eq, rootsTest_union d, ← start_enlarge]; exact (good_roots ..).H_left (good_roots ..) d m

end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
