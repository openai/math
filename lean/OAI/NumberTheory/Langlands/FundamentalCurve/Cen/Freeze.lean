module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Bench

/-!
# Freezing all but a few seats

Once the occupied seats are fixed on a bench, remove edges between
remaining seats. The constraints left over are just

* a finite-degree cut off all remaining seats;
* a wing at each of the remaining seats.

Prove this by deployment into arbitrary larger rooms.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cen

open ArithmeticIntersections Arith TimeGroup Filter Topology
open scoped Ac

variable {R : Arith} [Ambient R]
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {p : PrimePlaces R} {s : Sample p G}

open Ctx

variable {T U V : Room R} {I : Type} [LinearOrder I] [Fintype I]

namespace Freeze

variable {H : Finset I} (r : Bench s T H)

/-- Deployments of the bench that occupy the old seats consistently. -/
def Ext (b : r.U.Emb V) (g : I → Guest s V) : Prop :=
  ∀ i hi, g i = (r.g i hi).map b

abbrev Rule := {V : Room R} → r.U.Emb V → (I → Guest s V) → V.space.Cut

def Has (f : Rule r) : Prop :=
  ∃ L : Trace r.U, ∃ W : I → Wing s r.U,
    ∀ {V : Room R} (b : r.U.Emb V) (g : I → Guest s V), Ext r b g →
      f b g = cyl b L.val ⊓ H.inf (fun i => (W i).eval b (g i))

variable {r}

section
omit [Fintype I] [LinearOrder I]

lemma Has.inf {f k : Rule r} (hf : Has r @f) (hk : Has r @k) :
    Has r (fun b g => f b g ⊓ k b g) := by
  obtain ⟨L,W,h⟩ := hf
  obtain ⟨L',W',h'⟩ := hk
  refine ⟨⟨_,L.rat.inf L'.rat⟩,fun i => (W i).merge (W' i), fun b g hg => ?_⟩
  simp_rw [Wing.eval_merge, cyl_inf, h b g hg, h' b g hg]
  rw [inf_inf_inf_comm, ← Finset.inf_inf]
  rfl

lemma trace {f : Rule r} (L : Trace r.U)
    (h : ∀ {V : Room R} (b : r.U.Emb V) (g : I → Guest s V), Ext r b g →
      f b g = cyl b L.val) : Has r @f := by
  exact ⟨L, fun _ => .empty, fun b g hg => by simp [h b g hg]⟩

lemma arm {f : Rule r} {i : I} (hi : i ∈ H) (W : Wing s r.U)
    (h : ∀ {V : Room R} (b : r.U.Emb V) (g : I → Guest s V), Ext r b g →
      f b g = W.eval b (g i)) : Has r @f := by
  classical
  refine ⟨⟨_,r.U.space.rational_top⟩, fun j => if j=i then W else .empty, fun b g hg => ?_⟩
  rw [h b g hg, cyl_top, top_inf_eq]
  apply le_antisymm
  · refine Finset.le_inf fun j _ => ?_
    by_cases e : j = i
    · subst j; simp
    · simp [e]
  · exact (Finset.inf_le hi).trans (by simp)

lemma many {α : Type*} {S : Finset α} {f : α → Rule r}
    (h : ∀ i ∈ S, Has r (f i)) : Has r (fun b g => S.inf (fun i => f i b g)) := by
  classical
  induction S using Finset.induction with
  | empty =>
    refine trace ⟨_, r.U.space.rational_top⟩ ?_
    simp
  | insert i S _ ih =>
    simp only [Finset.inf_insert]
    exact (h i (by simp)).inf (ih fun j hj => h j (by simp [hj]))

end

variable [T2Space G] [SecondCountableTopology G] [KernelAPI]
variable (r)

section
omit [Fintype I] [LinearOrder I]

lemma wing (W : Wing s T) (i : I) :
    Has r (fun b g => W.eval (r.a.trans b) (g i)) := by
  by_cases hi : i ∈ H
  · exact arm hi (W.map r.a) fun _ _ _ => (W.eval_map ..).symm
  · refine trace ⟨_, W.eval_rat r.a (r.g i hi)⟩ fun b g hg => ?_
    rw [hg i hi]
    exact (W.cyl_eval ..).symm

lemma edge {i j : I} (h : ¬ (i ∈ H ∧ j ∈ H)) (E : Finset (Pattern G T)) (P : LProfile G) :
    Has r (fun b g => rimCut (r.a.trans b) (g i) (g j) E P) := by
  by_cases hi : i ∈ H
  · have hj : j ∉ H := fun hj => h ⟨hi,hj⟩
    exact arm hi (.rim _ _ (r.sep j hj) E P) fun b g hg =>
      by rw [Wing.eval_rim,hg j hj]
  by_cases hj : j ∈ H
  · exact arm hj (.rim _ _ (r.sep i hi) (Rim.flip E) P.rev) fun b g hg =>
      by rw [Wing.eval_rim, Rim.cut_flip, hg i hi]
  exact trace ⟨_, Rim.rational r.a (r.g i hi) (r.g j hj) E P⟩ fun b g hg =>
    by rw [hg i hi, hg j hj]; exact (Rim.cyl_cut ..).symm

end

def between (H : Finset I) : Finset (Link I) :=
  Finset.univ.filter (fun d => d.1.1 ∈ H ∧ d.1.2 ∈ H)

lemma peel (B : Venue s T I) (P : Link I → LProfile G) :
    Has r (fun b g =>
      cyl (r.a.trans b) B.mask.val ⊓
      Finset.univ.inf (fun i => (B.wing i).eval (r.a.trans b) (g i)) ⊓
      ((between H)ᶜ).inf (fun d =>
        rimCut (r.a.trans b) (g d.1.1) (g d.1.2) (B.rim d) (P d))) := by
  refine Has.inf (Has.inf ?_ ?_) ?_
  · exact trace (B.mask.map r.a) fun _ _ _ => (cyl_cyl ..).symm
  · exact many (f := fun i => fun b g => (B.wing i).eval (r.a.trans b) (g i))
      fun i _ => wing ..
  · exact many (f := fun d : Link I => fun b g =>
        rimCut (r.a.trans b) (g d.1.1) (g d.1.2) (B.rim d) (P d))
      fun d hd => edge r (by simpa [between] using hd) _ _

lemma freeze (B : Venue s T I) (P : Link I → LProfile G) :
    ∃ L : Trace r.U, ∃ W : I → Wing s r.U,
      ∀ {V : Room R} (b : r.U.Emb V) (g : I → Guest s V), Ext r b g →
      ∀ Q : Link I → LProfile G, (∀ d ∉ between H, P d = Q d) →
        B.eval (r.a.trans b) g Q =
          cyl b L.val ⊓ H.inf (fun i => (W i).eval b (g i)) ⊓
          (between H).inf (fun d =>
            rimCut (r.a.trans b) (g d.1.1) (g d.1.2) (B.rim d) (Q d)) := by
  obtain ⟨L,W,h⟩ := peel r B P
  refine ⟨L,W,fun b g hg Q hQ => ?_⟩
  rw [Venue.eval, ← h b g hg,
    show Finset.univ = (between H)ᶜ ∪ between H by ext; simp; tauto,
    Finset.inf_union, ← inf_assoc]
  congr 2
  exact Finset.inf_congr rfl fun d hd => by rw [hQ d (Finset.mem_compl.mp hd)]

end Freeze

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen
