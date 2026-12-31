module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Chamber
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Freeze
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Scenes

/-!
# Successively read rank with one and two active seats

These lemmas identify the remaining rank problem after freezing all but
one vertex with a wing, and after freezing all but two with a chamber.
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
variable [T2Space G] [SecondCountableTopology G]
variable [KernelAPI]

open Ctx

variable {T U V : Room R} {I : Type} [LinearOrder I] [Fintype I]

open Freeze

omit [Ambient R] [T2Space G] [SecondCountableTopology G] [KernelAPI] in
lemma prod_single (i : I) (x : I → Slot s) :
    (∏ j, (x j).mu) =
      (x i).mu * ∏ j ∈ Finset.univ.erase i, (x j).mu :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

namespace Venue

variable (B : Venue s T I) (P : Link I → LProfile G)

lemma one_seat (hn : T.Neutral) (x : I → Slot s) (i : I) :
    ∃ U : Room R, U.Neutral ∧ ∃ W : Wing s U, ∃ c : ℝ, 0 < c ∧
      ∀ y : I → Slot s, (∀ j, j ≠ i → x j = y j) →
        B.rank y P = rk (W.cut (y i)) / (y i).mu / c := by
  let H := insert i (∅ : Finset I)
  have he : between H = ∅ := by
    ext d
    simp only [between, Finset.mem_filter, Finset.mem_univ, true_and, H,
      Finset.mem_insert, Finset.notMem_empty, or_false, iff_false]
    exact fun h => d.prop.ne (h.1.trans h.2.symm)
  obtain ⟨r,hr⟩ := Bench.make T (insert i ∅) x
  obtain ⟨L,W,h⟩ := freeze r B P
  let Y := (Wing.single (.off L)).merge (W i)
  refine ⟨_, r.neutral hn, Y, ∏ j ∈ Finset.univ.erase i, (x j).mu,
    Finset.prod_pos (fun j _ => (x j).mu_pos), ?_⟩
  intro y hy
  have hry : r.Sets y := fun j hj =>
    (hr j hj).trans (hy j (Bench.away hj).1)
  have hi : i ∉ (∅ : Finset I) := by simp
  let k := r.fill (y i) hi
  let b := Emb.inl r.U (y i).room
  let g : I → Guest s (r.U.pair (y i).room) := k.lineup
  have hg : Ext r b g := fun j hj => r.fill_old (y i) hi j hj
  have hi' : g i = rear r.U (y i) := r.fill_same ..
  have hev : B.eval (r.a.trans b) g P = Y.cut (y i) := by
    rw [h b g hg P (by simp),
      Finset.inf_insert, hi',
      show between (insert i ∅) = ∅ from he]
    simp [Y,b,Wing.cut,Atom.eval]
  have hp : (∏ j ∈ Finset.univ.erase i, (x j).mu) =
      ∏ j ∈ Finset.univ.erase i, (y j).mu :=
    Finset.prod_congr rfl fun j hj => by rw [hy j (Finset.mem_erase.mp hj).1]
  have hv : B.rank y P = rk (B.eval (r.a.trans b) g P) / ∏ j, (y j).mu :=
    B.rank_bench y P k (r.fill_sets _ hi hry rfl)
  rw [hv, hev, prod_single i y, hp, div_mul_eq_div_div]

/-- Freeze all but a chosen pair. Compare two deployments on the same frozen
bench when the common profile at that pair changes. -/
lemma two_seats (hn : T.Neutral) (x : I → Slot s) {i j : I} (hij : i < j) :
    ∃ U : Room R, U.Neutral ∧ ∃ C : Chamber s U,
      ∀ (y : I → Slot s), (∀ k, k ≠ i → k ≠ j → x k = y k) →
      ∀ Q : Link I → LProfile G, (∀ d, d ≠ ⟨(i,j),hij⟩ → P d = Q d) →
        B.rank y Q = rk (C.cut (y i) (y j) (Q ⟨(i,j),hij⟩)) / ∏ k, (y k).mu := by
  let e : Link I := ⟨(i,j),hij⟩
  have he : between (insert j (insert i ∅)) = {e} := by
    ext d
    rcases d with ⟨⟨k,l⟩,hkl⟩
    simp [between,e]
    constructor
    · rintro ⟨h,h'⟩; rcases h with rfl|rfl <;> rcases h' with rfl|rfl
      · exact (lt_irrefl _ hkl).elim
      · exact (hij.not_gt hkl).elim
      · exact ⟨rfl,rfl⟩
      · exact (lt_irrefl _ hkl).elim
    · rintro ⟨rfl,rfl⟩; simp
  obtain ⟨r,hr⟩ := Bench.make T (insert j (insert i ∅)) x
  obtain ⟨L,W,h⟩ := freeze r B P
  let C : Chamber s r.U :=
    ⟨W i, (Wing.single (.off L)).merge (W j), Rim.map r.a (B.rim e)⟩
  refine ⟨_,r.neutral hn,C,?_⟩
  intro y hy Q hQ
  have hry : r.Sets y := by
    intro k hk
    obtain ⟨hk',hk''⟩ := Bench.away hk
    exact (hr k hk).trans (hy k (Bench.away hk'').1 hk')
  have hj : j ∉ insert i (∅ : Finset I) := by simp [hij.ne']
  have hi : i ∉ (∅ : Finset I) := by simp
  let m := r.fill (y j) hj
  let t := m.fill (y i) hi
  let b := base r.U (y j).room (y i).room
  let g : I → Guest s ((r.U.pair (y j).room).pair (y i).room) := t.lineup
  have hg : Ext r b g := by
    intro k hk
    refine (m.fill_old (y i) hi k (Bench.away hk).2).trans ?_
    exact congrArg (fun q => Guest.map q (.inl ..)) (r.fill_old (y j) hj k hk)
  have gi : g i = rear (r.U.pair (y j).room) (y i) := m.fill_same ..
  have gj : g j = mid r.U (y j) (y i).room :=
    (m.fill_old (y i) hi j hj).trans
      (congrArg (fun q => Guest.map q (.inl ..)) (r.fill_same (y j) hj))
  have hv : B.rank y Q = rk (B.eval (r.a.trans b) g Q) / ∏ k, (y k).mu :=
    B.rank_bench y Q t (m.fill_sets _ hi (r.fill_sets _ hj hry rfl) rfl)
  have hev : B.eval (r.a.trans b) g Q = C.cut (y i) (y j) (Q e) := by
    rw [h b g hg Q (by simpa only [he, Finset.mem_singleton] using hQ),
      he, Finset.inf_singleton, Finset.inf_insert, Finset.inf_insert, Finset.inf_empty,
      inf_top_eq]
    dsimp only [e]
    rw [gi, gj]
    simp only [C, Chamber.cut, Chamber.eval, Wing.eval_merge, Wing.eval_single, Atom.eval,
      Rim.cut_map]
    rw [← inf_assoc (cyl b L.val), inf_comm (cyl b L.val ⊓ _)]
  rw [hv, hev]

end Venue

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen
