module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Factor.Window
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Factor.Stem
import Mathlib.Data.Int.Interval


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Factor

open SharedCat

universe r
variable {I : Type} {R : Type r} [Ring R] {σ : Supports I R}
variable {S : Series σ} {a b c : Block I}
open Matrix MulOpposite
variable {p : Set I} {i j m : ℤ}

attribute [local simp] Prod.fst_sum Prod.snd_sum

def unit (S : Series σ) (a : Block I) : Total S a a :=
  fun i l => (Pi.single i (Pi.single l 1),0)

lemma mv_unit {α : Mat R} (A : Matrix α (S.col a i) R) (l) :
    mv A (unit S a i) l = (Pi.single i (A l),0) := by
  apply Prod.ext
  · funext j k
    by_cases h : j=i
    · subst j; simp [unit,mv_apply,Pi.single_apply]
    · simp [unit,mv_apply,Pi.single_eq_of_ne h]
  · simp [unit,mv_apply]

lemma unit_closed : Closed ∅ ∅ m (unit S a) where
  at_station := .first
  mem i l := Room.pure_row (fun j k => by
    by_cases h : j=i
    · subst j; by_cases g : l=k
      · simp [g]
      · simp [Pi.single_eq_of_ne (Ne.symm g)]
    · simp [Pi.single_eq_of_ne h]) (fun _ h => Pi.single_eq_of_ne h _)
  cycle i j e _ := by
    ext1 l
    rw [mv_unit,V_apply,unit,v_row]
    refine Prod.ext (funext fun k => ?_) rfl
    dsimp only
    by_cases h : k=i
    · subst k; simp [preRow_eq _ i j e,Matrix.row]
    · have hk : k+1≠j := by omega
      simp [Pi.single_eq_of_ne h,preRow_eq _ k _ rfl,Pi.single_eq_of_ne hk]

/-! ## A finite ancestral nest -/

def ancestors (q : Key S a) : Set (Key S a) :=
  {r | Relation.ReflTransGen (fun x y : Key S a => x.target.2 y ≠ 0) q r}

lemma Valid.finite {q : Key S a} (h : Valid p q) : (ancestors q).Finite := by
  induction h with
  | @mk q _ _ _ _ _ _ ih =>
    refine ((q.target.2.support.finite_toSet.biUnion (t:=ancestors)
      (fun _ he => ih _ (Finsupp.mem_support_iff.mp he))).insert q).subset ?_
    intro r hr
    rcases Relation.ReflTransGen.cases_head hr with e|⟨s,hs,hs'⟩
    · exact .inl e.symm
    · exact .inr (Set.mem_iUnion₂.mpr ⟨s,Finsupp.mem_support_iff.mpr hs,hs'⟩)

lemma Valid.ancestor {q r : Key S a} (h : Valid p q) (hr : r ∈ ancestors q) :
    Valid p r ∧ r.wt ≤ q.wt := by
  induction hr with
  | refl => exact ⟨h,le_rfl⟩
  | tail _ e ih => exact ⟨ih.1.room.valid e,
      le_trans (by rw [← ih.1.room.key e]; omega) ih.2⟩

/-- Choose finite list for a primitive h. -/
structure Nest (h : Total S a b) (m : ℤ) (p : Set I) where
  L : Mat R
  q : L ↪ Key S a
  valid (l) : Valid p (q l)
  low (l) : (q l).wt < m
  below (l r) : (q l).target.2 r ≠ 0 → r ∈ Set.range q
  cover (i : ℤ) (hi : i < m) (x r) : (h i x).2 r ≠ 0 → r ∈ Set.range q

variable {h : Total S a b}

lemma nest (g : Fits p (p ∪ b.s) h) (m) : Nonempty (Nest h m p) := by
  let K := ⋃ i : Set.Ico (0:ℤ) m, ⋃ x, ⋃ r ∈ (h i x).2.support, ancestors r
  have fin : K.Finite := Set.finite_iUnion fun i => Set.finite_iUnion fun x =>
    (h i x).2.support.finite_toSet.biUnion fun _ hr =>
      ((g i x).valid (Finsupp.mem_support_iff.mp hr)).finite
  let := fin.fintype
  let e := (Fintype.equivFin K).symm
  let q := e.toEmbedding.trans (Function.Embedding.subtype K)
  have range {r} (hr : r ∈ K) : r ∈ Set.range q :=
    ⟨e.symm ⟨r,hr⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
  have valid l : Valid p (q l) ∧ (q l).wt < m := by
    have hl : q l ∈ K := (e l).2
    simp only [K,Set.mem_iUnion] at hl
    obtain ⟨i,x,r,hr,hr'⟩ := hl
    have ne := Finsupp.mem_support_iff.mp hr
    have res := ((g i x).valid ne).ancestor hr'
    have wt : r.wt = i := add_right_cancel ((g i x).key ne)
    exact ⟨res.1,res.2.trans_lt (wt ▸ i.2.2)⟩
  refine ⟨Mat.of (Fin (Fintype.card K)),q, fun l => (valid l).1,
    fun l => (valid l).2, fun l r ne => range ?_, fun i hi x r ne => range ?_⟩
  · have hl : q l ∈ K := (e l).2
    simp only [K,Set.mem_iUnion] at hl ⊢
    obtain ⟨i,x,t,ht,ht'⟩ := hl
    exact ⟨i,x,t,ht,Relation.ReflTransGen.tail ht' ne⟩
  · have wt : r.wt = i := add_right_cancel ((g i x).key ne)
    simp only [K,Set.mem_iUnion]
    exact ⟨⟨i,(wt ▸ ((g i x).valid ne).wt),hi⟩,x,r,Finsupp.mem_support_iff.mpr ne,
      Relation.ReflTransGen.refl⟩

/-! ## Extraction -/

namespace Nest

variable (N : Nest h m p)

lemma v_fin (x : RoomSpace S a) (hx : ∀ r, x.2 r ≠ 0 → r ∈ Set.range N.q) :
    v x = (preRow x.1,0) + ∑ t : N.L, op (x.2 (N.q t)) • (N.q t).target := by
  rw [v_eq, ← Finset.sum_map _ N.q (fun r => op (x.2 r) • r.target)]
  congr 1
  refine Finset.sum_subset (fun r hr => ?_) (fun r _ hr => ?_)
  · obtain ⟨l,rfl⟩ := hx r (Finsupp.mem_support_iff.mp hr)
    exact Finset.mem_map.mpr ⟨l,Finset.mem_univ _,rfl⟩
  · simp [Finsupp.notMem_support_iff.mp hr]

variable {T : S.Move a b}
  (g : Fits p (p ∪ b.s) h) (z : Deep m (push T (unit S a) - drop h))

include g z in
lemma extract (hm : 0 < m) (hp : p.Infinite) (cp : p.Countable)
    (cls : Closed p (p ∪ b.s) m (push T (unit S a))) (pos : S.Positive) :
    Nonempty (Frame m p T) := by
  obtain ⟨F⟩ := nest g m
  have cyc (l) := (F.v_fin _ (F.below l)).symm.trans (F.valid l).cycle
  refine ⟨{
    positive := pos
    pos := hm
    countable := cp
    infinite := hp
    disj := cls.at_station.off
    past := ((cls.at_station.active.2 hp.nonempty).2.mono_right Set.subset_union_right).symm
    suppT := ?_
    L := F.L
    w := fun l => (F.q l).wt
    D := Matrix.of fun l t => -(F.q t).target.2 (F.q l)
    e := fun i => Matrix.of fun x l => (F.q l).target.1 i x
    c := fun i => Matrix.of fun l x => (h i x).2 (F.q l)
    hom := fun i j => Matrix.of fun x y => (h j y).1 i x
    range_w := fun l => ⟨(F.valid l).wt,F.low l⟩
    gradeD := fun l t ne => (F.valid t).room.key (neg_ne_zero.mp ne)
    gradeE := fun i x l ne => by
      by_contra bad
      exact ne (congrFun ((F.valid l).room.row bad) x)
    gradeC := fun i _ x ne => add_right_cancel ((g i x).key ne)
    suppD := fun _ t => neg_mem ((F.valid t).room.z _)
    suppE := fun _ _ l => (F.valid l).room.y ..
    suppC := fun _ _ _ => (g _ _).z _
    suppH := fun _ _ _ _ => (g _ _).y ..
    sq := ?_
    evaluation := ?_
    coev := ?_
    lift := ?_
  }⟩
  · intro i x y
    have mem := cls.mem i y
    rw [push_apply,mv_unit] at mem
    have hy := mem.y i x
    simpa [Series.Move.tensor] using hy
  · ext l t
    have eq := congrArg (fun w => w.2 (F.q l)) (cyc t)
    simpa [mul_apply] using eq
  · intro i j e
    ext x l
    have eq := congrArg (fun w => w.1 i x) (cyc l)
    simpa [mul_apply,pre_apply,preRow_eq _ i j e,vecMul,dotProduct,
      add_eq_zero_iff_eq_neg] using eq
  · intro i j e hj
    ext l y
    have out := congrFun (sub_eq_zero.mp (z j hj)) y
    rw [push_apply,mv_unit,drop_eq h i j e,Pi.add_apply,V_apply,F.v_fin _ (F.cover j hj y)] at out
    have eq := congrArg (fun w => w.2 (F.q l)) out.symm
    simpa [mul_apply,post_apply,mv_apply,add_eq_zero_iff_eq_neg] using eq
  · intro i j k e f hj
    ext x y
    have out := congrFun (sub_eq_zero.mp (z j hj)) y
    rw [push_apply,mv_unit,drop_eq h i j e,Pi.add_apply,V_apply,F.v_fin _ (F.cover j hj y)] at out
    have eq := congrArg (fun w => w.1 j x) out
    rw [add_comm,add_assoc]
    simpa [Series.Move.tensor,mul_apply,post_apply,pre_apply,mv_apply,preRow_eq _ j k f,
      vecMul,dotProduct] using eq

end Nest

theorem factor (pos : S.Positive) {d} (bounds : S.Bounds d m)
    (P : PathShape I (chainLength d m)) :
    Nonempty (Frame m (P.past (Fin.last _)) (S.comparison P.toPathSpine)) := by
  obtain ⟨cls,h,g,z⟩ := window P pos bounds unit_closed
  obtain ⟨hp,eq⟩ := P.active bounds.pos
  rw [eq] at g cls
  exact Nest.extract g z bounds.1 hp (P.count _).1 cls pos

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Factor
