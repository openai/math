module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Bench

/-!
# Scene independence

Scene changes just permute the exact tensor room; deployment respects this
permutation. Thus any scene may be used to compute rank.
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

namespace Scene
omit [Ambient R]

lemma nonempty (T : Room R) (x : I → Slot s) : Nonempty (Scene T x) :=
  (Bench.make T ∅ x).elim fun r h => ⟨r.scene h⟩

omit [Fintype I] [LinearOrder I]

variable {x : I → Slot s} (r t : Scene T x)

def key : T.pos ⊕ I → r.U.pos :=
  Sum.elim r.a (fun i => (r.g i).pos)

lemma bijective : Function.Bijective r.key := by
  constructor
  · rintro (u|i) (v|j) h
    · exact congrArg Sum.inl (r.a.injective h)
    · exact (r.staged.sep j u () h).elim
    · exact (r.staged.sep i v () h.symm).elim
    · exact congrArg Sum.inr (by_contra fun ne => r.staged.dis ne () () h)
  · intro b
    rcases r.staged.spans b with ⟨u,h⟩ | ⟨i,h⟩
    · exact ⟨.inl u,h⟩
    · exact ⟨.inr i,h⟩

lemma label (i : I) : r.U.lab (r.key (.inr i)) = (x i).space :=
  ((r.g i).port.lab ()).trans (congrArg Slot.space (r.slots i))

lemma guest_ext {g h : Guest s U} (hx : g.x = h.x) (hp : g.pos = h.pos) : g = h := by
  cases g; cases h; cases hx
  congr
  exact Emb.ext (by rintro ⟨⟩; exact hp)

lemma permute :
    ∃ e : r.U.Iso t.U, r.a.trans e.emb = t.a ∧ (fun i => (r.g i).map e.emb) = t.g := by
  let u := Equiv.ofBijective _ r.bijective
  let v := Equiv.ofBijective _ t.bijective
  let e := u.symm.trans v
  have he (b) : e (r.key b) = t.key b :=
    congrArg v (u.symm_apply_apply b)
  have lab (b) : t.U.lab (e b) = r.U.lab b := by
    obtain ⟨d,rfl⟩ := r.bijective.2 b
    rw [he]
    rcases d with k|i
    · exact (t.a.lab k).trans (r.a.lab k).symm
    · rw [label,label]
  exact ⟨⟨e,lab⟩, Emb.ext (fun k => he (.inl k)), funext fun i =>
    guest_ext ((r.slots i).trans (t.slots i).symm) (he (.inr i))⟩

end Scene

namespace Venue

variable (B : Venue s T I)

lemma cyl_eval (a : T.Emb U) (g : I → Guest s U) (P : Link I → LProfile G) (b : U.Emb V) :
    cyl b (B.eval a g P) = B.eval (a.trans b) (fun i => (g i).map b) P := by
  simp [eval, Wing.cyl_eval, Rim.cyl_cut, cyl_cyl]

variable (x : I → Slot s) (P : Link I → LProfile G)

lemma rank_scene (r : Scene T x) :
    B.rank x P = rk (B.eval r.a r.g P) / ∏ i, (x i).mu := by
  rw [rank, dite_eq_left (Scene.nonempty _ _)]
  obtain ⟨e,h,g⟩ := (Classical.choice (Scene.nonempty T x)).permute r
  dsimp only
  rw [← rk_cyl_iso e, cyl_eval, h, g]

lemma rank_bench (r : Bench s T ∅) (h : r.Sets x) :
    B.rank x P = rk (B.eval r.a r.lineup P) / ∏ i, (x i).mu :=
  B.rank_scene x P (r.scene h)

lemma rank_zero (i : I) (hi : (x i).w ≤ 0) : B.rank x P = 0 := by
  have h0 : (x i).space.rank = 0 := by
    rw [Slot.rank, Slot.paid, max_eq_right hi, mul_zero]
  obtain ⟨r,h⟩ := Bench.make T (insert i ∅) x
  let b := r.fill (x i) (by simp)
  have ht : rk (⊤ : b.U.space.Cut) = 0 := by
    rw [Sb.rk_top]
    change R.rank (r.U.space.gen ⊗ₒ (x i).space.gen) = 0
    rw [R.rank_tensor]
    exact mul_eq_zero_of_right _ h0
  have hz : rk (B.eval b.a b.lineup P) = 0 :=
    le_antisymm ((rk_mono le_top).trans_eq ht) (rk_nonneg _)
  rw [B.rank_bench x P b (r.fill_sets (x i) _ h rfl), hz, zero_div]

end Venue

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen
