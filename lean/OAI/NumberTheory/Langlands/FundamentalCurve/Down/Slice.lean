module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atelier.Polish
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Cloth
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Ink
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atelier.Tile
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Stable
import OAI.NumberTheory.Langlands.AFBasic

/-! Slice a cloth by an invariant family. Strictness follows from balance. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down
open scoped Ac
open ED

variable {G : Ac} [Abel G] {J : Type} {S : Atelier G J}
  [Division] {d : Type} [Fintype d] {A : Diagram d G}

namespace Invariant

variable {K : ∀ W, Sb (A W)} (k : Invariant A K)

/-- Slice of all-width family. -/
def slice : Diagram d G where
  obj W := (K W).obj
  map f := (k.sec f).restrict

def inc (W) : Mor (k.slice W) (A W) := (K W).incl

theorem inc_monic (W) : (k.inc W).Monic := (K W).incl_monic

@[simp] theorem inc_range (W) : (k.inc W).range = K W := (K W).range_incl

theorem map_inc {W V} (f : Division.Arrow W V) :
    k.slice.map f ≫ₐ k.inc V = k.inc W ≫ₐ A.map f :=
  (k.sec _).restrict_incl

private theorem halves (W) :
    (bip.map (k.inc W) (k.inc W)).Monic :=
  Mor.monic_iff_ker.mpr (by simp [bip.ker_map, (k.inc_monic W).ker])

theorem pinc_inc (W u) :
    pinc k.slice W u ≫ₐ bip.map (k.inc _) (k.inc _) =
      k.inc _ ≫ₐ pinc A W u := by
  apply bip.ext_in <;> simp [pinc, i₀, i₁, map_inc]

theorem pquo_inc (W u) :
    pquo k.slice W u ≫ₐ k.inc _ =
      bip.map (k.inc _) (k.inc _) ≫ₐ pquo A W u := by
  apply bip.ext_out <;> simp [pquo, i₀, i₁, map_inc]

theorem short (p : Patch A) (W u) :
    ShortExactA (pinc k.slice W u) (pquo k.slice (W + twice u) u) where
  monic := by
    have h := (k.inc_monic _).seq (p.short W u).monic
    rw [← k.pinc_inc] at h
    exact h.of_seq
  exact := by
    apply ExactA.iff_range.mpr
    apply (k.halves _).push_injective
    rw [← (k.inc_monic _).ker_seq, k.pquo_inc, Mor.ker_seq, Mor.push_pull, bip.range_map,
      ← Mor.range_seq, k.pinc_inc, Mor.range_seq, inc_range, inc_range]
    conv_lhs => rw [← (k.stable p).pinc_pull W u, Mor.push_pull, (p.short W u).exact.range]
    exact inf_comm _ _
  epic := by
    apply Mor.epic_iff_range.mpr
    apply (k.inc_monic _).push_injective
    rw [← Mor.range_seq, k.pquo_inc, Mor.range_seq, bip.range_map, Mor.push_top, inc_range,
      inc_range, (k.stable p).pquo_push]

theorem paints {s : Pigment G} (hs : Tints s)
    (p : Patch A) (h : Sketches (gallery s) A) : Sketches (gallery s) k.slice where
  id W := (k.inc_monic _).cancel.mp (by simp [map_inc, h.id])
  comp f g := (k.inc_monic _).cancel.mp (by
    rw [map_inc, h.comp, Mor.seq_assoc, map_inc,
      ← Mor.seq_assoc, ← map_inc, Mor.seq_assoc])
  add f g := (k.inc_monic _).cancel.mp (by
    simp [map_inc, h.add, Mor.add_seq, Mor.seq_add])
  scalar W a := (k.inc_monic _).cancel.mp (by rw [map_inc, h.scalar]; exact (hs.natural ..).symm)
  short := k.short p

end Invariant

namespace Cloth

variable (F : Cloth S A) {K : ∀ W, Sb (A W)} (k : Invariant A K)

/-- Slice models. -/
def sliceM (W) : S.M (k.slice W) :=
  S.span (F.m W) (.mono _ (k.inc_monic W))

theorem slice_sub (W) :
    S.Sub S.tr (F.sliceM k W) (F.m W) (k.inc W) :=
  S.sub_span ..

theorem slice_total (W j) : S.d j (F.sliceM k W) ⊤ = F.val j W (K W) := by
  rw [← ((F.slice_sub k W).all j).degree, k.inc_range]
  rfl

theorem slice_pinc (W u) : S.Sub S.tr (F.sliceM k W)
    (S.plus (F.sliceM k _) (F.sliceM k _)) (pinc k.slice W u) := by
  have m := F.slice_sub k (W + twice u)
  apply (m.map m).of_seq
  rw [k.pinc_inc]
  exact (F.slice_sub ..).seq (F.sub ..)

theorem slice_pquo (W u) : S.Qu S.tr
    (S.plus (F.sliceM k W) (F.sliceM k W)) (F.sliceM k _) (pquo k.slice W u) := by
  obtain ⟨V, rfl⟩ : ∃ V, W = V + twice u := ⟨_, (sub_add_cancel W _).symm⟩
  have m := F.slice_sub k (V + twice u)
  have h := k.short F.patch V u
  refine ⟨(F.slice_sub ..).lift ?_, h.epic, ?_⟩
  · rw [k.pquo_inc]
    exact (m.good.map m.good).seq (F.qu ..).good
  · rw [← h.exact.range, (F.slice_pinc ..).degree, S.plus_top, ← two_mul]
    simp only [slice_total]
    exact F.balance k S.tr V u

/-- Restriction of models. -/
def slice : S.Table k.slice where
  m := F.sliceM k
  sec f := (F.slice_sub ..).lift (by
    rw [k.map_inc]; exact (F.slice_sub ..).good.seq (F.sec f))
  sub := F.slice_pinc k
  qu := F.slice_pquo k

end Cloth
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
