module

public import OAI.NumberTheory.Langlands.TensorSb
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BackWire
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.Sb.BoxPlus
public import OAI.NumberTheory.Langlands.RankHom
import OAI.NumberTheory.Langlands.RankHomLimit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReturnFilter.ReturnPlace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongCuts
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Bringing cuts back along a return filter

Preservation properties of `r.backCut A`, typically simultaneous for
all cuts on fixed bundles (except identity on old cuts).
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open scoped Ac
open Filter

variable {R S : Arith} {m : Map R S}

@[expose] def Return.backCut (r : Return m) (A : R.Bundle) (x : (m.bundle A).Cut) : A.Cut :=
  (r.backG A.gen).push (r.g.sub x)

theorem Return.backCut_sup (r : Return m) (A : R.Bundle) (x y : (m.bundle A).Cut) :
    r.backCut A (x ⊔ y) = r.backCut A x ⊔ r.backCut A y := by
  unfold backCut
  rw [r.exactG.sub_sup, Mor.push_sup]

namespace ReturnFilter
variable {θ} (b : ReturnFilter m θ) (A B : R.Bundle)

theorem backCut_sub (x : A.Cut) : ∀ᶠ r in b.l, r.backCut A (m.g.sub x) = x := by
  filter_upwards [b.round_cut x] with r h
  unfold Return.backCut
  rw [← m.exactG.seq_sub]
  exact h

theorem backCutHom :
    ∀ᶠ r in b.l, ∃ f : RankHom (m.bundle A).Cut A.Cut, f.scale = 1 ∧ (⇑f) = r.backCut A := by
  filter_upwards [b.isoG A.gen] with r h
  let f : RankHom (m.bundle A).Cut A.Cut :=
    { toFun := r.backCut A
      map_sup' := r.backCut_sup A
      map_inf' := fun x y => by
        unfold Return.backCut; rw [r.exactG.sub_inf, h.monic.push_inf]
      map_top' := by unfold Return.backCut; rw [AF.sub_top, Mor.push_top, h.epic.range]
      map_bot' := by unfold Return.backCut; rw [AF.sub_bot, Mor.push_bot]
      scale := 1
      scale_nonneg := zero_le_one
      rk_apply' := fun x => by
        rw [one_mul]
        exact ((len R.G).sb_push_monic h.monic _).trans (r.rk_g_sub x) }
  exact ⟨f, rfl, rfl⟩

theorem backCut_top :
    ∀ᶠ r in b.l, r.backCut A ⊤ = ⊤ := by
  filter_upwards [b.backCutHom A] with r hr
  obtain ⟨f, _, h⟩ := hr
  rw [← h]
  exact f.map_top'

theorem backCut_rk :
    ∀ᶠ r in b.l, ∀ x, rk (r.backCut A x) = rk x := by
  filter_upwards [b.backCutHom A] with r hr x
  obtain ⟨f, h1, h⟩ := hr
  rw [← h, RankHom.rk_apply, h1, one_mul]

theorem backCut_dist :
    ∀ᶠ r in b.l, ∀ x y, dist (r.backCut A x) (r.backCut A y) = dist x y := by
  filter_upwards [b.backCutHom A] with r hr x y
  obtain ⟨f, h1, h⟩ := hr
  rw [← h, RankHom.dist_apply, h1, one_mul]

theorem backCut_tensor :
    ∀ᶠ r in b.l, ∀ (x : (m.bundle A).Cut) (y : (m.bundle B).Cut),
      r.backCut (A.tensor B) ((m.gT.mul A.gen B.gen).hom.push (x.tensor y)) =
      (r.backCut A x).tensor (r.backCut B y) := by
  filter_upwards [b.mulG A.gen B.gen] with r h x y
  unfold Return.backCut
  rw [r.exactG.sub_push]
  have ht := r.gT.sub_tensor r.exactG.rightExact x y
  change r.g.sub (x.tensor y) = _ at ht
  erw [ht, ← Mor.seq_push, ← Mor.seq_push, h, Sb.push_tensor]
  rfl

theorem backCut_boxPlus :
    ∀ᶠ r in b.l, ∀ (x : (m.bundle A).Cut) (y : (m.bundle B).Cut),
      r.backCut (A.tensor B) ((m.gT.mul A.gen B.gen).hom.push (x.boxPlus y)) =
      (r.backCut A x).boxPlus (r.backCut B y) := by
  filter_upwards [b.backCut_tensor A B, b.backCut_top A, b.backCut_top B] with r h hA hB x y
  unfold Sb.boxPlus
  rw [← Sb.tensor_top, ← Sb.top_tensor, Mor.push_sup, r.backCut_sup, h, h,
    hA, hB, Sb.tensor_top, Sb.top_tensor]

variable [Coherent R] [Coherent S]

theorem backCut_iInf :
    ∀ᶠ r in b.l, ∀ {ι : Sort*} (x : ι → (m.bundle A).Cut),
      r.backCut A (⨅ i, x i) = ⨅ i, r.backCut A (x i) := by
  filter_upwards [b.backCutHom A] with r hr ι x
  obtain ⟨f, _, h⟩ := hr
  rw [← h, RankHom.map_iInf]

theorem backCut_d :
    ∀ᶠ r in b.l, ∀ x, A.d (r.backCut A x) = (m.bundle A).d x := by
  filter_upwards [b.bundle_square A, b.isoC A.obj] with r h hr x
  unfold Return.backCut
  rw [← h]
  exact ((r.bundle (m.bundle A)).d_iso A hr.iso _).trans (r.strong.d _ x)

theorem backCut_clear :
    ∀ᶠ r in b.l, ∀ x, (A.Clear (r.backCut A x) ↔ (m.bundle A).Clear x) := by
  filter_upwards [b.backCut_d A] with r h x
  unfold Bundle.Clear
  rw [h]

end ReturnFilter
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
