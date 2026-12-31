module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Pack
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Local.Locality
public import Mathlib.Order.Filter.AtTopBot.Basic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Fresh
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Width and freshness
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Pack

open Filter

/-- Filter of large fresh packets. -/
def outward : Filter Pack where
  sets := {s | ∃ t : Set Wire, Local t ∧ ∃ a, ∀ p : Pack, a ≤ p.size → p.wire ∉ t → p ∈ s}
  univ_sets := ⟨∅,.empty,0,by simp⟩
  sets_of_superset := by
    rintro _ _ ⟨t,h,a,g⟩ i
    exact ⟨t,h,a,fun p ap d => i (g p ap d)⟩
  inter_sets := by
    rintro _ _ ⟨t,h,a,g⟩ ⟨u,k,b,g'⟩
    exact ⟨_,h.union k,max a b, fun p hp d =>
      ⟨g p ((le_max_left _ _).trans hp) (fun i => d (.inl i)),
        g' p ((le_max_right _ _).trans hp) (fun i => d (.inr i))⟩⟩

instance : outward.NeBot := by
  refine ⟨fun e => ?_⟩
  obtain ⟨t,h,a,g⟩ := show ∅ ∈ outward from e.symm ▸ mem_bot
  obtain ⟨n, hn⟩ := exists_nat_gt a
  obtain ⟨⟨_,x⟩,rfl,d⟩ := h.exists_notMem (.inl (n+1))
  exact g ⟨n+1,x⟩ (hn.le.trans (Nat.cast_le.mpr n.le_succ)) d

lemma size_outward : Tendsto size outward atTop :=
  tendsto_atTop.2 fun _ => ⟨∅,.empty,_, fun _ h _ => h⟩

lemma fresh_outward {t} (h : Local t) : ∀ᶠ p in outward, p.wire ∉ t :=
  ⟨t,h,0,fun _ _ d => d⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Pack
