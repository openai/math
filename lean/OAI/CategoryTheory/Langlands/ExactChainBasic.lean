module

public import OAI.CategoryTheory.Langlands.ExactChain
public import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Comparing exactness tests
-/

public section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] {X Y : ℕ → C}
variable {d : ∀ i, Mor (X i) (X (i + 1))} {e : ∀ i, Mor (Y i) (Y (i + 1))}

namespace ExactMod

variable {U : ∀ i, Sb (X i)} {V : ∀ i, Sb (Y i)}

lemma iff (d : ∀ i, Mor (X i) (X (i + 1))) (U : ∀ i, Sb (X i)) :
    ExactMod d U ↔
      (d 0).pull (U 1) = U 0 ∧
      ∀ i, (d (i + 1)).pull (U (i + 2)) = (d i).range ⊔ U (i + 1) :=
  ⟨fun h ↦ ⟨h.zero, h.succ⟩, fun h ↦ ⟨h.1, h.2⟩⟩

lemma le_pull (h : ExactMod d U) (i : ℕ) : U i ≤ (d i).pull (U (i + 1)) := by
  cases i with
  | zero => exact h.zero.ge
  | succ i => exact (h.succ i).symm ▸ le_sup_right

@[simp] lemma bot_iff : ExactMod d (fun _ ↦ ⊥) ↔ ExactChain d := by
  rw [iff]
  simp only [Mor.pull_bot, sup_bot_eq, ← Mor.monic_iff_ker]
  exact ⟨fun h ↦ ⟨h.1, fun i ↦ ExactA.iff_range.mpr (h.2 i).symm⟩,
    fun h ↦ ⟨h.monic, fun i ↦ (h.exact i).range.symm⟩⟩

/-- Change of presentation by quotient maps at each term. -/
lemma epi_iff (q : ∀ i, Mor (X i) (Y i)) (epi : ∀ i, (q i).Epic)
    (pull : ∀ i, (q i).pull (V i) = U i)
    (comm : ∀ i, d i ≫ₐ q (i + 1) = q i ≫ₐ e i) :
    ExactMod d U ↔ ExactMod e V := by
  have image (i : ℕ) : (q (i + 1)).push (d i).range = (e i).range := by
    rw [← Mor.range_seq, comm, Mor.range_seq, (epi _).range, Mor.push_top]
  have square (i : ℕ) : (q i).pull ((e i).pull (V (i + 1))) = (d i).pull (U (i + 1)) := by
    rw [← Mor.seq_pull, ← comm, Mor.seq_pull, pull]
  rw [iff, iff]
  refine and_congr ?_ (forall_congr' fun i ↦ ?_)
  · rw [← (epi 0).pull_injective.eq_iff (a := (e 0).pull _), square, pull]
  · rw [← (epi _).pull_injective.eq_iff (a := (e _).pull _), square, ← image,
      Mor.pull_sup_push, pull]

lemma quotient_iff (q : ∀ i, Mor (X i) (Y i)) (epi : ∀ i, (q i).Epic)
    (ker : ∀ i, (q i).ker = U i)
    (comm : ∀ i, d i ≫ₐ q (i + 1) = q i ≫ₐ e i) :
    ExactMod d U ↔ ExactChain e := by
  rw [← bot_iff]
  exact epi_iff q epi (by simp [ker]) comm

variable {D : Ac} [Abel D] {F : AF C D}

lemma map_iff' (hf : F.Exact) :
    ExactMod (fun i => F.map (d i)) (fun i => F.sub (U i)) ↔
      F.sub ((d 0).pull (U 1)) = F.sub (U 0) ∧
      ∀ i, F.sub ((d (i + 1)).pull (U (i + 2))) = F.sub ((d i).range ⊔ U (i + 1)) := by
  simp only [iff, hf.sub_pull, hf.sub_sup, hf.sub_range]

lemma map (h : ExactMod d U) (hf : F.Exact) :
    ExactMod (fun i => F.map (d i)) (fun i => F.sub (U i)) := by
  rw [map_iff' hf]
  simp [h.zero, h.succ]

lemma map_iff (hf : F.Exact) (h : F.Faithful) :
    ExactMod (fun i => F.map (d i)) (fun i => F.sub (U i)) ↔ ExactMod d U := by
  rw [map_iff' hf]
  simp only [h.sub_inj, iff]

end ExactMod

namespace ExactChain

variable {D : Ac} [Abel D] {F : AF C D}

lemma map (h : ExactChain d) (hf : F.Exact) : ExactChain (fun i => F.map (d i)) :=
  ⟨hf.map_monic h.monic, fun i ↦ hf.map_exact (h.exact i)⟩

lemma of_map (hf : F.Faithful) (h : ExactChain (fun i => F.map (d i))) :
    ExactChain d :=
  ⟨hf.of_map_monic h.monic, fun i ↦ hf.of_map_exact (h.exact i)⟩

lemma iso_iff (q : ∀ i, IsoA (X i) (Y i))
    (comm : ∀ i, d i ≫ₐ (q (i + 1)).hom = (q i).hom ≫ₐ e i) :
    ExactChain d ↔ ExactChain e :=
  ExactMod.bot_iff.symm.trans (ExactMod.quotient_iff _ (fun i ↦ (q i).hom_epic)
    (fun i ↦ (q i).hom_monic.ker) comm)

lemma of_short {f : ∀ i, Mor (Y i) (X i)} {g : ∀ i, Mor (X i) (Y (i + 1))}
    (hz : IsZeroA (Y 0))
    (h : ∀ i, ShortExactA (f i) (g i))
    (hd : ∀ i, g i ≫ₐ f (i + 1) = d i) :
    ExactChain d := by
  constructor
  · rw [← hd]
    exact ((h 0).exact.monic_iff.mpr (hz.eq_from _)).seq (h 1).monic
  · intro i
    rw [← hd, ← hd, ExactA.epi_seq (h i).epic, ExactA.seq_mono (h _).monic]
    exact (h _).exact

/-- In an exact chain, the tests on a subobject are equivalent to those on the quotient. -/
lemma exactOn_iff (h : ExactChain d) (U : ∀ i, Sb (X i)) :
    ExactOn d U ↔ ExactMod d U := by
  constructor
  · intro e
    have pull (i : ℕ) : (d i).pull (U (i + 1)) = (d i).ker ⊔ U i := by
      rw [sup_comm, ← Mor.pull_push, ← e.succ, ← (h.exact i).range,
        Mor.pull_inf, Mor.pull_range, top_inf_eq]
    exact ⟨by rw [pull, h.monic.ker, bot_sup_eq],
      fun i ↦ by rw [pull, (h.exact i).range]⟩
  · intro e
    refine ⟨by rw [h.monic.ker, bot_inf_eq], fun i ↦ ?_⟩
    rw [← (h.exact i).range, inf_comm, ← Mor.push_pull]
    cases i with
    | zero => rw [e.zero]
    | succ i =>
      rw [e.succ, Mor.push_sup, (h.exact i).range, Mor.push_ker, bot_sup_eq]

end ExactChain
end OAI.CategoryTheory.Langlands
