module

public import OAI.NumberTheory.Langlands.Cube.Round
public import OAI.NumberTheory.Langlands.ULPlan.Eventually
import OAI.NumberTheory.Langlands.AF.SubVia

/-!
# Cube KS clear gap through samples

No complex assumption for the gap predicate is needed here.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Cube.Round

open Filter

section

variable {C D : Ac} [Abel C] [Abel D] {n : ℕ} {F : AF C D}

private theorem clear_mapped
    (X : Vtx n → C) (e : ∀ s t, Edge s t → Mor (X s) (X t)) (k)
    (h : F.Exact) :
    Clear (fun s => F (X s)) (onEdges X e F) k ↔
      F.sub (diff X e k).ker ≤ F.sub (incoming X e k).range := by
  rw [clear_iff, ← (carries_diff X e F k).subVia_ker h,
    ← (carries_incoming X e F k).subVia_range h]
  exact (sh X F k).sub.le_iff_le

open scoped Ac

theorem clear_equiv {X Y : Vtx n → C}
    {e : ∀ s t, Edge s t → Mor (X s) (X t)} {f : ∀ s t, Edge s t → Mor (Y s) (Y t)}
    {k} (i : ∀ s, IsoA (X s) (Y s))
    (h : ∀ s t g, e s t g ≫ₐ (i t).hom = (i s).hom ≫ₐ f s t g) :
    Clear X e k ↔ Clear Y f k := by
  let j k := bipro.iso (fun s : Layer n k => i s)
  have u k : (AF.id C).Carries (j k) (j (k+1)) (diff X e k) (diff Y f k) := by
    change diff X e k ≫ₐ bipro.map (fun t => (i t).hom) =
      bipro.map (fun s : Layer n k => (i s).hom) ≫ₐ _
    apply bipro.ext
    intro t s
    rw [bipro.entry_seq_map, bipro.entry_map_seq, entry_diff, entry_diff]
    unfold inc
    split
    · change (i t).hom.postHom (_ • _) = (i s).hom.preHom (_ • _)
      rw [map_zsmul, map_zsmul]
      exact congrArg (_ • ·) (h ..)
    · simp
  have v k : (AF.id C).Carries (j (k-1)) (j k) (incoming X e k) (incoming Y f k) := by
    cases k
    · simp [incoming, AF.Carries]
      exact Mor.zero_seq _ _
    · exact u _
  rw [clear_iff, clear_iff, ← (u _).subVia_ker (.id C), ← (v _).subVia_range (.id C)]
  exact ((AF.Faithful.id C).subVia_le_iff _).symm

theorem clear_map_iff (h : F.Exact) (hf : F.Faithful)
    (X : Vtx n → C) (e : ∀ s t, Edge s t → Mor (X s) (X t)) (k) :
    Clear (fun s => F (X s)) (onEdges X e F) k ↔ Clear X e k := by
  rw [clear_mapped _ _ _ h, hf.sub_le_sub, clear_iff]

theorem clear_across {X : Vtx n → C} {Y : Vtx n → D}
    {e : ∀ s t, Edge s t → Mor (X s) (X t)} {f : ∀ s t, Edge s t → Mor (Y s) (Y t)}
    {k} (h : F.Exact) (hf : F.Faithful)
    (i : ∀ s, IsoA (F (X s)) (Y s))
    (comm : ∀ s t g, F.map (e s t g) ≫ₐ (i t).hom = (i s).hom ≫ₐ f s t g) :
    Clear X e k ↔ Clear Y f k :=
  (clear_map_iff h hf X e k).symm.trans (clear_equiv i comm)

end

universe u v
variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}}
  [∀ i, Abel (C i)] [Serre.Available.{max u v}] {P : ULPlan U C}

theorem Clear.of_aggregate {n} (X : Vtx n → P.cat)
    (e : ∀ s t, Edge s t → ∀ i, Mor ((X s).rep i) ((X t).rep i)) (k)
    (h : ∀ᶠ i in U.f, Clear (fun s => (X s).rep i) (fun s t g => e s t g i) k) :
    Clear X (fun s t g => P.map (X s) (X t) (e s t g)) k := by
  let Y s := P.repr (X s)
  let f (s t) (g) : Mor (Y s) (Y t) := P.raw (X s) (X t) (e s t g)
  apply (clear_mapped Y f k P.q_exact).mpr
  rw [← P.sub_eval, ← P.sub_eval]
  apply P.sub_mono_ae
  exact h.mono fun i hi => (clear_mapped Y f k (P.eval_exact i)).mp hi

end OAI.NumberTheory.Langlands.Cube.Round
