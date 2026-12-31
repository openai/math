module

public import OAI.NumberTheory.Langlands.CubeGap
public import OAI.NumberTheory.Langlands.AbelBipro
public import OAI.NumberTheory.Langlands.AF.AbelCarries
public import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.Cube.Sign
import Mathlib.Algebra.Module.BigOperators

/-!
# Exactness at one Koszul layer
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Cube.Round

open scoped Ac

variable {n : ℕ} {C D : Ac} (X : Vtx n → C)
variable (e : ∀ s t, Edge s t → Mor (X s) (X t))

lemma sign_layer {k} (s : Layer n k) (t : Vtx n) :
    ∑ u : Layer n (k+1), @sign n s u * @sign n u t = 0 := by
  let p := fun u : Vtx n => level u = k+1
  have h : ∑ u : {u // ¬ p u}, @sign n s u * @sign n u t = 0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    have hn : ¬ Edge s.val u.val := fun h => u.2 (by unfold p; rw [h.level,s.2])
    rw [sign_zero hn, zero_mul]
  have g := Fintype.sum_subtype_add_sum_subtype p (fun u => @sign n s u * @sign n u t)
  rw [h, add_zero, sign_sign] at g
  exact g

section
variable {P Q R : C} (f : Mor P Q) (g : Mor Q R)
private theorem scale (a b : ℤ) :
    (a • f) ≫ₐ (b • g) = (a*b) • (f ≫ₐ g) :=
  (map_zsmul (Mor.postHom (b • g)) _ _).trans ((congrArg (a • ·)
    (map_zsmul (Mor.preHom f) _ _)).trans (mul_smul ..).symm)
end

def incoming (k) : Mor (bipro fun s : Layer n (k-1) => X s) (bipro fun s : Layer n k => X s) :=
  match k with
  | 0 => 0
  | k+1 => diff X e k

def Pair (k) :=
  incoming X e k ≫ₐ diff X e k = 0

theorem pair_zero : Pair X e 0 := Mor.zero_seq _ _

theorem diff_sq {k}
    (h : ∀ (s : Layer n k) (t : Layer n (k+2)),
      ∃ w, ∀ (u : Layer n (k+1)) (a : Edge s.val u.val) (b : Edge u.val t.val),
        e s u a ≫ₐ e u t b = w) :
    diff X e k ≫ₐ diff X e (k+1) = 0 := by
  apply bipro.ext
  intro t s
  obtain ⟨w, hw⟩ := h s t
  rw [bipro.entry_seq, bipro.entry_zero]
  have : (∑ u : Layer n (k+1), (@sign n s u * @sign n u t) • w) = 0 := by
    rw [← Finset.sum_smul, sign_layer, zero_smul]
  refine Eq.trans (Finset.sum_congr rfl fun u _ => ?_) this
  rw [entry_diff, entry_diff]
  by_cases a : Edge s.val u.val
  · by_cases b : Edge u.val t.val
    · rw [inc_edge a, inc_edge b, scale, hw]
    · rw [inc_zero b, Mor.seq_zero, sign_zero b, mul_zero, zero_smul]
  · rw [inc_zero a, Mor.zero_seq, sign_zero a, zero_mul, zero_smul]

variable (F : AF C D)

abbrev onEdges (s t) (h) := F.map (e s t h)

abbrev sh (k) := F.biproIso (fun s : Layer n k => X s)

theorem map_inc (s t) :
    F.map (inc s t (e s t)) = inc s t (onEdges X e F s t) := by
  by_cases a : Edge s t
  · rw [inc_edge a, inc_edge a]
    exact map_zsmul (F.mapHom _ _) _ _
  · rw [inc_zero a, inc_zero a, F.map_zero]

theorem carries_diff (k) :
    F.Carries (sh X F k) (sh X F (k+1)) (diff X e k)
      (diff (fun s => F (X s)) (onEdges X e F) k) := by
  unfold AF.Carries diff sh
  rw [F.biproIso_matrix]
  simp only [map_inc]

theorem carries_incoming (k) :
    F.Carries (sh X F (k-1)) (sh X F k) (incoming X e k)
      (incoming (fun s => F (X s)) (onEdges X e F) k) :=
  match k with
  | 0 => F.carries_zero ..
  | k+1 => carries_diff X e F k

variable {X e}

theorem Pair.map {k} (h : Pair X e k) :
    Pair (fun s => F (X s)) (onEdges X e F) k :=
  ((carries_incoming X e F k).seq (carries_diff X e F k)).of_eq (F.carries_zero ..) h

variable (X e)
section
variable [Abel C]

def Clear (k) :=
  demand X e (fun _ => ⊤) (fun _ => ⊥) k ≤ supply X e (fun _ => ⊤) (fun _ => ⊥) k

lemma clear_iff (k) :
    Clear X e k ↔ (diff X e k).ker ≤ (incoming X e k).range := by
  cases k <;> simp [Clear,demand,supply,layerCut,incoming,Sb.prodPi_top,Sb.prodPi_bot]

variable {X e}

theorem Pair.clear_iff_exact {k} (h : Pair X e k) :
    Clear X e k ↔ ExactA (incoming X e k) (diff X e k) := by
  rw [clear_iff, ExactA.iff_range]
  exact ⟨fun a => le_antisymm (Mor.range_le_ker_iff.mpr h) a, fun a => a.ge⟩

end

variable {X e}

theorem Pair.test [Abel D] {k} (h : Pair X e k) :
    Clear (fun s => F (X s)) (onEdges X e F) k ↔
      ExactA (F.map (incoming X e k)) (F.map (diff X e k)) := by
  rw [(h.map F).clear_iff_exact]
  have a := carries_incoming X e F k
  have b := carries_diff X e F k
  constructor
  · exact fun c => c.of_iso (sh X F _).symm (sh X F _).symm (sh X F _).symm a.inv_comm b.inv_comm
  · exact fun c => c.of_iso _ _ _ a.comm b.comm

end OAI.NumberTheory.Langlands.Cube.Round
