module

public import OAI.NumberTheory.BSD.C04.Face.Cap
public import OAI.NumberTheory.BSD.C04.WallExp
import OAI.NumberTheory.BSD.C04.Herm.Basic

/-!
# Effective widths

Algebraic API. In particular the effective width is unchanged on every
nontransverse ray (in particular by paying the listed walls).
-/

public section

namespace OAI.NumberTheory.BSD.Face

open Matrix

variable {ι κ R K : Type*}

section
variable [Zero R] [LE R] [Field K] [CharZero K] [StarRing K]
  (F : Face ι R)

section
variable [Finite ι]

@[simp] lemma eff_zero : F.eff (0 : Herm ι K) = 0 := Herm.push_zero _

lemma eff_add (A B : Herm ι K) : F.eff (A+B) = F.eff A + F.eff B := Herm.push_add ..

lemma eff_neg (A : Herm ι K) : F.eff (-A) = - F.eff A := Herm.push_neg ..

lemma eff_sub (A B : Herm ι K) : F.eff (A-B) = F.eff A - F.eff B := Herm.push_sub ..

lemma eff_sum (s : Finset κ) (A : κ → Herm ι K) :
    F.eff (∑ i ∈ s, A i) = ∑ i ∈ s, F.eff (A i) := Herm.push_sum ..

lemma eff_smul {S : Type*} [Semiring S] [Star S] [TrivialStar S] [Module S K] [StarModule S K]
    [SMulCommClass S K K] [IsScalarTower S K K] (s : S) (A : Herm ι K) :
    F.eff (s • A) = s • F.eff A := Herm.push_smul ..

lemma cast_eff (L : Type*) [Field L] [CharZero L] [StarRing L]
    [Algebra K L] [StarModule K L] (A : Herm ι K) :
    (F.eff A).cast L = F.eff (A.cast L) := by
  rw [eff, Herm.cast_push, tangent_map, eff]


lemma eff_surjective : Function.Surjective (F.eff (K := K)) := by
  let := Fintype.ofFinite ι
  obtain ⟨S,hS⟩ := exists_section (F.isTangent_tangent K).indep
  exact fun A => ⟨A.push S, by rw [eff, Herm.push_push, hS, Herm.push_one]⟩

variable {F} {G : Face ι R}

lemma eff_factor (h : F.support ⊆ G.support) :
    ∃ U : Matrix (Fin G.dim) (Fin F.dim) K, LinearIndependent K U.row ∧
      ∀ A, G.eff A = (F.eff A).push U := by
  let := Fintype.ofFinite ι
  obtain ⟨U,hu,he⟩ := (F.isTangent_tangent K).factor_mono (G.isTangent_tangent K) h
  exact ⟨U,hu,fun _ => by rw [eff, eff, Herm.push_push, he]⟩

lemma eff_eq_mono (h : F.support ⊆ G.support) {A B : Herm ι K} (he : F.eff A = F.eff B) :
    G.eff A = G.eff B := by
  obtain ⟨_,_,hf⟩ := eff_factor (K := K) h
  rw [hf, hf B, he]

lemma IsTangent.eff_eq_iff [Finite κ] {T : Matrix κ ι K} (h : F.IsTangent T)
    {A B : Herm ι K} :
    F.eff A = F.eff B ↔ A.push T = B.push T := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [eff, eff]
  constructor
  · obtain ⟨_,_,he⟩ := (F.isTangent_tangent K).factor h
    intro ha
    rw [← he, ← Herm.push_push, ← Herm.push_push, ha]
  · obtain ⟨_,_,he⟩ := h.factor (F.isTangent_tangent K)
    intro ha
    rw [← he, ← Herm.push_push, ← Herm.push_push, ha]

lemma pd_congr [PartialOrder K] {A B : Herm ι K} (h : F.eff A = F.eff B) :
    F.PD A ↔ F.PD B := by rw [PD, h, PD]

lemma eff_outer_zero {v : ι → K} (hv : v ∈ F.normal K) :
    F.eff (Herm.outer v) = 0 := by
  let := Fintype.ofFinite ι
  rw [eff, Herm.push_outer, ((F.isTangent_tangent K).mulVec_eq_zero v).mpr hv, Herm.outer_zero]

lemma eff_sq_zero {c : Col ι} (hc : ¬ F.Transverse c) :
    F.eff (c.sq K) = 0 := by
  let := Fintype.ofFinite ι
  exact eff_outer_zero ((F.col_mem_normal c).mpr (not_not.mp hc))

lemma eff_wall_zero {w} (hw : ¬ F.Free w) : F.eff (w.sq K) = 0 := by
  rw [← Wall.sq_col]
  exact eff_sq_zero hw

lemma eff_support {w} (hw : w ∈ F.support) : F.eff (w.sq K) = 0 :=
  eff_wall_zero (fun hn => hn.notMem hw)

end

lemma eff_outer [Fintype ι] (v : ι → K) :
    F.eff (Herm.outer v) = Herm.outer (F.tangent K *ᵥ v) :=
  Herm.push_outer ..

end

lemma bot_eff_injective [Finite ι] [Zero R] [PartialOrder R]
    [Field K] [CharZero K] [StarRing K] :
    Function.Injective ((⊥ : Face ι R).eff (K := K)) := by
  classical
  intro A B h
  simpa only [Herm.push_one] using (isTangent_bot K).eff_eq_iff.mp h

section
variable [Field R] [StarRing R] [LinearOrder R] [IsStrictOrderedRing R]

section
variable [Finite ι] {F : Face ι R}

lemma val_congr {A B : Herm ι R} (h : F.eff A = F.eff B) : F.val A = F.val B := by
  rw [val, h, val]

lemma cap_congr {A B : Herm ι R} (h : F.eff A = F.eff B) : F.cap A = F.cap B := by
  rw [cap, h, cap]

end

variable [TrivialStar R]

omit [IsStrictOrderedRing R] in
lemma cost_eq_weight (F : Face ι R) :
    F.cost = WallExp.weight F.thick := rfl

variable [Finite ι]

omit [IsStrictOrderedRing R] in
lemma cost_nonneg [StarOrderedRing R] (F : Face ι R) : 0 ≤ F.cost := by
  rw [cost_eq_weight]
  exact WallExp.weight_nonneg F.nonneg

lemma eff_weight_zero {F : Face ι R} {x : WallExp ι R}
    (hx : ∀ w ∈ x.support, ¬ F.Free w) :
    F.eff (WallExp.weight x) = 0 := by
  change F.eff (∑ w ∈ x.support, x w • w.sq R) = 0
  rw [eff_sum]
  exact Finset.sum_eq_zero fun w hw => by rw [eff_smul, eff_wall_zero (hx w hw), smul_zero]

lemma eff_cost_of_subset {F G : Face ι R} (h : F.support ⊆ G.support) : G.eff F.cost = 0 :=
  eff_weight_zero (x := F.thick) fun _ hw hn => hn.notMem (h hw)

@[simp] lemma eff_cost (F : Face ι R) : F.eff F.cost = 0 := eff_cost_of_subset le_rfl

variable (F : Face ι R) (A : Herm ι R)

lemma eff_add_cost : F.eff (A + F.cost) = F.eff A := by
  rw [eff_add, eff_cost, _root_.add_zero]

lemma pd_add_cost : F.PD (A + F.cost) ↔ F.PD A :=
  pd_congr (F.eff_add_cost A)

lemma val_add_cost : F.val (A + F.cost) = F.val A :=
  val_congr (F.eff_add_cost A)

lemma cap_add_cost : F.cap (A + F.cost) = F.cap A :=
  cap_congr (F.eff_add_cost A)


lemma eff_sub_cost : F.eff (A - F.cost) = F.eff A := by
  rw [eff_sub, eff_cost, sub_zero]

lemma pd_sub_cost : F.PD (A - F.cost) ↔ F.PD A :=
  pd_congr (F.eff_sub_cost A)

lemma val_sub_cost : F.val (A - F.cost) = F.val A :=
  val_congr (F.eff_sub_cost A)

lemma cap_sub_cost : F.cap (A - F.cost) = F.cap A :=
  cap_congr (F.eff_sub_cost A)

end

end OAI.NumberTheory.BSD.Face
