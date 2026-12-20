module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.Finer
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.Complete
public import Mathlib.RingTheory.AdicCompletion.Basic

/-!
# Completeness for congruence filtrations
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Depth

variable {R : Type} [CommRing R]

def multiples (w : R) : AddSubgroup R := (ideal w).toAddSubgroup

lemma mem_multiples {w x : R} : x ∈ multiples w ↔ w ∣ x :=
  Ideal.mem_span_singleton

lemma complete_multiples (w : R) [IsAdicComplete (ideal w) R] :
    Complete (fun n => multiples (w^n)) 0 := by
  have d (n : ℕ) (_ : 0 ≤ n) : multiples (w^(n+1)) ≤ multiples (w^n) := fun _ h =>
    mem_multiples.mpr ((pow_dvd_pow w (Nat.le_succ n)).trans (mem_multiples.mp h))
  have e (a b : R) (n : ℕ) :
      a ≡ b [SMOD (ideal w)^n • (⊤ : Submodule R R)] ↔ a - b ∈ multiples (w^n) := by
    rw [SModEq.sub_mem, Ideal.smul_top_eq_map, ideal, Ideal.span_singleton_pow]
    rw [Algebra.algebraMap_self, Ideal.map_id]
    rfl
  refine ⟨d,fun x h => IsHausdorff.haus' x (fun n => (e ..).mpr (by
    simpa using h n (by omega))),fun x h => ?_⟩
  obtain ⟨a,ha⟩ := IsPrecomplete.prec' x (fun k =>
    SModEq.symm ((e ..).mpr (Complete.far d h (Nat.zero_le _) k)))
  exact ⟨a,fun n _ => (e ..).mp (ha n).symm⟩

variable {S : Scheme.{0}} (G : AGp S) (s : S.pt R)

lemma complete_U [IsLocalRing R] [S.IsSeparated]
    (w : R) [IsAdicComplete (ideal w) R] (hw : ¬ IsUnit w) :
    Complete (fun n => U G s (w^n)) 1 := by
  have mul := (complete_multiples w).mono (Nat.zero_le 1)
  have d (n : ℕ) (_ : 1 ≤ n) : U G s (w^(n+1)) ≤ U G s (w^n) :=
    U_mono (pow_dvd_pow w (Nat.le_succ _))
  let f := fun (i : ℕ+) => cut (w^i.val)
  have j : Joint f := fun a b h => sub_eq_zero.mp
    (mul.sep _ (fun n hn => mem_multiples.mpr (cut_eq_zero.mp (by
      rw [map_sub]; exact sub_eq_zero.mpr (h ⟨n,hn⟩)))))
  refine ⟨d,fun x h => j.agp (s := s) (fun _ => rfl) (fun i => ?_),fun x h => ?_⟩
  · rw [map_zero]; exact mem_U.mp (h i i.pos)
  · let D := fun (i : ℕ+) => R ⧸ ideal (w^i.val)
    let g (i : ℕ+) : R →+* D i := f i
    have (i : ℕ+) : IsLocalRing (D i) :=
      cut_local fun hu => hw (isUnit_of_dvd_unit (dvd_pow_self _ i.pos.ne') hu)
    have (i : ℕ+) : IsLocalHom (g i) := IsLocalHom.of_surjective _ (cut_surj _)
    let y (i : ℕ+) := G.map (g i) rfl (x i)
    have rel (m : ℕ) (i : ℕ+) (k : i.val ≤ m) :=
      (map_eq_iff (g i) (x := x m) (y := x i) rfl).mp (by
        rw [← sub_eq_zero, ← map_sub]
        exact mem_U.mp (Complete.far d h i.pos k))
    obtain ⟨a,ha⟩ := Joint.glue_agp (f := g) j (s := s) (fun _ => rfl) y
      (fun i => ((x i).val.support_map (g i)).trans (rel _ 1 i.pos).1)
      (fun z => by
        obtain ⟨b,hb⟩ := mul.lim (fun n => (x n).val.eval z) (fun n hn =>
          mem_multiples.mpr (cut_eq_zero.mp (by
            rw [map_sub]; exact sub_eq_zero.mpr ((rel _ ⟨n,hn⟩ (Nat.le_succ n)).2 z))))
        exact ⟨b,fun i => (Scheme.pt.eval_map (x i).val (g i) z).symm ▸
          (sub_eq_zero.mp (by
            rw [← map_sub]; exact cut_eq_zero.mpr (mem_multiples.mp (hb _ i.pos))))⟩)
    exact ⟨a,fun n hn => mem_U.mpr (by rw [map_sub]; exact sub_eq_zero.mpr (ha ⟨n,hn⟩))⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Depth
