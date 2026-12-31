module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Arena.Backwind
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.Length.LengthBipro
import Mathlib.Tactic.Linarith

/-!
# Charging for drift
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream

open Filter
open scoped Ac Topology

variable {I : Type*}

/-- A rate, acting on yearly numbers. -/
structure Wind (I : Type*) where
  f : Filter I
  scale : I → ℝ
  nn (i) : 0 ≤ scale i

namespace Wind

def Dies (r : Wind I) (x : I → ℝ) :=
  Tendsto (fun i => r.scale i * x i) r.f (𝓝 0)

variable {r : Wind I} {x y : I → ℝ}

lemma Dies.add (h : r.Dies x) (j : r.Dies y) :
    r.Dies fun i => x i + y i := by
  unfold Dies at *
  simpa only [mul_add,add_zero] using h.add j

lemma Dies.mono (h : r.Dies y) (nn : ∀ i, 0 ≤ x i)
    (le : ∀ᶠ i in r.f, x i ≤ y i) :
    r.Dies x :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun i => mul_nonneg (r.nn i) (nn i))
    (le.mono fun i => (mul_le_mul_of_nonneg_left · (r.nn i)))

lemma dies_sum {α : Type*} [Fintype α] {z : α → I → ℝ}
    (h : ∀ j, r.Dies (z j)) :
    r.Dies fun i => ∑ j, z j i := by
  unfold Dies at *
  simp only [Finset.mul_sum]
  simpa using tendsto_finsetSum Finset.univ (fun j _ => h j)

end Wind


namespace Arena
open Cube hiding gap

variable {n : ℕ}

section
variable {C : Ac} [Abel C] [Measured C]

lemma lens {X : C} (S T : Sb X) :
    len C (S.defect T) = gap S T :=
  defect_length _ _ _

lemma dgap {X Y : C} (u : Mor X Y) (s s' : Sb X) (t t' : Sb Y) :
    |gap (u.push s) t - gap (u.push s') t'| ≤ dist s s' + dist t t' := by
  have a (s s' t t') :
      gap (u.push s) t - gap (u.push s') t' ≤ dist s s' + dist t t' := by
    have d : gap (u.push s) (u.push s') ≤ dist s s' :=
      (u.gap_push ..).trans (gap_le_rdist ..)
    have e : gap t' t ≤ dist t t' := by rw [dist_comm]; exact gap_le_rdist ..
    linarith only [d, e, gap_triangle (u.push s) (u.push s') t,
      gap_triangle (u.push s') t' t]
  rw [abs_sub_le_iff]
  exact ⟨a ..,by rw [dist_comm s,dist_comm t]; exact a ..⟩

lemma layers (X : Vtx n → C) (S T : ∀ v, Sb (X v)) (l) :
    dist (layerCut X S l) (layerCut X T l) =
      ∑ v : Layer n l, dist (S v) (T v) := by
  simp only [layerCut,Sb.dist_eq, Length.sbDist, ← Sb.prodPi_sup,
    ← Sb.prodPi_inf,Length.sb_prodPi, Finset.sum_sub_distrib]

end


lemma shift (a b : Runway → ℝ) :
    shortage a ≤ shortage b +
      (|a .mid - b .mid| + |a .source - b .source| + |a .target - b .target|) := by
  apply max_le
  · exact add_nonneg (le_max_left ..) (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
  · refine le_trans ?_ (add_le_add (le_max_right ..) le_rfl)
    linarith only [le_abs_self (a .mid - b .mid), neg_le_abs (a .source - b .source),
      neg_le_abs (a .target - b .target)]

variable {C : I → Ac} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
variable {r : Wind I}

theorem drift (x : ∀ i, Arena (C i) n)
    (u : ∀ i v w, Edge v w → Mor ((x i).obj v) ((x i).obj w))
    (H L J : ∀ i v, Sb ((x i).obj v))
    (k : ℕ)
    (high : ∀ v, Ringed k v → r.Dies (fun i => dist ((x i).hi v) (H i v)))
    (low : ∀ v, Ringed k v → r.Dies (fun i => dist ((x i).lo v) (L i v)))
    (ideal : ∀ v, Ringed k v → r.Dies (fun i => gap (J i v) ((x i).lo v)))
    (edge : ∀ᶠ i in r.f, ∀ v w (g : Edge v w) z, u i v w g z - (x i).edge v w g z ∈ J i w)
    (h : r.Dies (fun i =>
      ({ x i with edge := u i, hi := H i, lo := L i } : Arena ..).cost (len _) k)) :
    r.Dies (fun i => (x i).cost (len _) k) := by
  let y i := { x i with edge := u i }
  let z i := { y i with hi := H i, lo := L i }
  have err (t : Runway) : r.Dies (fun i => |len _ ((y i).gauge k t) - len _ ((z i).gauge k t)|) := by
    refine ((Wind.dies_sum fun v => high _ (t.src_near k v)).add
      (Wind.dies_sum fun v => low _ (t.tgt_near k v))).mono
        (fun i => abs_nonneg _) (.of_forall fun i => ?_)
    rw [← layers,← layers,gauge,gauge,lens,lens]
    exact dgap _ _ _ _ _
  have mid : r.Dies (fun i => (y i).cost (len _) k) :=
    (h.add (((err .mid).add (err .source)).add (err .target))).mono
      (fun _ => cost_nonneg ..) (.of_forall fun _ => shift ..)
  refine ((mid.add (Wind.dies_sum (fun v => ideal _ (Runway.mid.tgt_near k v)))).add
    (Wind.dies_sum (fun v => ideal _ (Runway.target.tgt_near k v)))).mono
      (fun _ => cost_nonneg ..) (edge.mono fun i a => ?_)
  simpa only [lens] using! backwind (len _) (x i) (u i) (J i) a k

end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream
