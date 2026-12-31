module

public import OAI.NumberTheory.Langlands.Fock.Reel
public import OAI.NumberTheory.Langlands.Stock.Wired
public import OAI.NumberTheory.Langlands.TriAc
import OAI.NumberTheory.Langlands.BiproSum
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.Length.LengthBipro

/-!
# Bounded reading on left reel
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open CategoryTheory

open scoped Ac
open Fock

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} (W : Stock K S) [W.Sound]
  {D : TriCat.{0}} {f : D → ℝ} (F : AF W.wired D.ac)
  {e : W.wired} {b : ℝ}

private lemma force {x y b : ℝ} (h : ∀ n : ℕ, |n*x - n*y| ≤ b) : x = y := by
  by_contra q
  obtain ⟨n,p⟩ := exists_nat_gt (b / |x-y|)
  apply not_le_of_gt ((div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr q))).mp p)
  simpa only [← mul_sub, abs_mul, Nat.abs_cast] using h n

private lemma linear (g : IsCharge f) (one : len _ e = 1)
    (c : ∀ X, |f (D.unpack (F X))| ≤ b * len _ X)
    (X) :
    f (D.unpack (F X)) = len _ X * f (D.unpack (F e)) := by
  let w Y := f (D.unpack (F Y))
  have add {ι : Type} [Fintype ι] (Y : ι → W.wired) : w (bipro Y) = ∑ i, w (Y i) :=
    g.biproData (F.mapBipro (biproData Y))
  change w X = len _ X * w e
  apply force (b := |b| + |w e|)
  intro n
  let r := n * len _ X
  let m := ⌊r⌋₊
  have r0 : 0 ≤ r := mul_nonneg (by positivity) ((len _).nonneg _)
  have d : 0 ≤ r - m := sub_nonneg.mpr (Nat.floor_le r0)
  have d' : r - m ≤ 1 := sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one r).le
  obtain ⟨Y,Yl⟩ := W.avail_wired _ d
  let Z : Option (Fin m) → W.wired := fun i => i.elim Y (fun _ => e)
  have eqn : n * w X = w Y + m * w e := by

    have len_eq : len _ (bipro (fun _ : Fin n => X)) = len _ (bipro Z) := by
      simp [Length.apply_bipro,Fintype.sum_option,Z,Yl,one,r]
    obtain ⟨j⟩ := W.rich_wired len_eq
    have t : w _ = w _ := g.iso (F.iso j).untri
    rw [add,add,Fintype.sum_option] at t
    simpa [Z] using t
  rw [eqn, ← mul_assoc]
  change |w Y + m * w e - r * w e| ≤ _
  rw [add_sub_assoc,← sub_mul]
  apply (abs_add_le ..).trans (add_le_add ((c Y).trans ?_) ?_)
  · rw [Yl]
    exact (mul_le_mul (le_abs_self b) d' d (abs_nonneg _)).trans_eq (mul_one _)
  · rw [abs_mul,abs_sub_comm,abs_of_nonneg d]
    exact (mul_le_mul_of_nonneg_right d' (abs_nonneg _)).trans_eq (one_mul _)


lemma legible {Λ : Type} (A : Λ → Reel W.wired D) (P : Price D)
    (pj : ∀ i, (A i).Projects P (len _)) (g : IsCharge f) (b0 : 0 ≤ b)
    (c : ∀ X, |f X| ≤ b * P.mass X)
    (one : len _ e = 1)
    (unit : ∀ i X, f (A i e X) = f X) :
    GoodReading (len _) A P f b := by
  refine ⟨b0,g,c,fun i Y X => ?_⟩
  let F : AF W.wired D.ac := {
    obj y := D.pack (A i y X)
    map t := D.packMor ((A i).map t (𝟙 X))
    map_aid y := (A i).map_id y X
    map_seq t t' := by
      have h := (A i).map_comp t t' (𝟙 X) (𝟙 X)
      rw [Category.id_comp] at h
      exact h
    map_add t t' := (A i).add_map t t' (𝟙 X) }
  exact (linear W F (b := b * P.mass X) g one (fun y =>
    (c (A i y X)).trans_eq (by rw [(pj i).mass]; ring)) Y).trans
      (congrArg _ (unit i X))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
