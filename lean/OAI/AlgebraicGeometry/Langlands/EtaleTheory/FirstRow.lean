module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.VanCompose
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Ladder
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Edge
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal.StrictPoint

/-! # First row from Leray -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Site Function NumberTheory.Langlands.AG Space IsLocalRing

private lemma iff {U V : Type 1} {f : U → V} (h : Bijective f) :
    Subsingleton U ↔ Subsingleton V :=
  ⟨fun _ => h.2.subsingleton, fun _ => h.1.subsingleton⟩

section
variable {S : Site} {X : Spc} {ℓ : ℕ}
  {row : ℕ → ℕ → Adic ℓ S X} {total : ℕ → Adic ℓ S X}
  (t : Adic.Ladder row total) (p : S.Pt X)

private lemma node (n : ℕ)
    (h : ∀ i, ∀ j < n, Subsingleton (((row i j).obj 0).pt p)) (i) :
    Subsingleton (((t.node i n).obj 0).pt p) ↔
    Subsingleton (((row i n).obj 0).pt p) := by
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    have l j (hj : j < n) :=
      (ih j hj (fun a b v => h a b (v.trans hj)) (i+1)).mpr (h _ _ hj)
    refine (iff (f := (((t.rung i).enter n).app 0).pt p) ?_).symm
    cases n with
    | zero => exact (t.rung i).bijective 0 p
    | succ n =>
      refine ⟨?_, fun x => ((t.rung i).exact_B n 0 p x).mp ((l n (by omega)).allEq ..)⟩
      cases n with
      | zero => exact (t.rung i).injective 0 p
      | succ n =>
        apply (injective_iff_map_eq_zero _).mpr
        intro x hx
        obtain ⟨y,rfl⟩ := ((t.rung i).exact_A n 0 p x).mp hx
        rw [(l n (by omega)).allEq y 0,map_zero]

end

public theorem firstRow [Concrete] : FirstRow where
  iff {X Y R} _ _ _ f g A n h := by
    let T : Adic 0 etale X :=
      { obj := fun _ => A
        step := fun _ => A.id
        killed := by intro j p x; simp }
    obtain ⟨t⟩ := T.exists_ladder f g
    let K := AlgebraicClosure (ResidueField R)
    let z := (algebraMap (ResidueField R) K).comp (residue R)
    let p : etale.Pt (spec R) := ⟨.of K, sp z⟩
    have s : p.Split := StrictLocal.split_point z
    obtain ⟨_,b⟩ := t.start n
    refine (iff (A.split_edge_at (f ≫ g) p s n)).trans ?_
    refine (iff (b 0 p)).trans ((node t p n ?_ 0).trans ?_)
    · intro i j l
      exact (iff ((A.image f i).split_edge_at g p s j)).mp (h i j l)
    · exact (iff ((A.image f 0).split_edge_at g p s n)).symm

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
