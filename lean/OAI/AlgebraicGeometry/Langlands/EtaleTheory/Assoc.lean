module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.AW

/-! # Associativity of Alexander–Whitney -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

namespace Cx

variable {A B C D E F : Cx}

def Assoc (ab : Pair A B D) (dc : Pair D C F)
    (bc : Pair B C E) (ae : Pair A E F) : Prop :=
  ∀ ⦃a b c d e f : ℕ⦄ (i : a+b=d) (j : d+c=f) (k : b+c=e) (l : a+e=f) x y z,
    dc.cup j (ab.cup i x y) z = ae.cup l x (bc.cup k y z)

lemma Assoc.H {ab : Pair A B D} {dc : Pair D C F}
    {bc : Pair B C E} {ae : Pair A E F} (h : Assoc ab dc bc ae)
    ⦃a b c d e f : ℕ⦄ (i : a+b=d) (j : d+c=f) (k : b+c=e) (l : a+e=f) (x y z) :
    dc.H j (ab.H i x y) z = ae.H l x (bc.H k y z) := by
  induction x using Cx.induction
  induction y using Cx.induction
  induction z using Cx.induction
  simp only [Pair.H_cls]
  exact F.cls_congr (h i j k l _ _ _)

def Pair.act (p : Pair A B C) (x : A.X 0) (hx : A.d 0 x = 0) : B.Hom C where
  f i := p.cup (Nat.zero_add i) x
  comm i y := by rw [Pair.d_cup, hx]; simp

lemma Pair.act_H (p : Pair A B C) (x) (hx) (i) (y) :
    (p.act x hx).H i y = p.H (Nat.zero_add i) (A.cls x hx) y := by
  induction y using Cx.induction
  rfl

end Cx

namespace Bix

variable {A B C D E F : Bix}

lemma total_assoc (ab : Pair A B D) (dc : Pair D C F)
    (bc : Pair B C E) (ae : Pair A E F)
    (h : ∀ {a b c d e f : ℕ} (i : a+b=d) (j : d+c=f) (k : b+c=e) (l : a+e=f),
      Cx.Assoc (ab.col i) (dc.col j) (bc.col k) (ae.col l)) :
    Cx.Assoc ab.total dc.total bc.total ae.total := by
  intro _ _ _ _ _ _ i j k l x y z
  induction x using Bix.induction with
  | add _ _ hx hy => simp [hx, hy]
  | single a a' _ _ =>
    induction y using Bix.induction with
    | add _ _ hx hy => simp [hx, hy]
    | single b b' _ _ =>
      induction z using Bix.induction with
      | add _ _ hx hy => simp [hx, hy]
      | single c c' _ _ =>
        rw [ab.total_single _ _ _ rfl rfl, bc.total_single _ _ _ rfl rfl,
          map_zsmul, AddMonoidHom.zsmul_apply, map_zsmul,
          dc.total_single _ _ _ (Nat.add_assoc a b c) (Nat.add_assoc a' b' c'),
          ae.total_single _ _ _ rfl rfl,
          h rfl (Nat.add_assoc a b c) rfl rfl rfl (Nat.add_assoc a' b' c') rfl rfl,
          smul_smul, smul_smul, Nat.add_mul, Nat.mul_add, sgn_add, sgn_add]
        rw [← mul_assoc, mul_comm _ (sgn (b'*c))]

end Bix

namespace CoCx

variable {A B C D E F : CoCx}

lemma total_assoc (ab : Pair A B D) (dc : Pair D C F)
    (bc : Pair B C E) (ae : Pair A E F)
    (h : ∀ n, Cx.Assoc (ab.pair n) (dc.pair n) (bc.pair n) (ae.pair n)) :
    Cx.Assoc ab.total dc.total bc.total ae.total := by
  apply Bix.total_assoc
  intro a b c d e f i j k l _ _ _ _ _ _ i' j' k' l' x y z
  simp only [Pair.formula]
  rw [ab.natural _ i', bc.natural _ k', h _ i' j' k' l']
  simp only [← map_comp, Δ.front_comp, Δ.back_comp]
  have h' :
      (Δ.front (show d+1 ≤ f+1 by omega)).comp (.back (show b+1 ≤ _ by omega)) =
        (Δ.back (show e+1 ≤ f+1 by omega)).comp (.front (by omega)) := by
    ext; simp; omega
  rw [h']

lemma total_act (p : Pair A B C) (x : (A.c 0).X 0) (f : B.Hom C)
    (h : ∀ n j y, (p.pair n).cup (Nat.zero_add j) ((A.map (.empty n)).f 0 x) y =
      (f.hom n).f j y) (n) (y) :
    p.total.cup (Nat.zero_add n) (A.aug.f 0 x) y = f.total.f n y := by
  induction y using Bix.induction with
  | add _ _ hx hy => rw [map_add, hx, hy, map_add]
  | single i j _ _ =>
    rw [Bix.Hom.total_single, Bix.Augment.total_f,
      Bix.Pair.total_single _ _ _ _ (Nat.zero_add i) (Nat.zero_add j),
      Nat.zero_mul, sgn_zero, one_smul, Pair.formula, Δ.back_self, map_id]
    have hy (α : Δ 1 (i+1)) :
        (A.map α).f 0 (A.augment.map.f 0 x) = (A.map (.empty _)).f 0 x := by
      rw [Subsingleton.elim (Δ.empty (i+1)) (α.comp (.empty _)), map_comp]
      rfl
    rw [hy, h]
    rfl

end CoCx
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
