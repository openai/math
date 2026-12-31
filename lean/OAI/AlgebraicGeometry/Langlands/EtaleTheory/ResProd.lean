module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Assoc
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Resolution
import all OAI.AlgebraicGeometry.Langlands.EtaleTheory.Resolution

/-! # Strict associative and unit laws for pairings: the resolution step -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory

variable {X Y : Spc}

namespace Coeff

variable {A B C D E F : Coeff X}

def Assoc (p : A.Pair B D) (q : D.Pair C F)
    (r : B.Pair C E) (s : A.Pair E F) : Prop :=
  ∀ ⦃U⦄ (u : U ⟶ X), Cx.Assoc (p.app u) (q.app u) (r.app u) (s.app u)

variable {p : A.Pair B D} {q : D.Pair C F}
    {r : B.Pair C E} {s : A.Pair E F}
    (h : Assoc p q r s)
include h

lemma Assoc.pull (u : Y ⟶ X) :
    Assoc (p.pull u) (q.pull u) (r.pull u) (s.pull u) :=
  fun _ v => h (v ≫ u)

variable (S : Site)

lemma Assoc.stalk (x : Y ⟶ X) :
    Cx.Assoc (p.stalk S x) (q.stalk S x) (r.stalk S x) (s.stalk S x) := by
  intro a b c _ _ _ i j k l y z w
  obtain ⟨M,y,z,w,rfl,rfl,rfl⟩ := (A.colim S x a).rep₃ (B.colim S x b) (C.colim S x c) y z w
  rw [← p.stalk_germ M i, ← q.stalk_germ M j, ← r.stalk_germ M k,
    ← s.stalk_germ M l, h M.u i j k l]

private lemma Assoc.godement :
    Assoc (S.G.pair p) (S.G.pair q) (S.G.pair r) (S.G.pair s) :=
  fun _ u _ _ _ _ _ _ i j k l x y z => funext fun a =>
    (h.pull u).stalk S a.x i j k l (x a) (y a) (z a)

private lemma Assoc.power (n : ℕ) :
    Assoc ((S.G.power n).pair p) ((S.G.power n).pair q)
      ((S.G.power n).pair r) ((S.G.power n).pair s) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.godement S

lemma Assoc.resolution :
    Assoc (S.resolution.pair p) (S.resolution.pair q)
      (S.resolution.pair r) (S.resolution.pair s) := by
  unfold Site.resolution
  rw [S.package.property]
  exact
    fun _ u =>
      CoCx.total_assoc (S.η.powers.valuePair p u) (S.η.powers.valuePair q u)
        (S.η.powers.valuePair r u) (S.η.powers.valuePair s u) (fun n => h.power S n u)

end Coeff

lemma CoCx.total_act_right {A B C : CoCx} (p : B.Pair A C) (x : (A.c 0).X 0) (f : B.Hom C)
    (h : ∀ n j y, (p.pair n).cup (Nat.add_zero j) y ((A.map (.empty n)).f 0 x) =
      (f.hom n).f j y) (n) (y) :
    p.total.cup (Nat.add_zero n) y (A.aug.f 0 x) = f.total.f n y := by
  induction y using Bix.induction with
  | add _ _ hx hy => simp [hx, hy]
  | single i j _ _ =>
    rw [Bix.Hom.total_single, Bix.Augment.total_f,
      Bix.Pair.total_single _ _ _ _ (Nat.add_zero i) (Nat.add_zero j),
      Nat.mul_zero, sgn_zero, one_smul, Pair.formula, Δ.front_self, map_id]
    have hy (α : Δ 1 (i+1)) :
        (A.map α).f 0 (A.augment.map.f 0 x) = (A.map (.empty _)).f 0 x := by
      rw [Subsingleton.elim (Δ.empty (i+1)) (α.comp (.empty _)), map_comp]
      rfl
    rw [hy, h]
    rfl

namespace Coeff

variable {A B C : Coeff X}

private lemma germ_ρ {S : Site} {x : Y ⟶ X} (M : S.Nhd x) (i) (a) :
    (A.germ M).f i ((A.ρ M.u).f i a) = (A.η S x).f i a :=
  (A.term i).germ_ρ M a

namespace Pair

def Acts (p : A.Pair B C) (x : A.Ob.X 0) (f : B.Hom C) : Prop :=
  ∀ ⦃U⦄ (u : U ⟶ X) i y, (p.app u).cup (Nat.zero_add i) ((A.ρ u).f 0 x) y = (f.app u).f i y

namespace Acts

variable {p : A.Pair B C} {x : A.Ob.X 0} {f : B.Hom C} (h : p.Acts x f)
include h

lemma pull (u : Y ⟶ X) : (p.pull u).Acts ((A.ρ u).f 0 x) (f.pull u) := by
  intro _ v i y
  rw [show ((A.pull u).ρ v).f 0 ((A.ρ u).f 0 x) = (A.ρ (v ≫ u)).f 0 x from A.r_ρ u v 0 x]
  exact h (v ≫ u) i y

variable (S : Site)

lemma stalk (y : Y ⟶ X) (i z) :
    (p.stalk S y).cup (Nat.zero_add i) ((A.η S y).f 0 x) z = (f.stalk S y).f i z := by
  obtain ⟨M,z,rfl⟩ := (B.colim S y i).rep z
  rw [← germ_ρ M, ← p.stalk_germ M (Nat.zero_add i), h M.u, f.stalk_germ]

private lemma godement :
    (S.G.pair p).Acts ((S.η.app A).atX.f 0 x) (S.G.mapX f) := by
  intro _ u i y
  rw [show _ = ((S.η.app A).app u).f 0 ((A.ρ u).f 0 x) from
    (S.η.app A).natural (𝟙 _) u 0 x]
  exact funext fun a => (h.pull u).stalk S a.x i (y a)

private lemma power (n : ℕ) :
    ((S.G.power n).pair p).Acts
      (((S.η.coMap (.empty n)).app A).atX.f 0 x) ((S.G.power n).mapX f) := by
  induction n with
  | zero =>
    rw [Subsingleton.elim (Δ.empty 0) (.id 0), Op.Hom.coMap_id]
    exact h
  | succ n ih =>
    rw [Subsingleton.elim (Δ.empty _) (Δ.empty n).skip, Op.Hom.coMap_skip]
    exact ih.godement S

lemma atX (i y) : p.atX.cup (Nat.zero_add i) x y = f.atX.f i y := by
  have e := h (𝟙 _) i y
  rw [A.ρ_id] at e
  exact e

lemma resolution (i y) :
    (S.resolution.pair p).atX.cup (Nat.zero_add i) ((S.coaug.app A).atX.f 0 x) y =
      (S.resolution.mapX f).atX.f i y := by
  revert y
  unfold Site.coaug Site.resolution
  rw [S.package.property]
  intro y
  exact
    CoCx.total_act (S.η.powers.valuePair p (𝟙 _)) x (S.η.powers.valueMap f.arrow (𝟙 _))
      (fun n => (h.power S n).atX) i y

end Acts

def ActsRight (p : B.Pair A C) (x : A.Ob.X 0) (f : B.Hom C) : Prop :=
  ∀ ⦃U⦄ (u : U ⟶ X) i y, (p.app u).cup (Nat.add_zero i) y ((A.ρ u).f 0 x) = (f.app u).f i y

namespace ActsRight

variable {p : B.Pair A C} {x : A.Ob.X 0} {f : B.Hom C} (h : p.ActsRight x f)
include h

lemma pull (u : Y ⟶ X) : (p.pull u).ActsRight ((A.ρ u).f 0 x) (f.pull u) := by
  intro _ v i y
  rw [show ((A.pull u).ρ v).f 0 ((A.ρ u).f 0 x) = (A.ρ (v ≫ u)).f 0 x from A.r_ρ u v 0 x]
  exact h (v ≫ u) i y

variable (S : Site)

lemma stalk (y : Y ⟶ X) (i z) :
    (p.stalk S y).cup (Nat.add_zero i) z ((A.η S y).f 0 x) = (f.stalk S y).f i z := by
  obtain ⟨M,z,rfl⟩ := (B.colim S y i).rep z
  rw [← germ_ρ M, ← p.stalk_germ M (Nat.add_zero i), h M.u, f.stalk_germ]

private lemma godement :
    (S.G.pair p).ActsRight ((S.η.app A).atX.f 0 x) (S.G.mapX f) := by
  intro _ u i y
  rw [show _ = ((S.η.app A).app u).f 0 ((A.ρ u).f 0 x) from
    (S.η.app A).natural (𝟙 _) u 0 x]
  exact funext fun a => (h.pull u).stalk S a.x i (y a)

private lemma power (n : ℕ) :
    ((S.G.power n).pair p).ActsRight
      (((S.η.coMap (.empty n)).app A).atX.f 0 x) ((S.G.power n).mapX f) := by
  induction n with
  | zero =>
    rw [Subsingleton.elim (Δ.empty 0) (.id 0), Op.Hom.coMap_id]
    exact h
  | succ n ih =>
    rw [Subsingleton.elim (Δ.empty _) (Δ.empty n).skip, Op.Hom.coMap_skip]
    exact ih.godement S

lemma atX (i y) : p.atX.cup (Nat.add_zero i) y x = f.atX.f i y := by
  have e := h (𝟙 _) i y
  rw [A.ρ_id] at e
  exact e

lemma resolution (i y) :
    (S.resolution.pair p).atX.cup (Nat.add_zero i) y ((S.coaug.app A).atX.f 0 x) =
      (S.resolution.mapX f).atX.f i y := by
  revert y
  unfold Site.coaug Site.resolution
  rw [S.package.property]
  intro y
  exact
    CoCx.total_act_right (S.η.powers.valuePair p (𝟙 _)) x (S.η.powers.valueMap f.arrow (𝟙 _))
      (fun n => (h.power S n).atX) i y

end ActsRight

end Pair
end Coeff
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
