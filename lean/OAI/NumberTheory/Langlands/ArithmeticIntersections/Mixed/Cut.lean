module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Total
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.Sb.Prod
import OAI.CategoryTheory.Langlands.TensorScaling
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Algebra of finite averages: generic cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open scoped Ac

variable {ι : Type} {R : Arith}

namespace Fold

variable (t : Fold ι) (X : ι → R.Bundle)

theorem cut_bot :
    t.cut X (fun _ => ⊥) = ⊥ := by
  induction t with
  | leaf => rfl
  | pair s t ihs iht => rw [cut, ihs, iht, Sb.prod_bot_bot]

theorem cut_top :
    t.cut X (fun _ => ⊤) = ⊤ := by
  induction t with
  | leaf => rfl
  | pair s t ihs iht => rw [cut, ihs, iht, Sb.prod_top_top]

theorem cut_inf (c d : (i : ι) → (X i).Cut) :
    t.cut X (fun i => c i ⊓ d i) = t.cut X c ⊓ t.cut X d := by
  induction t with
  | leaf => rfl
  | pair s t ihs iht => rw [cut, ihs, iht, Sb.prod_inf]; rfl

theorem cut_sup (c d : (i : ι) → (X i).Cut) :
    t.cut X (fun i => c i ⊔ d i) = t.cut X c ⊔ t.cut X d := by
  induction t with
  | leaf => rfl
  | pair s t ihs iht => rw [cut, ihs, iht, Sb.prod_sup]; rfl

theorem rank_bundle :
    (t.bundle X).rank = t.total (fun i => (X i).rank) := by
  induction t with
  | leaf => rw [total_leaf]; rfl
  | pair s t ihs iht =>
    rw [total_pair, ← ihs, ← iht]
    exact R.rank_bip ..

theorem rk_cut (c : (i : ι) → (X i).Cut) :
    rk (t.cut X c) = t.total (fun i => rk (c i)) := by
  induction t with
  | leaf => rw [total_leaf]; rfl
  | pair s t ihs iht =>
    rw [total_pair, ← ihs, ← iht]
    exact (len R.G).sb_prod ..

abbrev gen (p : t.Path) := (X (t.label p)).map (t.bundle X) (t.incl X p)

theorem cut_le_iff (c : (i : ι) → (X i).Cut) (d : (t.bundle X).Cut) :
    t.cut X c ≤ d ↔ ∀ p, c (t.label p) ≤ (t.gen X p).pull d := by
  induction t with
  | leaf =>
    simp only [cut, gen, incl, label_leaf, bundle, Arith.Bundle.map_aid, Mor.aid_pull]
    exact (forall_const _).symm
  | pair s t ihs iht =>
    rw [cut, Sb.prod_le, ihs, iht]
    show _ ↔ ∀ p : s.Path ⊕ t.Path, _
    rw [Sum.forall]
    simp only [label_inl, label_inr, gen, incl, bundle,
      Arith.Bundle.map_seq _ (s.bundle X) ((s.bundle X).bip (t.bundle X)) _ bip.inl,
      Arith.Bundle.map_seq _ (t.bundle X) ((s.bundle X).bip (t.bundle X)) _ bip.inr,
      Arith.Bundle.map_inl, Arith.Bundle.map_inr, Mor.seq_pull]
    exact Iff.rfl

end Fold

namespace Avg

open CategoryTheory.Langlands

variable (a : Avg R ι) (X : ι → R.Bundle)

theorem cut_bot :
    a.cut X (fun _ => ⊥) = ⊥ := by
  simp only [cut, AF.sub_bot, Fold.cut_bot]

theorem cut_top :
    a.cut X (fun _ => ⊤) = ⊤ := by
  simp only [cut, AF.sub_top, Fold.cut_top]

theorem cut_inf (c d : (i : ι) → (X i).Cut) :
    a.cut X (fun i => c i ⊓ d i) = a.cut X c ⊓ a.cut X d := by
  simp only [cut, (tLeft_exact _).sub_inf, Fold.cut_inf]

theorem cut_sup (c d : (i : ι) → (X i).Cut) :
    a.cut X (fun i => c i ⊔ d i) = a.cut X c ⊔ a.cut X d := by
  simp only [cut, (tLeft_exact _).sub_sup, Fold.cut_sup]

theorem cut_mono {c d : (i : ι) → (X i).Cut} (h : ∀ i, c i ≤ d i) :
    a.cut X c ≤ a.cut X d := by
  rw [← sup_eq_right, ← a.cut_sup]
  simp only [sup_eq_right.mpr (h _)]

abbrev gen (i) := (a.ribbon.tensor (X i)).map (a.bundle X) (a.incl X i)

theorem cut_le_iff (c : (i : ι) → (X i).Cut) (d : (a.bundle X).Cut) :
    a.cut X c ≤ d ↔
    ∀ i, (tLeft a.ribbon.gen).sub (c i) ≤ (a.gen X i).pull d := by
  rw [cut, a.tree.cut_le_iff, a.bijective.2.forall]
  simp only [gen, Fold.gen, a.incl_label]; exact Iff.rfl

variable {a}

theorem Valid.rank_bundle (ha : a.Valid) :
    (a.bundle X).rank = avgReal (fun i => (X i).rank) := by
  rw [bundle, Fold.rank_bundle]
  exact ha.total_eq _ (fun _ => R.rank_tensor ..)

theorem Valid.rk_cut (ha : a.Valid) (c : (i : ι) → (X i).Cut) :
    rk (a.cut X c) = avgReal (fun i => rk (c i)) := by
  rw [cut, Fold.rk_cut]
  exact ha.total_eq _ fun _ => (tLeft_scales _).sb_mul _

end Avg

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
