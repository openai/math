module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Components.Action
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Reciprocal

/-!
# Assembling Lefschetz from connected diagonal classes

The remaining geometric inputs are:
* existence of diagonal classes on connected objects,
* identifying pullback to Frobenius graphs with sums of point classes,
* scaling of point classes across (twisted) Frobenius.

Here `P` marks those diagonal classes for which we impose these conditions.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
open CategoryTheory NumberTheory.Langlands.AG Space

variable {K R : Type} [Field K] [Field R]
variable {X Y : Over (spec K)} {i n : ℕ}

variable (T : HTheory K R)

abbrev Marking := ∀ {X d} (S : Square X d), T.H S.Y (2*d) → Prop

variable {T} {d : ℕ} {S : Square X d} {z : T.H S.Y (2*d)} (P : T.Marking)

structure Marked : Prop where
  exists_mark {X : Over (spec K)} (hx : CSP X) :
    ∃ (d : ℕ) (S : Square X d) (z : T.H S.Y (2*d)), P S z
  pd {X : Over (spec K)} {d : ℕ} {S : Square X d} {z : T.H S.Y (2*d)} :
    P S z → T.PD S z
  graph {X : Over (spec K)} {d : ℕ} {S : Square X d} {z : T.H S.Y (2*d)}
    (hz : P S z)
    {p : ℕ} [Fact p.Prime] [CharP K p] (hp : InChar p X.left)
    {n : ℕ} (hn : 0 < n) (g : X ⟶ X)
    (h : X.left ⟶ X.left) (hg : g.left = hp.power n ≫ h) :
    Finite (FixedPts g) ∧ T.pull (S.pair g (𝟙 X)) _ z =
      Nat.card (FixedPts g) • T.pointClass S z
  scale {X Y : Over (spec K)} {d : ℕ} {S : Square X d} {S' : Square Y d} {z : T.H S.Y (2*d)} {z' : T.H S'.Y (2*d)}
    (hz : P S z) (hz' : P S' z')
    {p : ℕ} [Fact p.Prime] [CharP K p] (hp : InChar p X.left)
    {n : ℕ} (hn : 0 < n) (g : X ⟶ Y)
    (h : X.left ⟶ Y.left) [IsIso h] (hg : g.left = hp.power n ≫ h) :
    T.pull g _ (T.pointClass S' z') = (↑(p^n : ℕ) : R)^d • T.pointClass S z

namespace Marked

private lemma dim_eq {U V : Space ℤ} (h : U ⟶ V) [IsIso h] : dim U = dim V := by
  have left (x) : ptMap (inv h) (ptMap h x) = x := by
    rw [← ptMap_comp, IsIso.hom_inv_id, ptMap_id]
  exact Order.krullDim_eq_of_orderIso {
    toFun := ptMap h
    invFun := ptMap (inv h)
    left_inv := left
    right_inv x := by rw [← ptMap_comp, IsIso.inv_hom_id, ptMap_id]
    map_rel_iff' := by
      intro x y
      change ptMap h x ⤳ ptMap h y ↔ x ⤳ y
      refine ⟨fun e => ?_, fun e => e.map (continuous_ptMap _)⟩
      simpa [left] using e.map (continuous_ptMap (inv h))
  }

variable {P} (m : Marked P) (b : T.Basic)
variable {p : ℕ} [Fact p.Prime] [CharP K p]

lemma scales_colors (B : Type) [Field B] [Algebra R B]
    {d' : ℕ} {S' : Square Y d'} {z'} (hz : P S z) (hz' : P S' z')
    (hp : InChar p X.left) (hn : 0 < n) (g : X ⟶ Y)
    (h : X.left ⟶ Y.left) [IsIso h] (hg : g.left = hp.power n ≫ h) :
    ((m.pd hz).colors B).Scales ((m.pd hz').colors B) g (↑(p^n : ℕ) : B) := by
  obtain rfl : d = d' := Nat.cast_injective (R := WithBot ℕ∞)
    (S.dim_eq.symm.trans ((dim_eq h).trans S'.dim_eq))
  exact PD.scales B _ _ (m.scale hz hz' hp hn g h hg)

include m

lemma finite (hx : CSP X) (i) : Module.Finite R (T.H X i) :=
  let ⟨_, _, _, hz⟩ := m.exists_mark hx
  (m.pd hz).finite i

lemma bounded (hx : CSP X) : ∃ s, T.Covers X s :=
  let ⟨_, _, _, hz⟩ := m.exists_mark hx
  (m.pd hz).bounded

lemma formula (hx : CSP X) (hp : InChar p X.left) (hn : 0 < n) (g : X ⟶ X)
    (h : X.left ⟶ X.left) (hg : g.left = hp.power n ≫ h) :
    T.Formula g := by
  obtain ⟨_, _, _, hz⟩ := m.exists_mark hx
  obtain ⟨hf, he⟩ := m.graph hz hp hn g h hg
  exact (m.pd hz).formula g hf he

include b

lemma lefschetz [CharZero R] (C : Components X) : T.Lefschetz X := by
  have hf (a i) := m.finite (C.csp a) i
  have hf' (i) := b.components_finite C (fun a => hf a i)
  refine ⟨hf', b.bounded_components C (fun a => m.bounded (C.csp a)), ?_, ?_⟩
  · intro p _ _ hp n hn g h hg
    refine b.formula_components (C.action h hp hg) hf C.points fun a => ?_
    exact m.formula (C.csp a.1) (hp.pull (C.leg a.1)) hn _ _ (C.action_run h hp hg a.2)
  intro p _ _ hp n hn g h _ hg B _ _ i x hx
  choose d S z hz using fun a => m.exists_mark (C.csp a)
  let t := fun a => (m.pd (hz a)).colors B
  have ht : (Colors.glue b C t).Scales (Colors.glue b C t) g (↑(p^n : ℕ) : B) := by
    refine Colors.scales_glue b C t (C.action h hp hg) (C.action_idx_bijective h hp hg)
      (fun a => ?_)
    have := C.branch_iso h (a := a) (b := (C.action h hp hg).idx a) rfl
    exact m.scales_colors B (hz a) (hz _) (hp.pull (C.leg a)) hn _ _ (C.action_run h hp hg rfl)
  have hq : (↑(p^n : ℕ) : B) ≠ 0 := by
    rw [← map_natCast (algebraMap R B), Ne, map_eq_zero]
    exact Nat.cast_ne_zero.mpr (pow_ne_zero n (Fact.out : p.Prime).ne_zero)
  exact Colors.companion (i := i) (a := x) hf' ht hq hx

end Marked
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
