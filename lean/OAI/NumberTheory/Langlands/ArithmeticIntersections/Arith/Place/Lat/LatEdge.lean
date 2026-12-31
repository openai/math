module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormEdge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LatWindow

/-!
# Edges of lattices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat

open scoped Ac

variable {R : Arith} {v : R.Place} {A B : R.Bundle} {X Y Z : R.C}

/-- X is the subquotient between the two lattices. -/
def Edge (x y : v.Lat A) (X : R.C) : Prop := x.form.Edge y.form X

/-- The quotient y/x, if x ≤ y. -/
def difference (x y : v.Lat A) := x.form.difference y.form

variable {x y z : v.Lat A}

theorem edge_difference (h : x ≤ y) : x.Edge y (x.difference y) :=
  Form.edge_difference h

namespace Edge

theorem form (e : x.Edge y X) : x.form.Edge y.form X := e

theorem le (e : x.Edge y X) : x ≤ y := e.form.le

theorem iso (e : x.Edge y X) (i : IsoA X Y) : x.Edge y Y := e.form.iso i

theorem unique (e : x.Edge y X) (f : x.Edge y Y) : Nonempty (IsoA X Y) := e.form.unique f.form

theorem split (e : x.Edge z X) (h : x ≤ y) (k : y ≤ z) :
    ∃ U : Sb X, x.Edge y U.obj ∧ y.Edge z U.quot :=
  e.form.split h k

theorem refine (e : x.Edge z Y) {i : Mor X Y} {q : Mor Y Z} (hs : ShortExactA i q) :
    ∃ y, x.Edge y X ∧ y.Edge z Z := by
  obtain ⟨M, h, k⟩ := e.form.refine hs
  obtain ⟨a, ha⟩ := x.exists_scalar_le
  obtain ⟨b, hb⟩ := z.exists_le_scalar
  exact ⟨⟨M, a, b, le_trans ha h.le, k.le.trans hb⟩, h, k⟩

theorem scalar (v : R.Place) (a b : ℝ) (A : R.Bundle) :
    (v.scalarLat A (min a b)).Edge (v.scalarLat A b) (v.reduce a b A.obj) := by
  rw [Edge, form_scalarLat _ _ b, Bundle.shift_form]
  exact Form.Edge.of_shadow (A.shift v b)
    (le_scalarLat_iff.mp (scalar_mono (min_le_right ..))) _
    (v.proj_epic a b _) (v.ker_proj_part ..)

theorem grow (v : R.Place) (a b : ℝ) (A : R.Bundle) (U : Sb (v.reduce a b A.obj)) :
    (v.scalarLat A (min a b)).Edge (v.grow a b A U) U.obj := by
  apply Form.Edge.of_image (A.shift v b) (v.grow_lower a b A U)
    (le_scalarLat_iff.mp (v.grow_upper a b A U)) (v.proj ..) U.incl_monic
  · change (v.proj ..).push ((v.grow a b A U).part b) = _
    rw [U.range_incl, part_grow, (v.proj_epic a b _).push_pull]
  · change _ ⊓ (v.grow a b A U).part b = (v.scalarLat A (min a b)).part b
    rw [← ker_proj_part]
    exact inf_eq_left.mpr (by rw [part_grow]; exact Mor.ker_le_pull ..)

theorem isLocal (e : x.Edge y X) : v.IsLocal X := by
  obtain ⟨a, ha⟩ := x.exists_scalar_le
  obtain ⟨b, hb⟩ := y.exists_le_scalar
  obtain ⟨U, _, h⟩ := (scalar v a b A).split
    ((scalar_mono (min_le_left ..)).trans ha) (e.le.trans hb)
  obtain ⟨V, hk, _⟩ := h.split e.le hb
  exact (((v.isLocal_reduce ..).of_epic U.proj_epic).of_monic V.incl_monic).of_iso
    (e.unique hk).some

theorem rank_sub (e : x.Edge y X) : Ranked.rk y - Ranked.rk x = v.len X := by
  rw [rank_eq, rank_eq, len, e.form.deg]; ring

theorem perspective (e : x.Edge (x ⊔ y) X) : (x ⊓ y).Edge y X := by
  let B := (x ⊔ y).form.rep
  have hb : (x ⊔ y).form = B.form := (Form.form_rep _).symm
  have hx : x.form ≤ B.form := hb ▸ (show x ≤ x ⊔ y from le_sup_left)
  have hy : y.form ≤ B.form := hb ▸ (show y ≤ x ⊔ y from le_sup_right)
  obtain ⟨p, hp⟩ := e.form
  apply Form.Edge.of_image B (show x ⊓ y ≤ y from inf_le_right) hy p (Mor.IsIso.aid _).monic
  · rw [Mor.range_aid, ← hp.epic.range, ← Mor.push_top, ← B.shadow_self, ← hb,
      B.shadow_lub hx hy (x.isLUB_form y), Mor.push_sup, ← hp.ker, Mor.push_ker, bot_sup_eq]
  · rw [hp.ker]
    exact (B.shadow_glb hx hy (x.isGLB_form y)).symm

theorem bip (e : x.Edge y X) {a b : v.Lat B} (f : a.Edge b Y) :
    (x.bip a).Edge (y.bip b) (Langlands.bip X Y) :=
  e.form.bip f.form

theorem changeBase (e : x.Edge y X) (i : IsoA A.gen B.gen)
    (h : v.Near B.form (A.form.reframe i)) :
    (changeBase i h x).Edge (changeBase i h y) X :=
  e.form.reframe i

theorem tensor_left (e : x.Edge y X) (a : v.Lat B) :
    (a.tensor x).Edge (a.tensor y) (a.form.rep.obj ⊗ₒ X) := by
  rw [Edge, form_tensor, form_tensor]
  simpa only [Form.form_rep] using e.form.tensor_left a.form.rep

theorem zero_tensor_left (e : x.Edge y X) (B : R.Bundle) :
    (tensor (0 : v.Lat B) x).Edge (tensor 0 y) (B.obj ⊗ₒ X) :=
  e.form.tensor_left B

theorem tensor_right (e : x.Edge y X) (a : v.Lat B) :
    (x.tensor a).Edge (y.tensor a) (X ⊗ₒ a.form.rep.obj) := by
  rw [Edge, form_tensor, form_tensor]
  simpa only [Form.form_rep] using e.form.tensor_right a.form.rep

theorem move (x : v.Lat A) (a b : ℝ) :
    (x.move (min a b)).Edge (x.move b) (v.reduce a b x.form.rep.obj) := by
  have h := (scalar v a b x.form.rep).form
  rw [form_scalarLat, form_scalarLat, Form.form_rep] at h
  exact h

end Edge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat
