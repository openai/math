module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Room
import OAI.NumberTheory.Langlands.BlochKato.Price.BaseOps

/-!
# Padding the ends of a coupon by unit factors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

variable {O K I : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I}

namespace Pre

variable (P : Pre O K s) {i m j : s}

/-- Insert units on right of the i-leg and left of the j-leg, via inverse unitors. -/
def pads (i j : s) (a : (P.S i).R) (b : (P.S j).R) (x) :=
  P.act i ((P.S i).Rinv a) (P.act j ((P.S j).Linv b) x)

lemma pads_undo (ij : i ≠ j)
    {a b} (ha : (P.S i).Obj a) (hb : (P.S j).Obj b)
    {x} (hi : P.act i a x = x) (hj : P.act j b x = x) :
    P.act i ((P.S i).Rho a) (P.act j ((P.S j).L b) (P.pads i j a b x)) = x := by
  rw [pads, P.act_comm ij.symm, P.act_act, P.act_act,
    (P.S i).right.fg, (P.S j).left.fg, (P.S i).idem ha, (P.S j).idem hb,
    id_eq, id_eq, hj, hi]

lemma pads_price (q : Charge P) (ij : i ≠ j)
    {a b} (ha : (P.S i).Obj a) (hb : (P.S j).Obj b)
    {x} (hi : P.act i a x = x) (hj : P.act j b x = x) :
    q.h (P.pads i j a b x) = q.h x :=
  le_antisymm ((q.act ..).trans (q.act ..))
    (le_trans (congrArg q.h (P.pads_undo ij ha hb hi hj).symm).le
      ((q.act ..).trans (q.act ..)))

lemma pads_natural (ij : i ≠ j)
    {f a a' : (P.S i).R} {g b b' : (P.S j).R}
    (fa : f * a = f) (af : a' * f = f) (gb : g * b = g) (bg : b' * g = g)
    (x) :
    P.act i ((P.S i).t f (P.S i).e)
      (P.act j ((P.S j).t (P.S j).e g) (P.pads i j a b x)) =
      P.pads i j a' b' (P.act i f (P.act j g x)) := by
  rw [pads, P.act_comm ij.symm, pads,
    P.act_comm ij.symm ((P.S j).Linv b'), P.act_act, P.act_act, P.act_act, P.act_act,
    (P.S i).right.gl, (P.S j).left.gl]
  have hf : (P.S i).Rinv a' * f = _ := (P.S i).right.gr a' f
  have hg : (P.S j).Linv b' * g = _ := (P.S j).left.gr b' g
  rw [hf, hg, af, bg, fa, gb]

lemma pads_extend (ij : i ≠ j) (im : i ≠ m) (mj : m ≠ j)
    {f a a' : (P.S i).R} {g b b' : (P.S j).R}
    (fa : f * a = f) (af : a' * f = f) (gb : g * b = g) (bg : b' * g = g)
    {x y z cap}
    (hx : P.act j (P.S j).e x = x) (hy : P.act i (P.S i).e y = y)
    (h : P.act m cap (P.t x y) = P.pads i j a b z) :

    P.act m cap (P.t (P.act i f x) (P.act j g y)) =
      P.pads i j a' b' (P.act i f (P.act j g z)) := by
  rw [← P.pads_natural ij fa af gb bg, ← h, P.act_comm mj.symm, P.act_comm im,
    P.valid.nat, hx, P.valid.nat, P.act_comm ij, hy]

variable {D E : Site O} (ψ : D.Hom E)

private lemma map_rinv (x) : ψ (D.Rinv x) = E.Rinv (ψ x) := by
  obtain ⟨a, ha, ⟨_, xa⟩, _⟩ := D.units x x
  have aa := D.idem ha
  have h : D.Rinv x = D.Rinv x * a := (xa ▸ D.right.gr x a).symm
  calc
    ψ (D.Rinv x) = ψ (D.Rinv x) * ψ a := by conv_lhs => rw [h, ψ.mul]
    _ = ψ (D.Rinv x) * (E.Rho (ψ a) * E.Rinv (ψ a)) := by
      rw [E.right.fg, ← ψ.mul a, aa, id_eq]
    _ = E.Rinv (ψ x) := by
      rw [← mul_assoc, ← ψ.Rho, ← ψ.mul, D.right.gf, xa, ψ.t, ψ.e, E.right.gl,
        ← ψ.mul, xa]

private lemma map_linv (x) : ψ (D.Linv x) = E.Linv (ψ x) := by
  obtain ⟨a, ha, ⟨_, xa⟩, _⟩ := D.units x x
  have aa := D.idem ha
  have h : D.Linv x = D.Linv x * a := (xa ▸ D.left.gr x a).symm
  calc
    ψ (D.Linv x) = ψ (D.Linv x) * ψ a := by conv_lhs => rw [h, ψ.mul]
    _ = ψ (D.Linv x) * (E.L (ψ a) * E.Linv (ψ a)) := by
      rw [E.left.fg, ← ψ.mul a, aa, id_eq]
    _ = E.Linv (ψ x) := by
      rw [← mul_assoc, ← ψ.L, ← ψ.mul, D.left.gf, xa, ψ.t, ψ.e, E.left.gl,
        ← ψ.mul, xa]

variable {P}

lemma Hom.map_pads {u : Set I} {Q : Pre O K u}
    (φ : P.Hom Q) (i j) (a b) (x) :
    φ.map (P.pads i j a b x) = Q.pads (Set.inclusion φ.incl i) (Set.inclusion φ.incl j)
      (φ.site i a) (φ.site j b) (φ.map x) := by
  rw [pads, φ.act, φ.act, map_rinv, map_linv, pads]

end Pre
end OAI.NumberTheory.Langlands.BlochKato.Price
