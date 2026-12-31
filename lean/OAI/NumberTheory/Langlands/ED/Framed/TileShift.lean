module

public import OAI.NumberTheory.Langlands.ED.Shape
public import OAI.NumberTheory.Langlands.ED.Tile
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.Bind
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.Within.Distance
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.Match
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
import OAI.NumberTheory.Langlands.ED.Framed.TileSide

/-!
# Unit walks in tiles
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Framed
open FundamentalCurve ArithmeticIntersections Division
open scoped Ac

variable [Division] {R : Arith} {d : Type} [Fintype d]
variable {k B : Type} [Field k] [Algebra K0 k] [CommRing B] [Algebra k B]
variable {s : k →+* R.k} {X : R.Bundle} {p : Framed k d B}
variable {ρ : B →ₐ[k] R.End s X.gen} {L : Width d → Arith.Form X.gen}
variable {u : Route d B} {ℓ : Arith.TorsionLength R}

public lemma Tile.follows {z : B} (h : p.Tile X ρ L) (hp : p.HasPivot z)
    (hz : ∀ W, (L W).Integral (L W) (KEnd.hom (ρ z))) :
    Follows hp.route X ρ L := by
  intro W x
  change p.eval (sqS W x) + p.eval (sqT W x) * z ∈
    Arith.Form.binds ρ (L W) (L (W + twice x))
  apply Submodule.add_mem
  · exact (h.step W x).int (p.eval (sqS W x))
      (by rw [sub_system]; exact Submodule.subset_span (by simp))
  · change (L W).Integral _ (KEnd.hom (ρ (_ * _)))
    rw [map_mul]
    exact (hz W).seq ((h.step W x).int (p.eval (sqT W x))
      (by rw [sub_system]; exact Submodule.subset_span (by simp)))

@[expose] public def walk (u : Route d B) (W : Width d) : List (d → GaussRat) → Bˣ
  | [] => 1
  | x :: l => walk u (W + twice x) l * u W x


omit [Division] [Fintype d] [Algebra K0 k] in
public lemma Follows.walk_int (hu : Follows u X ρ L) (W l) :
    (L W).Integral (L (W + advance l)) (KEnd.hom (ρ (walk u W l))) := by
  induction l generalizing W with
  | nil =>
    rw [advance_nil, add_zero, walk, Units.val_one, map_one]
    exact Arith.Form.integral_aid _
  | cons x l ih =>
    rw [walk,Units.val_mul,map_mul,advance_cons, ← add_assoc]
    exact (hu W x).seq (ih _)

public lemma Tile.walk_bound (h : p.Tile X ρ L) (hu : Follows u X ρ L) (t : ℓ.Tariff) (W l) :
    ℓ.Within (L W) (L (W + advance l)) (KEnd.isoOf ρ (walk u W l))
      ((Reading.fixed ρ).beta (X.meter s).height (p.pathSystem W l).term) := by
  rw [(h.path W l).rate]
  exact Arith.TorsionLength.Within.of_integral t (hu.walk_int W l)

public lemma Tile.shift_bound (h : p.Tile X ρ L) (hu : Follows u X ρ L) (t : ℓ.Tariff)
    {W V l m} (he : W + advance l = V + advance m) :
    ℓ.Within (L W) (L V) (KEnd.isoOf ρ ((walk u V m)⁻¹ * walk u W l))
      ((Reading.fixed ρ).beta (X.meter s).height
        (p.pathSystem W l * p.pathSystem V m).term) := by
  rw [Trop.System.term_mul, map_add]
  have g := h.walk_bound hu t W l
  rw [he] at g
  convert g.trans t (h.walk_bound hu t V m).symm using 1
  apply IsoA.ext
  change KEnd.hom (ρ (_ * _)) = _
  rw [map_mul]; rfl

end OAI.NumberTheory.Langlands.ED.Framed
end

/-!
# Tile shift certificate
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ED
@[expose] public section
open ArithmeticIntersections FundamentalCurve Division
open scoped Ac

variable {d e : Type}

namespace Framed

variable {k B : Type} [Field k] [Algebra K0 k] [CommRing B] [Algebra k B]

/-- Motion between widths W and V by a signed path. -/
def jump (u : Route d B) (W V) (g : Signed d) :=
  (walk u V g.fall)⁻¹ * walk u W g.rise

variable [Division] [Fintype d] [Fintype e]

/-- System paying for a jump. -/
def toll (p : Framed k d B) (W V) (g : Signed d) :=
  p.pathSystem W g.rise * p.pathSystem V g.fall

/-- For a transfer with original move S → T and fresh path f,
a shift goes backward on original, forward on fresh. -/
def Shift (S T : Width d) (f : Signed e) (g : Signed (d ⊕ e)) :=
  g.width = (S-T).sum f.width

def shift (u : Route (d ⊕ e) B) (S T : Width d) (f : Signed e) (g : Signed (d ⊕ e)) :=
  jump u (T.sum (advance f.fall)) (S.sum (advance f.rise)) g

variable {R : Arith} {s : k →+* R.k} {X : R.Bundle}
variable {ρ : B →ₐ[k] R.End s X.gen} {ℓ : Arith.TorsionLength R}
variable {p : Framed k d B} {j : Framed k (d ⊕ e) B}

lemma Tile.jump_bound {L} {u : Route d B} (h : p.Tile X ρ L)
    (hu : Follows u X ρ L) (t : ℓ.Tariff)
    {W V} {g : Signed d} (he : g.width = V-W) :
    ℓ.Within (L W) (L V) (KEnd.isoOf ρ (jump u W V g))
      ((Reading.fixed ρ).beta (X.meter s).height (p.toll W V g).term) := by
  apply h.shift_bound hu t
  rw [Signed.width] at he
  rw [show advance g.rise = (V-W) + advance g.fall by rw [← he]; abel]
  abel

variable {C : Type} [CommRing C] [Algebra k C]
  {a : C →ₐ[k] B} {q : Framed k e C}

/-- Forward motion i followed by shift, giving a match. -/
theorem Tile.match_shift [(X.meter s).Regular] [(X.meter s).Carries (X.meter s).height]
    [Laws] {L} (h : j.Tile X ρ L) {u : Route (d ⊕ e) B}
    (hu : Follows u X ρ L) (t : ℓ.Tariff) (hs : j.Splits p (q.map a))
    {S T : Width d} {f : Signed e} {g : Signed (d ⊕ e)} (hg : Shift S T f g)
    {c b r : ℝ} (hc : ℓ.Within (L (S.sum 0)) X.form (.refl _) c)
    {i} (hi : ∀ V, ℓ.Within (L (S.sum V)) (L (T.sum V)) i b)
    (hr : ∀ W V,
      (Reading.fixed ρ).beta (X.meter s).height (j.toll W V g).term ≤ r) :
    ℓ.Match X.form (ρ.comp a) (q.pathSystem 0 f.rise) (q.pathSystem 0 f.fall)
      (i.trans (KEnd.isoOf ρ (shift u S T f g))) c (b+r) := by
  have hq : q.Tile X (ρ.comp a) (fun V => L (S.sum V)) :=
    Tile.comap a (h.right hs S)
  refine ⟨_,_,_, hq.path 0 _, hq.path 0 _, hc, ?_⟩
  rw [zero_add,zero_add]
  refine (hi _).trans t ((h.jump_bound hu t ?_).mono (hr ..))
  rw [← Width.sum_sub]
  exact hg

end Framed
end
end OAI.NumberTheory.Langlands.ED
