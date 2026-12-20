module
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Variation
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Grove

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Post
open OAI.NumberTheory.HeckeWeil.AR Energy Filter Topology

namespace Border

variable {𝒞 : Sheet} [𝒞.Length]

/-- Term length on a curve in unit tangent coordinates, normalized
by the face factor. Like a call, but for an actual term.
See `Term.append_curve`. Not scaled by the multiplier. -/
def ratio (B : Border) (s : Finset ℕ) (u : Ev 𝒞.Cut) (q : QCol ℕ) (t : ℝ) : ℝ :=
  max (t + B.D.quad q) 0 * len (u s ∅
    (B.A - (t + B.D.quad q)⁻¹ • (B.C * q).cov))

end Border

/-- Length formulas for appending and stabilization. -/
class Appending : Prop where

  dot_deg {T : Tower} [T.Laws] {C : Sheet} [C.Length] [C.Ranked] [C.Ab]
    [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Linear KB] [C.Compatible KB]
    {W : World T C} [W.Good]
    {s} {c : Carrier C} {u} (hu : Term W s c u)
    {v} {P : ProbeCoords v} (hp : P.Fits W.k)
    {B : Border} (hB : B.Valid W.k s P.axes) {X : Form v} (hx : 0 ≤ X) :
    X.dot (B.deg P s u) = B.degree s u (P.lift X)

  tendsto_ratio {T : Tower} [T.Laws] {C : Sheet} [C.Length] [C.Ranked] [C.Ab]
    [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Linear KB] [C.Compatible KB]
    {W : World T C} [W.Good]
    {s} {c : Carrier C} {u} (hu : Term W s c u)
    {p} {B : Border} (hB : B.Valid W.k s p)
    {b q} (hq : W.k.Pin p b q) :
    Tendsto (fun t => B.μ * B.ratio s u q t - t * B.mass s u)
      atTop (𝓝 (B.degree s u q.cov))

  append_lane {T : Tower} [T.Laws] {C : Sheet} [C.Length] [C.Ranked] [C.Ab]
    [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Linear KB] [C.Compatible KB]
    {W : World T C} [W.Good]
    {s} {l : Lane C} (hl : l.Valid W s)
    {p} {B : Border} (hB : B.Valid W.k s p)
    {r} (hd : Disjoint s r) {Z} (hz : W.k.Cross p r Z) {F w} (hf : W.At r F w) :
    (l.X W (s ∪ r) F (B.appendWidth Z w)).rk = (l.X W s ∅ B.A).rk *
      (HMat.diagId r).capacity F.cost (w + (B.slope s l).pull Z)

  append_point {T : Tower} [T.Laws] {C : Sheet} [C.Length] [C.Ranked] [C.Ab]
    [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Linear KB] [C.Compatible KB]
    {W : World T C} [W.Good]
    {s} {c : Carrier C} {u} (hu : Term W s c u)
    {p} {B : Border} (hB : B.Valid W.k s p)
    {r} (hd : Disjoint s r) {Z} (hz : W.k.Cross p r Z) {F w} (hf : W.At r F w)
    (card : F.card = r.card) :
    len (u (s ∪ r) F (B.appendWidth Z w)) =
      (HMat.diagId r).capacity F.cost (.diagId r) * len (u s ∅ B.A)

  append_curve {T : Tower} [T.Laws] {C : Sheet} [C.Length] [C.Ranked] [C.Ab]
    [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Linear KB] [C.Compatible KB]
    {W : World T C} [W.Good]
    {s} {c : Carrier C} {u} (hu : Term W s c u)
    {p} {B : Border} (hB : B.Valid W.k s p)
    {r} (hd : Disjoint s r) {Z} (hz : W.k.Cross p r Z) {F w} (hf : W.At r F w)
    (card : F.card + 1 = r.card) {x : QCol ℕ}
    (hx : F.cost.mat * x = 0) (hi : (HMat.diagId r).quad x = 1) :
    len (u (s ∪ r) F (B.appendWidth Z w)) =
      (HMat.diagId r).capacity F.cost (.diagId r) * B.ratio s u (Z * x) (w.quad x)

  spectator {T : Tower} [T.Laws] {C : Sheet} [C.Length] [C.Ranked] [C.Ab]
    [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Linear KB] [C.Compatible KB]
    {W : World T C} [W.Good]
    {s} {c : Carrier C} {u} (hu : Term W s c u)
    {e} (he : e ∈ W.pool) (hne : e ∉ s)
    {A x} (ha : W.Valid s A) (hx : W.k.Pin s (W.k e) x)
    {t a : ℝ} (pos : 0 < t + a) :
    len (u (insert e s) ∅
      (a • (QMat.unitCol e).cov + (A + t • (x + QMat.unitCol e).cov))) =
      (t + a) * len (u s ∅ (A + (a * t / (t + a)) • x.cov))

  mass_stable {T : Tower} [T.Laws] {C : Sheet} [C.Length] [C.Ranked] [C.Ab]
    [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Linear KB] [C.Compatible KB]
    {W : World T C} [W.Good]
    {I J : Stage} {work p} (sub : work ⊆ W.pool)
    (hi : I.Valid W.k work p) (h : I.To W.k work p J)
    {c : Carrier C} {u} (hu : Term W I.axes c u) :
    J.border.mass J.axes u = I.border.mass I.axes u

  appended_stable {T : Tower} [T.Laws] {C : Sheet} [C.Length] [C.Ranked] [C.Ab]
    [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Biexact] [C.Linear KB] [C.Compatible KB]
    {W : World T C} [W.Good]
    {I J : Stage} {work p} (sub : work ⊆ W.pool)
    (hi : I.Valid W.k work p) (h : I.To W.k work p J)
    {r Z w} (hd : Disjoint J.axes r) (hz : W.k.Cross p r Z) (hw : W.Valid r w)
    {c : Carrier C} {u} (hu : Term W (I.axes ∪ r) c u) :
    J.border.μ * len (u (J.axes ∪ r) ∅ (J.border.appendWidth Z w)) =
      I.border.μ * len (u (I.axes ∪ r) ∅ (I.border.appendWidth Z w))

namespace Term
export Appending
  (dot_deg tendsto_ratio append_point append_curve spectator mass_stable appended_stable)
end Term

namespace Lane.Valid
export Appending (append_lane)
end Lane.Valid

end OAI.NumberTheory.BSD.RADCOM.C05.Post
