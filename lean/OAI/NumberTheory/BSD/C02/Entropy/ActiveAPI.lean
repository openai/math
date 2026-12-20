module

public import OAI.NumberTheory.BSD.C02.Entropy.StencilOps

public section
namespace OAI.NumberTheory.BSD.C02

open HeckeWeil.AR

class ActiveAPI : Prop where
  active {s : Scale} {K : NF} {P : FullPages s.ent K} {v : K.Pl} {t : Tower v}
      (S : Stencil P t)
      {F : NF} (hF : F ≤ K) (X : Coord s) (N : Modulus)
      {D : ℝ} (hD : 0 ≤ D) {k : ℕ}
      (B : Box) (A : Finset F.Gal)
      (he : Enough v.1 k B D)
      (ha : B.h * Real.log v.1.val ≤ N.w) :
    len (S.send D N (t.slot hF X k B A D)) = D * X.mult * A.card * B.m
  active_size_sq {s : Scale} {K : NF} {P : FullPages s.ent K} {v : K.Pl} {t : Tower v}
      (S : Stencil P t)
      {F : NF} (hF : F ≤ K) (X : Coord s) (N : Modulus)
      {D : ℝ} (hD : 0 ≤ D) {k : ℕ}
      (B : Box) (A : Finset F.Gal)
      (he : Enough v.1 k B D)
      (ha : B.h * Real.log v.1.val ≤ N.w) :
    size (P.loc (S.send D N (t.slot hF X k B A D))) ^ 2 =
      D ^ 2 * X.mult * A.card * B.m
  active_family {s : Scale} {K : NF} {P : FullPages s.ent K} {v : K.Pl} {t : Tower v}
      (S : Stencil P t)
      {F : NF} (hF : F ≤ K) (X : Coord s) (N : Modulus)
      {D : ℝ} (hD : 0 ≤ D) {k : ℕ}
      {ι : Type} (s₀ : Finset ι) (B : ι → Box) (A : ι → Finset F.Gal)
      (he : ∀ i ∈ s₀, Enough v.1 k (B i) D)
      (ha : ∀ i ∈ s₀, (B i).h * Real.log v.1.val ≤ N.w)
      (hi : (s₀.inf (fun i ↦ t.slot hF X k (B i) (A i) D)).col =
        ∑ i ∈ s₀, (t.slot hF X k (B i) (A i) D).col) :
    len (s₀.sup (fun i ↦ S.send D N (t.slot hF X k (B i) (A i) D))) =
      ∑ i ∈ s₀, D * X.mult * (A i).card * (B i).m

namespace Stencil
export ActiveAPI (active active_size_sq active_family)
end Stencil

end OAI.NumberTheory.BSD.C02
