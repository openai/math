module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.FrobeniusPolynomial
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.DetSpec
import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Descent
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly

open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization

variable [EtLineLocalSurj] [EtLocalBC.{0}] [Finiteness] [Mu.Weil]
  [Fld.Gysin.Available] [Resolution.Available] [Determinant]

variable {k : Type} [Field k] [Finite k] {G : AGp (Sp k)}

open Polynomial

private lemma av (a : G.AbVar) {d : ℕ} (hd : ∀ x, G.alg.π.rdim x = d) :
    (poly G).natDegree = 2*d ∧ (poly G).eval 0 = ((Nat.card k : ℚ)^d)⁻¹ := by
  obtain ⟨ℓ,_,hl⟩ := exists_ell k
  let i := algebraMap k (AlgebraicClosure k)
  have := Tate.finiteV _ _ (finite_torsion a.toGood (Sp.pt i) hl)
  obtain ⟨τ,ht⟩ := exists_geo i
  obtain ⟨σ,hs⟩ := exists_arith i
  obtain ⟨p,n,_,q⟩ := exists_size k
  let f := (q.cart G).fr
  have := a.smooth
  have rank (x) : f.alg.hom.finrank x = Nat.card k ^ d := by
    rw [AGp.Cart.fr_finrank,hd,q.card]
  obtain ⟨dim,_,det⟩ := Determinant.geometry hl a i hd f
  let u := G.map τ (fixes_geo i τ ht)
  have cp : (poly G).map (algebraMap ℚ ℚ_[ℓ]) = (Tate.map ℓ u).charpoly :=
    (polynomial (G.cart _) a.toGood hl ht).2.2
  constructor
  · rw [← natDegree_map (f := algebraMap ℚ ℚ_[ℓ]),cp,LinearMap.charpoly_natDegree,dim]
  · have e : u.comp (f.pt _) = AddMonoidHom.id _ := by
      refine AddMonoidHom.ext fun x => ?_
      change G.map τ (fixes_geo i τ ht) ((q.frob G).pt _ x) = x
      rw [q.frob_pt hs, AGp.map_map]
      exact (DFunLike.congr_fun (AGp.map_congr (show τ.comp σ = RingHom.id _ from
        RingHom.ext fun z => by simp [hs,ht])) _).trans (AGp.map_id _)
    have m : LinearMap.det (Tate.map ℓ u) * LinearMap.det (Tate.map ℓ (f.pt (Sp.pt i))) = 1 := by
      rw [← LinearMap.det_comp, ← Tate.map_comp,e,Tate.map_id]
      exact map_one _
    rw [det rank,Nat.cast_pow,LinearMap.det_eq_sign_charpoly_coeff,dim,
        (even_two_mul d).neg_one_pow,one_mul,← cp,coeff_zero_eq_eval_zero,eval_zero_map] at m
    apply (algebraMap ℚ ℚ_[ℓ]).injective
    rw [map_inv₀,_root_.map_pow,map_natCast]
    exact eq_inv_of_mul_eq_one_left m

public instance : Available where
  result {k} _ _ {G} a := {
    byCounts := by
      obtain ⟨ℓ,_,hl⟩ := exists_ell k
      obtain ⟨τ,ht⟩ := exists_geo (algebraMap k (AlgebraicClosure k))
      exact (polynomial (G.cart (Sp.map (algebraMap k (AlgebraicClosure k)))) a hl ht).2.1
    unique h := h.eq_poly (exists_dim a).choose_spec
    torsion_finite i _ _ hl := finite_torsion a _ hl
    geo i _ _ hl _ ht _ := (polynomial (G.cart (Sp.map i)) a hl ht).2.2
    natDegree h _ hd := (av h hd).1
    eval_zero h _ hd := (av h hd).2
  }

end OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly
