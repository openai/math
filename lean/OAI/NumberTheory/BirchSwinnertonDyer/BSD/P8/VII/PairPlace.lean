module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Reduction.Place

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII

open BSDSpec.P8.VII Polynomial Coord Classes

variable {K k : Type} [Field K] [Field k]
variable [IsAlgClosed K] [IsAlgClosed k]
variable [Healthy K] [Healthy k]

namespace PairPt

/-- Pair as a divisor class. -/
def toClass (p : PairPt K) : Classes K := cl (packet p.u p.v)

theorem toClass_rep (p : PairPt K) :
    p.toClass.rep = packet p.u p.v :=
  Classes.rep_eq (packet_canonical p.toMum)

theorem rep_poly (p : PairPt K) :
    fiberPoly p.toClass.rep = p.u := by
  rw [toClass_rep]
  exact packet_fiber p.toMum

theorem toClass_injective : Function.Injective (toClass (K := K)) :=
  fun _ _ h => toMum_injective (mum_bijective.injective h)

theorem toClass_size (p : PairPt K) : p.toClass.size = 2 := by
  rw [size, toClass_rep, packet_card, udeg]

theorem range_toClass (x : Classes K) :
    x ∈ Set.range toClass ↔ x.size = 2 := by
  constructor
  · rintro ⟨p, rfl⟩; exact p.toClass_size
  · obtain ⟨d, e⟩ := mum_bijective.surjective x
    rw [← e]
    dsimp only
    rw [size_eq (packet_canonical d), packet_card]
    intro h
    obtain ⟨p, rfl⟩ := exists_toMum h
    exact ⟨p, rfl⟩

theorem toClass_map (i : K →+* k) (p : PairPt K) :
    (p.map i).toClass = change i p.toClass := by
  rw [toClass, toClass, map_u, map_v, packet_map p.divides, change_cl]

end PairPt

namespace Reduction

open PairPt

variable {V : ValuationSubring K} (π : V →+* k) [IsLocalHom π]

theorem specialize_pair (p : PairPt V) :
    specialize π (p.map V.subtype).toClass = (p.map π).toClass := by
  rw [toClass, specialize_cl, toClass]
  congr 1
  apply eq_packet
  · rw [map_u p π]
    apply roots_reduce π (p.monic.map π).ne_zero
    rw [packet_x (p.map V.subtype).divides, map_u]
  · intro q hq
    obtain ⟨q, h, rfl⟩ := lift_of_mem π hq
    have e := packet_y (p.map V.subtype).divides h
    rw [Cpt.map_x, Cpt.map_y, map_v, eval_map_apply] at e ⊢
    rw [inj e]

theorem integral_cut {D : Multiset (Cpt K)} {v : K[X]} (h : D ≤ (cut v).zeros)
    (ht : Thin (reduce π D)) (hd : v.degree < (reduce π D).card) :
    ∃ w : Polynomial V, w.map V.subtype = v := by
  obtain ⟨g, c, hc, e, hn⟩ := normalize_coord π (cut_ne v)
  have hr : g.re.map V.subtype = C c * -v := by
    simpa using congrArg QuadraticAlgebra.re e
  have hi : g.im.map V.subtype = C c := by
    simpa using congrArg QuadraticAlgebra.im e
  let a := g.im.coeff 0
  have ha : V.subtype a = c := by
    simpa [coeff_map] using congrArg (fun u => u.coeff 0) hi
  have hi' : g.im = C a := by
    apply Polynomial.map_injective V.subtype inj
    rw [hi, map_C, ha]
  have hle : reduce π D ≤ (base π g).zeros := by
    rw [← reduce_zeros hn, e, zeros_mul (by simp [hc]) (cut_ne _), zeros_const hc, zero_add]
    exact reduce_mono π h

  -- If the reduction is scalar, it must contain the vertical product.
  have nz : π a ≠ 0 := by
    intro h0
    have he : base π g = emb (g.re.map π) :=
      QuadraticAlgebra.ext rfl (by simp [hi', h0])
    rw [he] at hn hle
    rw [Ne, emb_eq_zero] at hn
    have := degree_le_of_dvd (ht.fiber_divides hn hle) hn
    rw [fiberPoly_degree] at this
    have hdeg := (hd.trans_le this).trans_le degree_map_le
    rw [← degree_map_eq_of_injective inj g.re, hr, degree_C_mul_of_isUnit hc.isUnit,
      degree_neg] at hdeg
    exact lt_irrefl _ hdeg
  obtain ⟨b, hb⟩ := (isUnit_of_map_unit π a nz.isUnit).exists_left_inv
  refine ⟨-(C b * g.re), ?_⟩
  rw [Polynomial.map_neg, Polynomial.map_mul, map_C, hr, ← mul_assoc, ← map_mul,
    ← ha, ← map_mul, hb, map_one, map_one, one_mul, neg_neg]

theorem pair_lift (x : Classes K) (hx : (specialize π x).size = 2) :
    ∃ p : PairPt V, (p.map V.subtype).toClass = x := by
  have e : specialize π x = cl (reduce π x.rep) := by rw [← specialize_cl, cl_rep]
  rw [e] at hx
  have hle : 2 ≤ (reduce π x.rep).card := hx ▸ size_min (reduce π x.rep)
  have hsize : x.rep.card ≤ 2 := x.size_le
  obtain ⟨D, hD⟩ := (small_or_lift π x.rep).resolve_left (by omega)
  have heq : (reduce π x.rep).card = x.rep.card := by
    rw [← hD, reduce_map]; simp
  have hs : x.rep.card = 2 := by omega
  have ht : Thin (reduce π x.rep) := by
    have h := (cl (reduce π x.rep)).canonical.thin
    rwa [rep_eq_of_size (by rw [hx, heq]; exact hsize)] at h

  obtain ⟨v, hv⟩ := x.canonical.thin.exists_interp
  obtain ⟨w, hw⟩ := integral_cut π hv.le ht (by rw [heq]; exact hv.deg)
  have hdw : w.degree < 2 := by
    rw [← degree_map_eq_of_injective inj w, hw]
    simpa [hs] using hv.deg
  have hu : (fiberPoly D).map V.subtype = fiberPoly x.rep := by
    rw [fiberPoly_map, hD]
  have hdu : (fiberPoly D).natDegree = 2 := by
    rw [← natDegree_map_eq_of_injective inj (fiberPoly D), hu, fiberPoly_natDegree, hs]
  have hd : fiberPoly D ∣ quintic V - w ^ 2 := by
    rw [← modByMonic_eq_zero_iff_dvd (fiberPoly_monic D)]
    apply Polynomial.map_injective V.subtype inj
    rw [map_modByMonic _ (fiberPoly_monic D), Polynomial.map_sub, quintic_map,
      Polynomial.map_pow, hw, hu, Polynomial.map_zero, modByMonic_eq_zero_iff_dvd (fiberPoly_monic _)]
    exact hv.dvd
  obtain ⟨p, hpu, hpv⟩ := exists_of hdu.le (by rw [← hdu]; exact fiberPoly_monic D) hdw hd
  exact ⟨p, by rw [toClass, map_u, map_v, hpu, hpv, hu, hw, ← hv.as_packet, cl_rep]⟩

end Reduction
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII
