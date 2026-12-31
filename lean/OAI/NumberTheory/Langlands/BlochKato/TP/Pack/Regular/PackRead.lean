module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pack.YPack
public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Regular.RouteCost

/-!
# Passing from reads to caps
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pack.Regular

open ED Cap

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
variable {B : Budget R U} {M : ℕ}

variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable {ι κ : Type} {P : Pack B ι κ}

variable (h : P.Regular)
include h

lemma lift_d {i : ι} {n : κ} {d : U} (hd : d ∈ P.D i n) :
    ∃ a ∈ P.D i n, d ≤ a ∧ P.u i ≤ a := by
  obtain ⟨a, ha, hua⟩ := h.reaches i n
  obtain ⟨b, hb, hdb, hab⟩ := h.directed i n d hd a ha
  exact ⟨_, hb, hdb, hua.trans hab⟩

variable [Algebra K0 R] [B.Scalar] [Quartic] [Package]

lemma capped [NeZero M] {r : ℝ} (hr : 0 < r) {y : Pulse B (J M)} (hy : P.Target y)
    (hx : P.Reads r y) : P.Capped ((r / M) ^ 2) y := by
  let b := (r / M) ^ 2
  have hb : 0 < b := by have := NeZero.pos M; positivity
  obtain ⟨ℓ, rfl⟩ := Color.of_surjective _ y
  refine ⟨ℓ, rfl, fun i => ?_⟩
  obtain ⟨a, hau, he, x, ⟨_, xm, t, rfl, q, hq, hql⟩, ht⟩ := hx i
  rw [show J.tor M _ ℓ = J.tor M _ t + J.tor M _ (ℓ - t) by
    rw [map_sub, add_comm, sub_add_cancel]]
  refine ⟨_, hq.plus (J.caps_reference _), ?_, fun n => ?_⟩
  · refine ((h.mid i).cost_sensor _ _).plus le_rfl ?_ ?_
    · exact fun j k => he ((hql j k).1)
    · apply (h.mid i).reference_sensor
      rw [map_sub]
      exact sub_mem (hy.mid i) (Color.part_mono he xm)
  · obtain ⟨d, hd, hyx⟩ := ht n
    obtain ⟨u, hu, hdu, huu⟩ := h.lift_d hd
    refine ⟨u, hu, ((h.test i n).cost_route_zero _).plus hb.le ?_ ?_⟩
    · exact hql.mono (((h.test i n).low_le_route hb).trans
        ((h.test i n).route_mono (hau.trans huu) le_rfl le_rfl))
    · exact (h.test i n).reference_route hb.le (by
        rw [map_sub]
        exact (h.test i n).pulse_mono hdu le_rfl hyx)

end OAI.NumberTheory.Langlands.BlochKato.TP.Pack.Regular
