module

public import OAI.NumberTheory.Langlands.BlochKato.Poly.Polar
public import OAI.NumberTheory.Langlands.BlochKato.Poly.Twist

/-!
# Pairing on central twists

Self-duality identifies internal Hom with tensor; restrict perfect
pairing to fixed spaces, where it remains perfect by averaging.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Poly

section

variable {k H G : Type} [Field k] [CharZero k] [Group H] [Finite H] [Group G]

lemma Polarizable.part {X : FRep k (H × G)} {χ : G →* k} {s : k}
    (h : Polarizable X (χ.comp (MonoidHom.snd ..)) s) :
    Polarizable (part X) χ s := by
  let := Fintype.ofFinite H
  obtain ⟨p,h⟩ := h
  refine ⟨(p.restrict (MonoidHom.inr ..)).pull (addBack X),
    (Polar.nd_iff _).mpr fun x k0 => addBack_injective X ?_⟩
  rw [map_zero]
  refine (p.nd_iff.mp h) _ fun y => ?_
  let b : down X →ₗ[k] k := p.b (addBack X x)
  have eq (j : H) : b (act X j y) = b y := by
    change p.b _ _ = _
    rw [← act_addBack X j x]
    exact (p.move (j,1) ..).trans (by change χ 1 * _ = _; rw [_root_.map_one,one_mul])
  have e := k0 (project X y)
  change b (avg X y) = 0 at e
  rwa [avg_apply,map_smul,map_sum, Finset.sum_congr rfl (fun j _ => eq j),
    Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul k, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_smul] at e

end

variable {E F H : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Group H]

lemma View.τ_comm (x : View E) (a : ℚ_[x.v.p.val]) :
    x.τ.val (algebraMap _ _ a) = algebraMap _ _ a :=
  congrFun ((Padic.denseRange_ratCast _).equalizer
    (x.τ.2.continuous.comp (continuous_algebraMap _ _))
    (continuous_algebraMap _ _) (by ext; simp)) a

lemma Family.Healthy.twist_form [PeriodRings] [Finite H] {Y : Family E F H}
    (h : Y.Healthy) (r : E →+* ℝ) (x : View E) {χ : FRep ℂ (H × AbsGal F)}
    (alt : HasAlt χ 1) : Polarizable (Y.twist x χ) (cycloPow F _ 1) 1 := by
  refine Polarizable.part ?_
  have a : Polarizable (transferRep x χ) 1 (-1) := by
    simpa only [map_neg,_root_.map_one] using alt.polar.map_one x.ι.symm.toRingHom
  apply Polarizable.iso (FRep.dual_tensor_hom ..)
  have b : Polarizable (Y.split x) ((cycloPow F _ 1).comp (MonoidHom.snd ..)) (-1) := by
    have b' := (h.real r x.v).polar.map x.τ.val
    unfold split
    convert b'
    · ext g
      simp [cycloPowOver_apply',cycloPow,x.τ_comm]
    · simp
  simpa using (a.iso a.dual).tensor b

end OAI.NumberTheory.Langlands.BlochKato.Poly
