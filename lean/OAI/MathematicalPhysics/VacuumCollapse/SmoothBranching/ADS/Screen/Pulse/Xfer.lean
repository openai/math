module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.HearDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.JointCore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Transfer at the bottom of the pulse range

For ADS qpre. As one lowers frequency into the overlap of high-frequency
and outer solver budgets, transfer a parcel to ordinary matched profiles.
This uses a finer width plan, deep at small values of one null coordinate.
The packet is spatially supported where one null coordinate is indeed small.
In the midsection, radial front localization transfers to actual bulk
localization.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab Echo

variable [Request] [Design] [Block] [Loom]

/-- Range upon transfer. -/
abbrev Stage.refinery (S : Stage) (X : Plan) : Range :=
  ⟨s 486, X, S.Q, S.w, burner⟩

class XferTheory : Prop where
  full {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
      [Reps A B] [AddCommGroup B] [Module ℝ B] [RepsCart A B]
      {S : Stage} {T : BandSpec} {X : Plan} {v} {m : TField A} :
    Parcel S T m → S.OK → T.OK → T.r ≤ s 461 →
    (S.refinery X).Valid 14 → X.Refines S.P →
    (∀ t, Price (s 450) (K.sin t) → Price (s 480) (X.s.L t)) →
    (∀ θ x, x ∈ shell gate 1 → Price v (m θ x)) →
    (S.refinery X).Full 14 v m

namespace Parcel
export XferTheory (full)
end Parcel

/-- If the local temporal width sees a center short pulse,
it must be very narrow. -/
theorem near_disc {S : Stage} {T : BandSpec} {X : Plan} {k : ℝ} {u j t : K}
    (hs : S.OK) (hT : T.OK) (hx : X.Valid k)
    (deep : ∀ w, Price (s 450) (K.sin w) → Price (s 480) (X.s.L w))
    (hj : IntK j) (hu : Price (-T.β) (T.N * (u - S.G.vertex - K.pi * j)))
    (hd : u ∈ Hear.timeDisc X t) : Price (s 480) (X.s.L t) := by
  have hz := hs.price .plus 0 0 (KSph.toSph 0)
    (subset_kThick ⟨le_rfl, (half_pos K.pi_pos).le⟩)
  rw [hs.start,mul_zero,sub_zero] at hz
  unfold BandSpec.N at hu
  rw [mon_neg] at hu
  have he := (ExactPrice.mon T.r).price.mul hu
  rw [mul_inv_cancel_left₀ (mon_pos _).ne'] at he
  have h := deep u (price_sin_iff.mpr ⟨j,hj,by
    rw [mul_comm j, ← sub_add_cancel u S.G.vertex, add_sub_right_comm]
    exact (he.mono (by price [hT.buffer.2,hT.high])).add (hz.mono (by price []))⟩)
  obtain ⟨_,ht⟩ := hx.strip.width.exactAt t
  exact ht.price.mono (h.le (hx.strip.width.exact_of_rel hx.pos ht hd.price).low)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse
