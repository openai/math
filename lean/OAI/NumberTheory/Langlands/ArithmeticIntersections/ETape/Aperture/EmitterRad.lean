module

public import OAI.NumberTheory.Langlands.PortAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OffPitch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PlacesGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfile
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Auxiliary radices give local MDS on a fitting pair
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

open FundamentalCurve.Jet Filter
open scoped Ac

namespace Aperture

/-- Auxiliary theorem input: at full tapes we can pass between fitting widths. -/
class JetInput : Prop where
  jet {R : Arith} [R.Ambient] {P : PrimePlaces R} {L : ℝ} {t : Tape P L} :
    t.Valid → t.Full → ∃ l : t.Label Unit, l.Valid ∧ RadWindow l .tape

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {p : Nat.Primes} {B C : Box L} {w a b : ℝ}

lemma primal [JetInput] [R.Ambient] (h : t.Valid) (f : t.Full) (u : t.uses = Set.univ)
    (fit : B.mass + C.mass ≤ w)
    (off : ∀ j : ℤ, Disjoint (B.band.shift (j * logPrime p)).region C.band.region)
    (hab : a ≤ b) :
    (t.evR p B w a b).ker ⊔ (t.evR p C w a b).ker = ⊤ := by
  have hp : p ∈ t.uses := by rw [u]; trivial
  obtain ⟨q,hq⟩ := exists_ne p
  have qu : q ∈ t.uses := by rw [u]; trivial
  have := h.places.spec hp
  obtain ⟨l,v,r⟩ := JetInput.jet h f
  obtain ⟨z,k,g⟩ := ((eventually_ge_atTop w).and (h.off_sp hp B C off hab)).exists
  have hw : 0 ≤ w := (add_pos B.mass_pos C.mass_pos).le.trans fit
  let K (w : ℝ) (x : Profile Unit) := P.sp p a b (t.T w) (l.kernel w x)
  let m := (P.reduce p a b).map (t.radT q w z)
  have rad {x : Profile Unit} (e : x.mass ≤ w) : m.QuotIso (K w x) (K z x) :=
    r e qu k (h.places.coprime hp qu hq.symm) (P.spec p) a b
  have full : K z B.profile ⊔ K z C.profile = ⊤ := by
    simp only [K,v.kernel_profile h (hw.trans k)]
    exact g
  have sm (D : Box L) (ed : D.mass ≤ w) :
      m.pull (K z D.profile) ≤ (t.evR p D w a b).ker := by
    rw [(rad (x := D.profile) (by rwa [Box.mass_profile])).pull]
    unfold K
    rw [v.kernel_profile h hw, ← (t.evR p D w a b).pull_bot, ← h.places.sp_bot hp a b (t.S D w)]
    exact Mor.push_le_iff.mp (h.places.push_sp_le hp a b (t.ev D w) (Mor.push_ker _).le)
  apply top_unique
  refine le_trans ?_ (sup_le_sup (sm B ((le_add_of_nonneg_right C.mass_pos.le).trans fit))
    (sm C ((le_add_of_nonneg_left B.mass_pos.le).trans fit)))
  have ms : ((B.profile ⊔ C.profile : Profile Unit)).mass ≤ w := by
    apply le_trans _ fit
    rw [← Box.mass_profile (G:=Unit), ← Box.mass_profile (G:=Unit) C, ← Profile.mass_sup_add_mass_inf]
    exact le_add_of_nonneg_right (Profile.mass_nonneg _)
  rw [← (rad ms).pull_sup, full, Mor.pull_top]
  all_goals
    apply h.places.sp_mono hp
    rw [(v.kernel_laws h (hw.trans k)).sup]
  · exact inf_le_left
  · exact inf_le_right

end Aperture

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
