module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.TiltCompat
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.Via
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Defs
import OAI.NumberTheory.BSD.RADCOM.Pressure.Pens
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Slope
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Indic
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.CylinderFlag

/-!
# Penalties as tilts

`asFlags` converts nonnegative penalties to tilt flags.
Consequences of tilted compatibility for penalties.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} [C.Length] [C.Complete] {ι κ : Type*}

namespace Pens
variable (p : Pens ι C.Cut)

/-- Penalty flags, score 0 on target and `-weight` on quotient. -/
def asFlags (U : C.Cut) (i : ι) : U.Flag :=
  shift (dil (p.w i) (indic (U.bound (p.tgt i)))) (-p.w i)

lemma asFlags_append (q : Pens κ C.Cut) (U : C.Cut) :
    (p.append q).asFlags U = Sum.elim (p.asFlags U) (q.asFlags U) := by
  ext i; cases i <;> rfl

lemma simple_asFlags (U : C.Cut) (i : ι) : Simple (p.asFlags U i) :=
  ((simple_ind _).dil _).shift _

lemma asFlags_map {D : Sheet} [D.Length] [D.Complete] {U : C.Cut} {V : D.Cut}
    {c : ℝ} {f : C.Cut → D.Cut} {g : U.Flag → V.Flag} (via : Via c f g)
    (le : ∀ i, p.tgt i ≤ U) :
    (p.map f).asFlags V = fun i => g (p.asFlags U i) := by
  funext i
  have eq : f (U.bound (p.tgt i)) = (V.bound ((p.map f).tgt i) : D.Cut) := by
    change f (_ ⊓ U) = f (p.tgt i) ⊓ V
    rw [inf_eq_left.mpr (le i), inf_eq_left.mpr (via.le (le i))]
  simp only [asFlags, via.map_shift, via.map_dil, via.map_indic eq]
  rfl

variable {p}

lemma Nonneg.pair_asFlags (h : p.Nonneg) {U : C.Cut} (i : ι) (X : Set.Iic U) :
    pair (p.asFlags U i) (indic X) =
      -(p.w i * (len (X : C.Cut) - len (X.val ⊓ p.tgt i))) := by
  rw [asFlags, pair_shift_left, pair_dil_left (h i), pair_indic, len_indic]
  change _ * len ((p.tgt i ⊓ U) ⊓ X.val) + _ * len X.val = _
  rw [inf_assoc, inf_eq_right.mpr (show X.val ≤ U from X.property), inf_comm]
  ring

end Pens

variable [Fintype ι] [Fintype κ]

namespace Deg
variable {D : Deg C.Cut ℝ} {U : C.Cut} {p : Pens ι C.Cut}

lemma same_penalize_tilt (le : ∀ ⦃X⦄, D.Reg X → X ≤ U) (hp : p.Nonneg) :
    (D.penalize p).Same (D.tilt (p.asFlags U)) where
  iff _ := .rfl
  eq {X} hx := by
    rw [deg_tilt_of_le _ _ (le hx)]
    simp only [penalize, Pens.loss, hp.pair_asFlags, Finset.sum_neg_distrib, sub_eq_add_neg]

namespace FullOn
variable (h : D.FullOn U)
include h

lemma slope_penalize_tilt (hp : p.Nonneg) :
    (D.penalize p).slope = (D.tilt (p.asFlags U)).slope :=
  (same_penalize_tilt (fun _ => h.le) hp).slope

lemma P_tilt (hp : p.Nonneg) (t : ℝ) : D.P p t = (D.tilt (p.asFlags U)).slope.call (-t) := by
  rw [P, (h.tilt _).call]
  exact congrFun (same_penalize_tilt (fun _ => h.le) hp).H _

end FullOn
end Deg

namespace Coh.TiltCompat

variable {W : Coh} [W.Strict] [W.Metric] [W.TiltCompat] {A B : W.C.Ob}
    (ha : W.Bundle A) (hb : W.Bundle B) {p : Pens ι W.G.Cut}
include ha hb

lemma penalize_left (hp : p.Nonneg) (le : ∀ i, p.tgt i ≤ (W.η.ob A).full) :
    ((W.D (A * B)).penalize (p.map (· * (W.η.ob B).full))).slope =
      ((W.D A).penalize p).slope * W.slope B := by
  have h := (ha.mul hb).fullOn' (W.η.ob_mulT A B)
  rw [h.slope_penalize_tilt (hp.map _), ha.fullOn.slope_penalize_tilt hp,
    p.asFlags_map (Ob.via_lFlag _ _).toVia le]
  exact left ha hb rfl rfl _

lemma penalize_right (hp : p.Nonneg) (le : ∀ i, p.tgt i ≤ (W.η.ob B).full) :
    ((W.D (A * B)).penalize (p.map ((W.η.ob A).full * ·))).slope =
      W.slope A * ((W.D B).penalize p).slope := by
  have h := (ha.mul hb).fullOn' (W.η.ob_mulT A B)
  rw [h.slope_penalize_tilt (hp.map _), hb.fullOn.slope_penalize_tilt hp,
    p.asFlags_map (Ob.via_rFlag _ _).toVia le]
  exact right ha hb rfl rfl _

lemma penalize_mixed {q : Pens κ W.G.Cut}
    (hp : p.Nonneg) (hq : q.Nonneg)
    (le : ∀ i, p.tgt i ≤ (W.η.ob A).full) (le' : ∀ j, q.tgt j ≤ (W.η.ob B).full) :
    ((W.D (A * B)).penalize
      ((p.map (· * (W.η.ob B).full)).append (q.map ((W.η.ob A).full * ·)))).slope =
      ((W.D A).penalize p).slope * ((W.D B).penalize q).slope := by
  have h := (ha.mul hb).fullOn' (W.η.ob_mulT A B)
  rw [h.slope_penalize_tilt ((hp.map _).append (hq.map _)),
    ha.fullOn.slope_penalize_tilt hp, hb.fullOn.slope_penalize_tilt hq,
    Pens.asFlags_append,
    p.asFlags_map (Ob.via_lFlag _ _).toVia le,
    q.asFlags_map (Ob.via_rFlag _ _).toVia le']
  exact mixed ha hb rfl rfl _ _

end Coh.TiltCompat
end OAI.NumberTheory.BSD.RADCOM
