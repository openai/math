module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Tau
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rings
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.RealBasic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# The real scalar action and rounding for the integral lattices
-/

namespace BSD.Probe.Stone.Privacy

open RAb P3.Vol

variable {P : Probe.{0}} [P.Saturated] {B : P.Stone}
variable {q S : B.Privacy}

variable (q) in
lemma exists_WArch :
    ∃ g : Banach ℝ q.WR, (∀ r, g.ball r = q.Rball r) ∧ (∀ r, g.scalar r = q.rsmul r) := by
  exact ⟨q.WRBan.gauge,fun _ => rfl, fun _ => rfl⟩

variable (q) in
@[instance_reducible]
def WArch : Ban ℝ P where
  obj := q.WR
  gauge := q.exists_WArch.choose

lemma WArch_ball (q : B.Privacy) (r : ℝ) :
    q.WArch.ball r = q.Rball r := q.exists_WArch.choose_spec.1 r

lemma WArch_scalar (q : B.Privacy) (r : ℝ) :
    q.WArch.scalar r = q.rsmul r := q.exists_WArch.choose_spec.2 r

theorem arch_scalar (h : q ≤ S) (r : ℝ) :
    (S.arch h).scalar r ≫ (S.RGroup q).arrow =
      (S.RGroup q).arrow ≫ q.rsmul r := by
  rw [← WArch_scalar]
  exact Ban.linear (X := S.arch h) (Y := q.WArch) (S.RGroup q).arrow r

theorem arch_ball_labels (h : q ≤ S) {r : ℝ} (hr : 0 ≤ r)
    {U : P.C} (w : (S.arch h).obj U) :
    (S.arch h).ball r w ↔
      Loc (fun {V} (a : V ⟶ U) =>
        ∃ x, S.RRead x ∧ (∀ u, x u ∈ Set.Icc 0 r) ∧
          q.Rcls x = q.WR.res a ((S.RGroup q).arrow w)) := by
  rw [arch_ball,Part.preimage_apply]
  refine ⟨loc_bounded h ((S.RGroup q).arrow_part w) hr, fun hx => ?_⟩
  rw [Rball_apply,max_eq_left hr]
  exact hx.mono (by rintro _ _ ⟨x,-,h⟩; exact ⟨x,h⟩)

theorem arch_ibox (h : q ≤ S) (r : ℝ) :
    (((S.arch h).ball r).preimage (S.incl q)).image
      (S.group q ℤ).arrow = S.ibox q ⌊r⌋₊ := by
  rw [arch_ball,incl_box h]

theorem arch_discrete (h : q ≤ S) {r : ℝ} (hr : r < 1) :
    ((S.arch h).ball r).preimage (S.incl q) = ⊥ := by
  apply bot_unique
  rw [← Part.image_le_image_iff (S.group q ℤ).arrow, arch_ibox, Nat.floor_eq_zero.mpr hr,
    ibox_zero]
  exact bot_le

theorem arch_approx (h : q ≤ S) {r : ℝ} (hr : 1 < r) :
    ⊤ ≤ Part.image ⊤ (S.incl q) + (S.arch h).ball r := by
  rw [arch_ball]
  exact incl_approx _ _ hr

end BSD.Probe.Stone.Privacy

namespace BSD.P2.Realization

open Probe P3.Vol

variable (R : Realization) (D : R.Rect)

theorem V_discrete {r : ℝ} (hr : r < 1) :
    ((R.V D).arch.ball r).preimage (R.V D).incl = ⊥ :=
  Stone.Privacy.arch_discrete (R.q_le_field D) hr

theorem V_round :
    ⊤ ≤ RAb.Part.image ⊤ (R.V D).incl + (R.V D).arch.ball 1 := by
  change ⊤ ≤ _ + ((R.field D).arch (R.q_le_field D)).ball 1
  rw [Stone.Privacy.arch_ball]
  exact Stone.Privacy.compare_round (R.q_le_rect D)

open RAb

/-- Real analogue of embed. -/
@[instance_reducible]
def archEmbed : (R.V D).arch.obj ⟶ R.q.up.WR :=
  ((R.field D).RGroup R.q.up).arrow

instance : Mono (R.archEmbed D) :=
  inferInstanceAs (Mono (Subobject.arrow _))

@[reassoc] theorem incl_archEmbed :
    (R.V D).incl ≫ R.archEmbed D = R.embed D (.of ℤ ℤ) ≫ R.q.up.Wι :=
  Stone.Privacy.incl_arrow ..

@[reassoc] theorem V_scalar (r : ℝ) :
    (R.V D).arch.scalar r ≫ R.archEmbed D =
      R.archEmbed D ≫ R.q.up.rsmul r :=
  Stone.Privacy.arch_scalar (R.q_le_field D) r

theorem V_ball (r : ℝ) :
    (R.V D).arch.ball r = (R.q.up.Rball r).preimage (R.archEmbed D) :=
  Stone.Privacy.arch_ball (R.q_le_field D) r

theorem V_ibox (r : ℝ) :
    (((R.V D).arch.ball r).preimage (R.V D).incl).image (R.embed D (.of ℤ ℤ))
      = (R.field D).ibox R.q.up ⌊r⌋₊ :=
  Stone.Privacy.arch_ibox (R.q_le_field D) r

theorem V_ibox_preimage (r : ℝ) :
    ((R.V D).arch.ball r).preimage (R.V D).incl =
      ((R.field D).ibox R.q.up ⌊r⌋₊).preimage (R.embed D (.of ℤ ℤ)) := by
  rw [← R.V_ibox D r, Part.preimage_image_of_mono]

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
