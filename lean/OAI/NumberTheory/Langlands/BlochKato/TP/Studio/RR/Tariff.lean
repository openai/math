module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Rebate
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Hush
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Spill

/-!
# Affine cost above threshold of disc shadows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {L : Type*} [ConditionallyCompleteLattice L] [Ranked L] [OrderBot L] [Valley L]
variable {t : Weight} {W : Box (Pole K) → L} {i j : ℕ} {B C : Box (Pole K)}

/-- Denominator for the quotient where affine rate applies. -/
abbrev shadow (W : Box (Pole K) → L) (i j : ℕ) (F : Profile K) :=
  sieve W i j (Reads F)

namespace Price
variable {R : Rates K} (h : Price (coin R) t W) (ne : i ≠ j)
include h ne

theorem shadow_zero [HaveEdgeGeometry] : shadow W i j 0 = W := by
  have hb : ∃ T, (0 : Seam K).InBox T := ⟨0, fun _ n => (n rfl).elim⟩
  have eq : (0 : Seam K).profile le_rfl hb = 0 := by ext; rfl
  funext B
  rw [← eq]
  exact (h.toRect.sieve_profile ne _ _ _).trans (congrFun (h.toRect.soak_zero ne) _)

variable {F : Profile K} {e m : ℝ} {x y : Pole K}
open Rectangular (duet duet_def)

omit [OrderBot L] [Valley L] in
theorem shadow_pull (g : Gentle F) (hy : 0 ≤ y) :
    W (cut B j y) ⊓ shadow W i j F B = shadow W i j F (cut B j y) := by
  have nn : 0 ≤ (Pi.single true y : Bool → Pole K) := by
    rintro (_|_) <;> simp [hy]
  have q := h.pull (d := cut B j y) (F := F) ne g nn
  have eq : cut B j y + duet i j (Pi.single true y) = B := by
    simp [duet_def, cut]
  rwa [eq] at q

omit [Valley L] in
/-- Dimension of quotient by disc tests at a large box. -/
theorem shadow_gap (g : Disc R e m F) (wi : e < (t.atBox B).w i)
    (wj : e < (t.atBox B).w j) :
    gap (W B) (shadow W i j F B) =
      ((((t.atBox B).w i + (t.atBox B).w j) * F.mass - F.mass^2) + R.energy F) *
        (t.atBox B).coeff {i,j} := by
  have q := h.high ne (F := F) g.rate.gentle (coin_rate g.rate) wi wj
  change rk (shadow ..) = _ at q
  have nn := g.pos.le.trans g.small
  rw [gap_sub sieve_le, q, h.len, Weight.vol_two _ ne, max_eq_left (nn.trans wi.le),
    max_eq_left (nn.trans wj.le), g.dual]
  ring

omit [Valley L] in
/-- Change in shadow gap under lowering j. -/
theorem shadow_change (g : Disc R e m F) (hy : 0 ≤ y)
    (wi : e < (t.atBox B).w i) (wj : e + mass y < (t.atBox B).w j) :
    gap (W B) (shadow W i j F B ⊔ W (cut B j y)) =
      mass y * F.mass * (t.atBox B).coeff {i,j} := by
  have wj' := (le_add_of_nonneg_right (money hy)).trans_lt wj
  have same : gap (W (cut B j y)) (shadow W i j F B) =
      gap (W (cut B j y)) (shadow W i j F (cut B j y)) := by
    rw [gap, h.shadow_pull ne g.rate.gentle hy, gap_sub sieve_le]
  rw [gap_rest (h.toRect.below hy), h.shadow_gap ne g wi wj', same,
    h.shadow_gap ne g (by rwa [t.w_away ne.symm]) (by rw [t.w_cut]; linarith),
    t.w_cut, t.w_away ne.symm, t.coeff_cut (by simp)]
  ring

variable [HaveEdgeGeometry]

theorem rebate_high {a} (g : Gentle F) (rb : Rebate R F a e x y)
    (wi : 2*a < (t.atBox B).w i) (wj : 2*a < (t.atBox B).w j) :
    W (cut B i x) ≤ shadow W i j F B ⊔ W (cut B j y) := by
  have q := h.guard ne rb.guard g Gentle.zero Gentle.zero wi wj
  change shadow W i j 0 (B - duet i j (Pi.single false x)) ≤
    shadow W i j F (B - duet i j 0) ⊔ shadow W i j 0 (B - duet i j (Pi.single true y)) at q
  rw [h.shadow_zero ne, map_zero] at q
  simpa [duet_def, cut] using q

/-- Descend the guard to moderate width on i using an away-from-penalty
boost there. The image of that penalty at large width is inside the
denominator; so the small box surjects onto the large quotient by CRT.
Sizes agree by the change formula, giving pullback. -/
theorem redeem {a} (g : Disc R e m F) (rb : Rebate R F a e x y)
    (lt : e < a) (wi : a ≤ (t.atBox B).w i) (wj : 2*a < (t.atBox B).w j) :
    W (cut B i x) ≤ shadow W i j F B ⊔ W (cut B j y) := by
  have nn := g.pos.trans_le g.small
  have ap := nn.trans lt
  have hx := rb.nn.trans rb.le
  have cost : e + mass y ≤ 2*a := by rw [rb.width]; linarith
  obtain ⟨u,d,w⟩ := fresh hx (show 0 ≤ 2*a by linarith)
  let C := cut B i (-u)
  have eq : cut C i u = B := by rw [← cut_add, neg_add_cancel, cut_zero]
  have le : B ≤ C := eq ▸ cut_le d.right
  have cw : (t.atBox C).w i = (t.atBox B).w i + 2*a := by
    rw [t.w_cut, map_neg, w, sub_neg_eq_add]
  have ci : 2*a < (t.atBox C).w i := by linarith
  have cj : 2*a < (t.atBox C).w j := wj.trans_le (t.w_mono le)
  let D := shadow W i j F C ⊔ W (cut C j y)
  have high : W (cut C i x) ≤ D := h.rebate_high ne g.rate.gentle rb ci cj
  have sp : W C ≤ W B ⊔ D := by
    have crt := h.toRect.crt (B := C) (i := i) d.symm (by linarith [rb.upper])
    rw [eq] at crt
    exact crt.ge.trans (sup_le_sup le_rfl high)
  have hit : W (cut B i x) ≤ W B ⊓ D :=
    le_inf (h.toRect.below hx) ((h.toRect.mono (cut_mono le)).trans high)
  refine hit.trans (pull_down (sup_le sieve_le (h.toRect.below rb.nn))
    (sup_le_sup (h.toRect.sieve_mono le) (h.toRect.mono (cut_mono le))) sp ?_)
  rw [h.shadow_change ne g rb.nn (lt.trans_le wi) (cost.trans_lt wj),
    h.shadow_change ne g rb.nn (by linarith) (cost.trans_lt cj), t.coeff_cut (by simp)]

end Price
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
