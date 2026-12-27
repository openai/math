module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Specimen.Good.Prism
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Mixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GalQP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cycl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Planes.Planes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Purity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Galois
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.LefschetzHodge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GlobTracks
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Specimen.Good.Shade
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.KahlerCompact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Construction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Print
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProperTopology

/-!
# The Fermat-plane anti-class; the volume line

Difference of classes, and nonvanishing by an intersection.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.PoGeo.Planes

open Common Plate CategoryTheory Sing

theorem pull_away {R : Type} [CommRing R] {X Y Z : QP R}
    {i : Y ⟶ X} (j : Z ⟶ X) {c} (h : QP.ClosedCodim i c)
    (s : R →+* ℂ) (dis : ∀ y z, i.pt s y ≠ j.pt s z)
    (M : Type) [AddCommGroup M] (y) :
    j.B s M (h.gysin s M y) = 0 := by
  have e : Filter.principal (Set.range (j.pt s)) ≤
      Filter.principal (Set.range (i.pt s))ᶜ :=
    Filter.principal_mono.mpr (by
      rintro _ ⟨z, rfl⟩ ⟨y, hy⟩
      exact dis y z hy)
  change (pull (j.cont s) M).H ((kι _ M).H (h.support s M y)) = 0
  induction (h.support s M y) using DG.H_induction with
  | cl a ha =>
      rw [DG.Hom.H_cl, DG.Hom.H_cl, DG.cl_eq_zero]
      exact ⟨0, (map_zero _).trans (pull_kι_zero _ e a).symm⟩

variable {K : Type} [Field K] {n : ℕ}
variable {p : Specimen (n+n) K} (h : p.Good) (hp : p = fermat (n+n) K)
variable (s : K →+* ℂ) (A : Type) [CommRing A]

theorem codim (e : Bool) : QP.ClosedCodim (plane h hp e) n :=
  have := plane_closed h hp e
  .of_dim (dim K n) h.dim rfl

/-- Class of one plane. -/
def highlight : h.Y.B s A :=
  (codim h hp false).gysin s A (bOne _ A)

/-- Fermat anti-class. -/
def medal : h.Y.B s A :=
  highlight h hp s A - h.deck.B s A (highlight h hp s A)

theorem medal_anti :
    h.deck.B s A (medal h hp s A) = -medal h hp s A := by
  rw [medal, map_sub, neg_sub, QP.Hom.B_B, h.deck_squared, QP.Hom.B_id]
  rfl

theorem medal_coeff {B : Type} [CommRing B] (f : A →+* B) :
    bCoeff _ f.toAddMonoidHom (medal h hp s A) = medal h hp s B := by
  rw [medal, medal, map_sub, ← QP.Hom.B_bCoeff, highlight,
    QP.ClosedCodim.coeff_gysin, bCoeff_bOne]; rfl

theorem medal_detect :
    (Lawn K n).trace (proj K n) s A
      ((plane h hp true).B s A (medal h hp s A)) = 1 := by
  have := s.charZero
  have h2 : IsUnit (2 : K) := isUnit_iff_ne_zero.mpr two_ne_zero
  rw [medal, highlight, map_sub, QP.Hom.B_B,
    pull_away (_ ≫ h.deck) _ _ (fun _ _ => disjoint h hp h2), sub_zero,
    (codim h hp false).pull_gysin _ (QP.point_codim (dim K n) _) (pullback h hp h2),
    QP.Hom.B_bOne, QP.trace_gysin_point_one _ _ (dim K n)]

theorem medal_ne [Nontrivial A] : medal h hp s A ≠ 0 := by
  intro e
  have q := medal_detect h hp s A
  rw [e, map_zero, map_zero] at q
  exact zero_ne_one q

open Filter

theorem medal_galois (b : K →+* Qbar) [GalTag A] :
    ∀ᶠ g in seat b, h.Y.gact b A g (medal h hp (arch b) A) =
      (cycl A g ^ (-(n:ℤ))).val • medal h hp (arch b) A := by
  filter_upwards [(codim h hp false).eventually_gact_gysin b A,
    QP.eventually_gact_B b h.deck,
    (Lawn K n).eventually_close (seat_drift b)] with g gysin deck close
  have unit : (Lawn K n).gact b A g (bOne _ A) = bOne _ A :=
    (Lawn K n).gact_bCnst b A close 1
  rw [medal, highlight, map_sub, deck, gysin, unit,
    (h.deck.B_linear _ _ A).map_smul,
    ← smul_sub, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]

end BSD.P6.PoGeo.Planes

namespace BSD.P6.PoGeo.Planes

open Common Plate Sing Filter

variable {K : Type} [Field K] {n : ℕ}
variable {p : Specimen (n+n) K} (h : p.Good)

theorem medal_hodge (hp : p = fermat (n+n) K) (s : K →+* ℂ) :
    medal h hp s ℂ ∈ (h.Y.MH s).F n := by
  have high : highlight h hp s ℂ ∈ (h.Y.MH s).F n := by
    refine ((codim h hp false).filtered_gysin s).f n (x := bOne _ ℂ) ?_
    change _ ∈ ((Lawn K n).MH s).F ((n:ℤ) + -n)
    rw [add_neg_cancel]
    exact ((Lawn K n).MH_one s).2.1
  exact sub_mem high ((QP.MH_pull h.deck s).f n high)

public theorem award (hp : p = fermat (n+n) K) (b : K →+* Qbar) :
    ∃ x : h.Y.B (arch b) ℚ,
      x ≠ 0 ∧ h.deck.B (arch b) ℚ x = -x ∧
      bCoeff _ (algebraMap ℚ ℂ).toAddMonoidHom x ∈ (h.Y.MH (arch b)).F n ∧
      ∀ᶠ g in seat b,
        h.Y.gact b ℚ_[2] g (bCoeff _ (algebraMap ℚ ℚ_[2]).toAddMonoidHom x) =
          (cycl ℚ_[2] g ^ (-(n:ℤ))).val • bCoeff _ (algebraMap ℚ ℚ_[2]).toAddMonoidHom x := by
  refine ⟨_, medal_ne h hp _ _, medal_anti h hp _ _, ?_, ?_⟩ <;> rw [medal_coeff]
  · exact medal_hodge h hp (arch b)
  · exact medal_galois h hp ℚ_[2] b

end BSD.P6.PoGeo.Planes

/-! ## The volume line -/

namespace BSD.P6.PoGeo.Specimen.Good

open Plate Sing
open scoped Common.Analytic

variable {d : ℕ} {p : Specimen d ℂ} (h : p.Good)

local notation "here" => RingHom.id ℂ

theorem volform_mem : h.volume_holds.form ∈ h.view.dRF d :=
  h.view.mem_dRF.mpr h.high_volume

public theorem volClass_nz : h.volClass ≠ 0 := by
  have := p.Y_proper
  have : CompactSpace h.space := p.Y.compactSpace_pt_of_universallyClosed _
  obtain ⟨g⟩ : Nonempty (Kahler h.view) := h.Y.nonempty_kahler here
  intro e
  have zero : h.stage.dR.cl _ h.volume_holds.cycle = 0 :=
    h.stage.per_bijective.1 (by rw [map_zero, ← Stage.record_cl]; exact e)
  have flat := g.zero_holo
    ((Scene.holo_top_iff (h.stage.dR_deg.mpr h.volume_deg) h.volume_holds.cycle).mpr
      h.volform_mem) zero
  obtain ⟨x⟩ := h.nonempty_pt
  exact h.volume_ne x (congrFun (congrArg Subtype.val flat) x)

theorem crown (F : (h.Y.B here ℂ).Sub)
    (fit : (h.view.dRF d).Tracks F h.stage.per) :
    h.volClass ∈ F ∧ ∀ x ∈ F, h.deck.B here ℂ x = -x → ∃ c : ℂ, x = c • h.volClass := by
  constructor
  · rw [volClass, Stage.record_cl _ h.volume_holds]
    exact (fit.mem _).mpr (DG.Sub.cl_hIm _ _ h.volform_mem)
  · intro x mem anti
    obtain ⟨a,ca,ma,da,rep⟩ := fit.lift_deg mem (h.anti_deg ℂ anti)
    exact h.span_volClass_of_rep anti (h.stage.holds_val ca) (h.stage.dR_deg.mp da)
      (h.view.mem_dRF.mp ma) (by rw [Stage.record_val _ ca]; exact rep)

public theorem crown_mh :
    h.volClass ∈ (h.Y.MH here).F d ∧ ∀ x ∈ (h.Y.MH here).F d,
      h.deck.B here ℂ x = -x → ∃ c : ℂ, x = c • h.volClass := by
  exact h.crown _ (h.Y.dRF_tracks here h.proj d)

end BSD.P6.PoGeo.Specimen.Good

end OAI.NumberTheory.BirchSwinnertonDyer
