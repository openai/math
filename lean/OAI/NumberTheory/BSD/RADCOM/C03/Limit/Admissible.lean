module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawUI
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Mul

/-!
# Admissible families

Admissibility gives the required rank bound; thus any such family
has a canonical bundle link (using the canonical generic link).
Semistable families are admissible for bounded ranks and bounded slopes.
Semistability and neutrality pass.

Further closure properties later.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Filter Topology

variable {ι : Type*} {U : Ultrafilter ι} {W : ι → Coh}
variable {A B : ∀ i, (W i).C.Ob}

namespace Adm

variable [∀ i, (W i).Metric]

theorem bdd_r (h : Adm U W A) : ∃ r, ∀ᶠ i in U, (W i).r (A i) ≤ r := by
  obtain ⟨r, hr⟩ := h.ui.mass
  refine ⟨r, ?_⟩
  filter_upwards [hr,h.bundle] with i hi hb using hb.slope_mass ▸ hi

theorem fits (h : Adm U W A) : UP.Fits U (fun i => (W i).η.ob (A i)) :=
  h.bdd_r

theorem bdd_d (h : Adm U W A) : ∃ d, ∀ᶠ i in U, |(W i).d (A i)| ≤ d := by
  obtain ⟨d, hd⟩ := h.ui.moment
  refine ⟨d, ?_⟩
  filter_upwards [hd,h.bundle] with i hi hb using hb.slope_moment ▸ hi

theorem of_semi {x : ι → ℝ} (h : ∀ᶠ i in U, (W i).Semi (A i) (x i))
    (rank : ∃ r, ∀ᶠ i in U, (W i).r (A i) ≤ r)
    (slope : ∃ C, ∀ᶠ i in U, |x i| ≤ C) :
    Adm U W A :=
  ⟨h.mono (fun _ hi => hi.bundle),
   ((SLaw.UI.dirac slope.choose_spec).scale rank.choose_spec).congr
    (h.mono fun _ hi => hi.slope_eq.symm)⟩

theorem of_neutral (h : ∀ᶠ i in U, (W i).Neutral (A i))
    (rank : ∃ r, ∀ᶠ i in U, (W i).r (A i) ≤ r) :
    Adm U W A :=
  of_semi (x := fun _ => 0) h rank ⟨0, .of_forall fun _ => by simp⟩

omit [∀ i, (W i).Metric] in
theorem mul [∀ i, (W i).TensorCompat] (ha : Adm U W A) (hb : Adm U W B) :
    Adm U W (A * B) :=
  ⟨(ha.bundle.and hb.bundle).mono (fun _ h => h.1.mul h.2),
   (ha.ui.mul hb.ui).congr ((ha.bundle.and hb.bundle).mono fun i h =>
    ((W i).slope_mul h.1 h.2).symm)⟩

theorem one (U : Ultrafilter ι) (W : ι → Coh) [∀ i, (W i).Metric]
    [∀ i, (W i).TensorCompat] :
    Adm U W 1 :=
  of_neutral (.of_forall fun i => (W i).neutral_one)
    ⟨1, .of_forall fun i => (W i).r_one.le⟩

theorem zero (U : Ultrafilter ι) (W : ι → Coh) [∀ i, (W i).Metric] :
    Adm U W 0 := by
  refine ⟨.of_forall (fun i => (W i).bundle_zero), (SLaw.UI.const 0 _).congr (.of_forall fun i => ?_)⟩
  exact ((SLaw.mass_eq_zero _).mp ((W i).bundle_zero.slope_mass.trans (W i).r_zero)).symm

omit [∀ i, (W i).Metric] in
theorem const (U : Ultrafilter ι) {V : Coh} {C : V.C.Ob} (h : V.Bundle C) :
    Adm U (fun _ => V) (fun _ => C) :=
  ⟨.of_forall (fun _ => h), SLaw.UI.const (V.slope _) _⟩

end Adm

namespace Ultra

variable [Small.{1} ι] [UPTheory] {V : Coh} (L : Ultra U W V)

section

variable [∀ i, (W i).Metric]

/-- Bundle link via canonical generic link. -/
def bLink (h : Adm U W A) : L.BLink :=
  L.mkBLink h (L.g.upLink h.fits) (.of_forall fun _ => rfl)

@[simp] theorem bLink_src (h : Adm U W A) : (L.bLink h).src = A := rfl

@[simp] theorem bLink_g (h : Adm U W A) : (L.bLink h).g = L.g.upLink h.fits := rfl

theorem surj_src (h : Adm U W A) : ∃ a : L.BLink, a.src = A :=
  ⟨L.bLink h, rfl⟩

open Classical in
/-- The canonical bundle link if admissible. -/
def raw (A : ∀ i, (W i).C.Ob) : L.BLink :=
  if h : Adm U W A then L.bLink h else 0

theorem raw_eq (h : Adm U W A) : L.raw A = L.bLink h := dite_eq_left h

theorem raw_src (h : Adm U W A) : (L.raw A).src = A := by rw [L.raw_eq h, bLink_src]

theorem raw_g (h : Adm U W A) : (L.raw A).g = L.g.upLink h.fits := by rw [L.raw_eq h, bLink_g]

end

namespace BLink

variable {L} [L.BundleLaws] (a : L.BLink)

theorem lower {x : ι → ℝ} {t : ℝ}
    (h : ∀ᶠ i in U, ((W i).slope (a.src i)).Lower (x i))
    (lim : Tendsto x U (𝓝 t)) :
    (V.slope a.tgt).Lower t :=
  SLaw.lower_of_tendsto a.slope lim h

theorem upper {x : ι → ℝ} {t : ℝ}
    (h : ∀ᶠ i in U, ((W i).slope (a.src i)).Upper (x i))
    (lim : Tendsto x U (𝓝 t)) :
    (V.slope a.tgt).Upper t :=
  SLaw.upper_of_tendsto a.slope lim h

variable [∀ i, (W i).Metric] [V.Metric]

theorem semi {x : ι → ℝ} {t : ℝ}
    (h : ∀ᶠ i in U, (W i).Semi (a.src i) (x i))
    (lim : Tendsto x U (𝓝 t)) :
    V.Semi a.tgt t :=
  a.bundle_tgt.semi_iff.mpr
    ⟨a.lower (h.mono fun _ hi => hi.lower) lim,
      a.upper (h.mono fun _ hi => hi.upper) lim⟩

theorem neutral (h : ∀ᶠ i in U, (W i).Neutral (a.src i)) : V.Neutral a.tgt :=
  a.semi h tendsto_const_nhds

end BLink

end Ultra
end OAI.NumberTheory.BSD.RADCOM.Coh
