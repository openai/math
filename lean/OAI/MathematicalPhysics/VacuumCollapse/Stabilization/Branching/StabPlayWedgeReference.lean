module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.Mold
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Show
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Face
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleZoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ReadingAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# The reference for wedges

`Show.ref` on the I chamber (radial room around the horizon).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open scoped Matrix.Norms.Elementwise

open SmoothBranching.Wedge Stab Filter

namespace Stab

variable {θ : Turf}

def Take.view (τ : Take θ) : View :=
  View.slot τ.rates fun t => (τ.slots t).frame

def Show.ref (s : Show θ) : Ref θ.a where
  g := s.site.i
  h := s.site.shell.sheet
  P := s.P
  R := 0.133
  r := s.rates
  s t := (s.slots t).frame

lemma Show.ref_view (s : Show θ) : s.ref.view = s.view := rfl

/-- The red ray matches the aligned slots. -/
structure Show.Framed (s : Show θ) : Prop where
  period : s.site.P = s.P
  aligned : Frame.Aligned s.P s.site.i s.rates s.ref.s
  red : Frame.seam s.ref.s = s.site.shell.red 0
  high : ∀ t, ContDiffAt ℝ (θ.a + 20 : ℕ) s.site.i ((s.ref.s t).pt t)

end Stab

namespace Wedge

open Cal

class ReferenceAPI [SiteCore] : Prop where
  ref_ok {φ : Farm} {r : ℝ} {s : Show φ.θ}
    (hd : Header φ r s.site.shell) (h : s.Framed) : s.ref.OK

lemma Mold.Tight.mono {M : Mold} {a : ℕ} {R : Ref a} {ε δ : ℝ}
    (h : M.Tight R ε) (le : ε ≤ δ) : M.Tight R δ :=
  ⟨fun h' => (h.thin h').trans_le le, fun h' hδ => h.narrow h' (le.trans hδ)⟩

lemma Mold.Tight.rad_small {M : Mold} {a : ℕ} {R : Ref a} {ε : ℝ} (h : M.Tight R ε)
    (hb : IBand R.h) {x} (hx : M.f x ≤ 2) : SmoothBranching.rad (sp x) < ε + 0.104 :=
  lt_trans (sub_lt_iff_lt_add.mp (h.thin hx)) (by apply add_lt_add_right; exact (hb _ _).2)

end Wedge

namespace Cal.Header

export Wedge.ReferenceAPI (ref_ok)

lemma exists_mold [SiteCore] [HeaderFace] [Wedge.ReferenceAPI] [Mold.ConstructionAPI]
    {φ : Farm} {r : ℝ} {s : Show φ.θ}
    (hd : Header φ r s.site.shell) (h : s.Framed) :
    ∀ᶠ hi in atTop, ∀ lo < -5, ∀ ε > 0,
      ∃ M : Mold, M.Built s.ref ∧ M.hi = hi ∧ M.lo = lo ∧ M.rad < ε ∧ M.R < ε ∧
        M.Tight s.ref ε ∧ ∀ x, M.f x ≤ 2 → SmoothBranching.rad (sp x) < 0.122 := by
  filter_upwards [Mold.exists_built (hd.ref_ok h)] with hi hb
  intro lo hlo ε hε
  obtain ⟨M, b, h1, h2, h3, h4, h5⟩ := hb lo hlo (min ε 0.01) (lt_min hε (by norm_num))
  refine ⟨M, b, h1, h2, (lt_min_iff.mp h3).1, (lt_min_iff.mp h4).1, h5.mono (min_le_left ..),
    fun _ hx => lt_trans ((h5.mono (min_le_right ..)).rad_small hd.front.band hx) ?_⟩
  norm_num

/-- Match the I sheet to a given aligned slot frame along the red ray. -/
lemma matched [SiteCore] [HeaderFace] {φ : Farm} {r : ℝ} {s : Shell}
    {a : ℕ} {slot : ℝ → Frame.Slot a} {rates : Frame.Rates}
    (hd : Header φ r s) (frame : Frame.Aligned s.P s.i rates slot)
    (red : Frame.seam slot = s.red 0)
    (high : ∀ t, ContDiffAt ℝ (a + 20 : ℕ) s.i ((slot t).pt t)) :
    s.sheet.Matched s.i s.P s.src s.sink rates slot where
  labeling := ⟨_, hd.setting.labeling hd.gentle⟩
  facing := hd.setting.facing
  ns := hd.ns
  per_src := hd.periodic_src
  per_sink := hd.periodic_sink
  aligned := frame
  red := red
  cd := high

open SmoothBranching.Geometry

private lemma narrow : Geometry.shell 0 0.133 ⊆ Geometry.shell 0 Geometry.Sector.R :=
  fun _ hx => ⟨hx.1, hx.2.trans (by norm_num [Geometry.Sector.R])⟩

private lemma setting₁ [SiteCore] [HeaderFace] {φ : Farm} {r : ℝ} {s : Shell}
    (hd : Header φ r s) :
    s.sheet.Setting s.i s.P 0 0.133 where
  valid := hd.setting.valid
  periodic := hd.setting.periodic
  facing := hd.setting.facing
  inside t x := ⟨(hd.setting.inside t x).1, (hd.front.band t x).2.trans (by norm_num)⟩
  setup := {
    inner_nonneg := le_rfl
    lt := by norm_num
    reg := fun _ hx => hd.setting.setup.regular _ (narrow hx.2)
    inflow := fun h => (h rfl).elim
    outflow := fun x _ h v hv hn => by
      rw [dotProduct_comm]
      exact lt_of_lt_of_eq (hd.base.rad_i (x := x) (by rw [h]; constructor <;> norm_num) _ hv hn)
        (fderiv_apply_eq_sum_pd ..) }
  cd := fun _ hx => hd.setting.cd _ (narrow hx)

theorem reference [SiteCore] [HeaderFace] [Sheet.ZoomGentleAPI] [Frame.ReadingAPI] :
    Wedge.ReferenceAPI where
  ref_ok {φ _ s} hd h := by
    have hf := h.aligned
    rw [← h.period] at hf
    have hm := hd.matched hf h.red h.high
    refine {
      small := by norm_num [Show.ref]
      setting := ?_
      gentle := ⟨_, hd.gentle⟩
      only := hd.only.mono ?_
      aligned := h.aligned
      match_ray := ?_
      high := fun t => (h.high t).of_le (by exact_mod_cast Nat.add_le_add_left (by decide) _)
      upper := ?_
    }
    · change s.site.shell.sheet.Setting _ s.P _ _
      rw [← h.period]
      exact hd.setting₁
    · rintro x ⟨hx, hx'⟩
      refine ⟨narrow hx, hd.notMem_dirty ?_⟩
      exact hd.farm.rho_lt.le.trans ((le_trans (by norm_num)
        (hd.front.band _ _).1.le).trans (sub_nonneg.mp hx'))
    · intro t
      rw [hf.facts.pRay_eq, h.red, hd.pRay_red]
      exact hd.setting.valid.defect_phase ..
    · obtain ⟨C, hC, δ, hδ, hb⟩ := hm.zoom.bound
      exact ⟨C, hC, δ, hδ, fun _ _ _ hx hu => (hb _ _ _ hx hu).1⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Cal.Header.reference

end Cal.Header

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
