module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sky.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphHorizon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cylinder

/-!
# Upper optical strip (closed case)

The Engine's exterior input concerning the outgoing separator
(Am1.1, Iq2.1). A strip of optical levels on the **upper piece only**,
centred on a sheet launched from a supplied section on the fold.
Optical level normalised to `0` there; labels on each level are spatial
angles of launch. On this piece we assume the strip comes with C¹
coordinates to the cut. Higher regularity and the global hypersurface
are addressed later, following Am2.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped Matrix ContDiff

structure Strip (N : Mfd 4) where
  ε : ℝ
  u : N → ℝ
  T : N → ℝ
  L : N → sph 2
  F : ℝ × ℝ × sph 2 → N

namespace Strip

abbrev model := line ×ᵐ line ×ᵐ sph 2

variable {N : Mfd 4} (s : Strip N)

def dom : Set (ℝ × ℝ × sph 2) :=
  {p | |p.1| < s.ε ∧ p.2.1 ∈ Icc 0 1}

def coord (x : N) := (s.u x, s.T x, s.L x)

def vel (p : ℝ × ℝ × sph 2) : V 4 :=
  SmoothBranching.vel N (fun t => s.F (p.1, t, p.2.2)) p.2.1

end Strip

namespace Workspace

/-- Requirements on the Engine's upper continuation of a section on
the fold. Coordinates in the strip are `u` (optical label),
`T` (longitudinal parameter along the rulings),
`L` (sphere label at launch on the fold),
in that order. `u` also gives a sign throughout `Upper`.

We request `T` chosen C^k for each k near points on the physical portion of the
central sheet and agreeing near its bottom with chamber time.
All other coordinate requirements are at C¹ level only. -/
structure IsStrip (w : Workspace) (G : RadGraph)
    (sky : Sky w.N) (s : Strip w.N) : Prop where
  pos : 0 < s.ε
  continuousOn : ContinuousOn s.u w.Upper
  bound : ∀ x ∈ w.Upper, |s.u x| ≤ s.ε
  mem_D : ∀ x ∈ w.Upper, s.u x < s.ε → x ∈ w.D
  image : s.F '' s.dom = {x ∈ w.Upper | |s.u x| < s.ε}
  cd : ∀ p ∈ s.dom, CdAt Strip.model w.N 1 s.F p
  cd_coord : ∀ p ∈ s.dom, CdAt w.N Strip.model 1 s.coord (s.F p)
  left : ∀ p ∈ s.dom, s.coord ∘ s.F =ᶠ[𝓝 p] id
  causal : ∀ p ∈ s.dom, w.h.causal (s.F p) (s.vel p)
  optical : ∀ p ∈ s.dom, ∃ c : ℝ, 0 < c ∧ ∀ v,
    (jac w.N line s.u (s.F p) *ᵥ v) 0 =
      -c * bil (w.h.mat (s.F p)) (s.vel p) v
  bottom : ∀ p ∈ s.dom, s.F p ∈ w.E ↔ p.2.1 = 0
  label : ∀ p ∈ s.dom, p.2.1 = 0 →
    angle (sp (w.ec (s.F p))) = p.2.2.val
  comparable : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ w.E ∩ w.Upper,
    ∃ r ∈ Icc C⁻¹ C, s.u x = r * G.gap (w.ec x)
  leg : ∀ x ∈ w.leg, s.u x = -s.ε
  phys : ∀ p ∈ s.dom, s.F p ∈ w.P ↔ p.2.1 < 1
  transverse : ∀ p ∈ s.dom, p.2.1 = 1 →
    (jac w.N line sky.Ω (s.F p) *ᵥ s.vel p) 0 < 0
  top : s.ε < sky.top
  label_scri : ∀ p ∈ sky.dom, s.u (sky.e p) = max (-s.ε) (min s.ε p.1)
  smooth_T : ∀ t ∈ Ico 0 1, ∀ θ, CdAt w.N line ∞ s.T (s.F (0, t, θ))
  clock : ∀ θ, s.T =ᶠ[𝓝 (s.F (0, 0, θ))] w.t

section

variable (w : Workspace) (G : Graph.Horizon) (s : Strip w.N)

/-- Horizon candidate, parametrized right through the final cut.
The seam at longitudinal parameter zero is the section on the fold. -/
def cylinder : Cylinder w.N where
  e p := if p.1 < 0 then w.ec.symm (G.cyl (p.1, p.2.val)) else s.F (0, p)
  star := ⟨angle G.star, rad_eq_one.mp (rad_angle _)⟩

lemma cylinder_e_neg {p : ℝ × sph 2} (hp : p.1 < 0) :
    (w.cylinder G s).e p = w.ec.symm (G.cyl (p.1, p.2.val)) :=
  ite_eq_left hp

lemma cylinder_e_upper {p : ℝ × sph 2} (hp : 0 ≤ p.1) :
    (w.cylinder G s).e p = s.F (0, p) :=
  ite_eq_right hp.not_gt

lemma cylinder_star (hr : rad G.star = 1) : (w.cylinder G s).star.val = G.star :=
  angle_eq hr

end

namespace IsStrip

variable {w : Workspace} {G : RadGraph} {sky : Sky w.N} {s : Strip w.N}
variable (h : w.IsStrip G sky s)
include h
variable {p : ℝ × ℝ × sph 2} {x : w.N}

/-- Central sheet parameters. -/
lemma central {q : ℝ × sph 2} (hq : q.1 ∈ Icc 0 1) : (0, q) ∈ s.dom :=
  ⟨(abs_zero (α := ℝ)).trans_lt h.pos, hq⟩

lemma coord_F (hp : p ∈ s.dom) : s.coord (s.F p) = p :=
  (h.left p hp).self_of_nhds

lemma u_F (hp : p ∈ s.dom) : s.u (s.F p) = p.1 := congrArg Prod.fst (h.coord_F hp)

lemma T_F (hp : p ∈ s.dom) : s.T (s.F p) = p.2.1 := congrArg (·.2.1) (h.coord_F hp)

lemma L_F (hp : p ∈ s.dom) : s.L (s.F p) = p.2.2 := congrArg (·.2.2) (h.coord_F hp)

lemma injOn : InjOn s.F s.dom :=
  fun _ hp _ hq he => (h.coord_F hp).symm.trans ((congrArg _ he).trans (h.coord_F hq))

lemma mem_image : x ∈ s.F '' s.dom ↔ x ∈ w.Upper ∧ |s.u x| < s.ε := by rw [h.image]; rfl

lemma F_mem (hp : p ∈ s.dom) : s.F p ∈ w.Upper :=
  (h.mem_image.mp (mem_image_of_mem _ hp)).1

lemma mem_D_F (hp : p ∈ s.dom) : s.F p ∈ w.D :=
  h.mem_D _ (h.F_mem hp) <| (h.u_F hp).trans_lt (abs_lt.mp hp.1).2

lemma coord_mem (hx : x ∈ w.Upper) (hu : |s.u x| < s.ε) : s.coord x ∈ s.dom := by
  obtain ⟨p, hp, rfl⟩ := h.mem_image.mpr ⟨hx, hu⟩
  rw [h.coord_F hp]
  exact hp

lemma F_coord (hx : x ∈ w.Upper) (hu : |s.u x| < s.ε) : s.F (s.coord x) = x := by
  obtain ⟨p, hp, rfl⟩ := h.mem_image.mpr ⟨hx, hu⟩
  rw [h.coord_F hp]

lemma u_gap (hx : x ∈ w.E ∩ w.Upper) :
    ∃ r : ℝ, 0 < r ∧ s.u x = r * G.gap (w.ec x) := by
  obtain ⟨C, hC, H⟩ := h.comparable
  obtain ⟨r, hr, he⟩ := H x hx
  exact ⟨r, (inv_pos.mpr hC).trans_le hr.1, he⟩

lemma u_neg (hx : x ∈ w.E ∩ w.Upper) : s.u x < 0 ↔ G.gap (w.ec x) < 0 := by
  obtain ⟨r, hr, he⟩ := h.u_gap hx
  rw [he]
  simpa only [mul_zero] using (mul_lt_mul_iff_right₀ hr (b := G.gap (w.ec x)) (c := 0))

lemma u_zero (hx : x ∈ w.E ∩ w.Upper) : s.u x = 0 ↔ G.gap (w.ec x) = 0 := by
  obtain ⟨r, hr, he⟩ := h.u_gap hx
  rw [he, mul_eq_zero, or_iff_right hr.ne']

variable {q : ℝ × sph 2} {u : ℝ}

lemma sky_dom (hq : |q.1| < s.ε) : q ∈ sky.dom :=
  (abs_lt.mp hq).2.trans h.top

lemma u_sky (hq : |q.1| < s.ε) : s.u (sky.e q) = q.1 := by
  rw [h.label_scri q (h.sky_dom hq), min_eq_right (abs_lt.mp hq).2.le,
    max_eq_right (abs_lt.mp hq).1.le]

lemma recover_sky (hq : q ∈ sky.dom) (hu : |s.u (sky.e q)| < s.ε) :
    s.u (sky.e q) = q.1 := by
  rw [h.label_scri q hq] at hu ⊢
  obtain ⟨lo, hi⟩ := abs_lt.mp hu
  have lo' := (lt_max_iff.mp lo).resolve_left (lt_irrefl _)
  have hi' := (min_lt_iff.mp ((le_max_right ..).trans_lt hi)).resolve_left (lt_irrefl _)
  rw [max_eq_right lo'.le, min_eq_right hi'.le]

variable (fr : sky.Frame w.g w.h w.P w.D)
include fr

lemma F_end (hu : |u| < s.ε) (θ : sph 2) : ∃ φ, sky.e (u, φ) = s.F (u, 1, θ) := by
  have hp : (u, 1, θ) ∈ s.dom := ⟨hu, zero_le_one, le_rfl⟩
  have hend : s.F (u, 1, θ) ∈ sky.e '' sky.dom := by
    rw [fr.image]
    exact ⟨h.mem_D_F hp, (h.phys _ hp).not.mpr (lt_irrefl _)⟩
  obtain ⟨⟨v, φ⟩, hq, he⟩ := hend
  have eq : s.u (sky.e (v, φ)) = u := (congrArg _ he).trans (h.u_F hp)
  have : u = v := eq.symm.trans (h.recover_sky hq (eq.symm ▸ hu))
  subst v
  exact ⟨φ, he⟩

variable (up : w.D \ w.P ⊆ w.Upper)
include up

lemma F_scri (hq : |q.1| < s.ε) : s.F (q.1, 1, s.L (sky.e q)) = sky.e q := by
  have he := fr.e_mem (h.sky_dom hq)
  have he' : sky.e q ∈ s.F '' s.dom :=
    h.mem_image.mpr ⟨up he, by rw [h.u_sky hq]; exact hq⟩
  obtain ⟨p, hp, hp'⟩ := he'
  have hu := (h.u_sky hq).symm.trans <| (congrArg _ hp'.symm).trans (h.u_F hp)
  rw [← hp'] at he ⊢
  have hge := not_lt.mp <| (h.phys _ hp).not.mp he.2
  rw [h.L_F hp, hu, le_antisymm hge hp.2.2]

lemma bijective (hu : |u| < s.ε) :
    Function.Bijective (fun φ => s.L (sky.e (u, φ))) := by
  constructor
  · intro φ ψ he
    change s.L (sky.e (u, φ)) = s.L (sky.e (u, ψ)) at he
    have H (ψ) := h.F_scri fr up (q := (u, ψ)) hu
    have eq : sky.e (u, φ) = sky.e (u, ψ) := (H φ).symm.trans (by rw [he]; exact H ψ)
    exact congrArg Prod.snd (fr.inj_e (h.sky_dom hu) (h.sky_dom hu) eq)
  · intro θ
    obtain ⟨φ, hφ⟩ := h.F_end fr hu θ
    refine ⟨φ, (congrArg _ hφ).trans (h.L_F ?_)⟩
    exact ⟨hu, zero_le_one, le_rfl⟩

end IsStrip

end Workspace

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World
