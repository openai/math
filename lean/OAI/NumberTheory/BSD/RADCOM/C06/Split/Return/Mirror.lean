module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Compare.Anchors
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Cylinder
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Slope
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawConv
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Map
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor

/-!
# The mirror law for a shared-tail extension

Suppose given a family of anchors and an extension. For each anchor P we have
an embedding of all cuts of F(P) into old cuts of P*B (the mirror) with retained
cuts exactly images of regular cuts. This packages the essential properties of
the retained lattice identification without referring to carpets.

In particular the mirror commutes with mixed products (old cut on left,
new cut on right). It implies slope preservation by sandwich: slope calls on
P condition the left inequality via F, those on P*B the right via mirror,
but these slope laws are equal. We also give API for lifting retained cuts to
the extension.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.BSD.RADCOM.Log

variable {I : Type 1} {W V : Coh} [W.Strict] [V.Strict] {B : W.C.Ob}
variable (R : Retention B) (A : W.Anchors I) (F : W.Map V)

namespace Mirror

/-- New bundles of interest. -/
abbrev image (x : Expr I) : V.C.Ob := F.c.ob (A.bun x)

/-- New generic hosts of interest. -/
abbrev fiber (x : Expr I) : V.G.Ob := F.g.ob (A.host x)

/-- Full on new hosts. -/
abbrev limitCut (x : Expr I) : V.G.Cut := (fiber A F x).full

end Mirror
open Mirror

structure Mirror where
  cut : Expr I → V.G.Cut → W.G.Cut
  limit {x u} : u ≤ limitCut A F x → cut x u ≤ (A.host x * gen B).full
  inf {x u v} : u ≤ limitCut A F x → v ≤ limitCut A F x →
    cut x (u ⊓ v) = cut x u ⊓ cut x v
  sup {x u v} : u ≤ limitCut A F x → v ≤ limitCut A F x →
    cut x (u ⊔ v) = cut x u ⊔ cut x v
  len_cut {x u} : u ≤ limitCut A F x → len (cut x u) = len u
  keep {x u} : V.Reg (image A F x) u → R.Keep (A.bun x) (cut x u)
  surj {x w} : R.Keep (A.bun x) w → ∃ u, V.Reg (image A F x) u ∧ cut x u = w
  deg {x u} : V.Reg (image A F x) u →
    V.deg (image A F x) u = W.deg (A.bun x * B) (cut x u)
  left {y u} (x) : u ≤ limitCut A F y →
    cut (x*y) (limitCut A F x * u) = A.top x * cut y u
  right {x u} (y) : u ≤ limitCut A F x →
    cut (x*y) (u * limitCut A F y) = gcyl B (A.bun x) (A.bun y) (cut x u)
  old {x w} : w ≤ A.top x → cut x (F.g.cut w) = w * (gen B).full

namespace Mirror

theorem bundle_image (x) : V.Bundle (image A F x) := F.bundle (A.bundle x)

theorem image_mul (x y) : image A F (x*y) = image A F x * image A F y := by
  rwₒ [image, A.bun_mul, F.c.ob_mul]

theorem eta_image (x) : V.η.ob (image A F x) = fiber A F x := F.eta_ob _

theorem fiber_mul (x y) : fiber A F (x*y) = fiber A F x * fiber A F y := by
  rwₒ [fiber, A.host_mul, F.g.ob_mul]

theorem limit_mul (x y) : limitCut A F (x*y) = limitCut A F x * limitCut A F y := by
  rw [limitCut, fiber_mul, Ob.full_mul]

theorem limit_top (x) : F.g.cut (A.top x) = limitCut A F x :=
  F.g.cut_full (by wt)

variable {R A F} {x y : Expr I} {u v : V.G.Cut} {w : W.G.Cut}

theorem limit_reg (hu : V.Reg (image A F x) u) : u ≤ limitCut A F x := by
  rw [limitCut, ← eta_image]; exact hu.le

theorem reg_limit (A : W.Anchors I) (F : W.Map V) (x) :
    V.Reg (image A F x) (limitCut A F x) := by
  rw [← limit_top]
  exact F.reg (A.bundle x).reg_full

theorem limit_prod (hu : u ≤ limitCut A F x) (hv : v ≤ limitCut A F y) :
    u * v ≤ limitCut A F (x*y) := by
  rw [limitCut, fiber_mul]
  exact Cut.mul_le_full hu hv

theorem reg_prod (hu : V.Reg (image A F x) u) (hv : V.Reg (image A F y) v) :
    V.Reg (image A F (x*y)) (u * v) := by
  rw [image_mul]
  exact hu.mul hv

theorem limit_old (F : W.Map V) (hw : w ≤ A.top x) :
    F.g.cut w ≤ limitCut A F x := F.g.cut_le_fullT hw

section
variable (m : Mirror R A F)

theorem dist_cut (hu : u ≤ limitCut A F x) (hv : v ≤ limitCut A F x) :
    dist (m.cut x u) (m.cut x v) = dist u v := by
  rw [Cut.dist_eq, Cut.dist_eq, d1_eq_sub, d1_eq_sub,
    ← m.sup hu hv, ← m.inf hu hv,
    m.len_cut (sup_le hu hv), m.len_cut (inf_le_left.trans hu)]

theorem inj (hu : u ≤ limitCut A F x) (hv : v ≤ limitCut A F x) :
    m.cut x u = m.cut x v ↔ u = v := by
  rw [← dist_eq_zero, m.dist_cut hu hv, dist_eq_zero]

theorem le (hu : u ≤ limitCut A F x) (hv : v ≤ limitCut A F x) :
    m.cut x u ≤ m.cut x v ↔ u ≤ v := by
  rw [← sup_eq_right, ← m.sup hu hv, m.inj (sup_le hu hv) hv, sup_eq_right]

theorem mono (hv : v ≤ limitCut A F x) (h : u ≤ v) :
    m.cut x u ≤ m.cut x v := (m.le (h.trans hv) hv).mpr h

/-- Mixed rectangles. -/
theorem mixed (hw : w ≤ A.top x) (hu : u ≤ limitCut A F y) :
    m.cut (x*y) (F.g.cut w * u) = w * m.cut y u := by
  have h := limit_old F hw
  rw [← Cut.exchange h hu, m.inf (limit_prod h le_rfl) (limit_prod le_rfl hu),
    m.left x hu, m.right y h, m.old hw, gcyl, cyl_prod hw le_rfl,
    mul_assoc, ← Ob.full_mul, Cut.exchange hw (m.limit hu)]

/-- Recover the new regular cut rendering a given retained cut. -/
def lift (x : Expr I) (w : W.G.Cut) : V.G.Cut :=
  Classical.epsilon fun u => V.Reg (image A F x) u ∧ m.cut x u = w

theorem reg_lift (hw : R.Keep (A.bun x) w) : V.Reg (image A F x) (m.lift x w) :=
  (Classical.epsilon_spec (m.surj hw)).1

theorem cut_lift (hw : R.Keep (A.bun x) w) : m.cut x (m.lift x w) = w :=
  (Classical.epsilon_spec (m.surj hw)).2

theorem lift_cut (hu : V.Reg (image A F x) u) : m.lift x (m.cut x u) = u :=
  (m.inj (limit_reg (m.reg_lift (m.keep hu))) (limit_reg hu)).mp (m.cut_lift (m.keep hu))

theorem lift_len (hw : R.Keep (A.bun x) w) : len (m.lift x w) = len w := by
  rw [← m.len_cut (limit_reg (m.reg_lift hw)), m.cut_lift hw]

theorem lift_deg (hw : R.Keep (A.bun x) w) :
    V.deg (image A F x) (m.lift x w) = W.deg (A.bun x * B) w := by
  rw [m.deg (m.reg_lift hw), m.cut_lift hw]

variable {z : W.G.Cut}

theorem lift_inf (hw : R.Keep (A.bun x) w) (hz : R.Keep (A.bun x) z) :
    m.lift x (w ⊓ z) = m.lift x w ⊓ m.lift x z := by
  obtain ⟨u,hu,rfl⟩ := m.surj hw
  obtain ⟨v,hv,rfl⟩ := m.surj hz
  rw [← m.inf (limit_reg hu) (limit_reg hv), m.lift_cut (hu.inf hv), m.lift_cut hu, m.lift_cut hv]

theorem lift_sup (hw : R.Keep (A.bun x) w) (hz : R.Keep (A.bun x) z) :
    m.lift x (w ⊔ z) = m.lift x w ⊔ m.lift x z := by
  obtain ⟨u,hu,rfl⟩ := m.surj hw
  obtain ⟨v,hv,rfl⟩ := m.surj hz
  rw [← m.sup (limit_reg hu) (limit_reg hv), m.lift_cut (hu.sup hv), m.lift_cut hu, m.lift_cut hv]

theorem lift_old (hw : W.Reg (A.bun x) w) :
    m.lift x (w * (gen B).full) = F.g.cut w := by
  rw [← m.old hw.le]
  exact m.lift_cut (F.reg hw)

theorem lift_left (x) (hw : R.Keep (A.bun y) w) :
    m.lift (x*y) (A.top x * w) = limitCut A F x * m.lift y w := by
  obtain ⟨u,hu,rfl⟩ := m.surj hw
  rw [← m.left x (limit_reg hu), m.lift_cut (reg_prod (reg_limit ..) hu), m.lift_cut hu]

theorem lift_right (y) (hw : R.Keep (A.bun x) w) :
    m.lift (x*y) (gcyl B (A.bun x) (A.bun y) w) = m.lift x w * limitCut A F y := by
  obtain ⟨u,hu,rfl⟩ := m.surj hw
  rw [← m.right y (limit_reg hu), m.lift_cut (reg_prod hu (reg_limit ..)), m.lift_cut hu]

include m

/-- Preservation of slopes by squeezing between old bundle and
its expansion with tail. -/
theorem slope [W.Metric] [V.Metric] [W.TensorCompat] (h : R.Good) (x) :
    V.slope (image A F x) = W.slope (A.bun x) := by
  have a := A.bundle x
  have b := bundle_image A F x
  refine SLaw.call_ext (fun t => le_antisymm ?_ ?_)
  · have e : W.slope (A.bun x) = W.slope (A.bun x * B) := by
      rw [W.slope_mul a h.anchor, h.slope, mul_one]
    have c := a.mul h.anchor
    rw [e, c.slope_call, b.slope_call, b.fullOn.toGood.H_le_iff]
    intro u hu
    rw [Deg.score, D_deg, m.deg hu, ← m.len_cut (limit_reg hu)]
    exact c.fullOn.toGood.score_le_H t (h.reg (m.keep hu))
  · rw [a.slope_call, b.slope_call, a.fullOn.toGood.H_le_iff]
    intro w hw
    change W.Reg (A.bun x) w at hw
    rw [Deg.score, D_deg, ← F.deg hw, ← F.len_cut hw.le]
    exact b.fullOn.toGood.score_le_H t (F.reg hw)

end

/-- All bundles as anchors. -/
def palette (W : Coh) : W.Anchors {X // W.Bundle X} := ⟨_, Subtype.property⟩

/-- Expression for any bundle. -/
abbrev spot {W : Coh} {X} (h : W.Bundle X) : Expr {X // W.Bundle X} := .atom ⟨X,h⟩

omit [W.Strict] in
theorem palette_covers : (palette W).Covers := by
  intro X h
  exact ⟨spot h, X.id, show X.id :ₒ X ⟶ X by wt, by wt⟩

end Mirror
end OAI.NumberTheory.BSD.RADCOM.Split
