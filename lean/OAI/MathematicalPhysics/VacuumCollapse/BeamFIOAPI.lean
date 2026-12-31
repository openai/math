module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.FIOContract
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Lead

/-!
# Atlas operator calculus

`FIO.API` is the main analytic contract. Users work assuming `[FIO.API]`;
for some results assume also `[QTAPI]`.

Elementary algebra.
For `FTop`, use `Lead` API (e.g. `Lead.comp`). Also: commutation
with bundle glue, closure under adjoint.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped Extensions.Matrix

open LightFocusing.Beam SmoothBranching.Micro SmoothBranching.Ultra SmoothBranching.Stat.Rf
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

variable {Y : Mfd 3} [Pack Y] {r : Rad} {b : Budget} {m l : ℝ}
variable {I J : Type} [Fintype I] [Fintype J]
variable {T U : Hy (FOp 3 I J)} {a c : Hy (MSym 3 I J)}

namespace LightFocusing.Beam

instance [FIO.API] : Paint.Law (paint Y r) where
  of_std := FIO.of_std
  mono_order := FIO.mono_order
  mono_budget h := FIO.mono_budget h
  add := FIO.add
  smul h := FIO.smul h
  ord := FIO.ord
  comp := FIO.comp
  sup_band h hp hs := FIO.sup_band h hp hs

theorem FIO.congr_mat [FIO.API] (h : FIO Y r b m T) (hz : ∀ s, Ev (ByRows (vsob s) U))
    (he : Ev (mat T = mat U)) :
    FIO Y r b m U :=
  h.congr_fits (h.ord.eq_of_mat hz he)

end LightFocusing.Beam

namespace SmoothBranching.Stat.Rf.Lead

/-! ## Principal symbol calculus -/

section
variable {P : Paint} [P.Law]

theorem of_qt (h : Symb b 1 0 m a) : Lead P b m (qt 0 a) a :=
  .of_leading (.qt_left h)

omit [P.Law] in
theorem of_lower (h : InkOp P b (m - 1) T) : Lead P b m T 0 :=
  ⟨.zero, by simpa using h⟩

theorem id [DecidableEq I] :
    Lead P b 0 (LinearMap.id : Hy (FOp 3 I I)) 1 :=
  .of_leading .id

theorem congr_high (h : Lead P b m T a) (hc : Symb b 1 0 m c)
    (e : ∀ z : Hy (PS 3), 1 ≺[b] brk z.2 → Ev (a z = c z)) :
    Lead P b m T c :=
  perturb (.of_leading (h.qt_left.congr_high hc e)) h.sub_qt

theorem congr_fits (h : Lead P b m T a)
    (e : ∀ s, Ev (∀ x, Fits (vsob s) x → T x = U x)) :
    Lead P b m U a :=
  h.perturb (.of_std (.sub_symm (.of_smoothing fun _ => .diff_fits e)))

theorem garding [QTAPI] {T : Hy (FOp 3 I I)} {a : Hy (MSym 3 I I)}
    (h : Lead P b m T a)
    (hl : m - 1 ≤ l)
    (upper : ∀ z : Hy (PS 3), 1 ≺[b] brk z.2 → ∀ v : Hy (I → ℂ),
      max 0 (star v ⬝ᵥ (a z *ᵥ v)).re ≲[b] brk z.2 ^ l * ‖v‖ ^ 2) :
    FormUpper b (vsob (m / 2)) (vsob (l / 2)) T :=
  h.sym.garding_perturb .standard (by simpa using hl) upper (h.sub_qt.ord.mono_order hl)

end

theorem fgap (h : FTop Y r b m T a) :
    FIO Y r b (m - 1) (T - qt 0 a) := h.sub_qt

theorem mono_rad (h : FTop Y r b m T a) {s : Rad} (hr : r ≤ s) :
    FTop Y s b m T a :=
  ⟨h.sym, h.fgap.mono_rad hr⟩

variable [FIO.API]

theorem fio (h : FTop Y r b m T a) : FIO Y r b m T :=
  h.ink

theorem adj_atlas [QTAPI] (h : FTop Y r b m T a) :
    FTop Y r b m (Micro.adj T) (fun z => (a z)ᴴ) := by
  refine (of_leading h.qt_left.adj).perturb ?_
  simpa only [adj_sub] using h.fgap.adj

/-! ## Commutators -/

variable {F : PBun Y I} {G : PBun Y J} {p q : PM Y}

theorem comm_glue_radius {s : Rad} (h : FTop Y r b m T a)
    (hs : s ≤ r) (ha : SyncedHigh s b F G a)
    (hp : PMask s p) (hq : PMask s q) :
    FIO Y r b (m - 1) ((T ∘ₗ F.glue p q) - (G.glue p q ∘ₗ T)) := by
  have hc := (FIO.comm_glue_leading (.qt_left h.sym) ha hp hq).mono_rad hs
  have h₁ := h.fgap.comp ((FIO.glue F hp hq).mono_rad hs)
  have h₂ := ((FIO.glue G hp hq).mono_rad hs).comp h.fgap.sub_symm
  simp only [LinearMap.sub_comp, add_zero] at h₁
  simp only [LinearMap.comp_sub, zero_add] at h₂
  exact h₁.sub_trans (hc.sub_trans h₂)

/-- Commute through bundle transfers if the principal symbol syncs. -/
theorem comm_glue (h : FTop Y r b m T a)
    (ha : SyncedHigh r b F G a)
    (hp : PMask r p) (hq : PMask r q) :
    FIO Y r b (m - 1) ((T ∘ₗ F.glue p q) - (G.glue p q ∘ₗ T)) :=
  h.comm_glue_radius le_rfl ha hp hq

end SmoothBranching.Stat.Rf.Lead

end
end

end OAI.MathematicalPhysics.VacuumCollapse
