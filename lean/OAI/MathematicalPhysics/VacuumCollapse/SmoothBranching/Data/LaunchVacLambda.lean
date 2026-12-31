module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Data.LaunchVac

/-!
# Constraints with cosmological constant; pullback of data

This extends the definitions in `Launch.Vac`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Data

set_option autoImplicit false
noncomputable section

open scoped Topology ContDiff Matrix.Norms.Elementwise

/-- Riemannian data satisfying the vacuum constraints with cosmological constant Λ. -/
structure VacAtΛ (d : Data) (Λ : ℝ) (x : V 3) : Prop extends d.ValidAt x where
  ham : d.ham x = 2 * Λ
  mom : d.mom x = 0

structure SmoothVacΛ (d : Data) (Λ : ℝ) : Prop where
  cd : ContDiff ℝ ∞ d
  vac : ∀ x, d.VacAtΛ Λ x

lemma SmoothVacΛ.contDiff {d : Data} {Λ : ℝ} (hd : d.SmoothVacΛ Λ) (j : ℕ) :
    ContDiff ℝ j d :=
  hd.cd.of_le (WithTop.coe_le_coe.mpr le_top)

lemma VacAtΛ.congr [SecondAPI] {d e : Data} {Λ : ℝ} {x : V 3} (hd : d.VacAtΛ Λ x)
    (he : e =ᶠ[𝓝 x] d) : e.VacAtΛ Λ x := by
  have hh : e.h =ᶠ[𝓝 x] d.h := he.mono (fun _ hy => congrArg Prod.fst hy)
  have hk : e.k =ᶠ[𝓝 x] d.k := he.mono (fun _ hy => congrArg Prod.snd hy)
  exact ⟨hd.toValidAt.congr he.eq_of_nhds,
    (Coord.ham_congr hh hk).trans hd.ham, (Coord.mom_congr hh hk).trans hd.mom⟩

lemma vacAtΛ_zero {d : Data} {x : V 3} : d.VacAtΛ 0 x ↔ d.VacAt x :=
  ⟨fun hd => ⟨hd.toValidAt, hd.ham.trans (mul_zero _), hd.mom⟩,
   fun hd => ⟨hd.toValidAt, hd.ham.trans (mul_zero _).symm, hd.mom⟩⟩

lemma smoothVacΛ_zero {d : Data} : d.SmoothVacΛ 0 ↔ d.SmoothVac :=
  ⟨fun hd => ⟨hd.cd, fun x => vacAtΛ_zero.mp (hd.vac x)⟩,
   fun hd => ⟨hd.cd, fun x => vacAtΛ_zero.mpr (hd.vac x)⟩⟩

def pullback (d : Data) (f : V 3 → V 3) : Data :=
  fun x => (Coord.pullback f d.h x, Coord.pullback f d.k x)

lemma h_pullback (d : Data) (f : V 3 → V 3) :
    (d.pullback f).h = Coord.pullback f d.h := rfl

lemma k_pullback (d : Data) (f : V 3 → V 3) :
    (d.pullback f).k = Coord.pullback f d.k := rfl

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Data
