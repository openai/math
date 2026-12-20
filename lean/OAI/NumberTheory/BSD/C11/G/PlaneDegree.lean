module

public import OAI.NumberTheory.BSD.C11.G.PlaneTest
public import OAI.NumberTheory.BSD.C05.Energy.MatrixDegree

/-! # Matrix degrees on a real plane -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD

open Paints HeckeWeil.AR C11.G C11.G.Plane
open scoped RealInnerProductSpace

namespace C11.G

/-- One paint on two real axes. -/
abbrev twoInk (β : Set.Ioc (0 : ℝ) 1) : Paint := Paint.mono (Fin 2) β

/-- Matrix degrees on the plane. -/
abbrev PlaneDegree (β : Set.Ioc (0 : ℝ) 1) (L : Type*) [RankLat L] :=
  MatrixDegree (twoInk β) L

namespace Plane

variable (β : Set.Ioc (0 : ℝ) 1)

/-- Identify a plane matrix with a swatch. -/
def sw : Plane →ₗ[ℝ] (twoInk β).Swatch where
  toFun M _ := M
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma sw_apply (M : Plane) (u) : sw β M u = M := rfl

@[simp] lemma sw_one : sw β 1 = 1 := rfl

lemma sw_eta (X : (twoInk β).Swatch) : sw β (X ()) = X := rfl

lemma sw_ink (M : Plane) : sw β M = (twoInk β).ink () M := by
  funext u
  exact ((twoInk β).ink_self M).symm

lemma sw_outer (x : Fin 2 → ℝ) :
    sw β (Herm.outer x) = (twoInk β).probe () x :=
  sw_ink β _

lemma sw_basis (k : Fin 2) :
    sw β (basis k) = (twoInk β).probe () (Pi.single k 1) :=
  sw_outer β _

lemma sw_nonneg {M} (h : 0 ≤ M) : 0 ≤ sw β M := fun _ => h
lemma sw_pd {M : Plane} (h : M.PD) : (twoInk β).PD (sw β M) := fun _ => h
lemma sw_mono : Monotone (sw β) := fun _ _ h _ => h

lemma sw_dot (M : Plane) (X : (twoInk β).Swatch) :
    sw β M ⬝ₘ X = ⟪M, X ()⟫ := by
  rw [sw_ink, Paint.ink_dot, Herm.inner_eq_trace]

lemma inner_nonneg {M N : Plane} (hM : 0 ≤ M) (hN : 0 ≤ N) : 0 ≤ ⟪M, N⟫ := by
  let c : Set.Ioc (0 : ℝ) 1 := ⟨1, one_pos, le_rfl⟩
  rw [← show sw c N () = N from rfl, ← sw_dot c]
  exact (twoInk c).dot_nonneg (sw_nonneg c hM) (sw_nonneg c hN)

lemma inner_mono {M N S : Plane} (hM : 0 ≤ M) (h : N ≤ S) :
    ⟪M, N⟫ ≤ ⟪M, S⟫ := by
  rw [← sub_nonneg, ← inner_sub_right]
  exact inner_nonneg hM (sub_nonneg.mpr h)

lemma le_iff_outer {M N : Plane} :
    M ≤ N ↔ ∀ x, ⟪Herm.outer x, M⟫ ≤ ⟪Herm.outer x, N⟫ := by
  rw [← sub_nonneg, Herm.nonneg_iff_quad]
  simp only [← inner_outer, inner_sub_right, sub_nonneg]

lemma eq_iff_outer {M N : Plane} :
    M = N ↔ ∀ x, ⟪Herm.outer x, M⟫ = ⟪Herm.outer x, N⟫ := by
  simp only [le_antisymm_iff, le_iff_outer, forall_and]

lemma le_iff {M N : Plane} : M ≤ N ↔ ∀ X, 0 ≤ X → ⟪X, M⟫ ≤ ⟪X, N⟫ :=
  ⟨fun h _ hX => inner_mono hX h, fun h => le_iff_outer.mpr (fun x => h _ (outer_nonneg x))⟩

lemma eq_iff {M N : Plane} : M = N ↔ ∀ X, 0 ≤ X → ⟪X, M⟫ = ⟪X, N⟫ :=
  ⟨fun h _ _ => by rw [h], fun h => eq_iff_outer.mpr (fun x => h _ (outer_nonneg x))⟩

end Plane
end C11.G

namespace Paints.MatrixDegree
variable {β : Set.Ioc (0 : ℝ) 1} {L : Type*} [RankLat L]
variable (D : PlaneDegree β L)

/-- Degree in the plane. -/
def dm (x : L) : Plane := D.d x ()

/-- Plane test; use at nonnegative tests. -/
def pp (X : Plane) : Degree L := D.view (sw β X)

@[simp] lemma dm_bot : D.dm ⊥ = 0 := by rw [dm, d_bot]; rfl

@[simp] lemma reg_pp (X) : (D.pp X).reg = D.reg := rfl

lemma d_pp {X} (hX : 0 ≤ X) (x) : (D.pp X).d x = ⟪X, D.dm x⟫ := by
  rw [pp, d_view _ (sw_nonneg _ hX), sw_dot, dm]

lemma view_eq_pp (X : (twoInk β).Swatch) : D.view X = D.pp (X ()) := rfl

lemma ext_dm (E : PlaneDegree β L)
    (hr : ∀ x, D.reg x ↔ E.reg x) (hd : ∀ x, D.reg x → D.dm x = E.dm x) : D = E :=
  D.ext E hr (fun x hx => funext fun _ => hd x hx)

lemma ext_pp (E : PlaneDegree β L) (h : ∀ X, 0 ≤ X → D.pp X = E.pp X) : D = E := by
  apply ext_dm
  · intro x
    rw [← D.reg_pp 0, h _ le_rfl, reg_pp]
  · intro x _
    exact Plane.eq_iff.mpr (fun X hX => by rw [← D.d_pp hX, ← E.d_pp hX, h _ hX])

end Paints.MatrixDegree
end OAI.NumberTheory.BSD
