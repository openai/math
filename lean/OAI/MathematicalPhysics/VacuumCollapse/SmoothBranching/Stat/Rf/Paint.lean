module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PaintDef
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOKernel

/-!
# Paint law

Paints used in Rf should extend the standard operator calculus, and
retain some elementary algebra and composition, Sobolev boundedness,
and pointwise estimates on band-limited inputs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false

@[expose] public section

noncomputable section

open Micro Ultra
open scoped FastInstances

class Paint.Law (a : Paint) : Prop where
  of_std {I J : Type} [Fintype I] [Fintype J] {b : Budget} {m : ℝ}
    {T : Hy (FOp 3 I J)} : StdOp b m T → InkOp a b m T
  mono_order {I J : Type} [Fintype I] [Fintype J] {b : Budget} {m : ℝ}
    {T : Hy (FOp 3 I J)} {l : ℝ} : InkOp a b m T → m ≤ l → InkOp a b l T
  mono_budget {I J : Type} [Fintype I] [Fintype J] {b : Budget} {m : ℝ}
    {T : Hy (FOp 3 I J)} {c : Budget} : InkOp a b m T → b ≤ c → InkOp a c m T
  add {I J : Type} [Fintype I] [Fintype J] {b : Budget} {m : ℝ}
    {T U : Hy (FOp 3 I J)} : InkOp a b m T → InkOp a b m U → InkOp a b m (T + U)
  smul {I J : Type} [Fintype I] [Fintype J] {b : Budget} {m : ℝ}
    {T : Hy (FOp 3 I J)} {r : Hy ℂ} : InkOp a b m T → ‖r‖ ≲[b] 1 → InkOp a b m (r • T)
  ord [QTAPI] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {m : ℝ}
    {T : Hy (FOp 3 I J)} : InkOp a b m T → OrdOp b m T
  comp [QTAPI] {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {b : Budget} {m l : ℝ} {S : Hy (FOp 3 I J)} {T : Hy (FOp 3 J K)} :
    InkOp a b m T → InkOp a b l S → InkOp a b (m+l) (T ∘ₗ S)
  sup_band [QTAPI] {I J : Type} [Fintype I] [Fintype J] {b : Budget} {m : ℝ}
    {T : Hy (FOp 3 I J)} {R : Hy ℝ → Hy ℝ → Prop} [GRel R b]
    {p A : Hy ℝ} {s : Hy (Set (Λ 3))} {u : Hy (FSeq 3 I)} :
    InkOp a b m T → Ev (1 ≤ p) → Annular b p s → Ev (Supported (Prod.fst ⁻¹' s) u) →
    (∀ x : Hy (V 3), R ‖vsynth u x‖ A) → ∀ x : Hy (V 3),
      R ‖vsynth (T u) x‖ (p ^ m * A)

instance : Paint.Law .std where
  of_std := id
  mono_order := StdOp.mono_order
  mono_budget h := StdOp.mono_budget h
  add := StdOp.add
  smul h := StdOp.smul h
  ord := StdOp.ord
  comp := StdOp.comp
  sup_band h hp hs := StdOp.sup_band h hp hs

namespace InkOp

export Paint.Law (of_std mono_order mono_budget add smul ord comp sup_band)

variable {a : Paint} {I J : Type} [Fintype I] [Fintype J] {b : Budget} {m : ℝ}
  {T U : Hy (FOp 3 I J)}

theorem cong_order (h : InkOp a b m T) {l : ℝ} (he : m = l) : InkOp a b l T := he ▸ h

variable [a.Law]

theorem rsmul (h : InkOp a b m T) {r : Hy ℝ} (hr : r ≲[b] 1) : InkOp a b m (r • T) :=
  h.smul (r := Complex.ofReal r) (by simpa using hr.abs)

theorem zero : InkOp a b m (0 : Hy (FOp 3 I J)) := .of_std .zero

theorem neg (h : InkOp a b m T) : InkOp a b m (-T) := by
  have e : (fun [UIdx] => (-1:ℝ) • T) = ((-T) : Hy (FOp 3 I J)) :=
    funext fun _ => neg_one_smul ℝ T
  exact e ▸ h.rsmul (.const (-1))

theorem sub (h : InkOp a b m T) (g : InkOp a b m U) : InkOp a b m (T - U) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem of_sub (h : InkOp a b m U) (e : InkOp a b m (T - U)) : InkOp a b m T := by
  simpa using e.add h

theorem congr (h : InkOp a b m T) (e : Ev (T = U)) : InkOp a b m U :=
  h.of_sub (.of_std (.congr .zero (e.mono fun e => by rw [e, sub_self])))

theorem id : InkOp a b 0 (LinearMap.id : Hy (FOp 3 I I)) := .of_std .id

theorem weight (m : ℝ) : InkOp a b m (weightOp (vsob m) : Hy (FOp 3 I I)) :=
  .of_std (.weight m)

theorem diff (i : Fin 3) : InkOp a b 1 (vdiffOp i : Hy (FOp 3 I I)) := .of_std (.diff i)

theorem lpLow {p : Hy ℝ} (hp : 1 ≲[b] p) : InkOp a b 0 (lpLow p : Hy (FOp 3 I I)) :=
  .of_std (.lpLow hp)

theorem lpBand {p : Hy ℝ} (hp : 1 ≲[b] p) : InkOp a b 0 (lpBand p : Hy (FOp 3 I I)) :=
  .of_std (.lpBand hp)

end InkOp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf
