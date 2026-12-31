module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsCapSysDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Charge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Finite Schwartz estimates: elementary facts

See `CapSys.Defs`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Charge Ultra.Grow
open Micro Ultra
open scoped ContDiff Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {b b' : Budget} {A B r r' : Hy ℝ} {m n k n' k' : ℕ}
variable {E F G : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {I J : Type} [Fintype I] [Fintype J]

/-- Comparison of costs with an inverse-power tail. Typically the
variables are nonnegative, e.g. norms. -/
theorem bound_with_tail {x y : Hy ℝ} (hA : A ≲[b] B)
    (hx : Ev (0 ≤ x)) (hy : Ev (0 ≤ y))
    (hn : n' ≤ n) (h : (1+y) ≲[b] (1+x)) :
    A / (1+x)^n ≲[b] B / (1+y)^n' := by
  have p₁ : Ev (0 < (1+x)^n) := hx.mono (by intro _ _; positivity)
  have p₂ : Ev (0 < (1+y)^n') := hy.mono (by intro _ _; positivity)
  have c : Ev ((1+x)^n' ≤ (1+x)^n) :=
    hx.mono (fun hx => pow_le_pow_right₀ (le_add_of_nonneg_right hx) hn)
  have p : (1+y)^n' ≲[b] (1+x)^n :=
    (h.pow n').trans (.of_le (hx.mono (by intro _ _; positivity)) c)
  ugrow [p, hA, p₁, p₂]

/-- Centered jet of a linear map. -/
theorem jetAt_centered_clm {k : Hy ℕ} {x : Hy E} {L : Hy (E →L[ℝ] F)}
    (h : ‖L‖ ≲[b] A) : JetAt b k A (fun y => L y - L x) x := by
  refine (JetAt.of_hasFDerivAt (k := k) (.const h) ?_ ?_).of_le
    (.of_forall (Nat.le_succ _))
  · simp only [sub_self, norm_zero]
    exact .zero
  · exact .of_forall (Filter.Eventually.of_forall (fun _ => L.hasFDerivAt.sub_const _))

namespace Fleet

variable {f g : Hy (V m → E)}

theorem mono (h : Fleet b A n f) (hA : A ≲[b] B) : Fleet b B n f := fun ξ =>
  (h ξ).mono (by simpa only [div_eq_mul_inv] using hA.mul (.refl (((1 + ‖ξ‖)^n)⁻¹)))

theorem mono_budget (h : Fleet b A n f) (hb : b ≤ b') : Fleet b' A n f :=
  fun ξ => (h ξ).mono_budget hb

theorem lower (h : Fleet b A n f) (hn : n' ≤ n) : Fleet b A n' f :=
  fun ξ => ((h ξ).of_le (.of_forall hn)).mono (.of_abs_le (.of_forall <| by
    intro
    rw [abs_div, abs_div, abs_of_pos (pow_pos (show (0:ℝ) < 1 + ‖ξ‖ by positivity) n),
      abs_of_pos (pow_pos (show (0:ℝ) < 1 + ‖ξ‖ by positivity) n')]
    exact div_le_div_of_nonneg_left (abs_nonneg A) (by positivity)
      (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) hn)))

theorem congr (h : Fleet b A n f) (he : Ev (f = g)) : Fleet b A n g :=
  fun ξ => (h ξ).congr (he.mono (by intro _ e; rw [e]))

theorem val (h : Fleet b A n f) (ξ : Hy (V m)) : ‖f ξ‖ ≲[b] A / (1 + ‖ξ‖)^n := (h ξ).val

theorem val' (h : Fleet b A n f) (ξ : Hy (V m)) : ‖f ξ‖ ≲[b] A := by
  simpa only [pow_zero, div_one] using (h.lower n.zero_le).val ξ

theorem contDiff (h : Fleet b A n f) : Ev (ContDiff ℝ n f) := by
  have hc : Ev (∀ ξ, ContDiffAt ℝ n f ξ) := ev_forall.mpr fun ξ => (h ξ).cd
  exact hc.mono fun a => contDiff_iff_contDiffAt.mpr a

theorem continuous (h : Fleet b A n f) : Ev (Continuous f) :=
  h.contDiff.mono fun a => a.continuous

theorem zero : Fleet (E := E) (m := m) b A n 0 := fun _ => .zero

theorem add (h : Fleet b A n f) (hg : Fleet b A n g) : Fleet b A n (f+g) :=
  fun ξ => (h ξ).add (hg ξ)

theorem neg (h : Fleet b A n f) : Fleet b A n (-f) := fun ξ => (h ξ).neg

theorem sub (h : Fleet b A n f) (hg : Fleet b A n g) : Fleet b A n (f-g) :=
  fun ξ => (h ξ).sub (hg ξ)

/-- Sum, as a function. -/
theorem sum {ι : Type*} {s : Finset ι} {f : Hy (ι → V m → E)}
    (h : ∀ i ∈ s, Fleet b A n (f i)) :
    Fleet b A n (fun ξ => ∑ i ∈ s, f i ξ) := fun ξ =>
  .sum (fun i hi => h i hi ξ)

theorem map (L : E →L[ℝ] F) (h : Fleet b A n f) :
    Fleet b A n (fun ξ => L (f ξ)) := fun ξ => (h ξ).map L

theorem clm_comp {L : Hy (E →L[ℝ] F)} (h : Fleet b A n f) (hL : ‖L‖ ≲[b] B) :
    Fleet b (B * A) n (fun ξ => L (f ξ)) := fun ξ => by
  simpa only [← mul_div_assoc] using (h ξ).clm_comp hL

theorem bilinear_const (L : F →L[ℝ] E →L[ℝ] G) {c : Hy F}
    (h : Fleet b A n f) (hc : ‖c‖ ≲[b] B) :
    Fleet b (B * A) n (fun ξ => L c (f ξ)) :=
  h.clm_comp (.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (L.le_opNorm c)))
    ((Budget.Bound.const _).mul_left hc))

theorem const_smul (h : Fleet b A n f) {c : Hy ℝ} (hc : c ≲[b] B) :
    Fleet b (B * A) n (c • f) :=
  h.bilinear_const (.lsmul ℝ ℝ) hc.abs

theorem const_smul_complex [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    (h : Fleet b A n f) {c : Hy ℂ} (hc : ‖c‖ ≲[b] B) : Fleet b (B * A) n (c • f) :=
  h.bilinear_const (.lsmul ℝ ℂ) hc

theorem apply {f : Hy (V m → I → E)} (h : Fleet b A n f) (i : I) :
    Fleet b A n (fun ξ => f ξ i) := fun ξ => (h ξ).apply i

theorem pi {f : Hy (V m → I → E)} (h : ∀ i, Fleet b A n (fun ξ => f ξ i)) :
    Fleet b A n f := fun ξ => .pi fun i => h i ξ

theorem matrix_iff {f : Hy (V m → Matrix J I E)} :
    Fleet b A n f ↔ ∀ j i, Fleet b A n (fun ξ => f ξ j i) := by
  change Fleet b A n (E := J → I → E) (fun ξ j i => f ξ j i) ↔ _
  exact ⟨fun h j i => (h.apply j).apply i, fun h => .pi fun j => .pi fun i => h j i⟩

theorem jet (h : Fleet b A n f) (ξ : Hy (V m)) : JetAt b n A f ξ :=
  (h ξ).mono (.of_abs_le (.of_forall (by
    intro
    rw [abs_div]
    exact div_le_self (abs_nonneg A) ((one_le_pow₀
      (le_add_of_nonneg_right (norm_nonneg _))).trans (le_abs_self _)))))

theorem bilinear (L : E →L[ℝ] F →L[ℝ] G) {g : Hy (V m → F)}
    (h : Fleet b A n f) (hg : Fleet b B n g) :
    Fleet b (A * B) n (fun ξ => L (f ξ) (g ξ)) := fun ξ => by
  simpa only [← mul_div_assoc] using (h.jet ξ).bilinear L (hg ξ) (.const _)

/-- Well-conditioned linear change of variables. -/
theorem comp_clm {j : ℕ} {L : Hy (V j →L[ℝ] V m)} (h : Fleet b A n f)
    (hL : ‖L‖ ≲[b] 1) (hl : ∀ ξ : Hy (V j), ‖ξ‖ ≲[b] ‖L ξ‖) :
    Fleet b A n (fun ξ => f (L ξ)) := fun ξ => by
  apply ((h (L ξ)).comp_centered (jetAt_centered_clm hL) (.const _)).mono
  exact bound_with_tail .rfl (.of_forall (norm_nonneg _)) (.of_forall (norm_nonneg _))
    le_rfl (by ugrow [hl ξ])

protected theorem fderiv (h : Fleet b A (n+1) f) : Fleet b A n (fderiv ℝ f) :=
  fun ξ => (h ξ).fderiv.mono (bound_with_tail .rfl (.of_forall (norm_nonneg _))
    (.of_forall (norm_nonneg _)) (Nat.le_succ _) .rfl)

protected theorem pd (h : Fleet b A (n+1) f) (i : Fin m) : Fleet b A n (pd i f) :=
  h.fderiv.map (ContinuousLinearMap.apply ℝ E (Pi.single i 1))

@[charge_adjust]
theorem adjust (h : Fleet b A n f) (hA : A ≲[b] B) (hn : n' ≤ n) : Fleet b B n' f :=
  (h.lower hn).mono hA

attribute [charge_rule] zero add neg sub sum const_smul const_smul_complex
attribute [charge_rule] Fleet.fderiv Fleet.pd

end Fleet

namespace Profile

variable [HPeriod] {d : Page} {a a' : Hy (d.M → d.Vec → E)}

theorem adjust (h : Profile d b A r n k a) (hA : A ≲[b] B) (hr : r ≲[b] r')
    (hn : n' ≤ n) (hk : k' ≤ k) :
    Profile d b B r' n' k' a where
  fleet x := ((h.fleet x).lower hn).mono hA
  lip x y := ((h.lip x y).lower hn).mono ((hA.mul hr).mul .rfl)
  quad hk' s x y hx hy := ((h.quad (hk'.trans hk) s x y hx hy).lower hn).mono
    ((hA.mul (hr.pow _)).mul .rfl)
  diff hk' := h.diff (hk'.trans hk)

theorem lower (h : Profile d b A r n k a) (hn : n' ≤ n) :
    Profile d b A r n' k a :=
  h.adjust .rfl .rfl hn le_rfl

theorem mono (h : Profile d b A r n k a) (hA : A ≲[b] B) :
    Profile d b B r n k a :=
  h.adjust hA .rfl le_rfl le_rfl

theorem mono_budget (h : Profile d b A r n k a) (hb : b ≤ b') :
    Profile d b' A r n k a where
  fleet x := (h.fleet x).mono_budget hb
  lip x y := (h.lip x y).mono_budget hb
  quad hk s x y hx hy := (h.quad hk s x y hx hy).mono_budget hb
  diff := h.diff

theorem congr (h : Profile d b A r n k a) (he : Ev (a = a')) :
    Profile d b A r n k a' where
  fleet x := (h.fleet x).congr (he.mono (by intro _ h; rw [h]))
  lip x y := (h.lip x y).congr (he.mono (by intro _ h; rw [h]))
  quad hk s x y hx hy := (h.quad hk s x y hx hy).congr (he.mono (by intro _ h; rw [h]))
  diff hk := by
    filter_upwards [he, h.diff hk] with i e h
    rwa [← e]

theorem zero : Profile (E := E) d b A r n k 0 where
  fleet _ := .zero
  lip _ _ := by simp only [Pi.zero_apply, sub_self]; exact .zero
  quad _ _ _ _ _ _ := by
    simp only [Pi.zero_apply, sub_self, fderiv_fun_const, zero_apply]
    exact .zero
  diff _ := .of_forall fun _ _ _ _ => differentiableAt_const _

theorem add (h : Profile d b A r n k a) (g : Profile d b A r n k a') :
    Profile d b A r n k (a+a') where
  fleet x := (h.fleet x).add (g.fleet x)
  lip x y := ((h.lip x y).add (g.lip x y)).congr (.of_forall (sub_add_sub_comm ..))
  quad hk s x y hx hy := by
    refine ((h.quad hk s x y hx hy).add (g.quad hk s x y hx hy)).congr ?_
    filter_upwards [h.diff hk, g.diff hk, hx] with i h g hx
    funext ξ
    simp only [Pi.add_apply]
    rw [fderiv_fun_add (h s x hx ξ) (g s x hx ξ), add_apply,
      sub_add_sub_comm, sub_add_sub_comm]
  diff hk := by
    filter_upwards [h.diff hk, g.diff hk] with i h g s x hx ξ
    exact (h s x hx ξ).add (g s x hx ξ)

theorem clm_comp {L : Hy (E →L[ℝ] F)} (h : Profile d b A r n k a) (hL : ‖L‖ ≲[b] B) :
    Profile d b (B * A) r n k (fun x ξ => L (a x ξ)) where
  fleet x := (h.fleet x).clm_comp hL
  lip x y := by simpa only [Pi.sub_def, map_sub, mul_assoc] using (h.lip x y).clm_comp hL
  quad hk s x y hx hy := by
    simp only [mul_assoc]
    have hh := (h.quad hk s x y hx hy).clm_comp hL
    simp only [mul_assoc] at hh
    refine hh.congr ?_
    filter_upwards [h.diff hk, hx] with i h hx
    funext ξ
    have e := (L.hasFDerivAt.comp x (h s x hx ξ).hasFDerivAt).fderiv
    simp only [Function.comp_def] at e
    rw [map_sub, map_sub, e]
    rfl
  diff hk := by
    filter_upwards [h.diff hk] with i h s x hx ξ
    exact (L.differentiableAt.comp x (h s x hx ξ))

theorem map (L : E →L[ℝ] F) (h : Profile d b A r n k a) :
    Profile d b A r n k (fun x ξ => L (a x ξ)) := by
  simpa only [one_mul] using h.clm_comp (L := L) (.const _)

theorem neg (h : Profile d b A r n k a) : Profile d b A r n k (-a) :=
  h.map (-ContinuousLinearMap.id ℝ E)

theorem sub (h : Profile d b A r n k a) (g : Profile d b A r n k a') :
    Profile d b A r n k (a-a') := by simpa only [sub_eq_add_neg] using h.add g.neg

theorem sum {ι : Type*} {s : Finset ι} {a : Hy (ι → d.M → d.Vec → E)}
    (h : ∀ i ∈ s, Profile d b A r n k (a i)) :
    Profile d b A r n k (fun x ξ => ∑ i ∈ s, a i x ξ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem apply {a : Hy (d.M → d.Vec → I → E)} (h : Profile d b A r n k a) (i : I) :
    Profile d b A r n k (fun x ξ => a x ξ i) :=
  h.map (.proj i)

theorem pi {a : Hy (d.M → d.Vec → I → E)}
    (h : ∀ i, Profile d b A r n k (fun x ξ => a x ξ i)) :
    Profile d b A r n k a := by
  classical
  have h' : Profile d b A r n k (fun x ξ => ∑ i, Pi.single i (a x ξ i)) :=
    sum (a := fun i x ξ => Pi.single i (a x ξ i)) fun i _ =>
      (h i).map (.single ℝ (fun _ => E) i)
  simpa only [Finset.univ_sum_single] using h'

theorem matrix_iff {a : Hy (d.M → d.Vec → Matrix J I E)} :
    Profile d b A r n k a ↔ ∀ j i, Profile d b A r n k (fun x ξ => a x ξ j i) := by
  change Profile d b A r n k (E := J → I → E) (fun x ξ j i => a x ξ j i) ↔ _
  exact ⟨fun h j i => (h.apply j).apply i, fun h => .pi fun j => .pi fun i => h j i⟩

theorem bilinear_const (L : F →L[ℝ] E →L[ℝ] G) {c : Hy F}
    (h : Profile d b A r n k a) (hc : ‖c‖ ≲[b] B) :
    Profile d b (B * A) r n k (fun x ξ => L c (a x ξ)) :=
  h.clm_comp (.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (L.le_opNorm c)))
    ((Budget.Bound.const _).mul_left hc))

theorem const_smul (h : Profile d b A r n k a) {c : Hy ℝ} (hc : c ≲[b] B) :
    Profile d b (B * A) r n k (c • a) :=
  h.bilinear_const (.lsmul ℝ ℝ) hc.abs

theorem const_smul_complex [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    (h : Profile d b A r n k a) {c : Hy ℂ} (hc : ‖c‖ ≲[b] B) :
    Profile d b (B * A) r n k (c • a) :=
  h.bilinear_const (.lsmul ℝ ℂ) hc

theorem comp_clm {L : Hy (d.Vec →L[ℝ] d.Vec)} (h : Profile d b A r n k a)
    (hL : ‖L‖ ≲[b] 1) (hl : ∀ ξ : Hy d.Vec, ‖ξ‖ ≲[b] ‖L ξ‖) :
    Profile d b A r n k (fun x ξ => a x (L ξ)) where
  fleet x := (h.fleet x).comp_clm hL hl
  lip x y := (h.lip x y).comp_clm hL hl
  quad hk s x y hx hy := (h.quad hk s x y hx hy).comp_clm hL hl
  diff hk := (h.diff hk).mono fun g s x hx _ => g s x hx _

theorem rescale {l : Hy ℝ} (h : Profile d b A r n k a) (hl : l ≐[b] 1) :
    Profile d b A r n k (fun x ξ => a x (l • ξ)) := by
  apply h.comp_clm (L := l • ContinuousLinearMap.id ℝ d.Vec)
  · simp only [norm_smul, Real.norm_eq_abs]
    exact hl.1.abs.mul_left (.const _)
  · intro ξ
    simp only [smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_eq_abs]
    ugrow [hl]

attribute [charge_adjust] adjust
attribute [charge_rule] zero add neg sub sum const_smul const_smul_complex

end Profile

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
