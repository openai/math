module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Workshop
import OAI.MathematicalPhysics.NewtonianGravity.Three.Exact
import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.NewtonianGravity.Three.GermFlow
import OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Eval

/-!
# Nominal letters

If the action unit (s²) generates a *germ-complete* flow C on the base,
the phase tensor in s-units realizes every elementary lift by the bounded-time
flow of `Shape.ham`. In particular, each of the forward **letters** has a
nominal flow (even the "large" ones).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Shape
open Filter Symp PolyHam
open scoped FastNormed FastCore FastCLM

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {l : Filter ι} {S : Set E} {d : ℕ}

/-! ## Instantaneous formulas -/

section
variable (g : Shape d) {P : E → Bivec E} {s : E → ℝ} {b : E}

/-- Hamiltonian vector field for one elementary lift. -/
theorem ham_phase (hp : Sharp.IsSkew (P b)) (hs : AnalyticAt ℝ s b)
    (hne : s b ≠ 0) (t : ℝ) (z : Pairs d ℝ) :
    Sharp.ham (phaseTensor P d s) (fun y => (s y.1) ^ (2 : ℕ) * t * g.H y.2) (b, z) =
      ((t * g.contact z) • Sharp.ham P (fun x => (s x) ^ (2 : ℕ)) b, t • g.X z) := by
  let ds := fderiv ℝ s b
  let h (y : E × Pairs d ℝ) := (s y.1) ^ (2 : ℕ) * t * g.H y.2
  let α := t * g.contact z
  have dsq : HasFDerivAt (fun x => (s x) ^ (2 : ℕ)) ((2 * s b) • ds) b := by
    rw [two_mul, add_smul]
    simp only [sq]
    exact hs.differentiableAt.hasFDerivAt.mul hs.differentiableAt.hasFDerivAt
  have dh (u v) :
      fderiv ℝ h (b, z) (u, v) =
        (s b) ^ (2 : ℕ) * t * Pairs.bracket (g.X z) v + g.H z * (t * (2 * s b * ds u)) := by
    have h₁ := (dsq.mul_const t).comp (f := Prod.fst) (b, z) hasFDerivAt_fst
    have h₂ := (g.hasFDerivAt_H z).comp (f := Prod.snd) (b, z) hasFDerivAt_snd
    exact DFunLike.congr_fun (h₁.mul h₂).fderiv _
  change phaseTensor P d s _ (fderiv ℝ h _) = _
  rw [UnitsChart.apply_tensor' P hs hne _ (α • (2 * s b) • ds) (s b • t • g.X z)]
  · have hd : fderiv ℝ s b (P b ds) = 0 := neg_eq_self.mp (hp _ _).symm
    rw [Sharp.ham, dsq.fderiv]
    simp only [map_smul, hd, smul_zero, zero_smul, sub_zero, inv_smul_smul₀ hne]
    rfl
  · intro u
    rw [dh]
    simp only [map_smul, map_neg, smul_apply, α, contact_eq, smul_eq_mul, ds]
    field_simp
    ring
  · intro v
    rw [dh, map_zero, mul_zero, mul_zero, mul_zero, add_zero]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    field_simp

end
open AGerm

variable (g : Shape d) {p : Tensor (.local l S)} {s : (LGerm l S ℝ)ˣ}

theorem H_zpos_rep : (g.H zpos : PhGerm l S d ℝ).Rep (fun _ y => g.H y.2) := by
  cases g with
  | ct => exact one_rep
  | lin => exact zpos_rep _
  | quad | cubic =>
    simp only [H, ← Rat.cast_smul_eq_qsmul ℝ]
    exact ((zpos_rep _).pow _).const_smul _
  | mix a b =>
    by_cases h : a.pair = b.pair
    · simp only [H, ite_eq_left h]; exact zero_rep
    · simp only [H, ite_eq_right h]; exact (zpos_rep a).mul (zpos_rep b)

theorem evalPh_rep (t : ι → ℝ) {u} (hs : s.val.Rep u) :
    (evalPh s (g.ham s (const t))).Rep (fun i y => (u i y.1) ^ (2 : ℕ) * t i * g.H y.2) := by
  have h : evalPh s (g.ham s (const t)) =
      (s.val.onPh d) ^ (2 : ℕ) * (const t : LGerm l S ℝ).onPh d * g.H zpos :=
    g.eval_ham (onPhAlg d).toRingHom s _ zpos
  rw [h]
  exact (((hs.onPh d).pow _).mul ((const_rep t).onPh d)).mul g.H_zpos_rep

variable [CompleteSpace E]

theorem fieldPh_rep (t : ι → ℝ) {X} (hX : (p.ham (s.val ^ 2)).Rep X) :
    (fieldPh p s (g.ham s (const t))).Rep (fun i y =>
      ((t i * g.contact y.2) • X i y.1, t i • g.X y.2)) := by
  refine ((p.phase_rep d s).ham (g.evalPh_rep t s.val.rep_ok)).congr ?_
  filter_upwards [(ph_tendsto d).eventually (p.poiss.and
    (s.val.analytic_rep.and (s.val.rep_ok.unitOK.and
      ((p.tensor.rep_ok.ham (s.val.rep_ok.pow 2)).eventually hX))))] with y hy
  rw [← hy.2.2.2]
  exact g.ham_phase hy.1.eventually_skew.self_of_nhds hy.2.1 hy.2.2.1.1 _ _

private theorem ax_an (a : Axis d) (z : Pairs d ℝ) :
    AnalyticAt ℝ (fun w => w a) z :=
  (ContinuousLinearMap.proj a : Pairs d ℝ →L[ℝ] ℝ).analyticAt _

theorem analyticAt_contact_real (z : Pairs d ℝ) :
    AnalyticAt ℝ g.contact z := by
  change AnalyticAt ℝ (fun w => g.contact w) z
  cases g with
  | ct | quad | mix => exact analyticAt_const
  | lin a =>
    simp only [contact, Rat.smul_def]
    exact analyticAt_const.mul (ax_an _ _)
  | cubic a =>
    simp only [contact, Rat.smul_def]
    exact analyticAt_const.mul ((ax_an _ _).pow _)

theorem analyticAt_X_real (z : Pairs d ℝ) :
    AnalyticAt ℝ g.X z := by
  cases g with
  | ct | lin => exact analyticAt_const
  | quad a => exact (ax_an a z).smul analyticAt_const
  | cubic a => exact ((ax_an a z).pow _).smul analyticAt_const
  | mix a b =>
    change AnalyticAt ℝ (fun w => (mix a b).X w) z
    by_cases h : a.pair = b.pair
    · simp only [X, ite_eq_left h]; exact analyticAt_const
    · simp only [X, ite_eq_right h]
      exact ((ax_an _ _).smul analyticAt_const).add ((ax_an _ _).smul analyticAt_const)

/-! ## Complete phase flow -/

variable (h : GComplete (p.ham (s.val ^ 2)))
    {C} (hC : h.path.Rep C)
    {t : ι → ℝ} (ht : t =O[l] (1 : ι → ℝ))
include h ht

include hC in
private theorem exhibit :
    ∃ φ, IsFlowPath (fieldPh p s (g.ham s (const t))) φ ∧
      φ.Rep (fun i y =>
        (C i ((y.1 * t i) * g.contact y.2.2, y.2.1), g.step (y.1 * t i) y.2.2)) := by
  let T : Set ℝ := Set.univ
  let Z : Set (Pairs d ℝ) := Set.univ
  let A := T ×ˢ ph S d
  let B := (T ×ˢ T) ×ˢ Z
  let c : LMap l A T := .ofGEst _ (.const ht)
  let ψ : LMap l A B := (LMap.fst.pair c).pair (.comp .snd .snd)
  have hc : c.Rep _ := const_rep t
  have hψ : ψ.Rep _ :=
    (LMap.fst_rep.pair hc).pair (LMap.snd_rep.comp LMap.snd_rep)
  let τ (z : (ℝ × ℝ) × Pairs d ℝ) := z.1.1 * z.1.2
  have hτ z : AnalyticAt ℝ τ z :=
    (analyticAt_fst.comp analyticAt_fst).mul (analyticAt_snd.comp analyticAt_fst)
  have hx := LMap.fixed_rep (l := l) (S := B) (T := T)
    (fun z => τ z * g.contact z.2)
    (fun z _ => (hτ z).mul ((g.analyticAt_contact_real _).comp analyticAt_snd))
    (Set.mapsTo_univ _ _)
  have hy := LMap.fixed_rep (l := l) (S := B) (T := Z)
    (fun z => g.step (τ z) z.2)
    (fun z _ => analyticAt_snd.add ((hτ z).smul ((g.analyticAt_X_real _).comp analyticAt_snd)))
    (Set.mapsTo_univ _ _)
  obtain ⟨x, hx⟩ : ∃ x : LMap l A (T ×ˢ S),
      x.Rep (fun i y => ((y.1 * t i) * g.contact y.2.2, y.2.1)) :=
    ⟨_, (hx.comp hψ).pair (LMap.fst_rep.comp LMap.snd_rep)⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : LMap l A (ph S d),
      φ.Rep (fun i y =>
        (C i ((y.1 * t i) * g.contact y.2.2, y.2.1), g.step (y.1 * t i) y.2.2)) :=
    ⟨_, (hC.comp hx).pair (hy.comp hψ)⟩
  refine ⟨φ, ?_, hφ⟩
  refine IsFlowPath.of_ode (g.fieldPh_rep t (p.ham (s.val ^ 2)).rep_ok) hφ ?_ ?_
  · filter_upwards [(ph_tendsto d).eventually (h.path_zero hC)] with y hy
    rw [zero_mul, zero_mul, step_zero, hy]
  filter_upwards [(hx.into_iff.mp x.into).eventually
    (h.path_deriv hC (p.ham (s.val ^ 2)).rep_ok)] with y hy
  have hd : HasDerivAt (fun r => r * t y.1) (t y.1) y.2.1 := by
    simpa only [one_mul] using (hasDerivAt_id' y.2.1).mul_const (t y.1)
  simp only [contact_step, X_step]
  exact HasDerivAt.prodMk
    (hy.scomp (h := fun r => r * t y.1 * g.contact y.2.2.2) y.2.1
      (hd.mul_const (g.contact y.2.2.2)))
    ((hd.smul_const (g.X y.2.2.2)).const_add _)

theorem complete :
    GComplete (fieldPh p s (g.ham s (const t))) := by
  obtain ⟨_, hh, _⟩ := g.exhibit h h.path.rep_ok ht
  exact hh.complete

include hC

theorem path_rep :
    (g.complete h ht).path.Rep (fun i y =>
      (C i ((y.1 * t i) * g.contact y.2.2, y.2.1), g.step (y.1 * t i) y.2.2)) := by
  obtain ⟨φ, hh, hφ⟩ := g.exhibit h hC ht
  exact hh.eq_path ▸ hφ

/-- Exact action of a nominal command (`C` represents the base flow path). -/
theorem flowExp_rep :
    (flowExp (fieldPh p s (g.ham s (const t)))).val.Rep (fun i y =>
      (C i (t i * g.contact y.2, y.1), g.step (t i) y.2)) := by
  simpa only [one_mul] using (g.complete h ht).path_one (g.path_rep h hC ht)

end OAI.MathematicalPhysics.NewtonianGravity.Three.Shape

end
end

/-!
## Completeness of the action and nominal flows

The action `s²` admits a complete flow by smallness upon calibration.
This gives complete flows for all nominal commands (by finite splitting
for a varying command).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three
open Filter
open scoped FastCore

variable {ι : Type} {l : Filter ι}

section Parts
variable {α E : Type} [Finite α]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {S : Set E}

private theorem complete_parts (a : ι → α) {X : LGerm l S E}
    (h : ∀ c, GComplete (X.reidx (tendsto_part a c))) :
    GComplete X := by
  obtain ⟨f, hf⟩ := LMap.glue_parts a (fun c => (h c).path)
  refine ⟨f, ?_, ?_⟩
  · exact fun hv => local_of_parts a fun c =>
      (h c).isFlowPath.defined (hv.reidx (tendsto_part a c))
  · intro v hv
    refine AGerm.rep_of_parts a fun c => ?_
    change (f.reidx (tendsto_part a c)).Rep _
    rw [hf]
    exact (h c).isFlowPath.rep (hv.reidx (tendsto_part a c))

private theorem rep_exp_parts (a : ι → α) {X : LGerm l S E} (h : GComplete X)
    {F : α → ι → E → E} (Y : α → LGerm l S E)
    (hY : ∀ c, GComplete (Y c))
    (e : ∀ c, X.reidx (tendsto_part a c) = (Y c).reidx (tendsto_part a c))
    (rep : ∀ c, (flowExp (Y c)).val.Rep (F c)) :
    (flowExp X).val.Rep (fun i => F (a i) i) := by
  refine AGerm.rep_of_parts a fun c => ?_
  change ((flowExp X).val.reidx (tendsto_part a c)).Rep _
  rw [h.exp_reidx, e, ← (hY c).exp_reidx]
  refine ((rep c).reidx (tendsto_part a c)).congr ?_
  exact (ADom.tendsto_local_fst.eventually part_eq).mono fun z hz =>
    congrArg (fun c => F c z.1 z.2) hz.symm

end Parts

open Asymptotics

theorem Cmd.time_bound {d : ℕ} (c : Cmd d) {η : ι → ℝ} (h : η =O[l] (1 : ι → ℝ)) :
    (fun i => c.time (η i)) =O[l] (1 : ι → ℝ) := by
  cases c with
  | hatch => exact isBigO_zero ..
  | negSmall => exact h.neg_left
  | letter c =>
    change (fun i => if c = .small then η i else algebraMap ℚ ℝ c.nominal) =O[l] _
    split
    · exact h
    · exact isBigO_const_one ..

section Delta
variable {α E : Type} [DecidableEq α] [Fintype α]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}

private theorem sum_delta {R : Type} [AddCommGroup R] [Module (LGerm l S ℝ) R]
    (X : α → R) {a : ι → α} {c} (hc : ∀ᶠ i in l, a i = c) :
    (∑ b, (AGerm.const (fun i => if a i = b then 1 else 0) : LGerm l S ℝ) • X b) = X c := by
  rw [Finset.sum_eq_single c _ (fun h => (h (Finset.mem_univ c)).elim)]
  · have e : (AGerm.const (fun i => if a i = c then 1 else 0) : LGerm l S ℝ) = 1 :=
      (AGerm.const_rep _).eq AGerm.one_rep
        ((ADom.tendsto_local_fst.eventually hc).mono fun _ hz => ite_eq_left hz)
    rw [e, one_smul]
  · intro b _ hn
    have e : (AGerm.const (fun i => if a i = b then 1 else 0) : LGerm l S ℝ) = 0 :=
      (AGerm.const_rep _).eq AGerm.zero_rep
        ((ADom.tendsto_local_fst.eventually hc).mono
          fun _ hz => ite_eq_right (fun h => hn (h.symm.trans hz)))
    rw [e, zero_smul]

end Delta

namespace Cal.Model
variable {D : Dim} (M : Model D l)

theorem gen_eq_fixed (η : ι → ℝ) {a : ι → Cmd D.d} {c}
    (hc : ∀ᶠ i in l, a i = c) : M.gen η a = M.fixed η c :=
  sum_delta (S := D.nbDom) (M.fixed η) hc

section

variable (η : ι → ℝ)

theorem fixed_blank : M.fixed η Cmd.blank = 0 := by
  rw [fixed]
  have e : (AGerm.const (fun i => (Cmd.blank (d := D.d)).time (η i)) : NGerm D l ℝ) = 0 :=
    (AGerm.const_rep _).eq AGerm.zero_rep (.of_forall fun _ => Cmd.time_blank _)
  rw [e, Shape.ham_zero]

theorem fixed_hatch : M.fixed η Cmd.hatch = 0 := by
  rw [fixed]
  have e : (AGerm.const (fun i => (Cmd.hatch (d := D.d)).time (η i)) : NGerm D l ℝ) = 0 :=
    (AGerm.const_rep _).eq' AGerm.zero_rep
  rw [e, Shape.ham_zero]

theorem fixed_rev (a : Cmd D.d) : M.fixed η a.rev = -(M.fixed η a) := by
  have e : (AGerm.const (fun i => a.rev.time (η i)) : NGerm D l ℝ) =
      -(AGerm.const (fun i => a.time (η i))) :=
    (AGerm.const_rep _).eq (AGerm.const_rep _).neg (.of_forall fun _ => a.time_rev _)
  rw [fixed, Cmd.shape_rev, e, Shape.ham_neg]
  rfl

theorem gen_congr {a b : ι → Cmd D.d} (h : a =ᶠ[l] b) :
    M.gen η a = M.gen η b := by
  refine Finset.sum_congr rfl fun c _ => congrArg (· • M.fixed η c) ?_
  exact (AGerm.const_rep _).eq (AGerm.const_rep _) <|
    (ADom.tendsto_local_fst.eventually h).mono fun _ e =>
      congrArg (fun t => if t = c then (1 : ℝ) else 0) e

theorem gen_blank {a : ι → Cmd D.d} (h : ∀ᶠ i in l, a i = .blank) :
    M.gen η a = 0 :=
  (M.gen_eq_fixed η h).trans (M.fixed_blank η)

end
end Cal.Model

namespace Cal
open PolyHam
variable {κ : Type} {u : Filter κ} {ρ : κ → ι} {D : Dim} {p : ℝ}

namespace Model

section
variable {M : Model D l} {H : NHam D l}

theorem Weight.small (h : M.Weight p H) (hp : p < 0) :
    GSmall (M.field H) :=
  h.field.small hp

theorem Weight.complete (h : M.Weight p H) (hp : p < 0) : GComplete (M.field H) :=
  (h.small hp).complete

theorem exp_neg (hc : GComplete (M.field H)) :
    M.exp (-H) = (M.exp H)⁻¹ := by
  unfold exp
  rw [map_neg, hc.exp_neg]

theorem reidx_exp (hc : GComplete (M.field H)) (h : Tendsto ρ u l) :
    (M.exp H).val.reidx h = ((M.reindex h).exp (H.reidx h)).val := by
  unfold exp
  rw [hc.exp_reidx, M.field_reidx]

end

theorem reidx_fixed (M : Model D l) (h : Tendsto ρ u l)
    (η : ι → ℝ) (a : Cmd D.d) :
    (M.fixed η a).reidx h = (M.reindex h).fixed (η ∘ ρ) a := by
  refine (Shape.map_ham ((AGerm.reidxHom h).toRingHom) ..).trans ?_
  rw [fixed]
  exact congrArg₂ a.shape.ham (M.map_s h) (AGerm.reidx_const h _)

theorem reidx_gen (M : Model D l) (h : Tendsto ρ u l)
    (η : ι → ℝ) (a : ι → Cmd D.d) :
    (M.gen η a).reidx h = (M.reindex h).gen (η ∘ ρ) (a ∘ ρ) := by
  refine (map_sum (reidxHom h) _ _).trans ?_
  exact Finset.sum_congr rfl fun c _ =>
    (reidx_scale h _ (M.fixed η c)).trans
      (congrArg (PolyHam.scale _) (M.reidx_fixed h η c))

variable (M : Model D l)

theorem complete_action : GComplete (M.tensor.ham (M.s.val ^ 2)) := by
  have h := (Unitless.one (M := M)).to_pure
  rw [mul_one] at h
  exact (h.ham.small (by norm_num)).complete

variable {η : ι → ℝ}

theorem complete_fixed (hb : η =O[l] (1 : ι → ℝ)) (c : Cmd D.d) :
    GComplete (M.field (M.fixed η c)) :=
  c.shape.complete M.complete_action (c.time_bound hb)

private theorem part_field (η : ι → ℝ) (a : ι → Cmd D.d) (c : Cmd D.d) :
    (M.field (M.gen η a)).reidx (tendsto_part a c) =
      (M.field (M.fixed η c)).reidx (tendsto_part a c) := by
  rw [M.field_reidx, M.field_reidx, M.reidx_gen, M.reidx_fixed]
  exact congrArg _ (gen_eq_fixed _ _ part_eq)

theorem complete_nom (hb : η =O[l] (1 : ι → ℝ)) (a : ι → Cmd D.d) :
    GComplete (M.field (M.gen η a)) := by
  refine complete_parts a fun c => ?_
  rw [part_field]
  exact (M.complete_fixed hb c).reidx _

/-- Nominal flow with varying command. The offset formula is
command-wise; the base motion uses the action flow `C`, at a time
determined by the command and offsets. -/
theorem nom_rep (h : GComplete (M.tensor.ham (M.s.val ^ 2))) (hb : η =O[l] (1 : ι → ℝ))
    {C} (hC : h.path.Rep C) (a : ι → Cmd D.d) :
    (M.nom η a).val.Rep (fun i y =>
      (C i ((a i).time (η i) * (a i).shape.contact y.2, y.1),
        (a i).shape.step ((a i).time (η i)) y.2)) := by
  let F (c : Cmd D.d) (i : ι) (y : D.NPhase) : D.NPhase :=
    (C i (c.time (η i) * c.shape.contact y.2, y.1), c.shape.step (c.time (η i)) y.2)
  exact rep_exp_parts a (M.complete_nom hb a) (F := F)
    (fun c => M.field (M.fixed η c)) (M.complete_fixed hb) (M.part_field η a)
    (fun c => c.shape.flowExp_rep h hC (c.time_bound hb))

theorem reidx_nom (h : Tendsto ρ u l) (hb : η =O[l] (1 : ι → ℝ)) (a : ι → Cmd D.d) :
    (M.nom η a).val.reidx h = ((M.reindex h).nom (η ∘ ρ) (a ∘ ρ)).val := by
  rw [nom, reidx_exp (M.complete_nom hb a), M.reidx_gen]
  rfl

theorem nom_congr (η : ι → ℝ) {a b : ι → Cmd D.d} (e : a =ᶠ[l] b) :
    M.nom η a = M.nom η b :=
  congrArg M.exp (M.gen_congr η e)

theorem exp_zero : M.exp 0 = 1 := by rw [exp, map_zero, flowExp_zero]

theorem nom_blank (η : ι → ℝ) {a : ι → Cmd D.d} (h : ∀ᶠ i in l, a i = .blank) :
    M.nom η a = 1 := by rw [nom, M.gen_blank η h, exp_zero]

end Model
end Cal
end OAI.MathematicalPhysics.NewtonianGravity.Three
