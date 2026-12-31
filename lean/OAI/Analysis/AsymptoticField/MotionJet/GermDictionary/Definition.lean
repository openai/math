module

public import OAI.Analysis.AsymptoticField.Array
public import OAI.Analysis.AsymptoticField.Integer
public import OAI.Analysis.AsymptoticField.Taylor
public import OAI.Analysis.AsymptoticField.Vector
public import OAI.Analysis.AsymptoticField.Magnitude
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.Analysis.AsymptoticField.Param


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace MotionJet.GermDictionary

open Set Metric
open scoped FastCol Matrix

variable [Scale]

/-- Underlying finite-dimensional spaces; nothing depends on the exact count here. -/
def size (i : ℕ) : ℕ := ⌊Real.log (Scale.n i)⌋₊ + 1

abbrev Q₀ (i : ℕ) := Fin (size i) → ℝ

/-- Parameter space for one run. -/
abbrev Q := DCol Q₀

/-- Open unit ball. -/
abbrev B : Set AsymptoticVector3 := ball 0 1

/-- Analytic map on the open unit ball with uniform bound `A`. -/
structure Germ (f : AsymptoticVector3 → AsymptoticVector3) (A : ℝ) : Prop where
  reg : RegularOn f B
  jetNorm (x) (hx : x ∈ B) : JetBound (closedBall 0 1) f x A

/-- A selection of jet observations agrees. -/
def Seen (f g : AsymptoticVector3 → AsymptoticVector3) : Prop :=
  ∀ x ∈ B, ∀ i : Fin 3, i ≠ 2 ∨ x 2 = 0 → f x i = g x i

/-- Velocity scheduling: slot count, slot projectors, velocity family. -/
structure Engine where
  L : 𝓡
  P : 𝓡 → AsymptoticMatrix3
  v : Q → 𝓡 → AsymptoticVector3 → AsymptoticVector3

instance : Nonempty Engine := ⟨⟨0, fun _ => 0, fun _ _ _ => 0⟩⟩

namespace Engine

variable (e : Engine)

/-- Linearized endpoint displacement. -/
def output (q : Q) (x : AsymptoticVector3) := intervalIntegral 0 1 fun t => e.v q t x

structure Spec : Prop where
  L_int : e.L ∈ cInt
  L_pos : 0 < e.L
  L_norm : ‖e.L‖ = 1
  ni_P : NearlyInternalOn e.P (irange 0 (e.L - 1))
  projector (j) (hj : j ∈ irange 0 (e.L - 1)) : e.P j * e.P j = e.P j
  trace (j) (hj : j ∈ irange 0 (e.L - 1)) : (e.P j).trace = 1
  bound (j) (hj : j ∈ irange 0 (e.L - 1)) (i k) : |e.P j i k| ≤ 1
  ni : NearlyInternal (fun p : Q × 𝓡 × AsymptoticVector3 => e.v p.1 p.2.1 p.2.2)
  add (q q' t x) : e.v (q + q') t x = e.v q t x + e.v q' t x
  smul (r : 𝓡) (q t x) : e.v (r • q) t x = r • e.v q t x
  reg (q) : RegularOn (Function.uncurry (e.v q)) univ
  jetNorm (q p) : JetBound (closedBall 0 1) (Function.uncurry (e.v q)) p ‖q‖
  div (q t x) : cdiv univ (e.v q t) x = 0
  supp {q t x} (h : e.v q t x ≠ 0) : cmag x < 1 / 4 ∧ t ∈ Ioo (1 / 3) (2 / 3)
  slot {j} (hj : j ∈ irange 0 (e.L - 1)) {t} (ht : e.L * t - j ∈ Icc 0 1) {q x}
    (h : e.v q t x ≠ 0) : e.L * t - j ∈ Ioo (1 / 3) (2 / 3)
  shear {j} (hj : j ∈ irange 0 (e.L - 1)) {t} (ht : e.L * t - j ∈ Icc 0 1) (q)
    {x} (hx : x ∈ B) : e.P j *ᵥ e.v q t x = 0 ∧ e.v q t (e.P j *ᵥ x) = e.v q t x

end Engine

section lift

variable {I : ℕ → Type} [∀ i, Fintype (I i)]

structure Family (f : Ultra I → AsymptoticVector3 → AsymptoticVector3) (A : ℝ) : Prop where
  germ (j) : Germ (f j) A
  ni : NearlyInternalOn (Function.uncurry f) (univ ×ˢ B)

/-- Match a batch of motion goals up to observation at linearized level. -/
structure LiftBatch (e : Engine)
    (s : (Ultra I → AsymptoticVector3 → AsymptoticVector3) → ColArray I Q₀) : Prop where
  bound {f A} (h : Family f A) : ‖s f‖ ≤ A
  seen {f A} (h : Family f A) (j) : Seen (e.output (cget (s f) j)) (f j)
  disc {f : 𝓡 → Ultra I → AsymptoticVector3 → AsymptoticVector3}
    (hg : ∀ z, ‖z‖ < 1 → ∃ A, Family (f z) A)
    (hd : ∀ j x, x ∈ B → Disc (fun z => f z j x)) : Disc (fun z => s (f z))

end lift

structure Good (e : Engine) : Prop extends e.Spec where
  batch (I : ℕ → Type) [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)] : ∃ s, LiftBatch (I := I) e s

/-- The dictionary used outside this folder; see `good`. -/
def d : Engine := Classical.epsilon Good

/-! ## Basic calculus -/

lemma zero_mem_B : (0 : AsymptoticVector3) ∈ B := mem_ball_self one_pos

lemma thick_B : JetThick B (closedBall 0 1) := by
  simpa only [closedBall, dist_zero_right] using JetThick.ball (0 : AsymptoticVector3) 1

lemma asymptoticUnitVec_mem (i : Fin 3) : asymptoticUnitVec i ∈ closedBall 0 1 := by
  simp [asymptoticUnitVec, Pi.norm_single]

lemma axis_step {x : AsymptoticVector3} (hx : x ∈ B) {t : 𝓡} (ht : ‖t‖ < 1) (i) :
    x + t • asymptoticUnitVec i ∈ B :=
  thick_B _ hx _ (asymptoticUnitVec_mem i) _ ht

variable {f g : AsymptoticVector3 → AsymptoticVector3} {A A' : ℝ}

namespace Germ

lemma id : Germ id 1 :=
  ⟨.id, fun _ hx => .id (mem_ball_zero_iff.mp hx).le fun _ => mem_closedBall_zero_iff.mp⟩

lemma add (hf : Germ f A) (hg : Germ g A') :
    Germ (fun x => f x + g x) (max A A') :=
  ⟨hf.reg.add hg.reg, fun x h => (hf.jetNorm x h).add (hg.jetNorm x h)⟩

lemma sub (hf : Germ f A) (hg : Germ g A') :
    Germ (fun x => f x - g x) (max A A') :=
  ⟨hf.reg.sub hg.reg, fun x h => (hf.jetNorm x h).sub (hg.jetNorm x h)⟩

lemma mono (hf : Germ f A) (h : A ≤ A') : Germ f A' :=
  ⟨hf.reg, fun _ hx => (hf.jetNorm _ hx).mono h⟩

lemma rebind (hf : Germ f A) (h : ∀ x ∈ B, ‖f x‖ ≤ A') : Germ f A' :=
  ⟨hf.reg, hf.reg.interp isOpen_ball .rfl thick_B.step hf.jetNorm h⟩

end Germ

namespace Engine.Spec
variable {e : Engine} (h : e.Spec)
include h

lemma v_jetNorm (q t x) : JetBound (closedBall 0 1) (e.v q t) x ‖q‖ :=
  (h.jetNorm q (t, x)).right fun v hv => by simpa [Prod.norm_def] using hv

lemma output_germ (q) : Germ (e.output q) ‖q‖ := by
  let f x t := e.v q t x
  have hr : RegularOn (fun p => f p.1 p.2) (B ×ˢ uIcc 0 1) :=
    (h.reg q).after (RegularOn.id.snd.prod RegularOn.id.fst)
  refine ⟨hr.intervalIntegral_const_open isOpen_ball, fun x hx => ?_⟩
  simpa using! JetBound.ci (f := f) hr isOpen_ball hx (fun t _ => h.v_jetNorm q t x)

lemma output_ni : NearlyInternal (Function.uncurry e.output) :=
  NearlyInternalOn.intervalIntegral_const (F := fun (p : Q × AsymptoticVector3) t => e.v p.1 t p.2)
    (h.ni.after (NearlyInternalOn.id.fst.fst.prod
      (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst.snd)))

lemma v_ni (q x) : NearlyInternalOn (fun t => e.v q t x) (uIcc 0 1) :=
  h.ni.after (show NearlyInternalOn (fun t => (q, t, x)) _ by fun_prop)

lemma output_add (q q') : e.output (q + q') = e.output q + e.output q' := by
  funext x
  simp only [output, h.add, Pi.add_apply]
  exact intervalIntegral_add (h.v_ni q x) (h.v_ni q' x)

lemma output_smul (c : 𝓡) (q) : e.output (c • q) = c • e.output q := by
  funext x
  simp only [output, h.smul, Pi.smul_apply]
  exact intervalIntegral_smul (h.v_ni q x) c

lemma output_disc {q : 𝓡 → Q} (hq : Disc q) {x} (hx : x ∈ B) :
    Disc (fun z => e.output (q z) x) :=
  let L : Q →ₗ[𝓡] AsymptoticVector3 :=
    { toFun := fun p => e.output p x
      map_add' := fun p p' => congrFun (h.output_add p p') x
      map_smul' := fun c p => congrFun (h.output_smul c p) x }
  hq.map (L.mkContinuous 1
    (fun p => ((h.output_germ p).jetNorm x hx).norm.trans_eq (one_mul _).symm))

end Engine.Spec

/-! ## Recognizing volume germs

If first two component functions agree, the determinant equation controls
the vertical derivative by a small factor times the whole derivative.
CJet interpolation lets us use the sup size of the difference itself.
-/

open scoped Matrix.Norms.Elementwise

open Matrix in
private lemma vertical (F G : AsymptoticMatrix3)
    (hf : ‖F - 1‖ ≤ A) (ha : A < 1) (hF : F.det = 1) (hG : G.det = 1)
    (hb : ‖F - G‖ ≤ A') (he : ∀ i, i ≠ 2 → F i = G i) :
    ‖(F - G) 2 2‖ ≤ A' * A := by
  have e : F.updateRow 2 (G 2) = G := by
    ext i j
    obtain rfl | hi := eq_or_ne i 2
    · simp
    · simp [hi, he _ hi]
  -- Cramer's rule: the new vertical row needn't be unchanged, but
  -- pairing it with the vertical cofactor column still yields 1.
  have v : (G * F.adjugate) 2 2 = 1 := calc
    _ = (F.updateRow 2 (G 2)).det := by
      rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose]
      exact dotProduct_comm _ _
    _ = 1 := by rw [e, hG]
  have u : F * F.adjugate = 1 := by rw [mul_adjugate, hF, one_smul]
  have f : ‖F‖ ≤ 1 := by
    rw [← sub_add_cancel F 1]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hf.trans ha.le) norm_one.le)
  have adj := (norm_adjugate_le F).trans (pow_le_one₀ (norm_nonneg _) f)
  have h : ‖1 - F.adjugate‖ ≤ A := calc
    _ = ‖(F - 1) * F.adjugate‖ := by rw [sub_mul, u, one_mul]
    _ ≤ ‖F - 1‖ := (norm_matMul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) adj)
    _ ≤ A := hf
  rw [show (F - G) 2 2 = ((F - G) * (1 - F.adjugate)) 2 2 by
    rw [mul_sub, mul_one, sub_mul, u]; simp [v]]
  apply (norm_entry_le_entrywise_sup_norm ..).trans
  exact (norm_matMul_le ..).trans (mul_le_mul hb h (norm_nonneg _) ((norm_nonneg _).trans hb))

private lemma Germ.jacobian (hf : Germ f A) {x} (hx : x ∈ B) :
    ‖jacobianWithin univ f x‖ ≤ A :=
  ((hf.jetNorm x hx).jacobianWithin_of_asymptoticUnitVec_mem asymptoticUnitVec_mem).norm

private lemma jacobian_value {x} (hf : RegularAt f x) (i j) :
    jacobianWithin univ f x i j = cds univ [asymptoticUnitVec j] (fun y => f y i) x :=
  congrFun (jacobianWithin_row hf.diff i) j

/-- If unobserved, the entire price can be set from one Jacobian entry. -/
private lemma plane {r : ℝ} (hr : 0 ≤ r) (hf : Germ f A)
    (he : Seen f (fun _ => 0))
    (hv : ∀ x ∈ B, ‖jacobianWithin univ f x 2 2‖ ≤ r) :
    Germ f r := by
  refine hf.rebind fun x hx => (pi_norm_le_iff_of_nonneg hr).mpr fun i => ?_
  obtain hi | rfl := ne_or_eq i 2
  · rw [he x hx _ (.inl hi)]
    simpa
  let t := -(x 2)
  have ht : ‖t‖ < 1 :=
    (norm_neg _).trans_lt ((norm_le_pi_norm x _).trans_lt (mem_ball_zero_iff.mp hx))
  have seg s (hs : s ∈ uIcc 0 t) := axis_step hx ((dc_norm_step hs).trans_lt ht) 2
  have endpt : f (x + t • asymptoticUnitVec 2) 2 = 0 :=
    he _ (axis_step hx ht 2) _ (.inr (by simp [t, asymptoticUnitVec]))
  refine le_trans ?_ (mul_le_of_le_one_left hr ht.le)
  have bound y (hy : y ∈ B) : ‖cds univ [asymptoticUnitVec 2] (fun z => f z 2) y‖ ≤ r := by
    rw [← jacobian_value (hf.jetNorm y hy).reg]; exact hv _ hy
  simpa [cds_nil, endpt] using
    (hf.reg.apply 2).taylor_le_open isOpen_ball 1 seg (fun s hs => bound _ (seg s hs))

theorem eq_of_seen (hf : Germ (fun x => f x - x) A)
    (hg : Germ (fun x => g x - x) A) (ha : A < 1)
    (fh : ∀ x ∈ B, (jacobianWithin univ f x).det = 1)
    (gh : ∀ x ∈ B, (jacobianWithin univ g x).det = 1)
    (he : Seen f g) : EqOn f g B := by
  have h0 := (hf.jetNorm _ zero_mem_B).nonneg
  have est (n : ℕ) : Germ (f - g) (A ^ n) := by
    induction n with
    | zero =>
      simpa [Pi.sub_def] using (hf.sub hg).mono (max_le ha.le ha.le)
    | succ n ih =>
      refine plane (pow_nonneg h0 _) ih (fun x hx i hi => sub_eq_zero.mpr (he x hx i hi)) ?_
      intro x hx
      have rf : RegularAt f x := by simpa using (hf.jetNorm _ hx).reg.add RegularAt.id
      have rg : RegularAt g x := by simpa using (hg.jetNorm _ hx).reg.add RegularAt.id
      rw [pow_succ, jacobianWithin_sub rf.diff rg.diff]
      refine vertical _ _ ?_ ha (fh _ hx) (gh _ hx) ?_ ?_
      · rw [← jacobianWithin_id x, ← jacobianWithin_sub rf.diff differentiableAt_id]
        exact hf.jacobian hx
      · rw [← jacobianWithin_sub rf.diff rg.diff]
        exact ih.jacobian hx
      · intro i hi
        funext j
        rw [jacobian_value rf, jacobian_value rg]
        exact cds_congr_nhds ((isOpen_ball.eventually_mem hx).mono fun y hy =>
          he y hy i (.inl hi)) _
  intro x hx
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one h0 ha)
      fun n => ((est n).jetNorm x hx).norm))

end MotionJet.GermDictionary

end

end OAI.Analysis.AsymptoticField
