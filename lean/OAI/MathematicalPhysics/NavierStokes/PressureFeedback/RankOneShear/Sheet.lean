module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.Price
public import OAI.Analysis.NormEstimates.Absorption
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.Diff

import OAI.Analysis.AsymptoticField.SpatialIntegral.Param
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Pricing on sheets
-/

open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.RankOneShear

open Analysis.AsymptoticField Set Function MovingDomain
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix

variable [Scale]

/-! ## Pricing a field on the whole sheet -/

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-- Price uniformly in space; include joint regularity. -/
structure Paid (p : Cap) (d : Grade) (f : Sheet3 X) (A : ℝ) : Prop where
  smooth : Smooth slit f
  price : ∀ x, Price p d (f · x) A

variable {p : Cap} {d : Grade} {A B : ℝ}

lemma Price.gauge (f : 𝓡 → X) : AbsorptionTest (Price p d f) where
  mono h := h.mono
  of_gt h := ⟨(h _ (lt_add_one _)).reg, fun k hk =>
    le_of_forall_gt_imp_ge_of_dense fun b hb => (h b hb).bound k hk⟩

variable {f g : Sheet3 X}

namespace Paid

lemma mono (hf : Paid p d f A) (ha : A ≤ B) : Paid p d f B :=
  ⟨hf.smooth, fun x => (hf.price x).mono ha⟩

lemma nonneg (hf : Paid p d f A) : 0 ≤ A := (hf.price 0).nonneg

lemma weak (hf : Paid p d f A) : Paid p .weak f A :=
  ⟨hf.smooth, fun x => (hf.price x).weak⟩

lemma grow {c e} (hf : Paid p d f A) (hc : 1 ≤ c) (he : 1 ≤ e) (h : c ≤ e * p.limit) :
    Paid (p.reset hc) d f (e * A) :=
  ⟨hf.smooth, fun x => (hf.price x).grow hc he h⟩

variable [ModelVectorSpace X X₀]

lemma congr (hf : Paid p d f A) (he : EqOn g f slit) : Paid p d g A :=
  ⟨.of_regularOn isOpen_slit (hf.smooth.joint.congr fun _ h => congrFun (he h.1) _),
   fun x => (hf.price x).congr (fun _ h => congrFun (he h) x)⟩

lemma add (hf : Paid p d f A) (hg : Paid p d g B) :
    Paid p d (f + g) (max A B) :=
  ⟨hf.smooth.add hg.smooth, fun x => (hf.price x).add (hg.price x)⟩

lemma neg (hf : Paid p d f A) : Paid p d (-f) A :=
  ⟨hf.smooth.neg, fun x => (hf.price x).neg⟩

lemma sub (hf : Paid p d f A) (hg : Paid p d g B) :
    Paid p d (f - g) (max A B) :=
  ⟨hf.smooth.sub hg.smooth, fun x => (hf.price x).sub (hg.price x)⟩

lemma scale (hf : Paid p d f A) (c : 𝓡) :
    Paid p d (c • f) (‖c‖ * A) :=
  ⟨hf.smooth.scale c, fun x => (hf.price x).scale c⟩

lemma static (p : Cap) (d) {f : AsymptoticVector3 → X} (hf : Regular f) (hb : ∀ x, ‖f x‖ ≤ A) :
    Paid p d (fun _ => f) A :=
  ⟨.static hf, fun x => (Price.const _ _ _).mono (hb x)⟩

lemma zero (p : Cap) (d) : Paid p d (0 : Sheet3 X) 0 :=
  ⟨.const 0, fun _ => .zero ..⟩

lemma time (p : Cap) (d) : Paid p d (fun s _ => s) 1 :=
  ⟨.time, fun _ => .time ..⟩

lemma of_size (hf : Smooth slit f) (ha : Small slit f A) (p : Cap) :
    Paid p .weak f (p.limit * A) :=
  ⟨hf, fun x => .weak_local (hf.timeReg x) (fun _ hs => ha (p.ellipse.sub hs) x)⟩

lemma of_dt (hf : Smooth slit f) (ha : Small slit f A)
    (h : Paid p d (dt f) A) :
    Paid p .strong f A :=
  ⟨hf, fun x => .strong_local (hf.timeReg x) (fun _ hs => ha (p.ellipse.sub hs) x)
    (h.price x) (fun _ hs => hf.slope hs x)⟩

lemma upgrade [FiniteDimensional 𝓡 X] (h : ∀ p, Paid p d f A)
    (p : Cap) : Paid p .strong f A :=
  ⟨(h p).smooth, fun x => .of_fare (Price.fare (fun q => (h q).price x)) p _⟩

end Paid

variable [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

lemma Lin.paid {L : X → Y} (h : Lin L)
    (hf : Paid p d f A) :
    Paid p d (fun s x => L (f s x)) A :=
  ⟨h.smooth hf.smooth, fun x => h.price (hf.price x)⟩

variable [FiniteDimensional 𝓡 Y]
variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀]
  [NormedAddCommGroup Z] [NormedSpace 𝓡 Z] [ModelVectorSpace Z Z₀] [FiniteDimensional 𝓡 Z]

lemma Bi.paid {b : X → Y → Z} (h : Bi b) {g}
    (hf : Paid p .strong f A) (hg : Paid p d g B) :
    Paid p d (fun s x => b (f s x) (g s x)) (A * B) :=
  ⟨h.smooth hf.smooth hg.smooth, fun x => h.price (hf.price x) (hg.price x)⟩

lemma Bi.paid' {b : X → Y → Z} (h : Bi b) {g}
    (hf : Paid p d f A) (hg : Paid p .strong g B) :
    Paid p d (fun s x => b (f s x) (g s x)) (A * B) :=
  (h.swap.paid hg hf).mono (mul_comm ..).le

omit [FiniteDimensional 𝓡 X]

lemma Cap.profile_zero (p : Cap) (k) {x} (h : ∀ s ∈ slit, f s x = 0) :
    p.profile f k x = 0 :=
  ((p.functional k).congr (fun s hs => h s hs)).trans (p.functional k).zero

lemma Paid.integral (hf : Paid p d f A) {R} (hc : Home slit R f) (hr : 0 ≤ R) :
    Price p d (fun s => spaceIntegral (f s)) (R ^ 3 * A) := by
  refine ⟨RegOn.spaceIntegral_open hf.smooth.joint hc.uniform isOpen_slit, fun k hk => ?_⟩
  have eqn : spaceIntegral (p.profile f k) = p.mode k (fun s => spaceIntegral (f s)) :=
    IsNIFunctional.comm_spaceIntegral (p.functional k) hf.smooth.joint.ni hc.uniform
  rw [← eqn, ← le_div_iff₀' (d.pos k), mul_div_assoc]
  exact norm_spaceIntegral_le (p.profile_regular hf.smooth.joint k).ni hr
    (fun _ hx => p.profile_zero k (fun _ hs => hc hs hx))
    (fun x => (le_div_iff₀' (d.pos k)).mpr ((hf.price x).bound k hk))

end

/-!
## Derivative price on a ball

Joint regularity gives a coarse bound on real values
through the ball (radius reciprocal of rate) and the cap's
closed interval. This reprices real spatial jets uniformly,
then weighted-mode spatial jets can be repriced via values.
-/

section

open Metric

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]

variable {p : Cap} {f : Sheet3 X} {R A : ℝ}

lemma Cap.profile_grad (p : Cap) (hf : Smooth slit f) (k) :
    p.profile (grad f) k = cgrad univ (p.profile f k) := by
  funext x i
  exact ((Lin.index i).mode p k (hf.grad.timeReg x)).symm.trans
    (p.profile_dirDerivWithin hf.joint k (asymptoticUnitVec i) x).symm

omit [FiniteDimensional 𝓡 X] in
private lemma rate (hf : Smooth slit f) (hb : Band slit R f) {c} (k)
    (ha : ∀ x ∈ ball c R⁻¹, ‖p.profile f k x‖ ≤ A) :
    ∀ x ∈ ball c R⁻¹, JetBound (dirs R) (p.profile f k) x A := by
  have thick := (JetThick.ball c R⁻¹).step
  obtain ⟨r, hr⟩ := (isBounded_ball (x := c) (r := R⁻¹)).exists_norm_le
  obtain ⟨B, -, h⟩ := p.tube hf.joint r
  have s := p.profile_regular hf.joint k
  refine s.interp isOpen_univ (subset_univ _) thick (B := ‖p.weight k‖ * B)
    (fun x hx => ⟨s.atPoint, fun vs hv => ?_⟩) ha
  rw [p.profile_cds hf.joint]
  refine p.mode_norm k ((hf.joint.sliceCds_right_prod isOpen_univ vs).holdRight trivial)
    (fun t ht => ?_)
  have ht' := p.ellipse.sub ht
  obtain ⟨_, j⟩ := hb ht'
  exact ((hf.slice ht').interp isOpen_univ (subset_univ _) thick
    (fun y _ => j y) (fun y hy => h t ht y (hr y hy)) x hx).bound vs hv

variable {d : Grade}

lemma price_grad (hf : Smooth slit f) (hb : Band slit R f) (hr : 0 < R) {c}
    (h : ∀ x ∈ ball c R⁻¹, Price p d (f · x) A) {x} (hx : x ∈ ball c R⁻¹) :
    Price p d (grad f · x) (R * A) := by
  refine ⟨hf.grad.timeReg x, fun k hk => ?_⟩
  change _ * ‖p.profile (grad f) k x‖ ≤ _
  rw [p.profile_grad hf, ← le_div_iff₀' (d.pos k), mul_div_assoc]
  have j := rate hf hb k
    (fun y hy => (le_div_iff₀' (d.pos k)).mpr ((h y hy).bound k hk)) x hx
  exact (jet_grad (f := fun _ => p.profile f k) (t := 0) hr j).norm

lemma Paid.grad (h : Paid p d f A) (hb : Band slit R f) (hr : 0 < R) :
    Paid p d (grad f) (R * A) :=
  ⟨h.smooth.grad, fun _ =>
   price_grad h.smooth hb hr (fun y _ => h.price y) (mem_ball_self (inv_pos.mpr hr))⟩

lemma Paid.jac {u : Field3} (h : Paid p d u A) (hb : Band slit R u) (hr : 0 < R) :
    Paid p d (jac u) (R * A) :=
  Lin.columns.paid (h.grad hb hr)

def plug (v : AsymptoticVector3) (F : Fin 3 → X) := ∑ i, v i • F i

omit [Model X X₀] X₀ [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X] in
lemma plug_grad (v : AsymptoticVector3) (f : AsymptoticVector3 → X) (x) :
    plug v (cgrad univ f x) = dirDerivWithin univ v f x :=
      (dirDerivWithin_eq_sum_asymptoticUnitVec univ v f x).symm

omit [FiniteDimensional 𝓡 X] in
include X₀ in
lemma Bi.plug : Bi (fun v F => (plug v F : X)) := by
  have : IsUltrametricDist X := ModelVectorSpace.ultraDist
  exact Bi.sum Finset.univ fun i => Bi.smul.pull (Lin.index i) (Lin.index i)

end

/-!
## Translating by a small strong-priced shift

To control the price at the endpoint, move through an interval of translations.
A priori prices are finite at a fixed cap, locally in space. Thus the whole
family over one spatial ball has a finite price. Repricing spatial derivatives
on that ball gives an estimate back on translation differences, letting
us absorb on the family.
-/

section

open Metric

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]

variable {p : Cap} {f : Sheet3 X} {a : 𝓡 → AsymptoticVector3} {d : Grade} {R A D : ℝ}

def shift (f : Sheet3 X) (a : 𝓡 → AsymptoticVector3) : Sheet3 X :=
  fun s x => f s (x + a s)

section

omit [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]

lemma Smooth.shift (hf : Smooth slit f) (ha : RegularOn a slit) :
    Smooth slit (shift f a) :=
  hf.pull (.of_regularOn isOpen_slit
    (RegularOn.id.snd.add (ha.comp RegularOn.id.fst (fun _ h => h.1))))

lemma Band.shift (hf : Band slit R f) (a) : Band slit R (shift f a) := by
  intro s hs
  obtain ⟨B, h⟩ := hf hs
  refine ⟨B, fun x => ?_⟩
  rw [show RankOneShear.shift f a s = fun x => f s (a s + x) from
    funext fun x => congrArg _ (add_comm ..)]
  exact JetBound.comp_affine (a s) (.id ..) (h _) (fun _ hv => hv)

private lemma slope (hf : Smooth slit f) (v : AsymptoticVector3) {s} (hs : s ∈ slit) (x) (t : 𝓡) :
    dirDerivWithin univ 1 (fun r => f s (x + r • v)) t =
      plug v (cgrad univ (fun y => f s (y + t • v)) x) := by
  have h := (hf.sliceAt hs (x + t • v)).diff.hasFDerivAt
  rw [dirDerivWithin_one, derivWithin_univ, plug_grad, dirDerivWithin_univ, fderiv_comp_add_right]
  exact (h.comp_hasDerivAt t (dc_affine ..)).deriv

end

/-- Prices of one translated family, on one ball. -/
private def Batch (p : Cap) (d : Grade) (f : Sheet3 X) (a : 𝓡 → AsymptoticVector3) (R : ℝ)
    (c : AsymptoticVector3) (M : ℝ) : Prop :=
  ∀ t : 𝓡, ‖t‖ ≤ 1 → ∀ x ∈ ball c R⁻¹, Price p d (fun s => f s (x + t • a s)) M

section
variable (hf : Paid p d f A) (ha : Price p .strong a D) {c : AsymptoticVector3}
include hf ha

omit [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X] in
private lemma joint :
    RegularOn (fun z : 𝓡 × (𝓡 × AsymptoticVector3) => f z.1 (z.2.2 + z.2.1 • a z.1)) (slit ×ˢ univ) :=
  hf.smooth.joint.comp
    (RegularOn.id.fst.prod (RegularOn.id.snd.snd.add (RegularOn.id.snd.fst.smul
      (ha.reg.comp RegularOn.id.fst (fun _ h => h.1)))))
    (fun _ h => ⟨h.1, trivial⟩)

omit [FiniteDimensional 𝓡 X] in
private lemma coarse :
    ∃ M, Batch p d f a R c M := by
  obtain ⟨r, hr⟩ := (isBounded_ball (x := c) (r := R⁻¹)).exists_norm_le
  obtain ⟨_, _, h⟩ := Price.finite (f := fun s (z : 𝓡 × AsymptoticVector3) => f s (z.2 + z.1 • a s))
    (joint hf ha) p (max 1 r)
  exact ⟨_, fun t ht x hx => (h (t, x) (max_le_max ht (hr _ hx))).any d⟩

variable (hb : Band slit R f) (hr : 0 < R)
include hb hr

private lemma moved {M} (h : Batch p d f a R c M)
    {t : 𝓡} (ht : ‖t‖ ≤ 1) {x} (hx : x ∈ ball c R⁻¹) :
    Price p d (fun s => f s (x + t • a s) - f s x) (D * (R * M)) := by
  have hpath : RegularOn (uncurry fun s r => f s (x + r • a s)) (slit ×ˢ univ) :=
    (joint hf ha).comp (.prod RegularOn.id.fst (.prod RegularOn.id.snd (.const _)))
      (fun _ hz => ⟨hz.1, trivial⟩)
  refine (Price.chord (y := t) (x := 0) hpath ?_).congr
    (fun _ _ => by simp only [zero_smul, add_zero])
  intro u hu
  rw [sub_zero, zero_add]
  let r := u • t
  have hu' : ‖u‖ ≤ 1 := by simpa using norm_mono hu.1 hu.2
  have hn : ‖r‖ ≤ 1 := (norm_smul ..).trans_le (ProductBound.le_one hu' (norm_nonneg _) ht)
  let ar := fun s => r • a s
  have hp := price_grad (hf.smooth.shift ((RegularOn.const r).smul ha.reg))
    (hb.shift ar) hr (h r hn) hx
  have hd := Bi.plug.price ha hp
  refine ((hd.scale t).mono (mul_le_of_le_one_left hd.nonneg ht)).congr ?_
  intro s hs
  change dirDerivWithin univ t _ r = t • plug _ (cgrad univ (fun y => f s (y + r • a s)) x)
  rw [← slope hf.smooth (a s) hs x r, ← dirDerivWithin_smul_dir, smul_eq_mul, mul_one]

variable (hs : D * R < 1)
include hs

private lemma absorb : Batch p d f a R c A := by
  have hg : AbsorptionTest (Batch p d f a R c) := by
    unfold Batch
    exact .all fun _ => .all fun _ => .all fun _ => .all fun _ => Price.gauge _
  refine hg.absorb_max hf.nonneg hs (coarse hf ha) fun M _ h t ht x hx => ?_
  rw [max_comm, mul_assoc]
  simpa only [sub_add_cancel] using (moved hf ha hb hr h ht hx).add (hf.price x)

lemma Paid.shift : Paid p d (shift f a) A := by
  refine ⟨hf.smooth.shift ha.reg, fun x => ?_⟩
  simpa only [RankOneShear.shift, one_smul] using!
    absorb hf ha hb hr hs 1 norm_one.le x (mem_ball_self (inv_pos.mpr hr))

lemma Paid.shift_self :
    Paid p d (RankOneShear.shift f a - f) (D * (R * A)) := by
  refine ⟨(hf.smooth.shift ha.reg).sub hf.smooth, fun x => ?_⟩
  simpa only [one_smul] using! moved hf ha hb hr (absorb hf ha hb hr hs)
    norm_one.le (mem_ball_self (x := x) (inv_pos.mpr hr))

end

lemma Paid.shift_sub {b} (hf : Paid p d f A) (hb : Band slit R f) (hr : 0 < R)
    (ha : Price p .strong a D) (hb' : Price p .strong b D) (hs : D * R < 1)
    {E} (hd : Price p .strong (fun s => a s - b s) E) :
    Paid p d (RankOneShear.shift f a - RankOneShear.shift f b) (E * (R * A)) := by
  have k := hf.shift hb' hb hr hs
  rcases lt_or_ge (E * R) 1 with e | e
  · refine (k.shift_self hd (hb.shift _) hr e).congr ?_
    intro s _
    funext x
    simp only [Pi.sub_apply, RankOneShear.shift, add_assoc, sub_add_cancel]
  · exact ((hf.shift ha hb hr hs).sub k).mono (by trop [hr, hd.nonneg, hf.nonneg, e])

end

end PressureFeedback.RankOneShear

end

end OAI.MathematicalPhysics.NavierStokes
