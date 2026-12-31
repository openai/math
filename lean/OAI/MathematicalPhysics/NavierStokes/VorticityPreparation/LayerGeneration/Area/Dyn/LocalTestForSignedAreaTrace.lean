module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.AreaStatement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Wave
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Graph.CoefficientsInGraphStateEquation
public import OAI.Analysis.MaximumPrinciple.Scalar


open OAI.Analysis.Calculus.JointSpatial OAI.Analysis.MaximumPrinciple OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus OAI.Combinatorics.Fin

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration.Area.Dyn

open Set Filter VortexLayer Phys Z
open scoped ContDiff Topology FastNormed FastVector

/-! ## Algebra -/

-- In norm estimates with bilinear maps.
variable {m n k : ℕ} in
cached_instances high (V m →L[ℝ] V n →L[ℝ] V k) [SeminormedAddGroup] []
cached_instances high (Mat 3 3 →L[ℝ] GS →L[ℝ] GS) [SeminormedAddGroup] []

/-- Stretching derivative that sends `source` entries to message entries. -/
def shear : R2 →L[ℝ] Mat 3 3 :=
  ((outerCLM ℝ).flip ez).comp insetXY

lemma shear_def (b : R2) : shear b = outer (put b 0) ez := by simp [shear, insetXY_apply]

lemma shear_apply (b : R2) (x : R3) : shear b x = x 2 • put b 0 := by
  rw [shear_def, outer_apply, ez, dot_unitVec_left]

lemma transp_shear (b : R2) (x : R3) :
    transp (shear b) x = (b 0 * x 0 + b 1 * x 1) • ez := by
  rw [shear_def, transp_outer, outer_apply]
  simp [dot, Fin.sum_univ_three]

/-- The three entries which contain the first-order release data. -/
def source : GS →L[ℝ] R3 :=
  GS.pick 0 1 5

/-- Observable coupling from horizontal stretching. -/
def N : R2 →L[ℝ] (R3 →L[ℝ] R3) := shear - (transpCLM ℝ).comp shear

lemma N_apply (b : R2) (y : R3) :
    N b y = !₂[b 0 * y 2, b 1 * y 2, -(b 0 * y 0 + b 1 * y 1)] := by
  unfold N
  rw [sub_apply, sub_apply, ContinuousLinearMap.comp_apply, transpCLM_apply,
    transp_shear, shear_apply]
  ext i; cases i using cases_fin_three <;> simp [mul_comm]

lemma source_mw (u : GS) :
    source u = !₂[GS.m u 0, GS.m u 1, GS.w u 2] := rfl

lemma select_mw (u : GS) :
    select u = !₂[GS.w u 0, GS.w u 1, GS.m u 2] := rfl

private lemma source_shear (b : R2) (u : GS) :
    source (Graph.stretch (shear b) u) = 0 := by
  rw [Graph.stretch_apply, source_mw, GS.m_pack, GS.w_pack, transp_shear, shear_apply]
  ext i; cases i using cases_fin_three <;> simp

private lemma select_shear (b : R2) (u : GS) :
    select (Graph.stretch (shear b) u) = - N b (source u) := by
  refine Eq.trans ?_ (congrArg Neg.neg (N_apply b (source u)).symm)
  simp [Graph.stretch_apply, select_mw, source_mw, transp_shear, shear_apply, mul_comm]
  ext i; cases i using cases_fin_three <;> simp

/-- The release affine model (in horizontal displacement). -/
structure Seed where
  a : R3
  A : R2 →L[ℝ] R3

/-- The message to which the affine model calibrates: from curl and
its two horizontal derivatives. -/
def Seed.letter (s : Seed) : R3 :=
  !₂[s.A (unitVec 1) 2, -s.A (unitVec 0) 2, s.A (unitVec 0) 1 - s.A (unitVec 1) 0]

/-! ## Patch and local generator -/

section
variable (d : Rigging)

/-- Time interval of interest. -/
abbrev era := Icc release d.g

/-- Linear gauge for the local patch.
Exploits the *effective* vertical motion being tiny
(much smaller than the horizontal motion). -/
def gauge := zoom d.p.E (d.Q * d.p.E ^ 9)

def patch (x : R3) := {y | ‖gauge d (y - x)‖ ≤ 1}

end

/-- Spatial operator for the estimate at a point.

Drive velocities `wind` are in diffusive units; agitates also from another
field (`side false`) to account for secant increment of velocity. -/
structure Drive where
  P : R3 →L[ℝ] R3
  wind : Eye → R3
  couple : Eye → R3

abbrev Fields (Y : Type*) := Eye → ℝ → R3 → Y

section
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Frozen diffusion. -/
def heat (P : R3 →L[ℝ] R3) (x : R3) (f : R3 → Y) : Y :=
  ∑ i, fderiv ℝ (fderiv ℝ f) x (P (unitVec i)) (P (unitVec i))

namespace Drive
variable (D : Drive)

def speed (i : Eye) := D.P (D.wind i)
def stir (i : Eye) := D.P (D.couple i)

/-- Coupled transport. -/
def drift (t : ℝ) (x : R3) (f : Fields Y) (i : Eye) : Y :=
  fderiv ℝ (f i t) x (D.speed i) + fderiv ℝ (f (.side false) t) x (D.stir i)

/-- Heat minus drift. -/
def op (t : ℝ) (x : R3) (f : Fields Y) (i : Eye) : Y :=
  heat D.P x (f i t) - D.drift t x f i

/-- Frozen-point RHS. -/
structure Law (I : Set ℝ) (t : ℝ) (x : R3) (f : Fields Y) (rhs : Eye → Y) : Prop where
  reg (i) : ContDiffAt ℝ 2 (f i t) x
  dt (i) : HasDerivWithinAt (fun s => f i s x) (D.op t x f i + rhs i) (I ∩ Ici t) t

structure Soft (d : Rigging) : Prop where
  noise (i : Fin 3) : ‖gauge d (D.P (unitVec i))‖ ≤ (d.p.E ^ (-0.4 : ℝ))
  wind (i) : ‖D.wind i‖ ≤ (d.p.T ^ (-0.04 : ℝ))
  couple (i) : ‖D.couple i‖ ≤ (d.p.T ^ (-0.04 : ℝ))

/-- Horizontal speed tuned to the wave. -/
structure Tuned (d : Rigging) (v : R2) : Prop extends D.Soft d where
  speed (i) : ‖hor (D.speed i) - v‖ ≤ d.p.r * d.p.T ^ (-0.62 : ℝ)
  stir (i) : ‖hor (D.stir i)‖ ≤ d.p.r * d.p.T ^ (-0.62 : ℝ)

end Drive
end

/-! ## The experiment -/

/-- Harmless costs for the algebraic maps. -/
structure Costs (p : TierBudgets) : Prop where
  stretch : ‖Graph.stretch‖ ≤ p.tierBudget 0
  coupling : ‖N‖ ≤ p.tierBudget 0
  input : ‖source‖ ≤ p.tierBudget 0
  output : ‖select‖ ≤ p.tierBudget 0

theorem costs : ∀ᶠ p in funded, Costs p := by
  filter_upwards [pennies ‖Graph.stretch‖, pennies ‖N‖, pennies ‖source‖, pennies ‖select‖]
  exact fun p h j k l => ⟨h, j, k, l⟩

/-- Data of the signed area experiment. -/
structure Run (d : Rigging) (r : Ripple) where
  k : ℕ
  Λ : Carriers
  g : Scheme
  K : Set R3
  s : Scan
  des : Design
  u : ℝ
  f : Tape
  ok : d.OK
  inside : |u| ≤ 0.80
  palette : Palette d.p Λ
  ripple : r.OK d
  scheme : g.Good d k Λ r K
  scan : s.OK d.p d.plan Λ k des
  early : f.Early d s k (r.u d)
  jets : Span d u f
  verdict : Purify.Verdict d.p d.port Λ.base (g.req s.base.f) (g.req s.tan.f) (f.dock d)
  costs : Costs d.p
  spell : Spell k d.p

namespace Run
variable {d : Rigging} {r : Ripple} (R : Run d r)

abbrev param (i : Bool) : ℝ := d.p.pair R.u i

/-- Field to be studied locally, in fast units. -/
def G : Fields GS := fun i => i.state d.p R.f.fastU R.u

/-! ## Local estimates -/

/-- Equation for the local field:

* Exact common diffusion and transport; stretching approximated;
* Freezes the wave at patch center;
* Allows error of order $E^{-5}$ in all slots. -/
def Pulsing : Prop :=
  ∀ a : R3, 0.601 ≤ d.n.U.hot a →
    ∀ t ∈ era d, ∀ x ∈ patch d a, ∃ (D : Drive) (err : Eye → GS),
      D.Tuned d (r.v d t a) ∧
      (∀ i, ‖err i‖ ≤ d.p.E ^ (-5 : ℝ)) ∧
      D.Law (era d) t x R.G (fun i =>
        err i - Graph.stretch (shear (r.vp d t a)) (R.G i t x))

/-- The release approximation on one patch. -/
structure LocalSeed (a : R3) (s : Eye → Seed) : Prop where
  amp (i) : ‖(s i).a‖ ≤ 1
  slope (i) : ‖(s i).A‖ ≤ 1
  fit (i) (x) : x ∈ patch d a →
    ‖select (R.G i release x)‖ ≤ d.p.E ^ (-4 : ℝ) ∧
    ‖source (R.G i release x) - ((s i).a + (s i).A (hor (x - a)))‖ ≤
      d.p.E ^ (-1.9 : ℝ)

end Run

/-! ## Drive calculus -/

section

variable {Y Z' : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z'] [NormedSpace ℝ Z']
  {P : R3 →L[ℝ] R3} {I : Set ℝ} {t : ℝ} {x : R3}

lemma derivative_map {f : R3 → Y} (hf : ContDiffAt ℝ 2 f x)
    (L : Y →L[ℝ] Z') (v : R3) :
    L (fderiv ℝ f x v) = fderiv ℝ (fun y => L (f y)) x v := by
  exact DFunLike.congr_fun
    (L.hasFDerivAt.comp x (hf.differentiableAt (by decide)).hasFDerivAt).fderiv.symm v

lemma heat_map {f : R3 → Y} (hf : ContDiffAt ℝ 2 f x)
    (L : Y →L[ℝ] Z') :
    L (heat P x f) = heat P x (fun y => L (f y)) := by
  have hi := L.iteratedFDeriv_comp_left hf (i := 2) le_rfl
  rw [heat, heat, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := DFunLike.congr_fun hi.symm (fun _ => P (unitVec i))
  change L (iteratedFDeriv ℝ 2 f x _) = _ at this
  simpa only [iteratedFDeriv_two_apply, Function.comp_def] using this

namespace Drive

variable {D : Drive} {f : Fields Y} {a : Eye → Y}

lemma op_map (hf : ∀ i, ContDiffAt ℝ 2 (f i t) x)
    (L : Y →L[ℝ] Z') (i) :
    L (D.op t x f i) = D.op t x (fun j s y => L (f j s y)) i := by
  rw [op, drift, map_sub, heat_map (hf _), map_add, derivative_map (hf _),
    derivative_map (hf _)]
  rfl

namespace Law

lemma map (hf : D.Law I t x f a) (L : Y →L[ℝ] Z') :
    D.Law I t x (fun i s y => L (f i s y)) (fun i => L (a i)) := by
  refine ⟨fun i => L.contDiff.comp_contDiffAt x (hf.reg i), fun i => ?_⟩
  rw [← op_map hf.reg, ← map_add]
  exact L.hasFDerivAt.comp_hasDerivWithinAt t (hf.dt i)

lemma clm (hf : D.Law I t x f a)
    {L : ℝ → Y →L[ℝ] Z'} {L' : Y →L[ℝ] Z'}
    (hL : HasDerivWithinAt L L' (I ∩ Ici t) t) :
    D.Law I t x (fun i s y => L s (f i s y)) (fun i => L t (a i) + L' (f i t x)) := by
  refine ⟨fun i => (L t).contDiff.comp_contDiffAt x (hf.reg i), fun i => ?_⟩
  have key : D.op t x (fun i s y => L s (f i s y)) i = L t (D.op t x f i) :=
    (op_map hf.reg (L t) i).symm
  rw [key, ← add_assoc, ← map_add, add_comm _ (L' _)]
  exact hL.clm_apply (hf.dt i)

lemma prod (hf : D.Law I t x f a) {g : Fields Z'} {b : Eye → Z'}
    (hg : D.Law I t x g b) :
    D.Law I t x (fun i s y => (f i s y, g i s y)) (fun i => (a i, b i)) := by
  let h i s y := (f i s y, g i s y)
  have reg i : ContDiffAt ℝ 2 (h i t) x := (hf.reg i).prodMk (hg.reg i)
  refine ⟨reg, fun i => ?_⟩
  have eq : D.op t x h i = (D.op t x f i, D.op t x g i) :=
    Prod.ext (op_map reg (ContinuousLinearMap.fst ..) i)
      (op_map reg (ContinuousLinearMap.snd ..) i)
  rw [eq]
  exact (hf.dt i).prodMk (hg.dt i)

lemma add (hf : D.Law I t x f a) {g : Fields Y} {b : Eye → Y} (hg : D.Law I t x g b) :
    D.Law I t x (fun i s y => f i s y + g i s y) (fun i => a i + b i) :=
  (hf.prod hg).map (ContinuousLinearMap.fst ℝ Y Y + ContinuousLinearMap.snd ..)

lemma sub (hf : D.Law I t x f a) {g : Fields Y} {b : Eye → Y} (hg : D.Law I t x g b) :
    D.Law I t x (fun i s y => f i s y - g i s y) (fun i => a i - b i) :=
  (hf.prod hg).map (ContinuousLinearMap.fst ℝ Y Y - ContinuousLinearMap.snd ..)

/-- Translating affine. -/
lemma affine (L : Eye → R2 →L[ℝ] Y) (c : Eye → Y) (a : R3)
    {b : ℝ → R2} {v : R2} (hb : HasDerivWithinAt b v (I ∩ Ici t) t) :
    D.Law I t x (fun i s y => c i + L i (hor (y - a) - b s))
      (fun i => L i (hor (D.speed i) - v) + L (.side false) (hor (D.stir i))) := by
  let g i s y := c i + L i (hor (y - a) - b s)
  refine ⟨fun i => by fun_prop, fun i => ?_⟩
  have deriv (j) : fderiv ℝ (g j t) = fun _ => (L j).comp hor := by
    funext y
    have h : HasFDerivAt (fun z => hor (z - a)) hor y := by
      exact hor.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const a)
    exact (((L j).hasFDerivAt.comp y (h.sub_const (b t))).const_add (c j)).fderiv
  have dt : HasDerivWithinAt (fun s => g i s x) (L i (-v)) (I ∩ Ici t) t :=
    ((L i).hasFDerivAt.comp_hasDerivWithinAt t (hb.const_sub _)).const_add _
  convert! dt using 1
  change D.op t x g i + _ = _
  simp only [op, drift, heat, deriv, fderiv_fun_const, Pi.zero_apply, zero_apply,
    Finset.sum_const_zero, ContinuousLinearMap.comp_apply, map_sub, map_neg]
  abel

end Law
end Drive
end

/-! ## Square energy for stacked fields

The three test slots (two base states and their step) get stacked in
a Hilbert space for the energy computation. This allows different
transport velocities plus a coupling, all controlled by diffusion.
-/

section
abbrev Stack (Y : Type*) := PiLp 2 (fun _ : Eye => Y)

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {D : Drive} {I : Set ℝ} {t : ℝ} {x : R3} {f : Fields Y}

omit [InnerProductSpace ℝ Y] in
lemma Stack.bound (s : Stack Y) {B : ℝ} (h : ∀ i, ‖s i‖ ≤ B) :
    ‖s‖ ≤ 2 * B := by
  have hB := (norm_nonneg _).trans (h .sec)
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2]
  apply (Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2)).trans
  rw [Finset.sum_const, Finset.card_univ, Eye.card, nsmul_eq_mul, mul_pow]
  gcongr
  norm_num

def stack (f : Fields Y) (t : ℝ) (x : R3) : Stack Y :=
  WithLp.toLp 2 (fun i => f i t x)

private def cut (i : Eye) : (Y × Y × Y) →L[ℝ] Y :=
  match i with
  | .side false => ContinuousLinearMap.fst ..
  | .side true => (ContinuousLinearMap.fst ..).comp (ContinuousLinearMap.snd ..)
  | .sec => (ContinuousLinearMap.snd ..).comp (ContinuousLinearMap.snd ..)

lemma stack_cx {S : Set (ℝ × R3)} (hf : ∀ i, SpatialContDiffOn 2 (f i) S) :
    SpatialContDiffOn 2 (stack f) S := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Eye => Y)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi cut)
  rw [show stack f =
    (fun t x => L (f (.side false) t x, f (.side true) t x, f .sec t x)) from by
      ext t x i
      rcases i with (_ | _)
      · rename_i i; cases i <;> rfl
      · rfl]
  exact ((hf _).prodMk ((hf _).prodMk (hf _))).postcomp L L.contDiff

lemma Drive.Law.stack_dt {rhs : Eye → Y} (h : D.Law I t x f rhs)
    (hr : ContDiffAt ℝ 2 (stack f t) x) :
    HasDerivWithinAt (fun s => stack f s x)
      (heat D.P x (stack f t) + WithLp.toLp 2 (fun i => rhs i - D.drift t x f i))
      (I ∩ Ici t) t := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Eye => Y)).symm.hasFDerivAt.comp_hasDerivWithinAt
    (f := fun s => (stack f s x).ofLp) (f' := WithLp.ofLp (p := 2) _) t
  refine hasDerivWithinAt_pi.mpr (fun i => ?_)
  convert! h.dt i using 1
  change PiLp.proj 2 (𝕜 := ℝ) _ i (heat D.P x (stack f t)) + (rhs i - D.drift t x f i) = _
  rw [heat_map hr]
  change heat D.P x (f i t) + _ = heat D.P x (f i t) - D.drift t x f i + _
  abel

private lemma drift_term (hr : ContDiffAt ℝ 2 (stack f t) x)
    {G : ℝ} (hG : ∀ j, ‖fderiv ℝ (stack f t) x (D.P (unitVec j))‖ ≤ G)
    (i : Eye) (v : R3) :
    ‖fderiv ℝ (f i t) x (D.P v)‖ ≤ 3 * (‖v‖ * G) := by
  let L := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Eye => Y) i
  change ‖fderiv ℝ (fun y => L (stack f t y)) x (D.P v)‖ ≤ _
  rw [← derivative_map hr]
  apply (PiLp.norm_apply_le _ i).trans
  nth_rw 1 [← sum_unitVec v]
  rw [map_sum, map_sum]
  apply (norm_sum_le_of_le _ (n := fun _ => ‖v‖ * G) ?_).trans
  · simp
  intro j _
  rw [map_smul, map_smul, norm_smul]
  exact mul_le_mul (PiLp.norm_apply_le _ _) (hG _) (by positivity) (by positivity)

open scoped RealInnerProductSpace

private lemma energy_arith {A G heat err : ℝ}
    (hh : heat + G ^ 2 ≤ 3 * (A ^ 2 / 10000))
    (he : err ≤ A * (2 * (A / 10000 + G / 100))) :
    heat + err ≤ A ^ 2 / 100 := by
  linarith only [hh, he, sq_nonneg (G - A / 100), sq_nonneg A]

/-- Square-energy derivative test when the spatial heat tests are favorable. -/
lemma Drive.Law.energy {rhs : Eye → Y} (h : D.Law I t x f rhs)
    {d : Rigging} (soft : D.Soft d)
    (hr : ContDiffAt ℝ 2 (stack f t) x)
    (high : 0 < ‖stack f t x‖)
    (hrhs : ∀ i, ‖rhs i‖ ≤ ‖stack f t x‖ / 10000)
    (test : ∀ v, ‖gauge d v‖ ≤ d.p.E ^ (-0.4 : ℝ) →
      Parabolic.heatTest (stack f t) x v ≤ ‖stack f t x‖ ^ 2 / 10000) :
    ∃ u, HasDerivWithinAt (stack f · x) u (I ∩ Ici t) t ∧
      ⟪stack f t x, u⟫ < ‖stack f t x‖ ^ 2 := by
  let g j := ‖fderiv ℝ (stack f t) x (D.P (unitVec j))‖
  obtain ⟨j, -, hm⟩ := Finset.univ.exists_max_image g Finset.univ_nonempty
  have hn : 0 ≤ g j := norm_nonneg _
  refine ⟨_, h.stack_dt hr, lt_of_le_of_lt ?_ (div_lt_self (by positivity) (by norm_num :
    (1 : ℝ) < 100))⟩
  rw [inner_add_right]
  apply energy_arith (G := g j)
  · rw [heat, inner_sum]
    have lb : g j ^ 2 ≤ ∑ i, g i ^ 2 :=
      Finset.single_le_sum (f := fun i => g i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    apply (add_le_add le_rfl lb).trans
    rw [← Finset.sum_add_distrib]
    apply (Finset.sum_le_sum (fun i _ => test _ (soft.noise i))).trans
    simp
  apply (real_inner_le_norm ..).trans
  apply mul_le_mul_of_nonneg_left _ high.le
  refine Stack.bound _ fun i => (norm_sub_le ..).trans (add_le_add (hrhs _) ?_)
  unfold Drive.drift Drive.speed Drive.stir
  have term := drift_term (D := D) (G := g j) hr (fun i => hm i (Finset.mem_univ i))
  refine (norm_add_le ..).trans ((add_le_add (term ..) (term ..)).trans ?_)
  payfund [soft.wind i, soft.couple i, hn]

end

/-! ## Geometry of the patch -/

variable {d : Rigging} {r : Ripple} {t : ℝ} {a x : R3}

lemma gauge_axes (h : d.OK) {A : ℝ} (hx : ‖gauge d x‖ ≤ A) :
    ‖hor x‖ ≤ d.p.E⁻¹ * A ∧ |x 2| ≤ (d.Q * d.p.E ^ 9)⁻¹ * A := by
  have hz : 0 < d.Q * d.p.E ^ 9 := by payfund [h.q, h.pitch]
  constructor
  · have hb := (norm_hor_le _).trans hx
    rw [gauge, zoom_apply, hor_put, norm_smul, Real.norm_of_nonneg (d.p.pos _).le] at hb
    exact (le_inv_mul_iff₀ (d.p.pos _)).mpr hb
  · have hb : |gauge d x 2| ≤ A := (PiLp.norm_apply_le _ _).trans hx
    rw [gauge, zoom_apply, put_2, abs_mul, abs_of_pos hz] at hb
    exact (le_inv_mul_iff₀ hz).mpr hb

lemma patch_axes (h : d.OK) (hx : x ∈ patch d a) :
    ‖hor (x - a)‖ ≤ d.p.E⁻¹ ∧ |x 2 - a 2| ≤ (d.Q * d.p.E ^ 9)⁻¹ := by
  simpa only [mul_one] using! gauge_axes h hx

lemma compact_gauge (h : d.OK) (a : R3) (A : ℝ) :
    IsCompact {x | ‖gauge d (x - a)‖ ≤ A} := by
  refine (isCompact_closedBall a (d.p.E⁻¹ * A + (d.Q * d.p.E ^ 9)⁻¹ * A)).of_isClosed_subset
    (isClosed_le (by fun_prop) continuous_const) ?_
  intro x hx
  obtain ⟨h₁, h₂⟩ := gauge_axes h hx
  rw [Metric.mem_closedBall, dist_eq_norm, ← put_hor (x - a)]
  exact (norm_put_le ..).trans (add_le_add h₁ h₂)

lemma center_patch (d : Rigging) (a : R3) : a ∈ patch d a := by simp [patch]

lemma convex_patch (d : Rigging) (a : R3) : Convex ℝ (patch d a) := by
  rw [show patch d a = gauge d ⁻¹' Metric.closedBall (gauge d a) 1 from by
    ext y; simp only [patch, mem_ofPred_eq, mem_preimage, Metric.mem_closedBall, dist_eq_norm,
      map_sub]]
  exact (convex_closedBall ..).linear_preimage _

/-- Width fits in a fast working window. -/
lemma patch_box (h : d.OK) (a : R3) :
    patch d a ⊆ box a d.p.V⁻¹ 1 := by
  intro x hx
  rw [mem_box, inv_inv, vertScale_apply]
  obtain ⟨hh, hv⟩ := patch_axes h hx
  apply (norm_put_le ..).trans
  rw [abs_mul, abs_of_pos (d.p.pos _)]
  change _ + d.p.V * |x 2 - a 2| ≤ 1
  payfund [hh, hv, h.pitch, h.q]

/-! ## Barrier

Squared norm tested against a barrier
growing exponentially towards the boundary. Compactness transfers the
heat tests slightly earlier; no time regularity of drive needed.
-/

section

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {f : Fields Y}

def price (p : TierBudgets) := p.r ^ 2 * p.T ^ (-0.4 : ℝ)

attribute [trop_rule] price.eq_1

structure Local (d : Rigging) (a : R3) (f : Fields Y) : Prop where
  ok : d.OK
  smooth (i) : SpatialContDiffOn 2 (f i) (era d ×ˢ patch d a)
  init (x : R3) : x ∈ patch d a → ∀ i, ‖f i release x‖ ≤ price d.p
  bound (t : ℝ) : t ∈ era d → ∀ x ∈ patch d a, ∀ i, ‖f i t x‖ ≤ d.p.E
  drive (t : ℝ) : t ∈ era d → ∀ x ∈ patch d a, ∃ (D : Drive) (rhs : Eye → Y),
    D.Soft d ∧ (∀ i, ‖rhs i‖ ≤ price d.p) ∧ D.Law (era d) t x f rhs

open Parabolic in
/-- Local estimate at the center. -/
theorem Local.center (h : Local d a f) (ht : t ∈ era d) (i : Eye) :
    ‖f i t a‖ ≤ d.p.r ^ 2 * d.p.T ^ (-0.2 : ℝ) := by
  apply (PiLp.norm_apply_le (stack f t a) i).trans
  have p : Patch (gauge d) (d.p.tierBudget 0)
    (d.p.tierBudget 0 ^ 512) (d.p.tierBudget 0) (patch d a) a :=
    ⟨⟨by payfund [], le_rfl, le_rfl⟩, compact_gauge h.ok a 1,
      fun x hx => hx.trans (by norm_num)⟩
  have cost : Real.exp (1 * (t - release)) ≤ 3 := by
    have g : d.g ≤ 0.30 := h.ok.gf.trans h.ok.plan.timeline.2.2.2
    exact (Real.exp_le_exp.mpr (by unfold release; linarith only [ht.2, g])).trans
      Real.exp_one_lt_three.le
  have cx := stack_cx h.smooth
  refine (p.comparison (d := 10000 * price d.p) zero_le_one (by payfund []) cx
    (fun t ht x hx => (Stack.bound _ (h.bound t ht x hx)).trans (by payfund [d.p.bond_eq 0]))
    (fun x hx => (Stack.bound _ (h.init x hx)).trans (by payfund [])) ?_ ht).trans
      (by payfund [cost])
  intro s hs x near high test
  have hx := near (mem_near ..)
  have hm := Ico_subset_Icc_self hs
  obtain ⟨D, rhs, soft, err, law⟩ := h.drive s hm x hx
  obtain ⟨g, dg, hg⟩ := law.energy soft (cx.smooth ⟨hm, hx⟩) (by payfund [high])
    (fun i => by payfund [err i, high])
    (fun v hv => (test.heat v (by payfund [hv])).trans (by payfund []))
  rw [one_mul]
  refine ⟨g, dg.mono_of_mem_nhdsWithin ?_, hg⟩
  filter_upwards [Ico_mem_nhdsGE hs.2] with u hu
  exact ⟨⟨hs.1.trans hu.1, hu.2.le⟩, hu.1⟩

end

/-! ## Patch in the experiment -/

/-- Working window. -/
def window (d : Rigging) (a : R3) : Window := ⟨d.fastU, a, d.p.V⁻¹⟩

namespace Run

variable (R : Run d r)

include R

lemma hit (i : Bool) : (head d.p R.k).hits (R.param i) :=
  d.p.abs_pair_le R.inside i (by change _ ≤ 0.85; norm_num)

lemma dom (hx : 0.60 ≤ d.n.U.hot x) : x ∈ d.U.dom :=
  R.ok.chartU.hot x (lt_of_lt_of_le (by norm_num) hx)

lemma warm (j : Part) {u v r' : ℝ} (ha : u ≤ j.hot d a)
    (hx : x ∈ box a d.p.V⁻¹ r')
    (num : v ≤ u - 0.0001 ∧ r' ≤ 1e4) :
    v ≤ j.hot d x :=
  j.shift R.ok ha num (box_mono_left (by payfund []) (j.width_bounds d).1 hx)

lemma hot (ha : 0.601 ≤ d.n.U.hot a) (hx : x ∈ box a d.p.V⁻¹ 8) :
    0.60 ≤ d.n.U.hot x :=
  R.warm .U ha hx (by norm_num)

lemma patch_hot (ha : 0.601 ≤ d.n.U.hot a) (hx : x ∈ patch d a) :
    0.60 ≤ d.n.U.hot x :=
  R.hot ha (box_mono (by norm_num) (patch_box R.ok _ hx))

lemma patch_dom (ha : 0.601 ≤ d.n.U.hot a) : patch d a ⊆ d.U.dom :=
  fun _ hx => R.dom (R.patch_hot ha hx)

lemma bounds (ha : 0.601 ≤ d.n.U.hot a) :
    WinBounds (window d a) (era d) (d.p.tierBudget 113000) (d.p.T ^ (0.0001 : ℝ)) :=
  windows R.ok .U _ _ le_rfl fun _ hx => R.dom (R.hot ha hx)

def body (b : Bool) := R.f.fastU.body R.f.toPool d.H (R.param b)

lemma equations (ha : 0.601 ≤ d.n.U.hot a) (b : Bool) :
    (R.body b).Equations (window d a) (era d) (R.G (.side b)) :=
  R.early.fastU.works.eqns _ (R.hit b) d.p.V a d.p.V⁻¹
    (fun _ hx => le_trans (by norm_num) (R.hot ha (box_mono (by norm_num) hx))) _ Subset.rfl

lemma smooth_box (ha : 0.601 ≤ d.n.U.hot a) (i : Eye) :
    SpatialContDiffOn 2 (R.G i) (era d ×ˢ box a d.p.V⁻¹ 5) := by
  have hc b : SpatialContDiffOn 2 (R.G (.side b)) (era d ×ˢ box a d.p.V⁻¹ 5) :=
    (R.equations ha b).regular
  cases i with
  | side b => exact hc b
  | sec => exact (cxOn_const d.p.factor).smul ((hc true).sub (hc false))

lemma smooth_patch (ha : 0.601 ≤ d.n.U.hot a) (i : Eye) :
    SpatialContDiffOn 2 (R.G i) (era d ×ˢ patch d a) :=
  (R.smooth_box ha i).mono (prod_mono Subset.rfl ((patch_box R.ok _).trans
    (box_mono (by norm_num))))

lemma jet (ht : t ∈ era d) (hx : 0.60 ≤ d.n.U.hot x) (i : Eye) :
    DJetAt 2 (d.fastU.d t) (R.G i t) x (d.p.T ^ (0.01 : ℝ)) := by
  exact R.jets t ht i x hx

lemma frozen (ha : 0.601 ≤ d.n.U.hot a) (ht : t ∈ era d) (hx : x ∈ patch d a)
    {v : ℝ → R3 → R2} (hv : Ripple.Weaves d v) :
    ‖v t x - v t a‖ ≤ d.p.E ^ (-10 : ℝ) := by
  have hs := ((convex_patch d a).segment_subset (center_patch d a) hx).trans (R.patch_dom ha)
  apply (hv.lip R.ok ht hs).trans
  obtain ⟨hh, hz⟩ := patch_axes R.ok hx
  unfold Ripple.Weaves.gap
  change _ + |x 2 - a 2| * _ ≤ _
  payfund [hh, hz, show 0 < d.Q by payfund [R.ok.pitch, R.ok.q]]

end Run

/-! ## Observable

We transport a particular output channel to the end of the Fast stage.
By using a time-dependent linear combination of state entries, we can
ignore nominal stretching. This leaves a pure transport calculation (with
coupling, for variation). It suffices to transport a horizontal affine.

Every estimate is local in both horizontal and vertical variables.
Thus we freeze even the wave velocity and its vertical derivative
at the patch center.
-/

/-- Stretch-cancelling test. -/
lemma Drive.Law.blade {G : Fields GS} {I : Set ℝ} {D : Drive} {err : Eye → GS}
    {b : ℝ → R2} {c : R2}
    (law : D.Law I t x G (fun i => err i - Graph.stretch (shear c) (G i t x)))
    (hb : HasDerivWithinAt b (-c) (I ∩ Ici t) t) :
    D.Law I t x (fun i s y => select (G i s y) + N (b s) (source (G i s y)))
      (fun i => select (err i) + N (b t) (source (err i))) := by
  have hN : HasDerivWithinAt (fun s => N (b s)) (N (-c)) (I ∩ Ici t) t :=
    N.hasFDerivAt.comp_hasDerivWithinAt t hb
  convert! (law.map select).add ((law.map source).clm hN) using 1
  funext i
  simp only [map_sub, select_shear, source_shear, sub_zero, map_neg, neg_apply]
  abel

namespace Run
variable (R : Run d r)

/-- The observable: stretch-cancelled slot minus transported affine prediction. -/
def H (a : R3) (s : Eye → Seed) : Fields R3 :=
  fun i t x =>
    select (R.G i t x) + N (r.Bp d d.g a - r.Bp d t a) (source (R.G i t x)) -
      N (r.Bp d d.g a) ((s i).a + (s i).A (hor (x - a) - r.B d t a))

variable {s : Eye → Seed}

lemma local_H (pulse : R.Pulsing) (ha : 0.601 ≤ d.n.U.hot a) (seed : R.LocalSeed a s) :
    Local d a (R.H a s) := by
  have ha' := R.patch_dom ha (center_patch d a)
  have w := R.ripple.good
  have dt := w.dt_B R.ok ha'
  have dt' := w.dt_Bp R.ok ha'
  have end_size := w.size_Bp R.ok (right_mem_Icc.mpr R.ok.rg) ha'
  refine ⟨R.ok, ?_, ?_, ?_, ?_⟩
  · intro i
    have hg := R.smooth_patch ha i
    have hb : SpatialContDiffOn 2 (fun t _ => r.B d t a) (era d ×ˢ patch d a) :=
      cxOn_param (dt.cont.comp continuousOn_fst (fun _ hx => hx.1))
    have hb' : SpatialContDiffOn 2 (fun t _ => r.Bp d t a) (era d ×ˢ patch d a) :=
      cxOn_param (dt'.cont.comp continuousOn_fst (fun _ hx => hx.1))
    have hn := ((cxOn_const (r.Bp d d.g a)).sub hb').postcomp N N.contDiff
    refine ((hg.postcomp select select.contDiff).add
      (hn.clm_apply (hg.postcomp source source.contDiff))).sub ((cxOn_const _).clm_apply
        ((cxOn_const _).add ((cxOn_const _).clm_apply ?_)))
    exact ((cxOn_id.sub (cxOn_const a)).postcomp hor hor.contDiff).sub hb
  · intro x hx i
    -- Release: seed's two approximation errors.
    rw [H, show r.B d release a = 0 by simp [Ripple.B],
      show r.Bp d release a = 0 by simp [Ripple.Bp], sub_zero, sub_zero,
      add_sub_assoc, ← map_sub]
    payfund [seed.fit i x hx, R.costs.coupling, end_size]
  · intro t ht x hx i
    rw [H]
    payfund [w.size_Bp R.ok ht ha', w.size_B R.ok ht ha', end_size,
      R.costs.coupling, R.costs.output, R.costs.input,
      (R.jet ht (R.patch_hot ha hx) i).norm_le,
      (patch_axes R.ok hx).1, seed.amp i, seed.slope i]
  · intro t ht x hx
    obtain ⟨D, err, tune, he, law⟩ := pulse a ha t ht x hx
    -- The 'blade' cancels the modeled stretch; leaves only small forcing.
    have test := law.blade ((dt'.deriv t ht).const_sub (r.Bp d d.g a))
    -- Translate the affine with exactly the nominal displacement.
    have aff := Drive.Law.affine (x := x) (D := D) (fun i => (s i).A)
      (fun i => (s i).a) a (dt.deriv t ht)
    refine ⟨D, _, tune.toSoft, ?_, test.sub (aff.map (N (r.Bp d d.g a)))⟩
    intro i
    payfund [w.size_Bp R.ok ht ha', end_size,
      R.costs.coupling, R.costs.output, R.costs.input, he i,
      tune.speed i, tune.stir i, seed.slope i, seed.slope (.side false)]

/-- Endpoint estimate from a local seed. -/
lemma arrival (pulse : R.Pulsing) (ha : 0.601 ≤ d.n.U.hot a)
    (seed : R.LocalSeed a s) (i : Eye) :
    ‖select (R.G i d.g a) -
      N (r.Bp d d.g a) ((s i).a - (s i).A (r.B d d.g a))‖ ≤
      d.p.r ^ 2 * d.p.T ^ (-0.2 : ℝ) := by
  have h := (R.local_H pulse ha seed).center (right_mem_Icc.mpr R.ok.rg) i
  simp only [H, sub_self, map_zero, zero_apply, add_zero, zero_sub, map_neg,
    ← sub_eq_add_neg] at h
  exact h

end Run

end VorticityPreparation.LayerGeneration.Area.Dyn

end

end OAI.MathematicalPhysics.NavierStokes
