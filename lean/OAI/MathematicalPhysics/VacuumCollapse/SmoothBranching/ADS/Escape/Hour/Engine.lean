module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BudgetPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.APIPen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.RootAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsLocalGeo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolAlgebraAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolPi
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CapsRaysTransport
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.JPrice
public meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.JPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
public meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow

/-!
# Transport derivative and base frequency for the escape function

We will build a degree-one frequency weight controlling drift along
the true bicharacteristics (ADS `yescape`). Throughout, work on
the sheet with positive `τ`; the symbol on the other sheet follows
by reversing all frequencies.

Here are the formulas for the derivative along the flow, in a couple
of useful coordinate systems:

* In canonical patch coordinates the transport direction is
  `hvec` of the coordinate expression for the Hamiltonian `H`;
  its action is the frame Poisson bracket.
* We also need the vector field in split coordinates (base point
  in a patch, covector in frame components). `Clean.transport`
  identifies it with `wake`, in which the entire dependence
  on metric derivatives comes through `readReal`.

We prepare scale estimates and tools used throughout this construction.
`seed` translates the slow growth estimate `Leak.Rays.Global`
on the background, which we need as the starting point.
Finally see "Removing dependence on normal frequency" here for
the construction of our wall-compatible base frequency,
largely self-contained in namespace `Disk`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Hour

open SmoothBranching.Extensions
open scoped Extensions.Matrix RealArith Ultra.Auction Ultra.JPrice

set_option autoImplicit false

@[expose] public section

noncomputable section

open Action WGeo.Ray Micro RM Ultra Years _root_.Filter Matrix
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma expand (v : V 4) : v = ∑ i, v i • Pi.single i (1:ℝ) := by
  funext i
  simp [Pi.single_apply]

lemma expand_D (L : V 4 →L[ℝ] E) (v : V 4) :
    L v = ∑ i, v i • L (Pi.single i 1) := by
  conv_lhs => rw [expand v]
  simp only [map_sum, map_smul]

lemma expand_PS (F : PS 4 → ℝ) (z v : PS 4) :
    fderiv ℝ F z v =
      (∑ i, v.1 i * px i F z) + ∑ i, v.2 i * pξ i F z := by
  conv_lhs => rw [show v = (v.1,0)+(0,v.2) by ext <;> simp, map_add]
  exact congrArg₂ (· + ·)
    (expand_D ((fderiv ℝ F z).comp (.inl ..)) v.1)
    (expand_D ((fderiv ℝ F z).comp (.inr ..)) v.2)

/-- Hamiltonian vector in canonical coordinates. -/
def hvec (F : PS 4 → ℝ) (z : PS 4) : PS 4 :=
  (fun i => pξ i F z, fun i => -px i F z)

lemma hvec_self (F : PS 4 → ℝ) (z : PS 4) :
    fderiv ℝ F z (hvec F z) = 0 := by
  rw [expand_PS, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ => by
    dsimp only [hvec]
    rw [neg_mul, mul_comm, add_neg_cancel]

abbrev Weight := ESU → V 4 → ℝ

/-- Coordinates using the patch in the base and frame components upstairs. -/
def over (s : Patch) (F : Weight) (z : PS 4) : ℝ := F (s.pt z.1) z.2

lemma cd_chart [LocalGeoAPI] {s : Patch} {F : Weight} {z : PS 4}
    (hf : ContDiffAt ℝ 1 (over s F) (z.1, s.freq z.1 *ᵥ z.2)) :
    ContDiffAt ℝ 1 (s.inChart F) z :=
  hf.comp z (contDiffAt_fst.prodMk
    ((((s.contDiff_freq.of_le (by simp)).contDiffAt.comp z contDiffAt_fst).matrix_mulVec
      contDiffAt_snd)))

lemma poisson_chart [SymbolAlg] (s : Patch) (z : PS 4) {F G : Weight}
    (hf : ContDiffAt ℝ 1 (over s F) (z.1, s.freq z.1 *ᵥ z.2))
    (hg : ContDiffAt ℝ 1 (over s G) (z.1, s.freq z.1 *ᵥ z.2)) :
    fderiv ℝ (s.inChart G) z (hvec (s.inChart F) z) =
      poisson F G (s.pt z.1) (s.freq z.1 *ᵥ z.2) := by
  rw [expand_PS, ← Finset.sum_add_distrib]
  simp only [hvec, neg_mul, ← sub_eq_add_neg]
  exact (s.poisson_inChart z hf hg).symm

/-- Velocity in base patch coordinates for a frame velocity. -/
def dx (s : Patch) (x v : V 4) : V 4 := (s.freq x)ᵀ *ᵥ v

section
variable [LocalGeoAPI] {s : Patch} {x : V 4} {f : ESU → E}

lemma dx_tan (hf : ContDiffAt ℝ 1 (fun y => f (s.pt y)) x) (v : V 4) :
    HasTan x (dx s x v) (fun y => f (s.pt y)) (∑ i, v i • Ederiv i f (s.pt x)) := by
  have hc : CmAt ESU 1 f (s.pt x) := (s.cmAt_pt (by simp)).mpr hf
  refine ⟨hf.differentiableAt one_ne_zero, ?_⟩
  rw [expand_D]
  simp only [s.deriv_pt hc, Finset.smul_sum, smul_smul,
    dx, mulVec, dotProduct, transpose_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

lemma dx_single (hf : ContDiffAt ℝ 1 (fun y => f (s.pt y)) x) (i : Fin 4) :
    HasTan x (dx s x (Pi.single i 1)) (fun y => f (s.pt y)) (Ederiv i f (s.pt x)) := by
  simpa [Pi.single_apply, ite_smul] using dx_tan hf (Pi.single i 1)

/-- Differential in these coordinates using the frame derivatives. -/
lemma over_eq {ζ : V 4} {F : Weight}
    (hf : ContDiffAt ℝ 1 (over s F) (x,ζ)) (v w : V 4) :
    fderiv ℝ (over s F) (x,ζ) (dx s x v,w) =
      (∑ i, v i * Ederiv i (fun p => F p ζ) (s.pt x)) +
        ∑ i, w i * pd i (F (s.pt x)) ζ := by
  have hd := hf.differentiableAt one_ne_zero
  rw [show (dx s x v,w) = ((dx s x v,0)+(0,w) : PS 4) by ext <;> simp, map_add]
  apply congrArg₂ (· + ·)
  · have h : ContDiffAt ℝ 1 (fun y => F (s.pt y) ζ) x :=
      hf.comp x (contDiffAt_id.prodMk contDiffAt_const)
    exact (((HasTan.id x (dx s x v)).prod (.const _ _ ζ)).comp
      (.of_diff hd)).eq.symm.trans (dx_tan (f := fun p => F p ζ) h v).eq
  · exact (((HasTan.const ζ w x).prod (.id ..)).comp
      (.of_diff hd)).eq.symm.trans (expand_D _ w)

end

/-! ### The half-wave Hamiltonian -/

/-- Positive-frequency defining function. -/
def H (g : ESU → Mat 4 4) : Weight :=
  fun p ζ => ζ 0 + hroot (g p) .pos (space ζ)

def ride (g : ESU → Mat 4 4) (F : Weight) : Weight :=
  poisson (H g) F

structure Clean (g : ESU → Mat 4 4) (p : ESU) (ζ : V 4) : Prop where
  cm : CmAt ESU 1 g p
  reg : ∀ᶠ q in 𝓝 p, RootReg (g q)
  nonzero : space ζ ≠ 0

def speed (g : ESU → Mat 4 4) (p : ESU) (ζ : V 4) : V 4 :=
  rootRay (g p) .pos (space ζ)

/-- Structure coefficients in the momentum equation. -/
def torsion (ζ v : V 4) : V 4 :=
  vecT 0 fun j => ∑ i : Fin 3,
    (-2 * (space ζ ⬝ᵥ cross3 (Pi.single i 1) (Pi.single j 1))) * v i.succ

def force (g : ESU → Mat 4 4) (p : ESU) (ζ : V 4) : V 4 :=
  (fun i => readReal (g p) .pos (space ζ) (Ederiv i g p)) + torsion ζ (speed g p ζ)

def wake (g : ESU → Mat 4 4) (s : Patch) (x ζ : V 4) : PS 4 :=
  (dx s x (speed g (s.pt x) ζ), force g (s.pt x) ζ)

lemma tan_H {x v : E} {G : E → Mat 4 4} {Z : E → V 4} {K : Mat 4 4} {a : V 4}
    (hr : ∀ᶠ y in 𝓝 x, RootReg (G y)) (hz : space (Z x) ≠ 0)
    (hg : HasTan x v G K) (hw : HasTan x v Z a) :
    HasTan x v (fun y => Z y 0 + hroot (G y) .pos (space (Z y)))
      (a ⬝ᵥ rootRay (G x) .pos (space (Z x)) - readReal (G x) .pos (space (Z x)) K) := by
  have sk := tan_eq hg.transpose hg (hr.mono fun _ h => h.symm)
  have h := hr.self_of_nhds
  have d := (hw.eval 0).add (tan_signed (u := fun y => space (Z y)) .pos hg hw.sp h hz sk)
  have da : ∀ b : V 4, a ⬝ᵥ b = a 0 * b 0 + space a ⬝ᵥ space b := fun b =>
    (congrArg (· ⬝ᵥ b) (vecT_space a).symm).trans (dot_vecT ..)
  rw [da, h.base.time_rootRay _ hz, mul_one, add_sub_assoc]
  simpa only [show Sense.pos.val = 1 from rfl, one_mul] using! d

lemma tan_H_freq (G : Mat 4 4) (ζ a : V 4)
    (hr : RootReg G) (hz : space ζ ≠ 0) :
    HasTan ζ a (fun ξ => ξ 0 + hroot G .pos (space ξ))
      (a ⬝ᵥ rootRay G .pos (space ζ)) := by
  simpa only [readReal_zero, sub_zero] using
    tan_H (.of_forall fun _ => hr) hz (.const ζ a G) (.id ..)

namespace Clean

variable {g : ESU → Mat 4 4} {p : ESU} {ζ : V 4}

lemma here (h : Clean g p ζ) : RootReg (g p) :=
  h.reg.self_of_nhds

lemma time (h : Clean g p ζ) : speed g p ζ 0 = 1 :=
  h.here.base.time_rootRay _ h.nonzero

lemma pd_H (h : Clean g p ζ) (i : Fin 4) :
    pd i (H g p) ζ = speed g p ζ i :=
  (tan_H_freq _ _ _ h.here h.nonzero).eq.trans
    ((single_dotProduct ..).trans (one_mul _))

variable [LocalGeoAPI] {s : Patch} {x : V 4}
variable (h : Clean g (s.pt x) ζ)
include h

lemma reg_pt : ∀ᶠ y in 𝓝 x, RootReg (g (s.pt y)) :=
  s.cd_pt.continuous.continuousAt.eventually h.reg

lemma cd_pt : ContDiffAt ℝ 1 (fun y => g (s.pt y)) x :=
  (s.cmAt_pt (by simp)).mp h.cm

lemma cd : ContDiffAt ℝ 1 (over s (H g)) (x, ζ) :=
  (contDiffAt_pi.mp contDiffAt_snd 0).add
    (h.here.base.cd_hroot (A := fun z : PS 4 => g (s.pt z.1)) (x := (x,ζ)) _
      (h.cd_pt.comp (g := fun y => g (s.pt y)) _ contDiffAt_fst)
      (cd_space contDiffAt_snd) h.nonzero)

lemma deriv_H (i : Fin 4) :
    Ederiv i (fun p => H g p ζ) (s.pt x) =
      -readReal (g (s.pt x)) .pos (space ζ) (Ederiv i g (s.pt x)) := by
  have hv : ContDiffAt ℝ 1 (fun y => H g (s.pt y) ζ) x :=
    h.cd.comp (g := over s (H g)) x (contDiffAt_id.prodMk contDiffAt_const)
  have d := (tan_H h.reg_pt h.nonzero (dx_single h.cd_pt i) (.const _ _ ζ)).eq
  rw [zero_dotProduct, zero_sub] at d
  exact (dx_single (f := fun p => H g p ζ) hv i).eq.symm.trans d

omit h [LocalGeoAPI] in
private lemma torsion_sum (z v w : V 4) :
    (∑ j, torsion z v j * w j) =
      ∑ i : Fin 3, ∑ j : Fin 3,
        (-2 * (space z ⬝ᵥ cross3 (Pi.single i 1) (Pi.single j 1))) •
          (v i.succ * w j.succ) := by
  rw [Fin.sum_univ_succ]
  simp only [torsion, vecT_zero, zero_mul, zero_add, vecT_succ, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [smul_eq_mul, mul_assoc]

/-- Vector field in split coordinates `(x,ζ)`. -/
lemma transport {F : Weight} (hf : ContDiffAt ℝ 1 (over s F) (x,ζ)) :
    HasTan (x,ζ) (wake g s x ζ) (over s F) (ride g F (s.pt x) ζ) := by
  refine ⟨hf.differentiableAt one_ne_zero, ?_⟩
  rw [wake, over_eq hf, ride, poisson]
  simp only [h.pd_H, h.deriv_H, neg_mul, sub_neg_eq_add, force, Pi.add_apply, add_mul,
    Finset.sum_add_distrib]
  rw [← add_assoc, torsion_sum ζ _ (fun i => pd i _ _)]
  simp only [neg_mul]

end Clean

lemma poisson_chart' [LocalGeoAPI] [SymbolAlg] {s : Patch} {x ζ : V 4} {F G : Weight}
    (hf : ContDiffAt ℝ 1 (over s F) (x, ζ)) (hg : ContDiffAt ℝ 1 (over s G) (x, ζ)) :
    let z := (x, s.cot x *ᵥ ζ)
    fderiv ℝ (s.inChart G) z (hvec (s.inChart F) z) =
      poisson F G (s.pt x) ζ := by
  intro z
  have e : s.freq z.1 *ᵥ z.2 = ζ := by
    simp only [z, mulVec_mulVec, s.freq_cot, one_mulVec]
  rw [poisson_chart s z (by rw [e]; exact hf) (by rw [e]; exact hg), e]

lemma Clean.tangent [LocalGeoAPI] [SymbolAlg] {s : Patch} {x ζ : V 4}
    {g : ESU → Mat 4 4} (h : Clean g (s.pt x) ζ) :
    HasTan (x,ζ) (wake g s x ζ) (over s (H g)) 0 := by
  rw [(h.transport h.cd).certificate, ride, ← poisson_chart' h.cd h.cd, hvec_self]

/-- Region of agreement for `dPi`. -/
def Keel (ζ : V 4) : Prop :=
  |-ζ 0 - rad (space ζ)| < 0.82 * rad (space ζ)

lemma Keel.eq [Action.DispersionAPI] {ζ : V 4} (h : Keel ζ) (G : Mat 4 4) :
    dPi G .pos ζ = -(ζ 0 + hroot G .pos (space ζ)) := by
  rw [dPi_cone]
  · dsimp [Sense.val]
    rarith
  · simpa only [Sense.val, one_mul] using h.le

lemma Keel.eventually {ζ : V 4} (h : Keel ζ) : ∀ᶠ ξ in 𝓝 ζ, Keel ξ :=
  let hc : Continuous (fun z : V 4 => rad (space z)) := continuous_rad.comp continuous_sp
  (((continuous_apply 0).neg.sub hc).abs.continuousAt).eventually_lt
    (continuous_const.mul hc).continuousAt h

section
variable [DispersionAPI] [StagePt] {ζ : V 4}

lemma Keel.disp (h : Keel ζ) (b : Bool) (p : ESU) :
    Leak.Rays.disp .pos b p ζ = -H (splitMetric b) p ζ :=
  h.eq _

lemma Keel.ride (h : Keel ζ) (b : Bool) (p : ESU) (F : Weight) :
    ride (splitMetric b) F p ζ = Leak.Rays.drift .pos b F p ζ := by
  let G := Leak.Rays.disp .pos b
  let A := H (splitMetric b)
  change poisson A F p ζ = -1 * poisson G F p ζ
  have h₁ (i : Fin 4) : pd i (G p) ζ = -(pd i (A p) ζ) := by
    have e : G p =ᶠ[𝓝 ζ] -(A p) := h.eventually.mono fun _ hk => hk.disp b p
    rw [pd, e.fderiv_eq, fderiv_neg]
    rfl
  have h₂ : (fun q => G q ζ) = -(fun q => A q ζ) := funext (h.disp b)
  have hn (i : Fin 4) (f : ESU → ℝ) : Ederiv i (-f) p = -Ederiv i f p := by
    unfold Ederiv frD mderiv
    rw [show (-f) ∘ _ = -(f ∘ (ESU.chart p).symm) from rfl, fderiv_neg]
    rfl
  rw [neg_one_mul, poisson, poisson]
  simp only [h₁, h₂, hn]
  simp only [neg_add, ← Finset.sum_neg_distrib, neg_mul, smul_neg, neg_neg,
    neg_sub']
end

/-! ### Arithmetic helpers

An adaptation of `price` using the vector hook from `VGrow`. No
preprocessing of vector equalities in hints; one can use `sz`.
Matrices and vectors here are all in sup norm.
-/

omit [NormedSpace ℝ E] in
lemma sz {x y : Hy E} (e : Ev (x = y)) : Ev (‖x‖ = ‖y‖) :=
  e.mono fun h => congrArg _ h

namespace Costs

variable {k m n : ℕ}

lemma dot (x y : V n) : |x ⬝ᵥ y| ≤ n * ‖x‖ * ‖y‖ := by
  apply (abs_dotProduct_le x y).trans
  apply (mul_le_mul (rad_le x) (rad_le y) (rad_nonneg _) (by positivity)).trans
  rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (by positivity), mul_assoc]

lemma mv (A : Mat m n) (x : V n) : ‖A *ᵥ x‖ ≤ n * ‖A‖ * ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
    (dot (A i) x).trans <|
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm A i) (by positivity)) (norm_nonneg _)

lemma mm (A : Mat m n) (B : Mat n k) : ‖A * B‖ ≤ n * ‖A‖ * ‖B‖ :=
  (Matrix.norm_le_iff (by positivity)).mpr fun i j =>
    (norm_le_pi_norm (A *ᵥ (Bᵀ j)) i).trans ((mv A (Bᵀ j)).trans <|
      mul_le_mul_of_nonneg_left ((norm_le_pi_norm Bᵀ j).trans_eq (norm_transpose _)) (by positivity))

lemma radial (x : V n) : ‖x‖ ≤ rad x ∧ rad x ≤ √n * ‖x‖ :=
  And.intro (norm_le_rad x) (rad_le x)

lemma spatial (x : V 4) : ‖space x‖ ≤ ‖x‖ ∧ ‖x‖ ≤ ‖space x‖ + |x 0| :=
  ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => norm_le_pi_norm x _,
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr (Fin.cases
      (show |x 0| ≤ _ by exact le_add_of_nonneg_left (norm_nonneg _))
      (fun i => (norm_le_pi_norm (space x) i).trans
        (le_add_of_nonneg_right (abs_nonneg _))))⟩

lemma vector (t : ℝ) (x : V 3) : ‖vecT t x‖ ≤ ‖x‖ + |t| := by
  simpa only [space_vecT, vecT_zero] using (spatial (vecT t x)).2

end Costs

end
end

public meta section

open Lean Meta Ultra

private def vec (x : Expr) : MetaM (Option Expr) := observing? do
  let e := if x.isAppOfArity ``Norm.norm 3 then x.appArg!.headBeta else x
  match_expr e with
  | HMul.hMul _ _ _ _ a b => mkAppM ``Costs.mm #[a, b]
  | Matrix.transpose _ _ _ a => mkAppM ``Matrix.norm_transpose #[a]
  | Matrix.mulVec _ _ _ _ _ a b => mkAppM ``Costs.mv #[a, b]
  | dotProduct _ _ _ _ _ a b => mkAppM ``Costs.dot #[a, b]
  | space _ a => mkAppM ``Costs.spatial #[a]
  | vecT _ a b => mkAppM ``Costs.vector #[a, b]
  | rad _ a => mkAppM ``Costs.radial #[a]
  | _ => failure

def hourOptions : Auction.Options := { priceOptions with
  pointHook := fun x => do
    if let some h ← vec x then return #[h]
    Grow.vecHookWith true x }

/-- `price` with vector and matrix norm bounds for the escape argument.
Handling vectors in arithmetic hints: pass norm inequalities as-is;
for vector identities `h` pass the equality of norms `sz h`. -/
scoped elab &"hprice" "[" hs:term,* "]" : tactic => Auction.evalWith hourOptions hs.getElems

end

@[expose] public section
noncomputable section

open Action WGeo.Ray Micro RM Ultra Years _root_.Filter Matrix
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ### Some scale tools -/

section
variable {E : Type} [NormedAddCommGroup E] {x y : Hy E}

lemma near_iff {a : E} : Ultra.Near (𝓝 a) x ↔ ‖x - a‖ ≺ 1 := by
  rw [near_nhds_iff]
  simp only [dist_eq_norm]

lemma bounded_near {a : E} (hx : Ultra.Near (𝓝 a) x) : ‖x‖ ≲ 1 := by
  hprice [near_iff.mp hx]

lemma near_sub {a : E} (hx : Ultra.Near (𝓝 a) x) (hy : ‖x-y‖ ≺ 1) :
    Ultra.Near (𝓝 a) y := by
  have e : Ev (x-y = (x-a)-(y-a)) := .of_forall (sub_sub_sub_cancel_right ..).symm
  apply near_iff.mpr
  hprice [near_iff.mp hx, hy, sz e]

lemma find_near [ProperSpace E] (hx : ‖x‖ ≲ 1) : ∃ a : E, Ultra.Near (𝓝 a) x := by
  obtain ⟨C, _, hC⟩ := hx
  exact exists_near_of_norm_le (C := C) (by aprice [hC])

lemma find_unit [ProperSpace E] (hx : ‖x‖ ≐ 1) : ∃ a : E, Ultra.Near (𝓝 a) x ∧ a ≠ 0 := by
  obtain ⟨a,h⟩ := find_near hx.1
  refine ⟨a, h, ?_⟩
  rintro rfl
  have h0 := near_iff.mp h
  simp only [sub_zero] at h0
  aprice [hx, h0]

variable [NormedSpace ℝ E] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {b : Budget} {A : Hy ℝ} {f : Hy (E → F)}

lemma mvt_scale (h : ∀ z : Hy E, Ev (z ∈ segment ℝ x y) →
    Ev (DifferentiableAt ℝ f z) ∧ ‖fderiv ℝ f z‖ ≲[b] A) :
    ‖f x - f y‖ ≲[b] A * ‖x-y‖ := by
  obtain ⟨C, cost, _, bound⟩ := b.uniform (· ∈ segment ℝ x y)
    (fun z => ‖fderiv ℝ f z‖) (fun _ => A) (fun z hz => (h z hz).2)
  have hd : Ev (∀ z ∈ segment ℝ x y, DifferentiableAt ℝ f z) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => (h z hz).1
  have hm : Ev (‖f x - f y‖ ≤ (C * |A|) * ‖x-y‖) := by
    filter_upwards [bound, hd] with i bound hd
    exact (convex_segment ..).norm_image_sub_le_of_norm_fderiv_le hd
      (fun z hz => (le_abs_self _).trans (bound z hz)) (right_mem_segment ..) (left_mem_segment ..)
  aprice [hm, cost]

lemma cd1 (h : AllJetAt b A f x) : Ev (ContDiffAt ℝ 1 f x) := by
  simpa only [Nat.cast_one] using (h 1).cd

lemma mvt (h : ∀ z : Hy E, Ev (z ∈ segment ℝ x y) → AllJetAt b A f z) :
    ‖f x - f y‖ ≲[b] A * ‖x-y‖ :=
  mvt_scale fun z hz =>
    ⟨(cd1 (h z hz)).mono fun hd => hd.differentiableAt one_ne_zero, (h z hz).fderiv.val⟩

lemma mvt_near {g : E → F} {a : E} (hg : ContDiffAt ℝ ∞ g a)
    (hx : Ultra.Near (𝓝 a) x) (hy : Ultra.Near (𝓝 a) y) :
    ‖g x - g y‖ ≲ ‖x-y‖ := by
  have hm := mvt (x := x) (y := y) (b := .base) fun _ hz =>
    AllJetAt.of_near hg (hx.of_segment hy hz)
  aprice [hm]

lemma segment_start {z : Hy E} (hz : Ev (z ∈ segment ℝ x y)) :
    Ev (‖x-z‖ ≤ ‖x-y‖) :=
  hz.mono fun hz => by rw [norm_sub_rev, norm_sub_rev x y]; exact norm_sub_le_of_mem_segment hz

end

/-! ### Normalizations in frequency and spacetime -/

/-- Region for testing symbols: a positive time frequency on unit scale. -/
structure Nice (ζ : Hy (V 4)) : Prop where
  neg : Ev (ζ 0 < 0)
  time : ζ 0 ≐ 1
  size : ‖ζ‖ ≲ 1

/-- Positive homogeneity at a point, on this half-space. -/
def scales (f : V 4 → ℝ) : Prop :=
  ∀ ζ, ζ 0 < 0 → ∀ a : ℝ, 0 < a → f (a • ζ) = a * f ζ

/-- Sheet, on a fixed annulus in time frequency. -/
structure Sheet (G : Mat 4 4) (ζ : V 4) : Prop where
  root : ζ 0 + hroot G .pos (space ζ) = 0
  height : -2 ≤ ζ 0 ∧ ζ 0 ≤ -1/2

abbrev Close (G : Hy (Mat 4 4)) := Ultra.Near (𝓝 ESU.eta) G

def Shore (G : Hy (Mat 4 4)) (ζ : Hy (V 4)) :=
  Close G ∧ Ev (Sheet G ζ)

lemma Nice.norm {ζ : Hy (V 4)} (h : Nice ζ) : ‖ζ‖ ≐ 1 := by
  hprice [h.time, h.size]

lemma Nice.near {ζ ξ : Hy (V 4)} (h : Nice ζ) (hx : ‖ζ - ξ‖ ≺ 1) : Nice ξ := by
  have e : ζ 0 - ξ 0 ≺ 1 := by
    change (ζ - ξ) 0 ≺ 1
    hprice [hx]
  exact ⟨by aprice [e, h.time, h.neg], by aprice [e, h.time], by hprice [hx, h.size]⟩

namespace Shore

variable [DispersionAPI] {G : Hy (Mat 4 4)} {ζ : Hy (V 4)}
variable (h : Shore G ζ)
include h

lemma wide :
    Ev (rad (space ζ) ∈ Set.Icc 0.4 3 ∧ Keel ζ) := by
  have e := h.1.ev DispersionAPI.dispersion
  filter_upwards [e,h.2] with i hG hζ
  change (0.4 ≤ _ ∧ _ ≤ (3:ℝ)) ∧ _
  unfold Keel
  aprice [hζ.root, hζ.height, hG.root_close .pos (space ζ)]

lemma keel : Ev (Keel ζ) := h.wide.right

lemma spatial : ‖space ζ‖ ≐ 1 := by
  have hr : Ev (0.4 ≤ rad (space ζ) ∧ rad (space ζ) ≤ 3) := h.wide.left
  hprice [hr]

lemma nice : Nice ζ := by
  have e : Ev (-2 ≤ ζ 0 ∧ ζ 0 ≤ -1/2) := h.2.mono fun hs => hs.height
  exact ⟨by aprice [e], by aprice [e], by hprice [e, h.spatial]⟩

end Shore

lemma clean_ev {g : Hy (ESU → Mat 4 4)} {p : Hy ESU} {ζ : Hy (V 4)}
    (hg : Close (g p)) (hz : ‖space ζ‖ ≐ 1)
    (hc : Ev (CmAt ESU 1 g p)) (hs : Ev (∀ q, (g q)ᵀ = g q)) :
    Ev (Clean g p ζ) := by
  have hx : Ev (‖space ζ‖ ≠ 0) := by aprice [hz]
  filter_upwards [hc, hs, hx, hg.ev eta_reg.base.eventually] with i hc hs hx h
  exact ⟨hc, (hc.continuousAt.eventually h.eventually).mono fun q h => h.reg (hs q),
    norm_ne_zero_iff.mp hx⟩

/-- A standard-limit point of regularity. -/
def Stable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : Hy E) : Prop :=
  ∃ a : E, Ultra.Near (𝓝 a) x ∧ ContDiffAt ℝ ∞ f a

namespace Stable

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x y : Hy E}

lemma jet (h : Stable f x) : AllJetAt .base 1 f x :=
  let ⟨_,ha,h⟩ := h; .of_near h ha

lemma bound (h : Stable f x) : ‖f x‖ ≲ 1 := by aprice [h.jet.val]

lemma diff (h : Stable f x) (h' : Stable f y) : ‖f x - f y‖ ≲ ‖x-y‖ := by
  by_cases e : ‖x-y‖ ≺ 1
  · obtain ⟨a,hx,hf⟩ := h
    exact mvt_near hf hx (near_sub hx e)
  hprice [h.bound,h'.bound,e]

lemma smooth [ProperSpace E] (hf : ContDiff ℝ ∞ f) (hx : ‖x‖ ≲ 1) : Stable f x :=
  let ⟨a,ha⟩ := find_near hx; ⟨a,ha,hf.contDiffAt⟩

end Stable

section

variable {G : Hy (Mat 4 4)} {ξ : Hy (V 3)}

lemma stable_root (hg : Close G) (hξ : ‖ξ‖ ≐ 1) :
    Stable (fun p : Mat 4 4 × V 3 => hroot p.1 .pos p.2) (G,ξ) :=
  let ⟨a,ha,ne⟩ := find_unit hξ
  ⟨_, hg.prodMk ha, RootOpen.cd_hroot (by exact eta_reg.base) _ contDiffAt_fst contDiffAt_snd ne⟩

lemma stable_ray (hg : Close G) (hξ : ‖ξ‖ ≐ 1) :
    Stable (fun p : Mat 4 4 × V 3 => rootRay p.1 .pos p.2) (G,ξ) :=
  let ⟨a,ha,ne⟩ := find_unit hξ
  ⟨_, hg.prodMk ha, RootOpen.cd_rootRay (by exact eta_reg.base) _ contDiffAt_fst contDiffAt_snd ne⟩

lemma stable_vec (hg : Close G) (hξ : ‖ξ‖ ≐ 1) :
    Stable (fun p : Mat 4 4 × V 3 => rootVec p.1 .pos p.2) (G,ξ) :=
  let ⟨a,ha,ne⟩ := find_unit hξ
  ⟨_, hg.prodMk ha, RootOpen.cd_rootVec (by exact eta_reg.base) _ contDiffAt_fst contDiffAt_snd ne⟩

lemma stable_read (hg : Close G) (hξ : ‖ξ‖ ≐ 1)
    {K : Hy (Mat 4 4)} (hk : ‖K‖ ≲ 1) :
    Stable (fun p : Mat 4 4 × V 3 × Mat 4 4 => readReal p.1 .pos p.2.1 p.2.2) (G,ξ,K) :=
  let ⟨a,ha,ne⟩ := find_unit hξ
  let ⟨_,hc⟩ := find_near hk
  ⟨_, hg.prodMk (ha.prodMk hc),
    RootOpen.cd_readReal (by exact eta_reg.base) _ contDiffAt_fst contDiffAt_snd.fst ne contDiffAt_snd.snd⟩

end

lemma stable_torsion {ζ v : Hy (V 4)} (hz : ‖ζ‖ ≲ 1) (hv : ‖v‖ ≲ 1) :
    Stable (fun p : PS 4 => torsion p.1 p.2) (ζ,v) :=
  .smooth (contDiff_iff_contDiffAt.mpr fun _ =>
    cd_vecT contDiffAt_const (contDiffAt_pi.mpr fun j =>
      ContDiffAt.sum fun i _ =>
        (contDiffAt_const.mul ((cd_space contDiffAt_fst).dotProduct contDiffAt_const)).mul
          (contDiffAt_pi.mp contDiffAt_snd _))) (by hprice [hz,hv])

section
variable [LocalGeoAPI]

abbrev Roomy (x : Hy (V 4)) := Ev (‖x‖ ≤ 25/64)

omit [LocalGeoAPI] in
lemma Roomy.size {x : Hy (V 4)} (hx : Roomy x) : ‖x‖ ≲ 1 := by aprice [hx]

/-- Choose patches giving literal representatives, so we can substitute. -/
lemma cover (p : Hy ESU) :
    ∃ (s : Hy Patch) (x : Hy (V 4)), Roomy x ∧ @p = (fun i => Patch.pt (@s i) (@x i)) := by
  choose s x hx he using fun i => Patch.cover (@p i)
  refine ⟨s inferInstance,x inferInstance, .of_forall ?_, funext fun i => (he i).symm⟩
  exact fun {i} => (hx i).trans (by norm_num)

omit [LocalGeoAPI] in
private lemma short_word {k : ℕ} {l : Hy (List (Fin 4))} (hl : Ev (l.length ≤ k)) :
    ∃ w : List (Fin 4), w.length ≤ k ∧ Ev (l = w) := by
  have hf : Set.Finite {w : List (Fin 4) | w.length ≤ k} := by
    refine (Set.finite_iUnion (fun j : Fin (k+1) =>
      Set.finite_range (fun g : Fin j → Fin 4 => List.ofFn g))).subset ?_
    exact fun w hw => Set.mem_iUnion.mpr
      ⟨⟨_, Nat.lt_succ_of_le hw⟩, w.get, List.ofFn_get w⟩
  by_contra! he
  have h : Ev (∀ w : List (Fin 4), w.length ≤ k → l ≠ w) :=
    hf.eventually_all.mpr fun w hw => ev_not.mpr (he w hw)
  obtain ⟨_, h, hl⟩ := (h.and hl).exists_point
  exact h _ hl rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : Budget} {A : Hy ℝ}
  {f : Hy (ESU → E)} {s : Hy Patch} {x : Hy (V 4)}

lemma patch_jet {k : ℕ} (hx : Roomy x)
    (hf : Ev (CmAt ESU k f (s.pt x)))
    (h : ∀ l : List (Fin 4), l.length ≤ k → ‖Ederivs l f (s.pt x)‖ ≲[b] A) :
    JetAt b k A (fun y => f (s.pt y)) x := by
  obtain ⟨C,hc⟩ := Patch.jnorm_pt (E := E) k
  obtain ⟨R,cost,_,hr⟩ := b.uniform (fun l => l.length ≤ k)
    (fun l => ‖Ederivs l f (s.pt x)‖) (fun _ => A) fun l hl => by
      obtain ⟨w,hw,e⟩ := short_word hl
      exact .trans (.of_abs_le <| e.mono fun e => by rw [e]) (h w hw)
  refine JetAt.of_bound (B := C * (R * |A|)) (by aprice [cost]) ?_
  filter_upwards [hf,hx,hr] with i hf hx hr
  exact ⟨(s.cmAt_pt (WithTop.coe_le_coe.mpr le_top)).mp hf,
    (hc _ _ hx _ hf).1 _ fun l hl => (le_abs_self _).trans (hr l hl)⟩

lemma coeff_jet [HPeriod] (hx : Roomy x) (hf : Coeff b A f) :
    AllJetAt b A (fun y => f (s.pt y)) x :=
  fun k => patch_jet hx ((hf.cm k).mono fun h => h.cmAt) fun l _ => hf.bound l _

end

lemma bracket (ζ : Hy (V 4)) : brk ζ ≐ 1 + ‖ζ‖ := by
  have e : Ev (brk ζ = √(1 + rad ζ ^ 2)) :=
    .of_forall (by intro; rw [rad_sq]; simp only [brk, sq, dotProduct])
  hprice [e]

lemma peak {E ι : Type} [Fintype ι] [Nonempty ι] [SeminormedAddCommGroup E]
    (x : Hy (ι → E)) : ∃ i : ι, Ev (‖x‖ = ‖x i‖) := by
  by_contra! h
  have h' : Ev (∀ i, ‖x‖ ≠ ‖x i‖) := eventually_all.mpr fun i => ev_not.mpr (h i)
  obtain ⟨u,h'⟩ := h'.exists_point
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖x i‖) Finset.univ_nonempty
  exact h' i (le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    fun j => hi j (Finset.mem_univ _)) (norm_le_pi_norm _ _))

/-! ### Starting near the background -/
section

variable [Request] [Design] [Scene] [Sparse]

lemma faint_M : 1 ≲[faint] M := by
  refine BudgetPrice.huge.bound_subpow_iff.mpr ?_
  intro ε he hp
  obtain ⟨a,ha⟩ := std_zero_iff.mp he
  have e : Ev (|1| ≤ m⁻¹ ^ a * |M|) := by price [ha,hp]
  filter_upwards [ha,e] with i ha e; rwa [ha]

lemma sigma_rate [Pace] [Timing] : Ev (0 < sigma) ∧ sigma ≐[faint] 1 := by
  price [Timing.rates, faint_M]

lemma kit_tiny : kitSize ≺ 1 := by unfold kitSize; price []

section
variable [Stage] [StageCost] (b : Bool)

lemma split_close (p : Hy ESU) : Close (splitMetric b p) := by
  have h := (StageCost.metric b).bound [] p
  apply near_iff.mpr
  change ‖splitMetric b p - ESU.eta‖ ≲[.base] kitSize at h
  aprice [h, kit_tiny]

omit [Request] [Design] [Scene] [Sparse] [StageCost] in
lemma split_symm : Ev (∀ p, (splitMetric b p)ᵀ = splitMetric b p) :=
  .of_forall fun p => by
    unfold splitMetric
    rw [transpose_mul, transpose_mul, transpose_transpose, eta_reg.symm, Matrix.mul_assoc]

lemma split_clean {p : Hy ESU} {ζ : Hy (V 4)} (hζ : ‖space ζ‖ ≐ 1) :
    Ev (Clean (splitMetric b) p ζ) := by
  refine clean_ev (split_close b p) hζ ?_ (split_symm b)
  filter_upwards [(StageCost.metric b).cm 1] with i h
  rw [show splitMetric b = fun p => splitMetric b p - ESU.eta + ESU.eta from
    funext fun _ => (sub_add_cancel ..).symm]
  exact h.cmAt.add cmAt_const

variable [LocalGeoAPI] (s : Hy Patch) {x : Hy (V 4)}

lemma split_jet (hx : Roomy x) :
    AllJetAt .base 1 (fun y => splitMetric b (s.pt y)) x := by
  have j := (coeff_jet (s := s) hx (StageCost.metric b)).mono (B := 1) (by aprice [kit_tiny])
  simpa only [sub_add_cancel] using j.add (AllJetAt.const (c := ESU.eta) (by aprice []))

lemma split_deriv (p : Hy ESU) (i : Fin 4) :
    ‖Ederiv i (splitMetric b) p‖ ≲ 1 := by
  obtain ⟨s,x,hx,rfl⟩ := cover @p
  have j := split_jet b s hx
  have e := sz ((cd1 j).mono fun h => (dx_single h i).eq)
  unfold dx at e
  hprice [e, j.fderiv.val, (Patch.jet_freq s .base hx).val]

end

lemma split_wake [Stage] [StageCost] [LocalGeoAPI] [DispersionAPI] (b : Bool)
    {s : Hy Patch} {x ζ : Hy (V 4)} (hx : Roomy x)
    (hζ : Shore (splitMetric b (s.pt x)) ζ) :
    ‖wake (splitMetric b) s x ζ‖ ≲ 1 := by
  let v : Hy (V 4) := speed (splitMetric b) (s.pt x) ζ
  have hv : ‖v‖ ≲ 1 := (stable_ray hζ.1 hζ.spatial).bound
  have hf : ‖force (splitMetric b) (s.pt x) ζ‖ ≲ 1 := by
    obtain ⟨i,hi⟩ := peak (force (splitMetric b) (s.pt x) ζ)
    suffices h : ‖force (splitMetric b) (s.pt x) ζ i‖ ≲ 1 by aprice [h,hi]
    simp only [force, Pi.add_apply]
    dsimp only [v] at hv
    hprice [(stable_read hζ.1 hζ.spatial (split_deriv b (s.pt x) i)).bound,
      (stable_torsion hζ.nice.size hv).bound]
  dsimp only [v] at hv
  unfold wake dx
  hprice [hv,hf,(Patch.jet_freq s .base hx).val]

section
omit [Sparse]
variable [Pace] [Stage] [Span]

/-- Starting global estimate in our normalization. -/
structure Seed (F : Hy Weight) (r : Hy ℝ) : Prop where
  jet (s : Hy Patch) (x ζ : Hy (V 4)) (hx : Roomy x) (hz : Nice ζ) :
    AllJetAt faint 1 (over s F) (x,ζ)
  hom : Ev (FrameHomog 1 F)
  mirror : Ev (∀ p ζ, ζ ≠ 0 → F (ESU.mirror p) (ESU.mirrorRot p *ᵥ ζ) = F p ζ)
  high : Ev (∀ p ζ, ζ ≠ 0 → r * ‖ζ‖ ≤ F p ζ)
  pos : Ev (0 < r)
  lower : 1 ≲[faint] r
  drift : Ev (∀ b p ζ, onSide b p → foldTime p.1 ∈ hearth → Keel ζ →
    Sheet (splitMetric b p) ζ →
    ride (splitMetric b) F p ζ ≤ iota / 10 * sigma * F p ζ)

lemma seed [GoodSpan] [DispersionAPI] [Leak.Rays.Global] [SymbolAlg] :
    ∃ (F : Hy Weight) (r : Hy ℝ), Seed F r := by
  obtain ⟨F,r,hF,hom,low,pos,h⟩ := Leak.Rays.Global.bound GoodSpan.timeOK .pos
  refine ⟨F,r,?_,hom,h.mono fun h p ζ hz => (h p ζ hz).2.1,
    h.mono fun h p ζ hz => (h p ζ hz).1,pos,low,?_⟩
  · intro s x ζ hx hζ
    -- rescale to high enough frequency
    let a : Hy ℝ := 2 / ‖ζ‖
    let P : Hy (V 4) := a • ζ
    have ha : Ev (0 < a) ∧ a ≐ 1 := by unfold a; aprice [hζ.norm]
    have hn : Ev (1 < ‖P‖) := by unfold P a; hprice [hζ.norm]
    have hp : ‖P‖ ≲ 1 := by unfold P; hprice [ha,hζ.norm]
    have hb : brk P ≐ 1 := by aprice [bracket P, hp]
    have hz : ‖(x,ζ)‖ ≲ 1 := by hprice [hx.size,hζ.size]
    have j := SymbolAlg.jet_big hF s x P hx hn
    unfold SymbolAt at j
    let u : Hy (PS 4 → PS 4) :=
      fun z => (z.1-x,(brk P)⁻¹ • (a • z.2 - P))
    have ju : AllJetAt faint 1 u (x,ζ) := by
      unfold u
      ajprice [hz,hx.size,hb,ha,hp]
    have e : Ev (0 = u (x,ζ)) := .of_forall (by intro; simp [u,P]; rfl)
    have ja := (ju.comp_left (j.congr_point e)).const_smul (c := a⁻¹) (B := 1)
      (by aprice [ha])
    refine (ja.mono (by aprice [hb])).congr ?_
    have ne : Ev (‖ζ‖ ≠ 0) := by aprice [hζ.norm]
    filter_upwards [hom,ha.1,ne] with i hom ha ne
    have nb : ∀ᶠ z : PS 4 in 𝓝 (x,ζ), z.2 ≠ 0 :=
      continuous_snd.continuousAt.eventually_ne (norm_ne_zero_iff.mp ne)
    filter_upwards [nb] with z hz
    dsimp only [over,u]
    rw [add_sub_cancel, smul_smul, mul_inv_cancel₀ (brk_pos _).ne', one_smul,
      add_sub_cancel, hom _ _ hz a ha, Real.rpow_one, inv_smul_smul₀ ha.ne']
  filter_upwards [h] with i h
  intro b p ζ side lit keel sheet
  have ne : ζ ≠ 0 := by
    intro e
    have := sheet.height.2
    rw [e, Pi.zero_apply] at this
    aprice [this]
  rw [keel.ride]
  exact (h p ζ ne).2.2 b side lit (by rw [keel.disp, H, sheet.root, neg_zero])

end

end

/-! ### Normal geometry -/

/-- Spatial conormal up to sign. -/
def nu (p : ESU) : V 4 :=
  vecT 0 (S3.xyz p.2)

lemma nu_zero (p : ESU) : nu p 0 = 0 := rfl

lemma nu_sq (p : ESU) : nu p ⬝ᵥ nu p + ESU.z p ^ 2 = 1 := by
  rw [nu, dot_vecT, space_vecT, zero_mul, zero_add, ← rad_sq]
  exact S3.sq_xyz_add_sq_z _

lemma nu_unit {p : ESU} (h : ESU.z p = 0) : nu p ⬝ᵥ nu p = 1 := by
  simpa [h] using nu_sq p

lemma mirror_freq {p : ESU} (h : ESU.z p = 0) (ζ : V 4) :
    ESU.mirrorRot p *ᵥ ζ = ζ - (2 * (nu p ⬝ᵥ ζ)) • nu p := by
  rw [ESU.mirrorRot_eq, ESU.spatialBlock_mulVec, ESU.mirrorO_wall h, nu, dot_vecT, zero_mul, zero_add]
  funext i
  cases i using Fin.cases <;> simp [vecT_zero, vecT_succ, space]

section
variable [LocalGeoAPI]

def sleeve (x : V 4) := 16 * sph.factor ((16 : ℝ) • space x)

omit [LocalGeoAPI] in
lemma sleeve_pos (x : V 4) : 0 < sleeve x :=
  mul_pos (by norm_num) (sph.factor_pos _)

omit [LocalGeoAPI] in
lemma smooth_sleeve : ContDiff ℝ ∞ sleeve :=
  contDiff_const.mul ((sph.contDiff_factor _).comp
    ((contDiff_const (c := (16:ℝ))).smul contDiff_sp))

lemma z_pt (s : Patch) (x : V 4) : ESU.z (s.pt x) = sleeve x * x 3 := by
  rw [s.z_pt, sleeve]
  rarith

lemma nu_pt (s : Patch) (x : V 4) :
    nu (s.pt x) = -(s.freq x *ᵥ fun j => pd j (fun x => ESU.z (s.pt x)) x) := by
  funext i
  refine Eq.trans ?_ (congrArg Neg.neg (s.deriv_pt (x := x) ESU.cm_z.cmAt i))
  rw [Ederiv_z, nu]
  cases i using Fin.cases <;> simp [vecT_zero, vecT_succ]

/-- Chart normal increments are conormal. -/
lemma chart_normal {s : Patch} {x : V 4} (h : ESU.z (s.pt x) = 0) (a : ℝ) :
    s.freq x *ᵥ Pi.single 3 a = (-a/sleeve x) • nu (s.pt x) := by
  rw [nu_pt, smul_neg, ← mulVec_smul, ← mulVec_neg]
  congr 1
  funext j
  rw [Pi.neg_apply, Pi.smul_apply, pd, show (fun x => ESU.z (s.pt x)) = _ from funext (z_pt s)]
  have d := ((HasTan.of_diff (smooth_sleeve.differentiable (by simp) x)).mul
    ((HasTan.id x (Pi.single j 1)).eval 3)).eq
  rw [z_pt, mul_eq_zero, or_iff_right (sleeve_pos x).ne'] at h
  rw [d,h]
  simp only [Pi.single_apply, eq_comm (a := j), smul_eq_mul]
  split
  · aprice [(sleeve_pos x)]
  · ring

lemma z_jet (s : Hy Patch) {x : Hy (V 4)} (h : Roomy x) :
    AllJetAt .base 1 (fun y => ESU.z (s.pt y)) x := by
  have d := smooth_sleeve.mul (contDiff_pi.mp contDiff_id 3)
  refine (Stable.smooth d h.size).jet.congr ?_
  exact .of_forall (Eventually.of_forall (z_pt _))

lemma nu_jet (s : Hy Patch) {x : Hy (V 4)} (h : Roomy x) :
    AllJetAt .base 1 (fun y => nu (s.pt y)) x := by
  have g : AllJetAt .base 1 (fun y => fun j => pd j (fun x => ESU.z (s.pt x)) y) x :=
    AllJetAt.pi fun i => (z_jet s h).pd i
  simp only [nu_pt]
  ajprice [g, Patch.jet_freq s .base h]

omit [LocalGeoAPI] in
lemma Roomy.segment {x y z : Hy (V 4)} (hx : Roomy x) (hy : Roomy y)
    (hz : Ev (z ∈ segment ℝ x y)) : Roomy z := by
  filter_upwards [hx,hy,hz] with i hx hy hz
  rw [← mem_closedBall_zero_iff] at hx hy ⊢
  exact (convex_closedBall ..).segment_subset hx hy hz

lemma wall_point (s : Hy Patch) {x : Hy (V 4)} (hx : Roomy x) :
    ∃ y : Hy (V 4), Roomy y ∧ Ev (ESU.z (s.pt y) = 0) ∧
      ‖x - y‖ ≲ ESU.z (s.pt x) := by
  let y : Hy (V 4) := x - Pi.single 3 (x 3)
  refine ⟨y, hx.mono ?_, .of_forall (by intro; simp [z_pt,y]), ?_⟩
  · intro i h
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun j => ?_
    by_cases e : j = 3
    · subst j; norm_num [y]
    · simpa [y, Pi.single_apply,e] using (norm_le_pi_norm x j).trans h
  · have hi := (Stable.smooth
      (smooth_sleeve.inv fun x => (sleeve_pos x).ne') hx.size).bound
    change ‖(sleeve x)⁻¹‖ ≲ 1 at hi
    have d : Ev (‖x - y‖ = ‖x 3‖) := .of_forall (by intro; simp [y, Pi.norm_single])
    have hp : Ev (0 < sleeve x) := .of_forall (sleeve_pos x)
    simp only [z_pt]
    aprice [d,hp,hi]

end

lemma fst_segment {E F : Type} [AddCommMonoid E] [AddCommMonoid F]
    [SMul ℝ E] [SMul ℝ F] {x y z : E × F} (h : z ∈ segment ℝ x y) :
    z.1 ∈ segment ℝ x.1 y.1 := by
  obtain ⟨a,b,ha,hb,e,rfl⟩ := h
  exact ⟨a,b,ha,hb,e,rfl⟩

lemma snd_segment {E F : Type} [AddCommMonoid E] [AddCommMonoid F]
    [SMul ℝ E] [SMul ℝ F] {x y z : E × F} (h : z ∈ segment ℝ x y) :
    z.2 ∈ segment ℝ x.2 y.2 := by
  obtain ⟨a,b,ha,hb,e,rfl⟩ := h
  exact ⟨a,b,ha,hb,e,rfl⟩

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma vanish_mvt {f : Hy (E → ℝ)} {x y : Hy E}
    (h : ∀ z : Hy E, Ev (z ∈ segment ℝ y x) → AllJetAt .base 1 f z)
    (h0 : Ev (f y = 0)) (h1 : Ev (fderiv ℝ f y = 0)) :
    f x ≲ ‖x-y‖ ^ 2 ∧ ‖fderiv ℝ f x‖ ≲ ‖x-y‖ := by
  have d (z : Hy E) (hz : Ev (z ∈ segment ℝ y x)) :
      ‖fderiv ℝ f z‖ ≲ ‖x-y‖ := by
    have v := mvt (x := z) (y := y) fun t ht =>
      (h t ((ht.and hz).mono fun p =>
        (convex_segment ..).segment_subset p.2 (left_mem_segment ..) p.1)).fderiv
    hprice [v, sz h1, hz.mono norm_sub_le_of_mem_segment]
  have v := mvt_scale (x := y) (y := x) (A := ‖x-y‖) (b := .base) fun z hz =>
    ⟨(cd1 (h z hz)).mono fun h => h.differentiableAt one_ne_zero,
      by aprice [d z hz]⟩
  have e : Ev (‖y-x‖ = ‖x-y‖) := .of_forall (norm_sub_rev ..)
  exact ⟨by aprice [v,h0,e], d x (.of_forall (right_mem_segment ..))⟩

lemma vanish_wall [LocalGeoAPI] {s : Hy Patch} {x : Hy (V 4)} {a : Hy E}
    {f : Hy (V 4 × E → ℝ)} (hx : Roomy x)
    (hf : ∀ y : Hy (V 4), Roomy y → AllJetAt .base 1 f (y,a))
    (hw : ∀ y : Hy (V 4), Roomy y → Ev (ESU.z (s.pt y) = 0) →
      Ev (f (y,a) = 0 ∧ fderiv ℝ f (y,a) = 0)) :
    f (x,a) ≲ ESU.z (s.pt x) ^ 2 ∧
      ‖fderiv ℝ f (x,a)‖ ≲ ESU.z (s.pt x) := by
  obtain ⟨y,hy,w,d⟩ := wall_point s hx
  have j (z : Hy (V 4 × E)) (hz : Ev (z ∈ segment ℝ (y,a) (x,a))) :
      AllJetAt .base 1 f z :=
    (hf z.1 (hy.segment hx (hz.mono fst_segment))).congr_point
      (hz.mono fun hz => Prod.ext rfl (by symm; simpa using snd_segment hz))
  have h := vanish_mvt j (hw y hy w).left (hw y hy w).right
  simp only [Prod.mk_sub_mk, sub_self] at h
  hprice [h,d]

end

/-! ### Smooth transition and underspill -/

def step (x : ℝ) : ℝ := Ramp.step ((x+1)/2)

lemma step_left {x} (h : x ≤ -1) : step x = 0 := Ramp.step_zero (by linarith)

lemma step_right {x} (h : 1 ≤ x) : step x = 1 := Ramp.step_one (by linarith)

lemma step_range (x) : 0 ≤ step x ∧ step x ≤ 1 :=
  ⟨Ramp.step_nonneg _, Ramp.step_le_one _⟩

lemma smooth_step : ContDiff ℝ ∞ step :=
  Ramp.step_smooth.comp ((contDiff_id.add contDiff_const).div_const _)

lemma step_deriv (x) : deriv step x = Ramp.root ((x+1)/2)^2 * (1/2) :=
  ((Ramp.step_deriv _).comp x (((hasDerivAt_id' x).add_const 1).div_const 2)).deriv

lemma step_slope (x) : 0 ≤ deriv step x := by rw [step_deriv]; positivity

lemma step_flat {x} (h : 1 ≤ |x|) : deriv step x = 0 := by
  rw [step_deriv, Ramp.root_zero (by aprice [h])]
  ring

lemma step_rise {x} (h : |x| ≤ 1/2) : 0 < deriv step x := by
  rw [step_deriv]
  have hr : 0 < Ramp.root ((x+1)/2) :=
    div_pos (mul_pos
      (Real.smoothTransition.pos_of_pos (by aprice [h]))
      (Real.smoothTransition.pos_of_pos (by aprice [h])))
      (Real.sqrt_pos_of_pos Ramp.mass_pos)
  positivity

lemma step_jet (x : Hy ℝ) : AllJetAt .base 1 step x := by
  by_cases hl : Ev (x < -1)
  · exact AllJetAt.zero.congr (hl.mono fun h => (gt_mem_nhds h).mono fun _ h => step_left h.le)
  by_cases hr : Ev (1 < x)
  · exact (AllJetAt.const (c := 1) (by aprice [])).congr
      (hr.mono fun h => (lt_mem_nhds h).mono fun _ h => step_right h.le)
  exact (Stable.smooth smooth_step (by aprice [hl,hr])).jet

lemma step_slow (x : Hy ℝ) : deriv step x ≲ 1 := by
  unfold deriv
  hprice [(step_jet x).fderiv.val]

lemma step_fast {x : Hy ℝ} (hx : Ev (|x| ≤ 1/2)) : deriv step x ≐ 1 := by
  obtain ⟨a,ha⟩ := find_near (x := x) (by aprice [hx])
  have hda := step_rise ((ha.map_nhds continuous_abs.continuousAt).le (.const _) hx)
  have h := ha.map_nhds (smooth_step.continuous_deriv (by simp)).continuousAt
  aprice [hda, near_iff.mp h]

/-- Selecting a regularizing scale after proving an internal claim at
all smaller scales (negligible relative to the budget). -/
lemma underspill {b : Budget} (p : Hy (ℝ → Prop))
    (h : ∀ δ : Hy ℝ, Ev (0 < δ) → δ ≺[b] 1 → Ev (p δ)) :
    ∃ δ : Hy ℝ, Ev (0 < δ ∧ δ ≤ 1) ∧ (δ ≐[b] 1) ∧ Ev (p δ) := by
  by_contra! hn
  obtain ⟨C,hc,pos,bound⟩ := b.uniform_little (fun x => (0 < x ∧ x ≤ 1) ∧ p x) id (fun _ => 1)
    fun x hx => by
      have n : ¬ (x ≐[b] 1) := fun e => hn x hx.left e hx.right
      change x ≺₀[b] 1
      aprice [n,hx.left]
  have hp := h (2*C) (by aprice [pos]) (by aprice [hc])
  have hδ : Ev (0 < 2*C ∧ 2*C ≤ 1) := by aprice [hc,pos]
  obtain ⟨i,hp,hδ,pos,bound⟩ := (hp.and (hδ.and (pos.and bound))).exists_point
  have e : |2*C| ≤ C * |(1:ℝ)| := bound _ ⟨hδ,hp⟩
  aprice [e,pos]

end
end

/-!
# Removing dependence on normal frequency

Construction of the base frequency for the escape argument
(ADS `yescape`). We need the slow logarithmic growth along the
background flow as furnished by `Leak.Rays.Global` (see
`Seed`). But at the wall we want a function of
*tangential* frequency. We will use this frequency in forming
the wall-compatible test pseudodifferential operator.

At the wall we descend to the disk using reflection symmetry,
and smoothly extend. Our construction only seeks to approximately
preserve the values on the characteristic set.

Write `n` for normal frequency. We have a normalized quadratic
form `Q` defining the cone such that at the wall `n² - Q` is
purely tangential. Modify just the even part `B` of our symbol,
by substituting for `n` a smooth approximation to
`√((n² - Q)₊)`. Thus on the cone we recover `B(n)` with a
small error; while at the wall our function becomes independent
of normal frequency exactly. We also cut to a collar of the wall:
for a symbol smooth through the wall we need to select one
extension for the quadratic form, and will work in a thin enough
collar that the error for the other extension is tolerable.

Checking the error in the transport derivative, we regularize
and cut off on the following scales:

* square root: add ∼`δ⁴` inside `√` (with a cutoff for negative arguments).
* collar: width `δ³`. Then quadratic forms agree through first
  order at wall, hence error ∼`δ⁶`, drift error ∼`δ³`.
  The cutoff derivative cost `δ⁻³` is acceptable since
  the *even* symbol error is ∼`δ⁴`.

The scale `δ` can remain subpower (by underspill).
-/

noncomputable section

open Action WGeo.Ray Micro RM Ultra Years _root_.Filter Matrix
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

@[expose] public section

/-- Tangential frequency dependence. -/
def shadow (p : ESU) (f : V 4 → ℝ) : Prop :=
  ∀ ζ, ζ 0 < 0 → ∀ a : ℝ, f (ζ + a • nu p) = f ζ

variable [Request] [Design] [Scene] [Pace] [Stage] [Span]

structure Base (F : Hy Weight) : Prop where
  jet (s : Hy Patch) (x ζ : Hy (V 4)) (hx : Roomy x) (hz : Nice ζ) :
    AllJetAt faint 1 (over s F) (x,ζ)
  hom : Ev (∀ p, scales (F p))
  shadow : Ev (∀ p, ESU.z p = 0 → shadow p (F p))
  high (b : Bool) (p : Hy ESU) (ζ : Hy (V 4)) (side : Ev (onSide b p))
    (sheet : Ev (Sheet (splitMetric b p) ζ)) :
    Ev (0 < F p ζ) ∧ 1 ≲[faint] F p ζ
  pole (p : Hy ESU) (ζ : Hy (V 4)) (h : Ev (0.9 < |ESU.z p|)) (hz : Nice ζ) :
    Ev (0 < F p ζ) ∧ 1 ≲[faint] F p ζ
  drift : Ev (∀ b p ζ, onSide b p → foldTime p.1 ∈ hearth →
    Sheet (splitMetric b p) ζ →
    ride (splitMetric b) F p ζ ≤ iota / 4 * sigma * F p ζ)

end

namespace Disk

/-! ### Formulas -/

def n : Weight := fun p ζ => nu p ⬝ᵥ ζ

def shift (p : ESU) (ζ : V 4) (r : ℝ) :=
  ζ + (r - n p ζ) • nu p

def B (F : Weight) (p : ESU) (ζ : V 4) (r : ℝ) :=
  (F p (shift p ζ r) + F p (shift p ζ (-r)))/2

def cut (t : ℝ) := step (2-16*t^2)

def χ (δ : ℝ) (p : ESU) := cut (ESU.z p / δ^3)

def soft (k h : ℝ) := k + h * step (4*h/k + 2)

section
variable [StagePt]

def a (b : Bool) (p : ESU) :=
  nu p ⬝ᵥ ((splitMetric b p)⁻¹ *ᵥ nu p) + ESU.z p ^ 2

def Q (b : Bool) : Weight := fun p ζ =>
  (ζ ⬝ᵥ ((splitMetric b p)⁻¹ *ᵥ ζ)) / a b p

def J (δ : ℝ) : Weight := fun p ζ =>
  √(soft (δ^4 * (ζ 0)^2) (n p ζ ^ 2 - Q true p ζ))

def fix (δ : ℝ) (F : Weight) : Weight := fun p ζ =>
  F p ζ + χ δ p * (B F p ζ (J δ p ζ) - B F p ζ (n p ζ))

end

lemma nonzero {ζ : V 4} (hz : ζ 0 < 0) : ζ ≠ 0 := by
  rintro rfl; exact (lt_irrefl (0:ℝ) hz)

lemma shift_time (p : ESU) (ζ : V 4) (r : ℝ) : shift p ζ r 0 = ζ 0 := by
  simp [shift, nu_zero]

lemma even (F : Weight) (p : ESU) (ζ : V 4) (r : ℝ) :
    B F p ζ (-r) = B F p ζ r := by rw [B, neg_neg, add_comm]; rfl

lemma cut_zero {t} (h : 1/2 ≤ |t|) : cut t = 0 :=
  step_left (by aprice [h])

lemma χ_zero {δ p} (hd : 0 < δ) (hp : δ^3/2 ≤ |ESU.z p|) : χ δ p = 0 :=
  cut_zero (by aprice [hd,hp])

lemma soft_pos {k} (hk : 0 < k) (h) : k/4 ≤ soft k h := by
  unfold soft
  by_cases hl : 4*h/k + 2 ≤ -1
  · rw [step_left hl]; aprice [hk]
  have l := (lt_div_iff₀ hk).mp (show -3 < 4*h/k by aprice [hl])
  have l : -3/4*k < h := by aprice [l]
  aprice [step_range (4*h/k + 2),hk,l]

lemma soft_hom (k h t : ℝ) (ht : t ≠ 0) :
    soft (t*k) (t*h) = t * soft k h := by
  unfold soft
  rw [mul_left_comm (4:ℝ), mul_div_mul_left _ _ ht]
  rarith

theorem hom [StagePt] {F : Weight} (h : FrameHomog 1 F) (δ : ℝ) (p : ESU) :
    scales (fix δ F p) := by
  intro ζ hz t ht
  have hf (x : V 4) (hx : x 0 < 0) : F p (t • x) = t * F p x := by
    rw [h _ _ (nonzero hx) _ ht, Real.rpow_one, smul_eq_mul]
  have hn : n p (t • ζ) = t * n p ζ := dotProduct_smul ..
  have hs (r : ℝ) : shift p (t • ζ) (t*r) = t • shift p ζ r := by
    rw [shift,hn, ← mul_sub, mul_smul, ← smul_add]; rfl
  have hb (r : ℝ) : B F p (t • ζ) (t*r) = t * B F p ζ r := by
    have neg (s) := lt_of_eq_of_lt (shift_time p ζ s) hz
    rw [B, hs, ← mul_neg, hs, hf _ (neg _), hf _ (neg _), B]
    rarith
  have hq : Q true p (t • ζ) = t^2 * Q true p ζ := by
    rw [Q, mulVec_smul, dotProduct_smul, smul_dotProduct, Q, smul_eq_mul, smul_eq_mul]
    rarith
  have hj : J δ p (t • ζ) = t * J δ p ζ := by
    rw [J, Pi.smul_apply, smul_eq_mul, hn, hq, mul_pow, mul_pow, ← mul_sub,
      mul_left_comm (δ^4), soft_hom _ _ _ (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq ht.le]; rfl
  rw [fix, hf _ hz, hj, hn, hb, hb, fix]
  rarith

/-! ### Tangential dependence -/

lemma quad_rot {G R : Mat 4 4} (hg : G = R*G*Rᵀ) (ho : Rᵀ*R = 1) (ζ : V 4) :
    (R *ᵥ ζ) ⬝ᵥ G⁻¹ *ᵥ (R *ᵥ ζ) = ζ ⬝ᵥ G⁻¹ *ᵥ ζ := by
  conv_lhs => rw [hg]
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv ho,
    Matrix.inv_eq_left_inv ho, ← mulVec_mulVec, ← mulVec_mulVec,
    mulVec_mulVec _ Rᵀ, ho, one_mulVec, ← vecMul_transpose R ζ,
    ← dotProduct_mulVec, mulVec_mulVec, ho, one_mulVec]

lemma qwall [StagePt] {p : ESU} (w : ESU.z p = 0) (ha : a true p ≠ 0)
    (hg : splitMetric true p =
      ESU.mirrorRot p * splitMetric true p * (ESU.mirrorRot p)ᵀ) (ζ : V 4) :
    n p ζ ^ 2 - Q true p ζ = -Q true p (shift p ζ 0) := by
  have q := quad_rot hg (ESU.mirrorRot_transpose_mul p) ζ
  rw [mirror_freq w] at q
  unfold Q
  field_simp
  simp only [shift, zero_sub, neg_smul, ← sub_eq_add_neg, a, n, w, mulVec_sub,
    mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul] at q ⊢
  linear_combination q/2

lemma wall [StagePt] {p : ESU} (w : ESU.z p = 0) (ha : a true p ≠ 0)
    (hg : splitMetric true p =
      ESU.mirrorRot p * splitMetric true p * (ESU.mirrorRot p)ᵀ)
    {F : Weight} (h : ∀ ζ, ζ ≠ 0 → F p (ESU.mirrorRot p *ᵥ ζ) = F p ζ) (δ : ℝ) :
    shadow p (fix δ F p) := by
  have eq (ζ : V 4) (hz : ζ 0 < 0) : fix δ F p ζ = B F p ζ (J δ p ζ) := by
    have b : B F p ζ (n p ζ) = F p ζ := by
      rw [B, shift, shift, sub_self, zero_smul, add_zero, ← neg_add', ← two_mul,
        neg_smul, ← sub_eq_add_neg, n, ← mirror_freq w, h _ (nonzero hz)]
      rarith
    rw [fix, b, χ, cut, w, zero_div, step_right (by norm_num)]
    rarith
  intro ζ hz u
  have t : (ζ + u • nu p) 0 = ζ 0 := by simp [nu_zero]
  have s (r : ℝ) : shift p (ζ + u • nu p) r = shift p ζ r := by
    rw [shift, n, dotProduct_add, dotProduct_smul, nu_unit w, smul_eq_mul,
      mul_one, add_assoc, ← add_smul, ← sub_sub, add_sub_cancel]
    rfl
  have j : J δ p (ζ + u • nu p) = J δ p ζ := by
    rw [J, J, t, qwall w ha hg, qwall w ha hg ζ, s]
  rw [eq _ (t.trans_lt hz), eq ζ hz, j, B, s, s]; rfl

/-! ### The quadratic form -/

section
variable [StagePt] [LocalGeoAPI] [SymbolAlg] {s : Patch} {x ζ : V 4} {b : Bool}

lemma q_zero
    (h : Clean (splitMetric b) (s.pt x) ζ)
    (hr : Sheet (splitMetric b (s.pt x)) ζ)
    (ha : ContDiffAt ℝ 1 (fun y => a b (s.pt y)) x)
    (ne : a b (s.pt x) ≠ 0) :
    Q b (s.pt x) ζ = 0 ∧
    fderiv ℝ (over s (Q b)) (x,ζ) (wake (splitMetric b) s x ζ) = 0 := by
  let G : PS 4 → Mat 4 4 := fun z => splitMetric b (s.pt z.1)
  let S := over s (H (splitMetric b))
  let L : PS 4 → ℝ := fun z =>
    (G z)⁻¹ 0 0 * (z.2 0 + (-Sense.pos).val * hroot (G z) (-Sense.pos) (space z.2)) /
      a b (s.pt z.1)
  have e : over s (Q b) =ᶠ[𝓝 (x,ζ)] fun z => S z * L z := by
    have nb : ∀ᶠ z in 𝓝 (x,ζ), RootReg (splitMetric b (s.pt z.1)) := by
      have t : Tendsto Prod.fst (𝓝 (x,ζ)) (𝓝 x) := continuous_fst.continuousAt
      have r := t.eventually h.reg_pt
      exact r
    filter_upwards [nb] with z hz
    have f := hz.factor (z.2 0) .pos (space z.2)
    rw [vecT_space, show Sense.pos.val = 1 from rfl, one_mul] at f
    dsimp only [S,L,over,Q,H]
    rw [f]
    rarith
  have hL : ContDiffAt ℝ 1 L (x,ζ) :=
    let d : ContDiffAt ℝ 1 G (x,ζ) := ContDiffAt.comp _
      (g := fun y => splitMetric b (s.pt y)) h.cd_pt contDiffAt_fst
    (((d.matrix_inv h.here.det_ne).matrix_elem 0 0).mul
      ((contDiffAt_pi.mp contDiffAt_snd 0).add
        (contDiffAt_const.mul
          (RootOpen.cd_hroot (by exact h.here.base) _ d (cd_space contDiffAt_snd) h.nonzero)))).div
      (ha.comp (g := fun y => a b (s.pt y)) _ contDiffAt_fst) ne
  have z : S (x,ζ) = 0 := hr.root
  constructor
  · exact e.eq_of_nhds.trans (by rw [z,zero_mul])
  · dsimp only [S] at z
    rw [e.fderiv_eq,
      (h.tangent.mul (.of_diff (hL.differentiableAt one_ne_zero))).eq,
      z, zero_mul, zero_mul, add_zero]

end

section
variable [StagePt] [LocalGeoAPI] {s : Patch} {x ζ : V 4} {b : Bool}

/-- Agreement through first order. -/
lemma q_match
    (h : ∀ c, ContDiffAt ℝ 1 (fun y => splitMetric c (s.pt y)) x)
    (e0 : splitMetric true (s.pt x) = splitMetric b (s.pt x))
    (e1 : ∀ i, Ederiv i (splitMetric true) (s.pt x) = Ederiv i (splitMetric b) (s.pt x))
    (det : (splitMetric b (s.pt x)).det ≠ 0)
    (ne : a b (s.pt x) ≠ 0)
    (hn : ContDiffAt ℝ 1 (fun y => nu (s.pt y)) x)
    (hz : ContDiffAt ℝ 1 (fun y => ESU.z (s.pt y)) x) :
    (over s (Q true) - over s (Q b)) (x,ζ) = 0 ∧
      fderiv ℝ (over s (Q true) - over s (Q b)) (x,ζ) = 0 := by
  let R : PS 4 × Mat 4 4 → ℝ := fun z =>
    (z.1.2 ⬝ᵥ z.2⁻¹ *ᵥ z.1.2) /
      (nu (s.pt z.1.1) ⬝ᵥ z.2⁻¹ *ᵥ nu (s.pt z.1.1) + ESU.z (s.pt z.1.1) ^ 2)
  let I (c) (z : PS 4) := (z,splitMetric c (s.pt z.1))
  change (R ∘ I true - R ∘ I b) (x,ζ) = 0 ∧ fderiv ℝ (R ∘ I true - R ∘ I b) (x,ζ) = 0
  have e : I true (x,ζ) = I b (x,ζ) := Prod.ext rfl e0
  refine ⟨sub_eq_zero.mpr (congrArg R e), ?_⟩
  have dr : ContDiffAt ℝ 1 R (I b (x,ζ)) := by
    have dn : ContDiffAt ℝ 1 (fun z => nu (s.pt z.1.1)) (I b (x,ζ)) :=
      hn.comp (g := fun y => nu (s.pt y)) _ contDiffAt_fst.fst
    have di : ContDiffAt ℝ 1 (fun z => z.2⁻¹) (I b (x,ζ)) :=
      contDiffAt_snd.matrix_inv det
    exact (contDiffAt_fst.snd.dotProduct (di.matrix_mulVec contDiffAt_fst.snd)).div
      ((dn.dotProduct (di.matrix_mulVec dn)).add
        ((hz.comp (g := fun y => ESU.z (s.pt y)) _ contDiffAt_fst.fst).pow 2)) ne
  refine ContinuousLinearMap.ext fun v => ?_
  let t := (s.cot x)ᵀ *ᵥ v.1
  have dxv : dx s x t = v.1 := by
    rw [dx, mulVec_mulVec, ← transpose_mul, s.cot_freq, transpose_one, one_mulVec]
  have dt (c) : HasTan (x,ζ) v (I c) (v,∑ i, t i • Ederiv i (splitMetric c) (s.pt x)) :=
    let d := dx_tan (h c) t
    (HasTan.id ..).prod ((HasTan.id ..).fst.comp (g := fun y => splitMetric c (s.pt y))
      (dxv ▸ d))
  have d := dr.differentiableAt one_ne_zero
  refine (((dt true).comp (.of_diff (show DifferentiableAt ℝ R (I true (x,ζ)) from e.symm ▸ d))).sub
    ((dt b).comp (.of_diff d))).eq.trans ?_
  simp only [e,e1,sub_self]
  rfl

end

section
variable [Request] [Design] [Scene] [Sparse] [Stage] [StageCost] [LocalGeoAPI]
variable (b : Bool)

lemma a_size (p : Hy ESU) : a b p ≐ 1 := by
  have hi := near_iff.mp ((split_close b p).map_nhds
    (contDiffAt_matrix_inv (k := 1) eta_reg.det_ne).continuousAt)
  simp only [eta_inv] at hi
  have e : Ev (a b p - 1 = nu p ⬝ᵥ (((splitMetric b p)⁻¹ - ESU.eta) *ᵥ nu p)) :=
    .of_forall (by
      intro; rw [a, sub_mulVec, dotProduct_sub, ← nu_sq p, nu, eta_vecT, neg_zero]
      rarith)
  have hn : ‖nu p‖ ≲ 1 := by
    obtain ⟨s,x,hx,rfl⟩ := cover @p
    aprice [(nu_jet s hx).val]
  hprice [e,hi,hn]

lemma a_ne (p : Hy ESU) : Ev (a b p ≠ 0) := by aprice [a_size b p]

variable (s : Hy Patch) {x ζ : Hy (V 4)}

lemma i_jet (hx : Roomy x) :
    AllJetAt .base 1 (fun y => (splitMetric b (s.pt y))⁻¹) x :=
  (split_jet b s hx).comp_left
    (AllJetAt.of_near (contDiffAt_matrix_inv eta_reg.det_ne) (split_close b _))

lemma a_jet (hx : Roomy x) :
    AllJetAt .base 1 (fun y => a b (s.pt y)) x := by
  unfold a
  ajprice [i_jet b s hx, z_jet s hx, nu_jet s hx]

lemma q_jet (hx : Roomy x) (hz : Nice ζ) :
    AllJetAt .base 1 (over s (Q b)) (x,ζ) := by
  unfold over Q
  have bd : ‖(x,ζ)‖ ≲ 1 := by hprice [hx.size,hz.size]
  have j : AllJetAt .base 1 Prod.fst (x,ζ) := by ajprice [bd]
  ajprice [bd,j.comp_left (i_jet b s hx), j.comp_left (a_jet b s hx),a_size b (s.pt x)]

lemma q_diff (hx : Roomy x) (hz : Nice ζ) :
    (over s (Q true) - over s (Q b)) (x,ζ) ≲ ESU.z (s.pt x)^2 ∧
    ‖fderiv ℝ (over s (Q true) - over s (Q b)) (x,ζ)‖ ≲ ESU.z (s.pt x) := by
  refine vanish_wall hx (fun y hy => (q_jet true s hy hz).sub (q_jet b s hy hz)) ?_
  intro y hy wall
  have hc : Ev (∀ c, ContDiffAt ℝ 1 (fun u => splitMetric c (s.pt u)) y) :=
    eventually_all.mpr fun c => cd1 (split_jet c s hy)
  filter_upwards [wall,hc,StageCost.metric_match,
      (split_close b (s.pt y)).ev eta_reg.base.eventually, a_ne b (s.pt y),
      cd1 (nu_jet s hy), cd1 (z_jet s hy)] with i w c m d ne n z
  apply q_match c _ _ d.det_ne ne n z
  · cases b
    · exact m [] (by decide) _ w
    · rfl
  · intro j; cases b
    · exact m [j] (by simp) _ w
    · rfl

lemma q_small [DispersionAPI] [SymbolAlg]
    (hx : Roomy x) (hz : Shore (splitMetric b (s.pt x)) ζ) :
    over s (Q true) (x,ζ) ≲ ESU.z (s.pt x)^2 ∧
    fderiv ℝ (over s (Q true)) (x,ζ) (wake (splitMetric b) s x ζ) ≲ ESU.z (s.pt x) := by
  have z : Ev (over s (Q b) (x,ζ) = 0 ∧
      fderiv ℝ (over s (Q b)) (x,ζ) (wake (splitMetric b) s x ζ) = 0) := by
    filter_upwards [split_clean (p := s.pt x) b hz.spatial, hz.2, cd1 (a_jet b s hx),
      a_ne b (s.pt x)] with i c r j n
    exact q_zero c r j n
  have d : Ev (fderiv ℝ (over s (Q true) - over s (Q b)) (x,ζ) (wake (splitMetric b) s x ζ) =
      fderiv ℝ (over s (Q true)) (x,ζ) (wake (splitMetric b) s x ζ)) := by
    filter_upwards [z.right, cd1 (q_jet true s hx hz.nice), cd1 (q_jet b s hx hz.nice)]
      with i z ht hb
    rw [fderiv_sub (ht.differentiableAt one_ne_zero) (hb.differentiableAt one_ne_zero),
      _root_.sub_apply, z, sub_zero]
  have h := q_diff b s hx hz.nice
  simp only [Pi.sub_apply] at h
  hprice [z,d,h,split_wake b hx hz]

end

/-! ### Even part -/

def graph (s : Patch) (F : Weight) (p : PS 4 × ℝ) :=
  B F (s.pt p.1.1) p.1.2 p.2

section
variable [LocalGeoAPI] (s : Hy Patch) {x ζ : Hy (V 4)}

lemma n_jet (hx : Roomy x) (hz : Nice ζ) :
    AllJetAt .base 1 (over s n) (x,ζ) := by
  unfold over n
  have bd : ‖(x,ζ)‖ ≲ 1 := by hprice [hx.size,hz.size]
  have j : AllJetAt .base 1 Prod.fst (x,ζ) := by ajprice [bd]
  ajprice [bd,j.comp_left (nu_jet s hx)]

variable [Request] [Design] [Scene] [Pace] [Stage] [Span] {F : Hy Weight} {r t : Hy ℝ}

lemma graph_jet (h : Seed F r) (hx : Roomy x) (hz : Nice ζ) (ht : t ≲ 1) :
    AllJetAt faint 1 (graph s F) ((x,ζ),t) := by
  let I : Hy (PS 4 × ℝ → PS 4) :=
    fun z => (z.1.1,shift (s.pt z.1.1) z.1.2 z.2)
  have gj (u : Hy ℝ) (hu : u ≲ 1) : AllJetAt faint 1 (fun z => over s F (I z)) ((x,ζ),u) := by
    have bd : ‖((x,ζ),u)‖ ≲ 1 := by hprice [hx.size,hz.size,hu]
    have jx : AllJetAt .base 1 (fun z => z.1.1) ((x,ζ),u) := by ajprice [bd]
    have ji : AllJetAt .base 1 I ((x,ζ),u) := by
      unfold I shift n
      ajprice [bd, jx.comp_left (nu_jet s hx)]
    refine (ji.mono_budget (Budget.base_le _)).comp_left
      (h.jet s x (I ((x,ζ),u)).2 hx ?_)
    have e : Ev ((I ((x,ζ),u)).2 0 = ζ 0) := .of_forall (shift_time ..)
    exact ⟨by aprice [e,hz.neg],by aprice [e,hz.time],by aprice [ji.snd.val]⟩
  have bd : ‖((x,ζ),t)‖ ≲ 1 := by hprice [hx.size,hz.size,ht]
  have jt : AllJetAt faint 1 (fun z => (z.1,-z.2)) ((x,ζ),t) := by ajprice [bd]
  change AllJetAt faint 1 (fun z => (over s F (I z) + over s F (I (z.1,-z.2)))/2) _
  ajprice [gj t ht, jt.comp_left (gj (-t) (by aprice [ht]))]

end

section Even
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma even_tan {f : E × ℝ → ℝ} (h : ∀ y t, f (y,-t) = f (y,t))
    (x v : E) (r u : ℝ) (hd : ContDiffAt ℝ 1 f (x,-r)) :
    fderiv ℝ f (x,-r) (v,-u) = fderiv ℝ f (x,r) (v,u) := by
  have i := HasTan.id (x,r) (v,u)
  have d := (((i.fst.prod i.snd.neg).comp (.of_diff (hd.differentiableAt one_ne_zero)))).eq
  simp only [h] at d
  exact d.symm

lemma even_zero {f : E × ℝ → ℝ} (h : ∀ y t, f (y,-t) = f (y,t))
    (x : E) (u : ℝ) (hd : ContDiffAt ℝ 1 f (x,0)) :
    fderiv ℝ f (x,0) (0,u) = 0 := by
  have e := even_tan h x 0 0 u (by rwa [neg_zero])
  rw [neg_zero, show (0,-u) = -((0:E),u) from Prod.ext (neg_zero (G := E)).symm rfl,
    map_neg] at e
  aprice [e]

variable {b : Budget} {x v : Hy E} {f : Hy (E × ℝ → ℝ)} {r s u w : Hy ℝ}
variable (j : ∀ t : Hy ℝ, t ≲ 1 → AllJetAt b 1 f (x,t))
variable (h : Ev (∀ y t, f (y,-t) = f (y,t)))
include j

lemma even_lip (hr : r ≲ 1) (hs : s ≲ 1) :
    ‖fderiv ℝ f (x,r) - fderiv ℝ f (x,s)‖ ≲[b] r-s := by
  have d (z : Hy (E × ℝ)) (hz : Ev (z ∈ segment ℝ (x,r) (x,s))) :
      AllJetAt b 1 f z :=
    (j z.2 (by aprice [segment_start (hz.mono snd_segment), hr,hs])).congr_point
      (hz.mono fun hz => Prod.ext (by symm; simpa using fst_segment hz) rfl)
  have c := mvt fun z hz => (d z hz).fderiv
  simp only [Prod.mk_sub_mk, sub_self] at c
  hprice [c]

include h

lemma even_partial (hr : r ≲ 1) (t : Hy ℝ) :
    fderiv ℝ f (x,r) (0,t) ≲[b] r*t := by
  have e : Ev ((fderiv ℝ f (x,r) - fderiv ℝ f (x,0)) (0,t) =
      fderiv ℝ f (x,r) (0,t)) := by
    filter_upwards [h,cd1 (j 0 (by aprice []))] with i h d
    rw [_root_.sub_apply, even_zero h x t d, sub_zero]
  hprice [e, even_lip (s := 0) j hr (by aprice [])]

lemma even_value' (hr : r ≲ 1) (hs : s ≲ 1) :
    f (x,r) - f (x,s) ≲[b] (|r|+|s|)*(r-s) := by
  let g : Hy (ℝ → ℝ) := fun t => f (x,t)
  suffices ‖g r - g s‖ ≲[b] (|r|+|s|)*‖r-s‖ by unfold g at this; aprice [this]
  refine mvt_scale ?_
  intro t ht
  have ht' : t ≲ 1 := by aprice [segment_start ht,hr,hs]
  have d : Ev (HasTan t 1 g (fderiv ℝ f (x,t) (0,1))) :=
    (cd1 (j t ht')).mono fun d =>
      ((HasTan.const t 1 x).prod (.id ..)).comp (.of_diff (d.differentiableAt one_ne_zero))
  refine ⟨d.mono fun d => d.diff, ?_⟩
  simp only [← norm_deriv_eq_norm_fderiv]
  have e : Ev (deriv g t = fderiv ℝ f (x,t) (0,1)) := d.mono fun d => d.eq
  aprice [e, even_partial j h ht' 1, segment_start ht]

lemma even_value (hr : r ≲ 1) (hs : s ≲ 1) :
    f (x,r) - f (x,s) ≲[b] r^2-s^2 := by
  have hn : -r ≲ 1 := by aprice [hr]
  have e : Ev (r^2 - s^2 = (r+s)*(r-s)) := .of_forall (by intro; rarith)
  by_cases hp : |r| + |s| ≲ r+s
  · aprice [e,hp,even_value' j h hr hs]
  have hm : |r| + |s| ≲ r-s := by aprice [hp]
  have v := even_value' j h hn hs
  simp only [abs_neg, ← neg_add'] at v
  have e' : Ev (f (x,-r) - f (x,s) = f (x,r) - f (x,s)) := h.mono fun h => by rw [h]
  aprice [e,hm,v,e']

lemma even_deriv' (hr : r ≲ 1) (hs : s ≲ 1) (hv : ‖v‖ ≲ 1) (hw : w ≲ 1) :
    fderiv ℝ f (x,r) (v,u) - fderiv ℝ f (x,s) (v,w) ≲[b]
      |r-s| + |r*u-s*w| := by
  have e : Ev (fderiv ℝ f (x,r) (v,u) - fderiv ℝ f (x,s) (v,w) =
      fderiv ℝ f (x,r) (0,u-w) + (fderiv ℝ f (x,r) - fderiv ℝ f (x,s)) (v,w)) :=
    .of_forall (by
      intro
      rw [_root_.sub_apply, ← add_sub_assoc, ← map_add, Prod.mk_add_mk, zero_add, sub_add_cancel])
  have ru : Ev (r*(u-w) = r*u-s*w - (r-s)*w) := .of_forall (by intro; rarith)
  hprice [e,ru,even_partial j h hr (u-w),even_lip j hr hs,hv,hw]

lemma even_deriv (hr : r ≲ 1) (hs : s ≲ 1) (hv : ‖v‖ ≲ 1) (hw : w ≲ 1) :
    fderiv ℝ f (x,r) (v,u) - fderiv ℝ f (x,s) (v,w) ≲[b]
      √|r^2-s^2| + |r*u-s*w| := by
  by_cases hp : r-s ≲ √|r^2-s^2|
  · aprice [even_deriv' (u := u) j h hr hs hv hw, hp]
  have e : Ev (r^2 - s^2 = (-r-s)*(-(r-s))) := .of_forall (by intro; rarith)
  have hm : -r-s ≲ √|r^2-s^2| := by aprice [e,hp]
  have hn : -r ≲ 1 := by aprice [hr]
  have d := even_deriv' (u := -u) j h hn hs hv hw
  simp only [neg_mul_neg] at d
  have ed := (h.and (cd1 (j (-r) hn))).mono fun p => even_tan p.1 x v r u p.2
  have es : Ev (fderiv ℝ f (x,-r) (v,-u) - fderiv ℝ f (x,s) (v,w) =
      fderiv ℝ f (x,r) (v,u) - fderiv ℝ f (x,s) (v,w)) := ed.mono fun e => by rw [e]
  aprice [es,d,hm]

end Even

lemma looser (b : Budget) {δ : Hy ℝ} (hp : Ev (0 < δ)) (hd : δ ≺[b] 1) :
    ∃ c : Budget, b ≤ c ∧ δ ≐[c] 1 := by
  have h : Huge 0 (δ⁻¹) := by
    intro x hx
    obtain ⟨r,hr⟩ := std_zero_iff.mp hx
    aprice [hr,hp,hd]
  refine ⟨.poly 0 δ⁻¹, ?_, by aprice [h.same_poly,hp]⟩
  aprice [hd,h.same_poly,hp]

/-! ### Regularity -/

section
variable {c : Budget}

lemma soft_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : Hy E} {k h : Hy (E → ℝ)} (jk : AllJetAt c 1 k x) (jh : AllJetAt c 1 h x)
    (hp : Ev (0 < k x)) (hk : k x ≐[c] 1) :
    AllJetAt c 1 (fun y => √(soft (k y) (h y))) x := by
  let R : Hy (E → ℝ) := fun y => soft (k y) (h y)
  have jr : AllJetAt c 1 R x := by
    unfold R soft
    ajprice [jk,jh,hk,step_jet (4*h x/k x + 2)]
  change AllJetAt c 1 (fun y => √(R y)) x
  have p : Ev (k x / 4 ≤ R x) := hp.mono fun h => soft_pos h _
  ajprice [jr,jr.val,p,hp,hk]

lemma cut_jet (t : Hy ℝ) : AllJetAt .base 1 cut t := by
  by_cases ht : t ≲ 1
  · unfold cut; ajprice [ht,step_jet (2-16*t^2)]
  have e : Ev (1/2 < |t|) := by aprice [ht]
  exact AllJetAt.zero.congr (e.mono fun h =>
    (continuous_abs.continuousAt.eventually (lt_mem_nhds h)).mono fun _ h => cut_zero h.le)

def K (δ : ℝ) (z : PS 4) := δ^4 * (z.2 0)^2

variable {δ : Hy ℝ} {x ζ : Hy (V 4)}

lemma k_size (hz : Nice ζ) (x : Hy (V 4)) (hd : Ev (0 < δ)) :
    Ev (0 < K δ (x,ζ)) ∧ K δ (x,ζ) ≐ δ^4 := by
  unfold K; aprice [hd,hz.time]

lemma k_jet (δ : Hy ℝ) (hx : Roomy x) (hz : Nice ζ) :
    AllJetAt .base (δ^4) (K δ) (x,ζ) := by
  have bd : ‖(x,ζ)‖ ≲ 1 := by hprice [hx.size,hz.size]
  unfold K; ajprice [bd]

variable [LocalGeoAPI] (s : Hy Patch)

def C (δ : ℝ) (s : Patch) (z : PS 4) := χ δ (s.pt z.1)

lemma zp_jet (hx : Roomy x) (hz : Nice ζ) :
    AllJetAt .base 1 (fun z => ESU.z (s.pt z.1)) (x,ζ) :=
  (show AllJetAt .base 1 Prod.fst (x,ζ) from
    (AllJetAt.id (by hprice [hx.size,hz.size])).fst).comp_left (z_jet s hx)

lemma c_jet (hx : Roomy x) (hz : Nice ζ) (hd : δ ≐[c] 1) :
    AllJetAt c 1 (C δ s) (x,ζ) := by
  unfold C χ
  ajprice [zp_jet s hx hz,hd,cut_jet (ESU.z (s.pt x)/δ^3)]

variable [Request] [Design] [Scene] [Sparse] [Stage] [StageCost]

lemma j_jet (hx : Roomy x) (hz : Nice ζ) (hp : Ev (0 < δ)) (hd : δ ≐[c] 1) :
    AllJetAt c 1 (over s (J δ)) (x,ζ) := by
  have hk := k_size hz x hp
  refine soft_jet (k := K δ) (h := fun z => over s n z ^ 2 - over s (Q true) z)
    ?_ ?_ hk.1 (by aprice [hk,hd])
  · ajprice [k_jet δ hx hz,hd]
  · ajprice [n_jet s hx hz, q_jet true s hx hz]

lemma j_size (hx : Roomy x) (hz : Nice ζ) (hd : δ ≲ 1) :
    over s (J δ) (x,ζ) ≲ 1 := by
  let h : Hy ℝ := over s n (x,ζ)^2 - over s (Q true) (x,ζ)
  have hh : h ≲ 1 := by
    unfold h; aprice [(n_jet s hx hz).val,(q_jet true s hx hz).val]
  change √(soft (K δ (x,ζ)) h) ≲ 1
  unfold soft
  aprice [(k_jet δ hx hz).val,hd,hh,(step_jet (4*h/K δ (x,ζ)+2)).val]

variable [Pace] [Span] {F : Hy Weight} {r : Hy ℝ}

lemma fix_jet (h : Seed F r) (hx : Roomy x) (hz : Nice ζ)
    (hp : Ev (0 < δ)) (hs : δ ≲ 1) (hc : faint ≤ c) (hd : δ ≐[c] 1) :
    AllJetAt c 1 (over s (fix δ F)) (x,ζ) := by
  change AllJetAt c 1 (fun z =>
    over s F z + C δ s z * (graph s F (z, over s (J δ) z) - graph s F (z, over s n z))) _
  have jn := n_jet s hx hz
  have hn : over s n (x,ζ) ≲ 1 := by aprice [jn.val]
  have bd : ‖(x,ζ)‖ ≲ 1 := by hprice [hx.size,hz.size]
  ajprice [hc,bd,h.jet s x ζ hx hz, c_jet s hx hz hd,
    graph_jet s h hx hz hn,graph_jet s h hx hz (j_size s hx hz hs),
    jn,j_jet s hx hz hp hd]

end

/-! ### Testing on the cone -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma soft_eq {k r q : ℝ} (hp : 0 < k) (hq : q < k/4) :
    (√(soft k (r^2-q)))^2 - r^2 = k-q := by
  have w : -1 ≤ 4*(r^2-q)/k := (le_div_iff₀ hp).mpr (by aprice [hq])
  rw [Real.sq_sqrt ((show 0 ≤ k/4 by positivity).trans (soft_pos hp _)), soft,
    step_right (by aprice [w])]
  rarith

lemma soft_tan {x v : E} {k r q j : E → ℝ} {dk dr dq dj : ℝ}
    (hp : 0 < k x) (hq : q x < k x / 4)
    (e : ∀ y, j y = √(soft (k y) (r y ^ 2 - q y)))
    (tk : HasTan x v k dk) (tr : HasTan x v r dr) (tq : HasTan x v q dq)
    (tj : HasTan x v j dj) :
    (j x)^2 - (r x)^2 = k x - q x ∧ j x * dj - r x * dr = (dk-dq)/2 := by
  have ck := tk.diff.continuousAt
  have he : (fun y => j y ^ 2 - r y ^ 2) =ᶠ[𝓝 x] fun y => k y - q y := by
    filter_upwards [ck.eventually (lt_mem_nhds hp),
      tq.diff.continuousAt.eventually_lt (ck.div_const 4) hq] with y hp hq
    rw [e]
    exact soft_eq hp hq
  refine ⟨he.eq_of_nhds, ?_⟩
  have d := tan_eq ((tj.pow 2).sub (tr.pow 2)) (tk.sub tq) he
  norm_num at d
  linear_combination d/2

lemma td {x : E} {g : E → ℝ} (v : E) (d : ContDiffAt ℝ 1 g x) :
    HasTan x v g (fderiv ℝ g x v) :=
  .of_diff (d.differentiableAt one_ne_zero)

/-- Error of the smoothed symbol in a shrinking collar, including
in a transport derivative. The crucial bounds on the defining
function `q` come from agreement at the wall. -/
lemma error {x v : Hy E} {δ : Hy ℝ} {b : Budget}
    {k n q j F G C : Hy (E → ℝ)} {f : Hy (E × ℝ → ℝ)}
    (hp : Ev (0 < δ)) (hd : δ ≺[b] 1) (hv : ‖v‖ ≲ 1)
    (H : ∀ t : Hy ℝ, t ≲ 1 → AllJetAt b 1 f (x,t))
    (h : Ev (∀ y t, f (y,-t) = f (y,t)))
    (jk : AllJetAt .base (δ^4) k x) (hk : Ev (0 < k x) ∧ k x ≐ δ^4)
    (jn : AllJetAt .base 1 n x)
    (dq : Ev (ContDiffAt ℝ 1 q x))
    (hq : q x ≲ δ^6) (hq' : fderiv ℝ q x v ≲ δ^3)
    (dj : Ev (ContDiffAt ℝ 1 j x))
    (ej : Ev (∀ y, j y = √(soft (k y) (n y ^ 2 - q y))))
    (dc : Ev (ContDiffAt ℝ 1 C x))
    (hc : C x ≲ 1 ∧ fderiv ℝ C x v ≲ (δ^3)⁻¹)
    (dF : Ev (ContDiffAt ℝ 1 F x))
    (e : Ev (G = fun y => F y + C y * (f (y,j y) - f (y,n y)))) :
    G x - F x ≺[b] 1 ∧ fderiv ℝ G x v - fderiv ℝ F x v ≺[b] 1 := by
  have dn := cd1 jn
  have sq : (j x)^2 - (n x)^2 ≲ δ^4 ∧
      j x * fderiv ℝ j x v - n x * fderiv ℝ n x v ≲ δ^3 := by
    have hq0 : Ev (q x < k x / 4) := by aprice [hk,hq,hp,hd]
    have t : Ev ((j x)^2 - (n x)^2 = k x - q x ∧
        j x * fderiv ℝ j x v - n x * fderiv ℝ n x v =
          (fderiv ℝ k x v - fderiv ℝ q x v)/2) := by
      filter_upwards [hk.1,hq0,ej, cd1 jk,dn,dq,dj] with i p q e a b c d
      exact soft_tan p q e (td v a) (td v b) (td v c) (td v d)
    hprice [t,hq,hq',hk,hd,jk.fderiv.val,hv]
  have hn : n x ≲ 1 := by aprice [jn.val]
  have hn' : fderiv ℝ n x v ≲ 1 := by hprice [jn.fderiv.val,hv]
  have hj : j x ≲ 1 := by aprice [sq.1,hn,hd]
  have hy : f (x,j x) - f (x,n x) ≲[b] δ^4 := by
    aprice [even_value H h hj hn,sq.1]
  constructor
  · have t : Ev (G x - F x = C x * (f (x,j x) - f (x,n x))) :=
      e.mono fun e => by rw [e]; exact add_sub_cancel_left ..
    aprice [t,hy,hc.1,hd]
  · have t : Ev (fderiv ℝ G x v - fderiv ℝ F x v =
        fderiv ℝ C x v * (f (x,j x) - f (x,n x)) +
          C x * (fderiv ℝ f (x,j x) (v,fderiv ℝ j x v) -
            fderiv ℝ f (x,n x) (v,fderiv ℝ n x v))) := by
      filter_upwards [e,dF,dc,dj,dn, cd1 (H _ hj), cd1 (H _ hn)] with i e p a b c b' c'
      rw [e]
      apply (sub_eq_iff_eq_add'.mpr _)
      exact ((td v p).add ((td v a).mul
        ((((HasTan.id x v).prod (td v b)).comp (td _ b')).sub
          (((HasTan.id x v).prod (td v c)).comp (td _ c'))))).eq
    aprice [t,hc,hy,sq,hp,hd,even_deriv (u := fderiv ℝ j x v) H h hj hn hv hn']

end

section
variable [LocalGeoAPI] (s : Hy Patch) {δ : Hy ℝ} {x ζ : Hy (V 4)}

lemma c_size (hx : Roomy x) (hz : Nice ζ) {v : Hy (PS 4)} (hv : ‖v‖ ≲ 1) :
    C δ s (x,ζ) ≲ 1 ∧ fderiv ℝ (C δ s) (x,ζ) v ≲ (δ^3)⁻¹ := by
  let z : Hy (PS 4 → ℝ) := fun y => ESU.z (s.pt y.1)
  have jz : AllJetAt .base 1 z (x,ζ) := zp_jet s hx hz
  have jc := cut_jet (z (x,ζ) / δ^3)
  have e : Ev (fderiv ℝ (C δ s) (x,ζ) v =
      fderiv ℝ cut (z (x,ζ)/δ^3) (fderiv ℝ z (x,ζ) v / δ^3)) := by
    filter_upwards [cd1 jz,cd1 jc] with i jz jc
    exact (((td v jz).div_const _).comp (td _ jc)).eq
  constructor
  · change cut (z (x,ζ) / δ^3) ≲ 1
    aprice [jc.val]
  · hprice [e,hv,jz.fderiv.val,jc.fderiv.val]

end

variable [Request] [Design] [Scene] [Pace] [Stage] [Span]
variable {F : Hy Weight} {r δ : Hy ℝ}

section
variable [Sparse] [StageCost] [LocalGeoAPI] [DispersionAPI] [SymbolAlg]
variable {b : Bool} {ζ : Hy (V 4)}

lemma patch_error (h : Seed F r) (hp : Ev (0 < δ)) (hd : δ ≺[faint] 1)
    {s : Hy Patch} {x : Hy (V 4)} (hx : Roomy x)
    (hz : Shore (splitMetric b (s.pt x)) ζ) :
    let v : Hy (PS 4) := wake (splitMetric b) s x ζ
    over s (fix δ F) (x,ζ) - over s F (x,ζ) ≺[faint] 1 ∧
      fderiv ℝ (over s (fix δ F)) (x,ζ) v -
        fderiv ℝ (over s F) (x,ζ) v ≺[faint] 1 := by
  intro v
  have hn := hz.nice
  by_cases large : Ev (δ^3/2 < |ESU.z (s.pt x)|)
  · have e : Ev (over s (fix δ F) =ᶠ[𝓝 (x,ζ)] over s F) := by
      filter_upwards [large,hp,cd1 (zp_jet s hx hn)] with i l p c
      filter_upwards [c.continuousAt.abs.eventually (lt_mem_nhds l)] with y l
      rw [over, fix, χ_zero p l.le, zero_mul, add_zero]; rfl
    have e' : Ev (over s (fix δ F) (x,ζ) - over s F (x,ζ) = 0 ∧
        fderiv ℝ (over s (fix δ F)) (x,ζ) v - fderiv ℝ (over s F) (x,ζ) v = 0) :=
      e.mono fun e => by rw [e.eq_of_nhds, e.fderiv_eq]; simp
    aprice [e']
  have q := q_small b s hx hz
  have hv := split_wake b hx hz
  obtain ⟨_,_,hc⟩ := looser faint hp hd
  unfold v
  exact error hp hd hv
    (fun _ ht => graph_jet s h hx hn ht) (.of_forall fun y t => even ..)
    (k_jet δ hx hn) (k_size hn x hp)
    (n_jet s hx hn) (cd1 (q_jet true s hx hn))
    (by aprice [q.1,large]) (by aprice [q.2,large])
    (cd1 (j_jet s hx hn hp hc)) (.of_forall fun _ => rfl)
    (cd1 (c_jet s hx hn hc)) (c_size s hx hn hv)
    (cd1 (h.jet s x ζ hx hn)) (.of_forall rfl)

lemma cone_error (h : Seed F r) (hp : Ev (0 < δ)) (hd : δ ≺[faint] 1)
    {p : Hy ESU} (hz : Shore (splitMetric b p) ζ) :
    fix δ F p ζ - F p ζ ≺[faint] 1 ∧
      ride (splitMetric b) (fix δ F) p ζ - ride (splitMetric b) F p ζ ≺[faint] 1 := by
  obtain ⟨s,x,hx,rfl⟩ := cover @p
  obtain ⟨e,d⟩ := patch_error h hp hd hx hz
  refine ⟨e, ?_⟩
  obtain ⟨_,h₁,h₂⟩ := looser faint hp hd
  have c := split_clean (p := s.pt x) b hz.spatial
  have j := cd1 (h.jet s x ζ hx hz.nice)
  have k := cd1 (fix_jet s h hx hz.nice hp (by aprice [hd]) h₁ h₂)
  have t : Ev (ride (splitMetric b) (fix δ F) (s.pt x) ζ - ride (splitMetric b) F (s.pt x) ζ =
      fderiv ℝ (over s (fix δ F)) (x,ζ) (wake (splitMetric b) s x ζ) -
        fderiv ℝ (over s F) (x,ζ) (wake (splitMetric b) s x ζ)) := by
    filter_upwards [c,j,k] with i c j k
    rw [(c.transport k).eq,(c.transport j).eq]
  aprice [t,d]

end

/-! ### Selection -/

lemma high (h : Seed F r) (p : Hy ESU) {ζ : Hy (V 4)} (hz : Nice ζ) :
    Ev (0 < F p ζ) ∧ 1 ≲[faint] F p ζ := by
  have e : Ev (r * ‖ζ‖ ≤ F p ζ) :=
    (h.high.and hz.neg).mono fun h => h.1 p ζ (nonzero h.2)
  aprice [e,h.pos,h.lower,hz.norm]

variable [Sparse] [StageCost] [LocalGeoAPI]

lemma walls (h : Seed F r) (δ : Hy ℝ) :
    Ev (∀ p, ESU.z p = 0 → shadow p (fix δ F p)) := by
  refine ev_forall.mpr fun p => ?_
  filter_upwards [a_ne true p,h.mirror,StageCost.metric_match,
      StageCost.metric_map] with i ha hm e g
  intro w
  have m := ESU.mirror_eq_self_iff.mpr w
  apply wall w ha
  · have k : splitMetric false (ESU.mirror p) =
        ESU.mirrorRot p * splitMetric true p * (ESU.mirrorRot p)ᵀ :=
      g .wall true p
    rw [m] at k
    exact Eq.trans (e [] (by decide) p w) k
  · simpa only [m] using hm p

variable [DispersionAPI] [SymbolAlg] [Timing]

lemma select (h : Seed F r) : ∃ δ : Hy ℝ,
    Ev (0 < δ ∧ δ ≤ 1) ∧ δ ≐[faint] 1 ∧
    Ev (∀ b p ζ, onSide b p → Sheet (splitMetric b p) ζ →
      F p ζ / 2 ≤ fix δ F p ζ ∧ (foldTime p.1 ∈ hearth →
        ride (splitMetric b) (fix δ F) p ζ ≤ iota / 4 * sigma * fix δ F p ζ)) := by
  let R : Hy (ℝ → Prop) := fun δ =>
    ∀ b p ζ, onSide b p → Sheet (splitMetric b p) ζ →
      F p ζ / 2 ≤ fix δ F p ζ ∧ (foldTime p.1 ∈ hearth →
        ride (splitMetric b) (fix δ F) p ζ ≤ iota / 4 * sigma * fix δ F p ζ)
  refine underspill R fun δ hp hd => ?_
  unfold R
  refine eventually_all.mpr fun b => ev_forall.mpr fun p => ev_forall.mpr fun ζ =>
    ev_imp.mpr fun side => ev_imp.mpr fun sheet => ?_
  have hz : Shore (splitMetric b p) ζ := ⟨split_close b p,sheet⟩
  obtain ⟨e,d⟩ := cone_error h hp hd hz
  have f := high h p hz.nice
  have small : Ev (-(F p ζ/2) ≤ fix δ F p ζ - F p ζ) := by aprice [e,f]
  have hf : Ev (F p ζ / 2 ≤ fix δ F p ζ) := by aprice [small]
  refine Ev.and hf (ev_imp.mpr fun lit => ?_)
  have dr : Ev (ride (splitMetric b) F p ζ ≤ iota / 10 * sigma * F p ζ) := by
    filter_upwards [side,sheet,lit,hz.keel,h.drift] with i s q l k d using d b p ζ s l k q
  have e' : Ev (ride (splitMetric b) (fix δ F) p ζ - ride (splitMetric b) F p ζ ≤
      iota / 40 * sigma * F p ζ) := by aprice [d,f,sigma_rate,iota_pos]
  filter_upwards [e',hf,dr,sigma_rate.1] with i e hf dr s
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hf
    (mul_nonneg (div_nonneg iota_pos.le (by norm_num)) s.le))
  linear_combination e + dr

lemma build (h : Seed F r) : ∃ G : Hy Weight, Base G := by
  obtain ⟨δ,hp,hd,k⟩ := select h
  refine ⟨fix δ F,
    fun s x ζ hx hz => fix_jet s h hx hz hp.left (by aprice [hp]) le_rfl hd,
    h.hom.mono fun hf => hom hf δ, walls h δ, ?_, ?_,
    k.mono fun k b p ζ side lit sheet => (k b p ζ side sheet).2 lit⟩
  · intro b p ζ side sheet
    have e : Ev (F p ζ / 2 ≤ fix δ F p ζ) := by
      filter_upwards [k,side,sheet] with i k s q using (k b p ζ s q).1
    have hz : Shore (splitMetric b p) ζ := ⟨split_close b p,sheet⟩
    aprice [e,high h p hz.nice]
  · intro p ζ pole hz
    have e : Ev (fix δ F p ζ = F p ζ) := by
      filter_upwards [hp,pole] with i hp pole
      rw [fix, χ_zero hp.1 (by aprice [hp,pole]), zero_mul, add_zero]
    aprice [e,high h p hz]

end Disk

/-- The wall-compatible base frequency exists. -/
public theorem base_exists [Request] [Design] [Scene] [Pace] [Stage] [Span]
    [Sparse] [StageCost] [LocalGeoAPI] [DispersionAPI] [SymbolAlg] [Timing]
    [GoodSpan] [Leak.Rays.Global] :
    ∃ F : Hy Weight, Base F := by
  obtain ⟨_,_,h⟩ := seed
  exact Disk.build h

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Hour
