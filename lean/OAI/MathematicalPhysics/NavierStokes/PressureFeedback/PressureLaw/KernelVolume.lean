module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Statement
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Families
public import OAI.Analysis.AsymptoticField.MovingDomain.LinearizedEuler
public import OAI.Analysis.AsymptoticField.Piola
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Param
public import OAI.Analysis.AsymptoticField.SpacetimeFrames
public import OAI.Analysis.AsymptoticField.VectorOps

/-!
# Volume calculus for moving charts

Paper III Part N. Compact sources, label integrals, Piola and integration
by parts in full and tangential form.
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.SpatialIntegral
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureLaw
open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

variable [Scale]

open Matrix Filter Function Topology

/-!
## Shots as charts
-/

namespace Shot.OK

variable {s : Shot} {Ω : Set AsymptoticVector3} (hs : s.OK Ω) {x : AsymptoticVector3}

include hs

theorem regF (ho : OpenRep Ω) : RegularOn (fun x => (s x).F) Ω :=
  (hs.regY.jacobianWithin_univ ho.isOpen).congr fun _ hx => (hs.jac _ hx).symm

theorem regDensity (ho : OpenRep Ω) : RegularOn s.density Ω :=
  (hs.regF ho).det

theorem density_pos (hx : x ∈ Ω) : 0 < s.density x :=
  (hs.spot x hx).det

theorem regReciprocal (ho : OpenRep Ω) : RegularOn (fun x => (s.density x)⁻¹) Ω :=
  (hs.regDensity ho).inv fun _ hx => (hs.density_pos hx).ne'

theorem regG : RegularOn (fun x => (s x).L.G) Ω :=
  hs.regL.fst.fst.adjugate.transpose

theorem regInvF (ho : OpenRep Ω) : RegularOn (fun x => (s x).F⁻¹) Ω :=
  (hs.regF ho).matInv fun _ hx => (hs.density_pos hx).ne'

theorem toIsChange (ho : OpenRep Ω) : IsChange Ω s.Y :=
  ⟨ho, hs.regY, hs.inj, fun x hx => by rw [hs.jac x hx]; exact (hs.density_pos hx).ne'⟩

theorem gradAt (hx : x ∈ Ω) (p) : MovingDomain.gradAt s.Y p x = s.grad p x := by
  unfold MovingDomain.gradAt Shot.grad
  rw [hs.jac x hx]

theorem jacAt (hx : x ∈ Ω) (v) : MovingDomain.jacAt s.Y v x = s.jac v x := by
  unfold MovingDomain.jacAt Shot.jac
  rw [hs.jac x hx]

/-- Flux identity: derivative component calculation. -/
theorem sdivAt (ho : OpenRep Ω) (hx : x ∈ Ω)
    {W : AsymptoticVector3 → AsymptoticMatrix3} (hW : RegularAt W x) :
    MovingDomain.sdivAt s.Y W x = s.div W x := by
  have hn := ho.isOpen.mem_nhds hx
  have hY := hs.regY.regAt hn
  have hm := (hs.regInvF ho).regAt hn
  have hd := (hs.regDensity ho).regAt hn
  have adj y (hy : y ∈ Ω) : (jacobianWithin univ s.Y y).adjugate = s.density y • (s y).F⁻¹ := by
    rw [hs.jac y hy]
    exact adj_of_det_ne (hs.density_pos hy).ne'
  funext i
  rw [MovingDomain.sdivAt, MovingDomain.divAt, hs.jacAt hx, Shot.jac, Shot.div, Pi.smul_apply,
    smul_eq_mul, eq_inv_mul_iff_mul_eq₀ (hs.density_pos hx).ne',
    trace_mul_comm, ← smul_eq_mul, ← trace_smul, ← smul_mul_assoc, ← adj x hx,
    ← cdiv_piola hY (hW.rowApply i), cdiv, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← (hd.smul ((hW.matMul hm.transpose).col j)).cdr.dirDerivWithin_apply,
    ← (hY.cjac.adjugate.mulVec (hW.rowApply i)).cdr.dirDerivWithin_apply]
  refine dirDerivWithin_congr_near (eventually_of_mem hn fun y hy => ?_) _
  rw [adj y hy, smul_mulVec, Pi.smul_apply, Pi.smul_apply]
  exact congrArg _ (dotProduct_comm ((s y).F⁻¹ j) _)

end Shot.OK

section

variable {P : Type} {P₀ : ℕ → Type} [Model P P₀]
    [NormedAddCommGroup P] [NormedSpace 𝓡 P]
variable {U : Set P} {Ω : Set AsymptoticVector3} {s : P → Shot} {p : P × AsymptoticVector3}

namespace Kernel

/-- Position on scene. -/
abbrev yOf (s : P → Shot) (p : P × AsymptoticVector3) := (s p.1).Y p.2

abbrev fOf (s : P → Shot) (p : P × AsymptoticVector3) := (s p.1 p.2).F

abbrev lOf (s : P → Shot) (p : P × AsymptoticVector3) := (s p.1 p.2).L

abbrev dOf (s : P → Shot) (p : P × AsymptoticVector3) := (s p.1).density p.2

end Kernel

namespace Scene
open Kernel

variable (hs : Scene U Ω s)
include hs

theorem spot (hp : p ∈ U ×ˢ Ω) : (s p.1 p.2).OK :=
  (hs.shot_ok _ hp.1).spot _ hp.2

theorem frame (hp : p ∈ U ×ˢ Ω) : MovingDomain.frame (yOf s) p = fOf s p :=
  (hs.shot_ok _ hp.1).jac _ hp.2

theorem travel : MovingDomain.Travel (U ×ˢ Ω) (yOf s) where
  op := hs.op.prod hs.openΩ
  reg := hs.regY
  inj _ _ hx _ hy := (hs.shot_ok _ hx.1).inj hx.2 hy.2
  det _ hp := by rw [hs.frame hp]; exact (hs.spot hp).det.ne'

end Scene
end

namespace Vie.OK

variable {g : Vie} {b : Board} (hg : g.OK b) {p : Event}

include hg

theorem shot {t} (ht : t ∈ b.U) : (g.shot t).OK b.Ω where
  regY := (hg.regY.freeze t).mono fun _ hx => ⟨ht, hx⟩
  regA := (hg.regA.freeze t).mono fun _ hx => ⟨ht, hx⟩
  regL := (hg.regL.freeze t).mono fun _ hx => ⟨ht, hx⟩
  spot _ hx := hg.spot _ ⟨ht, hx⟩
  inj := hg.inj _ ht
  jac x hx := hg.jac (t, x) ⟨ht, hx⟩

theorem asScene (hb : b.OK) : Scene b.U b.Ω g.shot :=
  ⟨hb.openU, hb.openΩ, fun _ ht => hg.shot ht, hg.regY, hg.regL⟩

theorem frameY (hp : p ∈ b.dom) : MovingDomain.frame g.Y p = g.F p :=
  hg.jac _ hp

theorem toTravel (hb : b.OK) : MovingDomain.Travel b.dom g.Y :=
  (hg.asScene hb).travel

theorem gradY (hp : p ∈ b.dom) (f) : MovingDomain.gradY g.Y f p = g.grad f p :=
  (hg.shot hp.1).gradAt hp.2 (slice f p.1)

theorem jacY (hp : p ∈ b.dom) (v) : MovingDomain.jacY g.Y v p = g.jac v p :=
  (hg.shot hp.1).jacAt hp.2 (slice v p.1)

theorem sdivY (hb : b.OK) (hp : p ∈ b.dom) {W : FieldOn AsymptoticMatrix3} (hW : RegularAt W p) :
    MovingDomain.sdivY g.Y W p = g.div W p :=
  (hg.shot hp.1).sdivAt hb.openΩ hp.2 hW.freeze

theorem strainY (hb : b.OK) (hp : p ∈ b.dom) : MovingDomain.strainY g.Y p = g.A p := by
  have hn := (hg.toTravel hb).op.isOpen.mem_nhds hp
  have he : MovingDomain.dot (MovingDomain.frame g.Y) p = dot g.F p :=
    MovingDomain.dot_congr (eventually_of_mem hn fun _ hq => hg.frameY hq)
  rw [MovingDomain.strainY, MovingDomain.jacY, ← MovingDomain.dot_frame
    (hg.regY.regAt hn), he, hg.frameY hp,
    hg.slope _ hp, mul_assoc, mul_nonsing_inv, mul_one]
  exact isUnit_iff_ne_zero.mpr (hg.spot _ hp).det.ne'

end Vie.OK

/-!
## Tangential stresses

For a stress annihilating the normal:
* the third flux vanishes;
* the other two may use vacuum deformation instead of actual deformation,
  apart from the density;
* row divergence and pairing against velocity gradient may thus both
  use only horizontal differentiations (`Shot.divT`, `Shot.watch`).
-/

theorem Lamp.OK.G_col_two {l : Lamp} (h : l.OK) : l.G.col 2 = l.N :=
  (adjugate_eq_cross l.V 2).trans h.cross.symm

theorem Lamp.OK.kill_flux {l : Lamp} (h : l.OK) {W : AsymptoticMatrix3} (hw : W *ᵥ l.N = 0) :
    (W * l.G).col 2 = 0 := by
  change W *ᵥ l.G.col 2 = 0
  rw [h.G_col_two, hw]

theorem Spot.OK.killed {s : Spot} (h : s.OK) {W : AsymptoticMatrix3} (hw : W *ᵥ s.L.N = 0) :
    W * (s.F⁻¹)ᵀ = W * s.L.G := by
  let A := (W * s.L.G)ᵀ
  have hh (i) : Horizontal (A.col i) := congrFun (h.lamp.kill_flux hw) i
  have he : s.L.V * A = s.F * A := by
    ext j i
    exact congrFun (h.horiz _ (hh i)) j
  dsimp only [A] at he
  apply transpose_injective
  rw [transpose_mul, transpose_transpose]
  calc
    _ = s.F⁻¹ * (s.L.V * (W * s.L.G)ᵀ) := by
      rw [transpose_mul, Lamp.G, transpose_transpose, ← mul_assoc s.L.V,
        mul_adj_cancel h.lamp.det, one_mul]
    _ = _ := by rw [he, ← mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det.ne'), one_mul]

namespace Shot

variable {s : Shot} {Ω : Set AsymptoticVector3}
  {W : AsymptoticVector3 → AsymptoticMatrix3} {x : AsymptoticVector3}

/-- Full transmission tests. -/
theorem contract_jac (s : Shot) (W : AsymptoticMatrix3)
    (z : AsymptoticVector3 → AsymptoticVector3) (x : AsymptoticVector3) :
    contract W (s.jac z x) =
      ∑ i, (W * ((s x).F⁻¹)ᵀ).col i ⬝ᵥ dirDerivWithin univ (asymptoticUnitVec i) z x := by
  rw [contract, jac, ← mul_assoc, trace_mul_cycle,
    ← transpose_transpose ((s x).F⁻¹), ← transpose_mul]
  rfl

theorem OK.watch (hs : s.OK Ω) (hx : x ∈ Ω) (hw : W x *ᵥ (s x).L.N = 0) (z) :
    s.watch W z x = contract (W x) (s.jac z x) := by
  rw [contract_jac]
  simp only [(hs.spot x hx).killed hw, Fin.sum_univ_three,
    (hs.spot x hx).lamp.kill_flux hw, zero_dotProduct, add_zero]
  rfl

theorem OK.div_eq_divT_of_eventually (hs : s.OK Ω) (ho : OpenRep Ω) (hx : x ∈ Ω)
    (hw : ∀ᶠ y in 𝓝 x, W y *ᵥ (s y).L.N = 0) :
    s.div W x = s.divT W x := by
  rw [div]
  let flux i y := s.density y • (W y * (s y).L.G).col i
  have hn := ho.isOpen.mem_nhds hx
  have hz : dirDerivWithin univ (asymptoticUnitVec 2) (flux 2) x = 0 := by
    rw [dirDerivWithin_congr_near (g := fun _ => 0) _, dirDerivWithin_const]
    filter_upwards [hn, hw] with y hy hwy
    dsimp only [flux]
    rw [(hs.spot y hy).lamp.kill_flux hwy, smul_zero]
  calc
    _ = (s.density x)⁻¹ • ∑ i, dirDerivWithin univ (asymptoticUnitVec i) (flux i) x := by
      refine congrArg _ (Finset.sum_congr rfl fun i _ => dirDerivWithin_congr_near ?_ _)
      filter_upwards [hn, hw] with y hy hwy
      dsimp only [flux]
      rw [(hs.spot y hy).killed hwy]
    _ = _ := by rw [Fin.sum_univ_three, hz, add_zero]; rfl

theorem OK.div_eq_divT (hs : s.OK Ω) (ho : OpenRep Ω)
    (hw : ∀ x ∈ Ω, W x *ᵥ (s x).L.N = 0) : EqOn (s.div W) (s.divT W) Ω :=
  fun _ hx => hs.div_eq_divT_of_eventually ho hx (eventually_of_mem (ho.isOpen.mem_nhds hx) hw)

end Shot

/-!
## Compact support toolkit
-/

section

variable {Ω K : Set AsymptoticVector3} {E F : Type}

namespace Tucked

variable [Zero E] [Zero F] {f : AsymptoticVector3 → E} {g : AsymptoticVector3 → F}

theorem zero : Tucked Ω (fun _ => (0 : E)) :=
  ⟨_, kSet_empty, empty_subset _, .zero⟩

theorem map (hf : Tucked Ω f) (h : ∀ x ∈ Ω, f x = 0 → g x = 0) :
    Tucked Ω g := by
  obtain ⟨_, hk, hs, hi⟩ := hf
  exact ⟨_, hk, hs, .of_zero fun x hx hn => h x hx (hi.zero_at hx hn)⟩

end Tucked

theorem Inside.support_subset [Zero E] {f : AsymptoticVector3 → E} (hi : Inside Ω K f) :
    Ω ∩ support f ⊆ K :=
  fun x hx => hi x hx.1 hx.2

theorem Inside.support_indicator [Zero E] {f : AsymptoticVector3 → E} (hi : Inside Ω K f) :
    support (Ω.indicator f) ⊆ K := by
  rw [Set.support_indicator]
  exact hi.support_subset

variable {E₀ F₀ : ℕ → Type}
  [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  [Model F F₀] [NormedAddCommGroup F] [NormedSpace 𝓡 F]
  {f g : AsymptoticVector3 → E} {k : AsymptoticVector3 → F}

namespace Source

theorem map (hf : Source Ω f) (hr : RegularOn k Ω) (h : ∀ x ∈ Ω, f x = 0 → k x = 0) :
    Source Ω k := ⟨hr, hf.tucked.map h⟩

theorem congr (hf : Source Ω f) (h : EqOn g f Ω) : Source Ω g :=
  hf.map (hf.reg.congr h) fun _ hx hz => (h hx).trans hz

theorem zero : Source Ω (fun _ => (0 : E)) :=
  ⟨.const _, .zero⟩

theorem deriv (hf : Source Ω f) (ho : OpenRep Ω) (v) : Source Ω (dirDerivWithin univ v f) := by
  obtain ⟨_, hk, hs, hi⟩ := hf.tucked
  exact ⟨hf.reg.cds_univ ho.isOpen [v], _, hk, hs, hi.cd ho.isOpen hk.isClosed v⟩

theorem dirDerivWithin_indicator (hf : Source Ω f) (ho : OpenRep Ω) (v) :
    dirDerivWithin univ v (Ω.indicator f) = Ω.indicator (dirDerivWithin univ v f) := by
  funext x
  by_cases hx : x ∈ Ω
  · rw [indicator_of_mem hx]
    exact dirDerivWithin_congr_near (eventually_of_mem (ho.isOpen.mem_nhds hx)
      fun _ hy => indicator_of_mem hy _) _
  · obtain ⟨K, hk, hs, hi⟩ := hf.tucked
    rw [indicator_of_notMem hx, dirDerivWithin_congr_near (g := fun _ => 0) _, dirDerivWithin_const]
    have hx' : x ∈ Kᶜ := fun hkx => hx (hs hkx)
    filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hx'] with y hy
    exact Classical.byContradiction fun hn => hy (hi.support_indicator hn)

variable [ModelVectorSpace E E₀]

theorem add (hf : Source Ω f) (hg : Source Ω g) : Source Ω (fun x => f x + g x) := by
  obtain ⟨_, hk, hs, hi⟩ := hf.tucked
  obtain ⟨_, hl, ht, hj⟩ := hg.tucked
  exact ⟨hf.reg.add hg.reg, _, hk.union hl, union_subset hs ht,
    (hi.mono subset_union_left).add (hj.mono subset_union_right)⟩

theorem neg (hf : Source Ω f) : Source Ω (fun x => -f x) :=
  hf.map hf.reg.neg fun _ _ hx => by rw [hx, neg_zero]

theorem sub (hf : Source Ω f) (hg : Source Ω g) : Source Ω (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

variable {r : AsymptoticVector3 → 𝓡}

theorem smul_right (hr : Source Ω r) (hf : RegularOn f Ω) : Source Ω (fun x => r x • f x) :=
  hr.map (hr.reg.smul hf) fun _ _ hx => by rw [hx, zero_smul]

theorem smul_left (hf : Source Ω f) (hr : RegularOn r Ω) : Source Ω (fun x => r x • f x) :=
  hf.map (hr.smul hf.reg) fun _ _ hx => by rw [hx, smul_zero]

theorem dot_right {u v : AsymptoticVector3 → AsymptoticVector3}
    (hu : Source Ω u) (hv : RegularOn v Ω) :
    Source Ω (fun x => u x ⬝ᵥ v x) :=
  hu.map (hu.reg.dot hv) fun _ _ hx => by rw [hx, zero_dotProduct]

theorem dot_left {u v : AsymptoticVector3 → AsymptoticVector3}
    (hv : Source Ω v) (hu : RegularOn u Ω) :
    Source Ω (fun x => u x ⬝ᵥ v x) :=
  hv.map (hu.dot hv.reg) fun _ _ hx => by rw [hx, dotProduct_zero]

theorem sum {ι : Type*} {s : Finset ι} {a : ι → AsymptoticVector3 → E}
    (h : ∀ i ∈ s, Source Ω (a i)) : Source Ω (fun x => ∑ i ∈ s, a i x) := by
  simpa only [← Finset.sum_apply] using
    Finset.sum_induction a (Source Ω) (fun _ _ u v => u.add v) zero h

theorem space (hf : Source Ω f) (ho : OpenRep Ω) : Spaceable (Ω.indicator f) := by
  obtain ⟨_, hk, hs, hi⟩ := hf.tucked
  exact IsChange.spaceable_of_support ho hk hs
    (hf.reg.ni.congr fun _ hx => indicator_of_mem hx _) hi.support_indicator

theorem indicator (hf : Source Ω f) (ho : OpenRep Ω) : Regular (Ω.indicator f) := by
  obtain ⟨_, hk, hs, hi⟩ := hf.tucked
  exact IsChange.regular_of_support ho hk hs
    (hf.reg.congr fun _ hx => indicator_of_mem hx _) hi.support_indicator

theorem integral_dirDerivWithin (hf : Source Ω f) (ho : OpenRep Ω) (v) :
    spaceIntegral (Ω.indicator (dirDerivWithin univ v f)) = 0 := by
  rw [← hf.dirDerivWithin_indicator ho]
  exact spaceIntegral_dirDerivWithin (hf.indicator ho) (hf.space ho).supp v

theorem put {Y : AsymptoticVector3 → AsymptoticVector3} (hf : Source Ω f) (h : IsChange Ω Y) :
    Regular (MovingDomain.put Ω Y f) ∧ Spaceable (MovingDomain.put Ω Y f) := by
  obtain ⟨_, hk, hs, hi⟩ := hf.tucked
  exact ⟨h.regular_chartPush hk hs hf.reg hi.support_subset,
    h.spaceable_chartPush hk hs hf.reg.ni hi.support_subset⟩

end Source

theorem LinearDomain.source [ModelVectorSpace E E₀] : LinearDomain (Source Ω (E := E)) :=
  ⟨Source.zero, fun h => h.add, fun h a => h.smul_left (.const a)⟩

end

/-!
## Label integrals and physical integrals
-/

section

variable {s : Shot} {Ω : Set AsymptoticVector3}
variable {E F : Type} {E₀ F₀ : ℕ → Type}
  [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  [Model F F₀] [NormedAddCommGroup F] [NormedSpace 𝓡 F]
  {f g : AsymptoticVector3 → E}

/-- Label volume integral. -/
def labelIntegral (Ω : Set AsymptoticVector3) (f : AsymptoticVector3 → E) : E :=
  spaceIntegral (Ω.indicator f)

theorem labelIntegral_congr (h : EqOn f g Ω) : labelIntegral Ω f = labelIntegral Ω g :=
  congrArg spaceIntegral (indicator_congr h)

theorem Shot.vol_congr (s : Shot) (h : EqOn f g Ω) : s.vol Ω f = s.vol Ω g :=
  labelIntegral_congr fun _ hx => congrArg _ (h hx)

variable [ModelVectorSpace E E₀] [ModelVectorSpace F F₀]

@[simp] theorem labelIntegral_zero : labelIntegral Ω (fun _ => (0 : E)) = 0 := by
  rw [labelIntegral, indicator_zero, spaceIntegral_zero]

@[simp] theorem Shot.vol_zero (s : Shot) (Ω) : s.vol Ω (fun _ => (0 : E)) = 0 := by
  change labelIntegral Ω (fun x => s.density x • (0 : E)) = _
  simp

theorem labelIntegral_add (ho : OpenRep Ω) (hf : Source Ω f) (hg : Source Ω g) :
    labelIntegral Ω (fun x => f x + g x) = labelIntegral Ω f + labelIntegral Ω g := by
  rw [labelIntegral, indicator_add]
  exact spaceIntegral_add (hf.space ho) (hg.space ho)

theorem labelIntegral_sum (ho : OpenRep Ω) {ι : Type*} {b : Finset ι} {a : ι → AsymptoticVector3 → E}
    (h : ∀ i ∈ b, Source Ω (a i)) :
    labelIntegral Ω (fun x => ∑ i ∈ b, a i x) = ∑ i ∈ b, labelIntegral Ω (a i) := by
  simpa only [labelIntegral, ← Finset.sum_apply, Finset.indicator_sum] using
    spaceIntegral_sum (s := b) fun i hi => (h i hi).space ho

theorem norm_labelIntegral_le (ho : OpenRep Ω) (hf : Source Ω f)
    {P B : ℝ} (hP : 0 ≤ P) (hB : 0 ≤ B)
    (hs : ∀ x ∈ Ω, f x ≠ 0 → ‖x‖ ≤ P)
    (h : ∀ x ∈ Ω, ‖f x‖ ≤ B) :
    ‖labelIntegral Ω f‖ ≤ P ^ 3 * B := by
  refine norm_spaceIntegral_le (hf.space ho).ni hP ?_ ?_
  · intro x hx
    by_cases he : x ∈ Ω
    · rw [indicator_of_mem he]
      exact Classical.byContradiction fun hn => hx.not_ge (hs x he hn)
    · exact indicator_of_notMem he _
  intro x
  by_cases he : x ∈ Ω
  · rw [indicator_of_mem he]
    exact h x he
  · rwa [indicator_of_notMem he, norm_zero]

namespace Shot.OK

variable (hs : s.OK Ω) (ho : OpenRep Ω)
include hs ho

theorem weight (hf : Source Ω f) : Source Ω (fun x => s.density x • f x) :=
  hf.smul_left (hs.regDensity ho)

theorem weighted (hf : Source Ω f) : Spaceable (Ω.indicator (fun x => s.density x • f x)) :=
  (hs.weight ho hf).space ho

theorem vol_add (hf : Source Ω f) (hg : Source Ω g) :
    s.vol Ω (fun x => f x + g x) = s.vol Ω f + s.vol Ω g := by
  simp only [Shot.vol, smul_add]
  exact labelIntegral_add ho (hs.weight ho hf) (hs.weight ho hg)

theorem vol_neg (hf : Source Ω f) : s.vol Ω (fun x => -f x) = -s.vol Ω f := by
  rw [eq_neg_iff_add_eq_zero, ← hs.vol_add ho hf.neg hf]
  simp

theorem vol_sub (hf : Source Ω f) (hg : Source Ω g) :
    s.vol Ω (fun x => f x - g x) = s.vol Ω f - s.vol Ω g := by
  simp only [sub_eq_add_neg, hs.vol_add ho hf hg.neg, hs.vol_neg ho hg]

theorem vol_sum {ι : Type*} {b : Finset ι} {a : ι → AsymptoticVector3 → E}
    (h : ∀ i ∈ b, Source Ω (a i)) :
    s.vol Ω (fun x => ∑ i ∈ b, a i x) = ∑ i ∈ b, s.vol Ω (a i) := by
  simp only [Shot.vol, Finset.smul_sum]
  exact labelIntegral_sum ho (fun i hi => hs.weight ho (h i hi))

theorem vol_map (hf : Source Ω f) {L : E →L[𝓡] F} (hL : NearlyInternal L) :
    s.vol Ω (fun x => L (f x)) = L (s.vol Ω f) := by
  unfold Shot.vol
  rw [← spaceIntegral_map (hs.weighted ho hf) hL]
  refine congrArg _ (funext fun x => ?_)
  rw [map_indicator]
  exact congrArg (fun g => Ω.indicator g x) (funext fun y => (map_smul _ _ _).symm)

theorem vol_clm [FiniteDimensional 𝓡 E] (hf : Source Ω f) (L : E →L[𝓡] F) :
    s.vol Ω (fun x => L (f x)) = L (s.vol Ω f) :=
  hs.vol_map ho hf (NearlyInternalOn.id.clm L)

theorem vol_smul (hf : Source Ω f) (c : 𝓡) :
    s.vol Ω (fun x => c • f x) = c • s.vol Ω f :=
  hs.vol_map ho hf (L := c • ContinuousLinearMap.id 𝓡 E)
    ((NearlyInternalOn.const c).smul NearlyInternalOn.id)

/-- Shot volume as actual integral after pushforward. -/
theorem spaceIntegral_push (hf : Source Ω f) :
    spaceIntegral (s.push Ω f) = s.vol Ω f := by
  obtain ⟨_, hk, hkΩ, hi⟩ := hf.tucked
  unfold Shot.push Shot.vol
  rw [(hs.toIsChange ho).spaceIntegral_chartPush hk hkΩ hf.reg.ni hi.support_subset]
  refine congrArg _ (indicator_congr fun x hx => ?_)
  rw [hs.jac x hx, abs_of_pos (hs.spot x hx).det]
  rfl

theorem space_push (hf : Source Ω f) : Spaceable (s.push Ω f) :=
  (hf.put (hs.toIsChange ho)).2

theorem regular_push (hf : Source Ω f) : Regular (s.push Ω f) :=
  (hf.put (hs.toIsChange ho)).1

end Shot.OK

end

/-!
## Flux integration by parts
-/

namespace Shot.OK

variable {s : Shot} {Ω : Set AsymptoticVector3}
  {W : AsymptoticVector3 → AsymptoticMatrix3} {z : AsymptoticVector3 → AsymptoticVector3}
variable (hs : s.OK Ω) (ho : OpenRep Ω)

include hs ho

/-- Abstract flux package. -/
structure Adj (s : Shot) (Ω : Set AsymptoticVector3) (d : AsymptoticVector3 → AsymptoticVector3)
    (w : (AsymptoticVector3 → AsymptoticVector3) → AsymptoticVector3 → 𝓡) : Prop where
  src : Source Ω d
  test : ∀ {z}, RegularOn z Ω → Source Ω (w z)
  ibp : ∀ {z}, RegularOn z Ω → s.vol Ω (w z) = -s.vol Ω (fun x => d x ⬝ᵥ z x)

private theorem flux_adj (I : Finset (Fin 3)) {u : Fin 3 → AsymptoticVector3 → AsymptoticVector3}
    (hu : ∀ i, Source Ω (u i)) :
    let flux i y := s.density y • u i y
    let d x := (s.density x)⁻¹ • ∑ i ∈ I, dirDerivWithin univ (asymptoticUnitVec i) (flux i) x
    let w (z : AsymptoticVector3 → AsymptoticVector3) x := ∑ i ∈
      I, u i x ⬝ᵥ dirDerivWithin univ (asymptoticUnitVec i) z x
    Adj s Ω d w := by
  intro flux d w
  have hf i : Source Ω (flux i) := hs.weight ho (hu i)
  have hd : Source Ω d :=
    (Source.sum fun i _ => (hf i).deriv ho _).smul_left (hs.regReciprocal ho)
  have hw {z} (hz : RegularOn z Ω) : Source Ω (w z) :=
    Source.sum fun i _ => (hu i).dot_right (hz.cds_univ ho.isOpen [_])
  refine ⟨hd, hw, fun {z} hz => ?_⟩
  let p i y := flux i y ⬝ᵥ z y
  have hp i : Source Ω (p i) := (hf i).dot_right hz
  rw [eq_neg_iff_add_eq_zero, add_comm, ← hs.vol_add ho (hd.dot_right hz) (hw hz)]
  calc
    _ = labelIntegral Ω (fun x => ∑ i ∈ I, dirDerivWithin univ (asymptoticUnitVec i) (p i) x) := by
      refine labelIntegral_congr fun x hx => ?_
      dsimp only [d, w, p]
      rw [smul_add, smul_dotProduct, smul_inv_smul₀ (hs.density_pos hx).ne',
        sum_dotProduct, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hn := ho.isOpen.mem_nhds hx
      rw [((hf i).reg.regAt hn).dirDerivWithin_dotProduct (hz.regAt hn), ← smul_dotProduct]
    _ = 0 := by
      rw [labelIntegral_sum ho fun i _ => (hp i).deriv ho _]
      exact Finset.sum_eq_zero fun i _ => (hp i).integral_dirDerivWithin ho _

omit hs ho in
private theorem flux_src (hW : Source Ω W)
    {A : AsymptoticVector3 → AsymptoticMatrix3} (ha : RegularOn A Ω)
    (i : Fin 3) : Source Ω (fun x => (W x * A x).col i) :=
  hW.map ((hW.reg.matMul ha).col i) fun _ _ hx => by rw [hx, zero_mul]; rfl

theorem div_adj (hW : Source Ω W) :
    Adj s Ω (s.div W) (fun z x => contract (W x) (s.jac z x)) := by
  simp only [contract_jac]
  exact hs.flux_adj ho _ (flux_src hW (hs.regInvF ho).transpose)

/-- Restricted IBP, even without tangency. -/
theorem watch_adj (hW : Source Ω W) :
    Adj s Ω (s.divT W) (s.watch W) := by
  have h := hs.flux_adj ho {0, 1} (flux_src hW hs.regG)
  simp only [Finset.sum_pair (show (0 : Fin 3) ≠ 1 by decide)] at h
  exact h

theorem div_ibp (hW : Source Ω W) (hz : RegularOn z Ω) :
    s.vol Ω (fun x => s.div W x ⬝ᵥ z x) =
      -s.vol Ω (fun x => contract (W x) (s.jac z x)) := by
  rw [(hs.div_adj ho hW).ibp hz, neg_neg]

theorem watch_ibp (hW : Source Ω W) (hz : RegularOn z Ω) :
    s.vol Ω (s.watch W z) = -s.vol Ω (fun x => s.divT W x ⬝ᵥ z x) :=
  (hs.watch_adj ho hW).ibp hz

end Shot.OK

end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
