module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerPotential.Definition
public import OAI.Analysis.AsymptoticField.VectorOps
public import OAI.Analysis.AsymptoticField.ElemJet
public import OAI.Analysis.AsymptoticField.Tropical.NormRules
public import OAI.Analysis.AsymptoticField.Param
public import OAI.Analysis.AsymptoticField.Chain
public import OAI.Analysis.AsymptoticField.Length
public import OAI.Analysis.AsymptoticField.PlanarIsometry.Basic
import OAI.LinearAlgebra.CrossProduct.Adjugate
import OAI.Analysis.AsymptoticField.CIWidth
import OAI.Analysis.AsymptoticField.Tropical.DiffRules.Diff
import Mathlib.LinearAlgebra.Matrix.DotProduct


open OAI.Analysis.AsymptoticField.PlanarIsometry OAI.Analysis.AsymptoticField.Tropical
open OAI.LinearAlgebra.CrossProduct
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.LayerPotential
open Analysis.AsymptoticField Set
open scoped Matrix Topology FastCol

variable [Scale]

/-! ## Kernels

Includes a frame-independent trace-free identity for the Hessian (used
in the integration by parts for velocity). -/

section Kernels
variable {x y : AsymptoticVector3}

attribute [local trop_rule] norm_clen norm_clen_sub_le

@[trop_rule] lemma norm_P (x : AsymptoticVector3) : ‖P x‖ = ‖x‖⁻¹ := by
  simp [P, norm_clen]

open scoped DiffRules in
lemma colForce_sub (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖colForce x - colForce y‖ ≤ ‖x - y‖ / (min ‖x‖ ‖y‖) ^ 3 := by
  simp only [colForce, pow_succ, pow_zero, one_mul]
  trop [norm_pos_iff.mpr hx, norm_pos_iff.mpr hy]

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] {w v : X} {S D : Set X}
variable {f : X → AsymptoticVector3} {df : AsymptoticVector3} {A : ℝ}

@[fun_prop] lemma reg_P (hf : RegularOn f S) (hn : ∀ w ∈ S, f w ≠ 0) :
    RegularOn (fun w => P (f w)) S :=
  ((hf.clen hn).inv fun w hw => (clen_pos.mpr (hn w hw)).ne').neg

@[jet_rule] lemma jet_P (hf : JetBound D f w A) (hn : f w ≠ 0) (hA : A ≤ ‖f w‖) :
    JetBound D (fun w => P (f w)) w ‖f w‖⁻¹ :=
  (((hf.mono hA).clen hn le_rfl).inv (clen_pos.mpr hn).ne' (norm_clen _).ge).neg

@[jet_rule] lemma cd_P (hf : HasRegularDerivAlongAt w v f df) (hn : f w ≠ 0) :
    HasRegularDerivAlongAt w v (fun w => P (f w)) (colForce (f w) ⬝ᵥ df) := by
  refine ((hf.clen hn).inv (clen_pos.mpr hn).ne').neg.of_eq ?_
  rw [colForce, smul_dotProduct, smul_eq_mul]
  field_simp [(clen_pos.mpr hn).ne']

/-- Hessian of the potential kernel. -/
def H (x v : AsymptoticVector3) : AsymptoticVector3 :=
  -(colHessian x *ᵥ v)

-- Package output as `H`, so we can apply the above notation also with jet tactics.
lemma cd_colForce (hf : HasRegularDerivAlongAt w v f df) (hn : f w ≠ 0) :
    HasRegularDerivAlongAt w v (fun w => colForce (f w)) (H (f w) df) :=
  hf.colForce hn

end

lemma H_symm (x a b : AsymptoticVector3) : H x a ⬝ᵥ b = H x b ⬝ᵥ a := by
  simp only [H, neg_dotProduct]
  rw [dotProduct_comm _ b, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, symm_colHessian]

lemma H_neg (x a : AsymptoticVector3) : H x (-a) = -H x a := by simp [H, Matrix.mulVec_neg]

/-- Trace-free identity without orthonormal frames. -/
lemma H_cyclic (x a b c : AsymptoticVector3) :
    H x a ⬝ᵥ b ⨯₃ c + H x b ⬝ᵥ c ⨯₃ a + H x c ⬝ᵥ a ⨯₃ b = 0 := by
  unfold H
  rw [neg_dotProduct, neg_dotProduct, neg_dotProduct, ← neg_add, ← neg_add,
    CrossMatrix.triple_trace, trace_colHessian, zero_mul, neg_zero]

lemma cross_H_cyclic (x a b c v : AsymptoticVector3) :
    H x a ⨯₃ v ⬝ᵥ b ⨯₃ c + H x b ⨯₃ v ⬝ᵥ c ⨯₃ a + H x c ⨯₃ v ⬝ᵥ a ⨯₃ b = 0 := by
  simp only [cross_dot_cross]
  rw [H_symm x a b, H_symm x b c, H_symm x c a]
  ring

end Kernels

attribute [local jet_rule] cd_colForce

/-! ## Rectangle integrals

We use globally regular integrands. Periodic translation, jets, and in
particular the logarithmic center estimate for near-singular integrals.
-/

section

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
variable {a b L : Coord} {f g : Coord → Y} {A : ℝ}

lemma inner_ni (hf : NearlyInternal f) {c d : 𝓡} {S : Set 𝓡} :
    NearlyInternalOn (fun x => intervalIntegral c d (fun y => f (x, y))) S :=
  NearlyInternalOn.intervalIntegral_const (F := fun x y => f (x, y)) (hf.mono (subset_univ _))

omit [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀] in
lemma slice_ni (hf : NearlyInternal f) (x : 𝓡) {S : Set 𝓡} : NearlyInternalOn (fun y => f (x, y)) S :=
  hf.after ((NearlyInternalOn.const x).prod .id)

lemma box_center (hf : NearlyInternal f) (h : ∀ z ∈ boxSet a b, ‖z.1‖ * ‖z.2‖ * ‖f z‖ ≤ A) :
    ‖box a b f‖ ≤ A := by
  let : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  refine norm_intervalIntegral_le_of_center (inner_ni hf) 0 fun x hx => ?_
  rw [sub_zero, ← norm_smul, ← intervalIntegral_smul (slice_ni hf x)]
  refine norm_intervalIntegral_le_of_center
    ((NearlyInternalOn.const x).smul (slice_ni hf x)) 0 fun y hy => ?_
  rw [sub_zero, norm_smul, ← mul_assoc, mul_comm ‖y‖]
  exact h (x, y) ⟨hx, hy⟩

section
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
variable [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
variable [FiniteDimensional 𝓡 E] {S : Set E} {F : E → Coord → Y}

private lemma inner_reg (hf : RegularOn (fun p : E × Coord => F p.1 p.2) (S ×ˢ univ)) (hs : IsOpen S)
    {c d : 𝓡} {T : Set 𝓡} :
    RegularOn (fun p => intervalIntegral c d (fun y => F p.1 (p.2, y))) (S ×ˢ T) := by
  suffices RegularOn (fun p => intervalIntegral c d (fun y => F p.1 (p.2, y))) (S ×ˢ univ) from
    this.mono (prod_mono_right (subset_univ _))
  exact RegularOn.intervalIntegral_const_open (f := fun (p : E × 𝓡) y => F p.1 (p.2, y))
    (hf.comp (.prod (.fst (.fst .id)) (.prod (.snd (.fst .id)) (.snd .id)))
      (fun _ hx => ⟨hx.1.1, trivial⟩)) (hs.prod isOpen_univ)

lemma box_reg (hf : RegularOn (fun p : E × Coord => F p.1 p.2) (S ×ˢ univ)) (hs : IsOpen S) :
    RegularOn (fun w => box a b (F w)) S :=
  RegularOn.intervalIntegral_const_open
    (f := fun w x => intervalIntegral a.2 b.2 (fun y => F w (x, y))) (inner_reg hf hs) hs

lemma box_cds (hf : RegularOn (fun p : E × Coord => F p.1 p.2) (S ×ˢ univ)) (hs : IsOpen S)
    {w : E} (hw : w ∈ S) (vs : List E) :
    cds univ vs (fun w => box a b (F w)) w =
      box a b (fun z => cds univ vs (fun w => F w z) w) := by
  refine (RegularOn.cds_intervalIntegral_const_open
    (f := fun w x => intervalIntegral a.2 b.2 (fun y => F w (x, y)))
    (inner_reg hf hs) hs hw vs).trans ?_
  refine intervalIntegral_congr fun x _ =>
    RegularOn.cds_intervalIntegral_const_open (f := fun w y => F w (x, y)) ?_ hs hw vs
  exact hf.comp (.prod (.fst .id) (.prod (.const x) (.snd .id))) (fun _ hw => ⟨hw.1, trivial⟩)

omit [ModelVectorSpace Y Y₀] [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E] in
private lemma cds_ni
    (hf : RegularOn (fun p : E × Coord => F p.1 p.2) (S ×ˢ univ)) (hs : IsOpen S)
    {w : E} (hw : w ∈ S) (vs : List E) :
    NearlyInternal (fun z => cds univ vs (fun w => F w z) w) :=
  (hf.sliceCds_left_prod hs vs).ni.comp
    ((NearlyInternalOn.const w).prod .id) (fun _ _ => ⟨hw, trivial⟩)

/-- Logarithmic center estimate with parameters.
The integrand's parameter jets can be priced pointwise with
weight `‖z.1‖ * ‖z.2‖`. -/
lemma box_jet (hf : RegularOn (fun p : E × Coord => F p.1 p.2) (S ×ˢ univ)) (hs : IsOpen S)
    {w : E} (hw : w ∈ S) {D : Set E}
    (h : ∀ z ∈ boxSet a b, ∃ B, JetBound D (fun w => F w z) w B ∧ ‖z.1‖ * ‖z.2‖ * B ≤ A) :
    JetBound D (fun w => box a b (F w)) w A := by
  refine ⟨(box_reg hf hs).regAt (hs.mem_nhds hw), fun vs hvs => ?_⟩
  rw [box_cds hf hs hw]
  refine box_center (cds_ni hf hs hw vs) fun z hz => ?_
  obtain ⟨B, hj, hB⟩ := h z hz
  exact (mul_le_mul_of_nonneg_left (hj.bound vs hvs)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans hB
end

section
omit [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

lemma per_iff : Per L f ↔
    (∀ y, Function.Periodic (fun x => f (x, y)) L.1) ∧
    (∀ x, Function.Periodic (fun y => f (x, y)) L.2) := by
  constructor
  · exact fun h => ⟨fun y x => by simpa using h _ (.inl rfl) (x, y),
      fun x y => by simpa using h _ (.inr rfl) (x, y)⟩
  · rintro ⟨hx, hy⟩ d (rfl | rfl) ⟨x, y⟩
    · simpa using hx y x
    · simpa using hy x y
end

omit [Model Y Y₀] [ModelVectorSpace Y Y₀] in
lemma Per.cd (hp : Per L f) (v : Coord) : Per L (dirDerivWithin univ v f) :=
  fun d hd => periodic_dirDerivWithin (hp d hd) v

private lemma shift {p : 𝓡} {u : 𝓡 → Y} (hn : NearlyInternal u) (hp : Function.Periodic u p) (x : 𝓡) :
    intervalIntegral (-(p / 2)) (p / 2)
      (fun y => u (x + y)) = intervalIntegral (-(p / 2)) (p / 2) u := by
  set a := -(p / 2)
  rw [show p / 2 = a + p from by unfold a; ring,
    intervalIntegral_comp_add_left (hn.mono (subset_univ _)), ← add_assoc,
    intervalIntegral_period hn hp, intervalIntegral_period hn hp]

lemma tor_shift (hf : NearlyInternal f) (hp : Per L f) (w : Coord) :
    tor L (fun z => f (w + z)) = tor L f := by
  obtain ⟨hx, hy⟩ := per_iff.mp hp
  let u (x : 𝓡) := intervalIntegral (-(L.2 / 2)) (L.2 / 2) (fun y => f (x, y))
  have hu : Function.Periodic u L.1 := fun x => intervalIntegral_congr fun y _ => hx y x
  refine Eq.trans ?_ (shift (inner_ni hf) hu w.1)
  exact intervalIntegral_congr fun x _ => shift (slice_ni hf (w.1 + x)) (hy _) w.2

lemma tor_dirDerivWithin (hf : Regular f) (hp : Per L f)
    (v : Coord) : tor L (dirDerivWithin univ v f) = 0 := by
  have h := box_cds (a := -half L) (b := half L) (F := fun x z => f (x + z))
    (hf.after (.add (.fst .id) (.snd .id))) isOpen_univ (mem_univ (0 : Coord)) [v]
  change dirDerivWithin _ v (fun x => tor L (fun z => f (x + z))) 0 =
    tor L (fun z => dirDerivWithin _ v (fun x => f (x + z)) 0) at h
  simp only [tor_shift hf.ni hp, dirDerivWithin_const] at h
  simp only [dirDerivWithin_comp_add_right, zero_add] at h
  exact h.symm

lemma kset_box (a b : Coord) : KSet (boxSet a b) := kSet_uIcc.prod kSet_uIcc

lemma Per.exists_mem_cell (hp : Per L f) (hf : NearlyInternal f)
    (hL : 0 < L.1 ∧ 0 < L.2) (v : Coord) :
    ∃ z ∈ cell L, f v = f z := by
  obtain ⟨hx, hy⟩ := per_iff.mp hp
  obtain ⟨y, hy', ey⟩ := exists_Ico_period (slice_ni hf v.1) (hy v.1) hL.2 (-(L.2 / 2)) v.2
  obtain ⟨x, hx', ex⟩ := exists_Ico_period (hf.after (NearlyInternalOn.id.prod (.const y)))
    (hx y) hL.1 (-(L.1 / 2)) v.1
  have hm (p t : 𝓡) (h : t ∈ Ico (-(p / 2)) (-(p / 2) + p)) : t ∈ uIcc (-(p / 2)) (p / 2) := by
    rw [show -(p / 2) + p = p / 2 from by ring] at h
    exact Icc_subset_uIcc ⟨h.1, h.2.le⟩
  exact ⟨(x, y), ⟨hm _ _ hx', hm _ _ hy'⟩, ey.trans ex⟩

lemma Per.kset_range (hp : Per L f) (hf : NearlyInternal f) (hL : 0 < L.1 ∧ 0 < L.2) :
    KSet (range f) := by
  have : f '' cell L = range f := by
    refine subset_antisymm (image_subset_range ..) ?_
    rintro _ ⟨v, rfl⟩
    obtain ⟨z, m, e⟩ := hp.exists_mem_cell hf hL v
    exact ⟨z, m, e.symm⟩
  rw [← this]
  exact (kset_box ..).image (hf.mono (subset_univ _))

/-- Helpers for integral identities. -/
structure IntEq (L : Coord) (f : Coord → Y) (y : Y) : Prop where
  ni : NearlyInternal f
  eq : tor L f = y

namespace IntEq
variable {w y : Y}

omit [ModelVectorSpace Y Y₀] in
lemma self (L : Coord) (hf : NearlyInternal f) : IntEq L f (tor L f) := ⟨hf, rfl⟩

private lemma outer (hf : IntEq L f y) :
    HasCI (-(half L).1) (half L).1 (fun x =>
      intervalIntegral (-(half L).2) (half L).2 (fun v => f (x, v))) y :=
  ⟨inner_ni hf.ni, hf.eq⟩

lemma add (hf : IntEq L f y) (hg : IntEq L g w) :
    IntEq L (fun z => f z + g z) (y + w) :=
  ⟨hf.ni.add hg.ni, ((hf.outer.add hg.outer).congr fun x _ =>
    (intervalIntegral_add (slice_ni hf.ni x) (slice_ni hg.ni x)).symm).eq⟩

lemma sub (hf : IntEq L f y) (hg : IntEq L g w) :
    IntEq L (fun z => f z - g z) (y - w) :=
  ⟨hf.ni.sub hg.ni, ((hf.outer.sub hg.outer).congr fun x _ =>
    (intervalIntegral_sub (slice_ni hf.ni x) (slice_ni hg.ni x)).symm).eq⟩

lemma zero (L : Coord) : IntEq L (fun _ => (0 : Y)) 0 :=
  ⟨NearlyInternalOn.const _, by simp [tor, box]⟩

lemma clm [FiniteDimensional 𝓡 Y] {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀]
    [NormedAddCommGroup Z] [NormedSpace 𝓡 Z] [ModelVectorSpace Z Z₀]
    (hf : IntEq L f y) (M : Y →L[𝓡] Z) :
    IntEq L (fun z => M (f z)) (M y) :=
  ⟨hf.ni.clm M, ((hf.outer.map M).congr fun x _ =>
    (intervalIntegral_clm (slice_ni hf.ni x) M).symm).eq⟩

lemma dot {f : Coord → AsymptoticVector3} {y} (hf : IntEq L f y) (a : AsymptoticVector3) :
    IntEq L (fun z => f z ⬝ᵥ a) (y ⬝ᵥ a) :=
  hf.clm (dotBiLinear.flip a)

lemma smul [FiniteDimensional 𝓡 Y] (hf : IntEq L f y) (a : 𝓡) :
    IntEq L (fun z => a • f z) (a • y) :=
  hf.clm (a • ContinuousLinearMap.id 𝓡 Y)

omit [ModelVectorSpace Y Y₀] in
lemma compare (hf : IntEq L f y) (hg : IntEq L g w) (h : ∀ z, f z = g z) : y = w := by
  rw [← hf.eq, ← hg.eq, funext h]

lemma shifted (hf : NearlyInternal f) (hp : Per L f) (v : Coord) :
    IntEq L (fun z => f (v + z)) (tor L f) :=
  ⟨hf.after ((NearlyInternalOn.const v).add .id), tor_shift hf hp v⟩

lemma of_dirDerivWithin (hf : Regular f) (hp : Per L f) (v : Coord) :
    IntEq L (dirDerivWithin univ v f) 0 :=
  ⟨(hf.cd uniqueDiffOn_univ v).ni, tor_dirDerivWithin hf hp v⟩

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
variable [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
variable [FiniteDimensional 𝓡 E] {S : Set E} {F : E → Coord → Y}

lemma deriv (L : Coord) (hf : RegularOn (fun p : E × Coord => F p.1 p.2) (S ×ˢ univ)) (hs : IsOpen S)
    {x : E} (hx : x ∈ S) (v : E) :
    IntEq L (fun z => dirDerivWithin univ v (fun w => F w z) x)
      (dirDerivWithin univ v (fun w => tor L (F w)) x) :=
  ⟨cds_ni hf hs hx [v], (box_cds hf hs hx [v]).symm⟩

end IntEq

end

/-! ## Off-surface potential -/

variable {L : Coord} {X : Coord → AsymptoticVector3} {j d : Coord → 𝓡} {p : AsymptoticVector3}

lemma sep (hp : p ∈ vacuum X) (z : Coord) : p - X z ≠ 0 :=
  sub_ne_zero.mpr fun h => hp ⟨z, h.symm⟩

lemma regular_normal (hx : Regular X) : Regular (normal X) :=
  (hx.cd uniqueDiffOn_univ _).cross (hx.cd uniqueDiffOn_univ _)

lemma per_normal (hp : Per L X) : Per L (normal X) := by
  intro w hw z
  unfold normal
  rw [hp.cd Adir w hw, hp.cd Xdir w hw]

namespace Good

variable (g : Good L X j d)
include g

lemma isOpen : IsOpen (vacuum X) :=
  (g.px.kset_range g.rx.ni g.pos).isClosed.isOpen_compl

lemma regular_current : Regular (current X j) :=
  ((g.rj.cd uniqueDiffOn_univ _).smul (g.rx.cd uniqueDiffOn_univ _)).sub
    ((g.rj.cd uniqueDiffOn_univ _).smul (g.rx.cd uniqueDiffOn_univ _))

lemma per_current : Per L (current X j) := by
  intro w hw z
  unfold current
  rw [g.px.cd Adir w hw, g.px.cd Xdir w hw,
    g.pj.cd Adir w hw, g.pj.cd Xdir w hw]

lemma per_pf : Per L (pf X j d p) := by
  intro w hw z
  unfold pf
  rw [g.px w hw, g.pd w hw, g.pj w hw, per_normal g.px w hw]

lemma per_vf : Per L (vf X j d p) := by
  intro w hw z
  unfold vf
  rw [g.px w hw, g.pd w hw, g.per_current w hw]

end Good

/-! ## Regularity -/

section
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
variable [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {S : Set E} {X : E → Coord → AsymptoticVector3}
  {j d : E → Coord → 𝓡} {p : E → AsymptoticVector3}
variable (hx : RegularOn (fun q : E × Coord => X q.1 q.2) (S ×ˢ univ))
variable (hj : RegularOn (fun q : E × Coord => j q.1 q.2) (S ×ˢ univ))
variable (hd : RegularOn (fun q : E × Coord => d q.1 q.2) (S ×ˢ univ))
variable (hp : RegularOn p S) (hv : ∀ x ∈ S, p x ∈ vacuum (X x)) (hs : IsOpen S)

include hx hj hd hp hv

lemma integrands :
    RegularOn (fun q : E × Coord => pf (X q.1) (j q.1) (d q.1) (p q.1) q.2) (S ×ˢ univ) ∧
    RegularOn (fun q : E × Coord => vf (X q.1) (j q.1) (d q.1) (p q.1) q.2) (S ×ˢ univ) := by
  have diff := (hp.comp (.fst .id) (fun _ h => h.1)).sub hx
  have k := reg_colForce diff (fun _ h => sep (hv _ h.1) _)
  have t (v) := hx.sliceCds_right_prod isOpen_univ [v]
  have u (v) := hj.sliceCds_right_prod isOpen_univ [v]
  exact ⟨(hd.mul (reg_P diff (fun _ h => sep (hv _ h.1) _))).add
      (k.dot (hj.smul ((t _).cross (t _)))),
    (hd.smul k).add (k.cross (((u _).smul (t _)).sub ((u _).smul (t _))))⟩

include hs

/-- Joint regularity for a family of surfaces, jumps, and evaluation points. -/
lemma reg_param [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E] (L : Coord) :
    RegularOn (fun x => (potential L (X x) (j x) (d x) (p x),
      velocity L (X x) (j x) (d x) (p x))) S := by
  obtain ⟨e, f⟩ := integrands hx hj hd hp hv
  exact .prod ((RegularOn.const _).smul (box_reg (F := fun x =>
    pf (X x) (j x) (d x) (p x)) e hs)) ((RegularOn.const _).smul
      (box_reg (F := fun x => vf (X x) (j x) (d x) (p x)) f hs))

end

namespace Good
variable (g : Good L X j d)
include g

private lemma joint :
    RegularOn (fun q : AsymptoticVector3 × Coord => pf X j d q.1 q.2) (vacuum X ×ˢ univ) ∧
    RegularOn (fun q : AsymptoticVector3 × Coord => vf X j d q.1 q.2) (vacuum X ×ˢ univ) :=
  integrands (X := fun _ => X) (j := fun _ => j) (d := fun _ => d)
    (p := fun p => p) (S := vacuum X)
    (g.rx.after (.snd .id)) (g.rj.after (.snd .id)) (g.rd.after (.snd .id)) .id
    (fun _ h => h)

lemma pf_regular (hp : p ∈ vacuum X) : Regular (pf X j d p) :=
  g.joint.1.comp ((RegularOn.const p).prod .id) (fun _ _ => ⟨hp, trivial⟩)

lemma reg_tor_pf :
    RegularOn (fun p => tor L (pf X j d p)) (vacuum X) :=
  box_reg (F := pf X j d) g.joint.1 g.isOpen

lemma reg_potential :
    RegularOn (potential L X j d) (vacuum X) :=
  (RegularOn.const _).smul g.reg_tor_pf

lemma vf_regular (hp : p ∈ vacuum X) : Regular (vf X j d p) :=
  g.joint.2.comp ((RegularOn.const p).prod .id) (fun _ _ => ⟨hp, trivial⟩)

lemma reg_tor_vf :
    RegularOn (fun p => tor L (vf X j d p)) (vacuum X) :=
  box_reg (F := vf X j d) g.joint.2 g.isOpen

lemma reg_velocity :
    RegularOn (velocity L X j d) (vacuum X) :=
  (RegularOn.const _).smul g.reg_tor_vf

/-! ## Gradient, divergence and curl

We want to work with the `colForce` singularity even for the velocity; this is
why `vf` uses the surface current. To identify it as the gradient,
`pf_parts` exhibits the surface divergence giving `∇pf - vf`, using
trace-freeness of H. This divergence integrates to zero by periodicity.
The `IntEq` API lets us read off the integral identity almost directly. -/

omit g in
lemma dirDerivWithin_pf (hp : p ∈ vacuum X) (z : Coord) (a : AsymptoticVector3) :
    dirDerivWithin univ a (fun p => pf X j d p z) p =
      d z * (colForce (p - X z) ⬝ᵥ a) + H (p - X z) a ⬝ᵥ (j z • normal X z) := by
  have hn := sep hp z
  unfold pf
  refine HasRegularDerivAlongAt.eqn ?_
  jets <;> first | exact hn | simp

omit g in
lemma dirDerivWithin_vf (hp : p ∈ vacuum X) (z : Coord) (a : AsymptoticVector3) :
    dirDerivWithin univ a (fun p => vf X j d p z) p =
      d z • H (p - X z) a + H (p - X z) a ⨯₃ current X j z := by
  have hn := sep hp z
  unfold vf
  refine HasRegularDerivAlongAt.eqn ?_
  jets <;> first | exact hn | simp

/-- The surface term for integration by parts. -/
private def flux (X : Coord → AsymptoticVector3) (j : Coord → 𝓡)
    (p a : AsymptoticVector3) (v : Coord) (z : Coord) : 𝓡 :=
  j z * (colForce (p - X z) ⬝ᵥ dirDerivWithin univ v X z ⨯₃ a)

private lemma fluxReg (hp : p ∈ vacuum X) (a : AsymptoticVector3) (v : Coord) :
    Regular (flux X j p a v) :=
  g.rj.mul ((reg_colForce ((RegularOn.const p).sub g.rx) (fun _ _ => sep hp _)).dot
    ((g.rx.cd uniqueDiffOn_univ _).cross (.const a)))

private lemma fluxPer (p a : AsymptoticVector3) (v : Coord) :
    Per L (flux X j p a v) := by
  intro w hw z
  unfold flux
  rw [g.pj w hw, g.px w hw, g.px.cd v w hw]

private lemma dirDerivWithin_flux (hp : p ∈ vacuum X) (a : AsymptoticVector3) (v w z : Coord) :
    dirDerivWithin univ w (flux X j p a v) z =
      dirDerivWithin univ w j z * (colForce (p - X z) ⬝ᵥ dirDerivWithin univ v X z ⨯₃ a) +
      j z * (-(H (p - X z) (dirDerivWithin univ w X z) ⬝ᵥ dirDerivWithin univ v X z ⨯₃ a)
        + colForce (p - X z) ⬝ᵥ dirDerivWithin univ w (dirDerivWithin univ v X) z ⨯₃ a) := by
  have hx := g.rx.regAt (x := z) Filter.univ_mem
  unfold flux
  refine HasRegularDerivAlongAt.eqn ?_
  jets [hx.cdat w, (hx.cd v).cdat w, (g.rj.regAt (x := z) Filter.univ_mem).cdat w]
  · exact sep hp z
  · simp [H_neg]

private lemma pf_parts (hp : p ∈ vacuum X) (a : AsymptoticVector3) (z : Coord) :
    dirDerivWithin univ a (fun p => pf X j d p z) p = vf X j d p z ⬝ᵥ a
      + dirDerivWithin univ Adir (flux X j p a Xdir) z
      - dirDerivWithin univ Xdir (flux X j p a Adir) z := by
  rw [dirDerivWithin_pf hp, g.dirDerivWithin_flux hp, g.dirDerivWithin_flux hp,
    (g.rx.regAt Filter.univ_mem).dirDerivWithin_comm Adir Xdir]
  unfold vf normal current
  generalize dirDerivWithin univ Adir X z = R, dirDerivWithin univ Xdir X z = T, p - X z = s
  rw [add_dotProduct, dotProduct_comm (_ ⨯₃ _) a, triple_product_permutation a]
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
    smul_dotProduct, dotProduct_smul, dotProduct_sub, smul_eq_mul]
  have h := H_cyclic s a R T
  rw [← cross_anticomm R a, dotProduct_neg] at h
  linear_combination j z * h

/-- Velocity is the gradient of potential. -/
lemma grad (hp : p ∈ vacuum X) (a : AsymptoticVector3) :
    dirDerivWithin univ a (potential L X j d) p = velocity L X j d p ⬝ᵥ a := by
  have hF (v w : Coord) :=
    IntEq.of_dirDerivWithin (g.fluxReg hp a v) (g.fluxPer p a v) w
  have h := (IntEq.deriv (F := pf X j d) L g.joint.1 g.isOpen hp a).compare
    ((((IntEq.self L (g.vf_regular hp).ni).dot a).add (hF Xdir Adir)).sub (hF Adir Xdir))
    (g.pf_parts hp a)
  unfold potential velocity
  rw [(g.reg_tor_pf.regAt (g.isOpen.mem_nhds hp)).cdr.dirDerivWithin_const_smul,
    h, add_zero, sub_zero, smul_dotProduct]

lemma cyclic (hp : p ∈ vacuum X) (a b c : AsymptoticVector3) :
    dirDerivWithin univ a (velocity L X j d) p ⬝ᵥ b ⨯₃ c +
    dirDerivWithin univ b (velocity L X j d) p ⬝ᵥ c ⨯₃ a +
    dirDerivWithin univ c (velocity L X j d) p ⬝ᵥ a ⨯₃ b = 0 := by
  unfold velocity
  simp only [(g.reg_tor_vf.regAt (g.isOpen.mem_nhds hp)).cdr.dirDerivWithin_const_smul,
    smul_dotProduct, ← smul_add]
  refine (congrArg (mass⁻¹ • ·) ?_).trans (smul_zero _)
  have h (a b c : AsymptoticVector3) :=
    (IntEq.deriv (F := vf X j d) L g.joint.2 g.isOpen hp a).dot (b ⨯₃ c)
  refine (((h a b c).add (h b c a)).add (h c a b)).compare (.zero L) fun z => ?_
  simp only [dirDerivWithin_vf hp, add_dotProduct, smul_dotProduct, smul_eq_mul]
  linear_combination d z * H_cyclic (p - X z) a b c +
    cross_H_cyclic (p - X z) a b c (current X j z)

lemma symm (hp : p ∈ vacuum X) (a b : AsymptoticVector3) :
    dirDerivWithin univ a (velocity L X j d) p ⬝ᵥ b =
      dirDerivWithin univ b (velocity L X j d) p ⬝ᵥ a := by
  have hn := g.isOpen.mem_nhds hp
  have h (a b : AsymptoticVector3) :
      dirDerivWithin univ a (dirDerivWithin univ b (potential L X j d)) p =
        dirDerivWithin univ a (velocity L X j d) p ⬝ᵥ b := by
    have hg : dirDerivWithin univ b (potential L X j d) =ᶠ[𝓝 p] fun p => velocity L X j d p ⬝ᵥ b :=
      Filter.eventually_of_mem hn (fun _ h => g.grad h b)
    exact (cds_congr_nhds hg [a]).trans
      ((g.reg_velocity.regAt hn).cdr.dirDerivWithin_clm (dotBiLinear.flip b) a)
  rw [← h, ← h, (g.reg_potential.regAt hn).dirDerivWithin_comm a b]

lemma harmonic (hp : p ∈ vacuum X) :
    HarmonicAt (fun p => p) (potential L X j d) (velocity L X j d) p := by
  constructor
  · simpa only [dirDerivWithin_id_univ] using g.grad hp
  · simpa only [dirDerivWithin_id_univ] using g.symm hp
  · simpa only [dirDerivWithin_id_univ] using g.cyclic hp

end Good

lemma HarmonicAt.comp {E F : Type} {E₀ F₀ : ℕ → Type} [Model E E₀] [Model F F₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E] [NormedAddCommGroup F] [NormedSpace 𝓡 F]
    {f : F → E} {x : F} {P : E → AsymptoticVector3} {φ : E → 𝓡} {v : E → AsymptoticVector3}
    (h : HarmonicAt P φ v (f x)) (hP : RegularAt P (f x)) (hφ : RegularAt φ (f x))
    (hv : RegularAt v (f x)) (hf : RegularAt f x) :
    HarmonicAt (fun x => P (f x)) (fun x => φ (f x)) (fun x => v (f x)) x := by
  constructor
  · intro a
    rw [hφ.cdr.dirDerivWithin_after hf.cdr, hP.cdr.dirDerivWithin_after hf.cdr]
    exact h.grad _
  · intro a b
    simp only [hv.cdr.dirDerivWithin_after hf.cdr, hP.cdr.dirDerivWithin_after hf.cdr]
    exact h.symm _ _
  · intro a b c
    simp only [hv.cdr.dirDerivWithin_after hf.cdr, hP.cdr.dirDerivWithin_after hf.cdr]
    exact h.cyclic _ _ _

/-! ## Symmetries

Solutions respect rotations (shifting sources) and linear relations.
We do both at once to cover also the action on complex modes later. -/

/-- Vertical-axis rotation through angle b (radians). -/
def rot (b : 𝓡) : AsymptoticVector3 →L[𝓡] AsymptoticVector3 :=
  O2.rotate (b / (2 * cpi))

section
variable (b c : 𝓡) (p q : AsymptoticVector3)

lemma rot_apply :
    rot b p = ![ccos b * p 0 - csin b * p 1, csin b * p 0 + ccos b * p 1, p 2] := by
  simp [rot, O2.act_apply, mk3, hor_apply, O2.act2_zero, O2.act2_one, O2.cos, O2.sin,
    mul_div_cancel₀ _ (mul_ne_zero two_ne_zero cpi_pos.ne')]

@[simp] lemma rot_zero : rot 0 p = p := by simp [rot]

lemma rot_add : rot (b + c) p = rot b (rot c p) := by
  simp [rot, add_div, O2.proper_add, O2.mul_act]

@[simp] lemma rot_dot : rot b p ⬝ᵥ rot b q = p ⬝ᵥ q := by simp [rot]

-- Could also use `O2.cross_cov` with extra imports.
lemma rot_cross : rot b p ⨯₃ rot b q = rot b (p ⨯₃ q) := by
  ext i
  fin_cases i <;> simp [rot_apply, cross_apply]
  · ring
  · ring
  · linear_combination (p 0 * q 1 - p 1 * q 0) * csin_sq_add_ccos_sq b

@[simp] lemma rot_clen : clen (rot b p) = clen p := by simp [clen]

@[simp] lemma rot_P : P (rot b p) = P p := by simp [P]

lemma rot_colForce : colForce (rot b p) = rot b (colForce p) := by simp [colForce]

end

variable {w : Coord} {b : 𝓡}

lemma rot_mem (h : ∀ z, X (z + w) = rot b (X z)) (hp : p ∈ vacuum X) :
    rot b p ∈ vacuum X := by
  rintro ⟨z, hz⟩
  have hinj : Function.Injective (rot b) := (O2.proper _).injective_act
  exact hp ⟨z - w, hinj (by rw [← h, sub_add_cancel, hz])⟩

lemma rot_tangent (hr : Regular X) (h : ∀ z, X (z + w) = rot b (X z)) (v z : Coord) :
    dirDerivWithin univ v X (z + w) = rot b (dirDerivWithin univ v X z) := by
  rw [← dirDerivWithin_comp_add_right, funext h]
  exact (hr.regAt Filter.univ_mem).cdr.dirDerivWithin_clm ..

lemma rot_normal (hr : Regular X) (h : ∀ z, X (z + w) = rot b (X z)) (z : Coord) :
    normal X (z + w) = rot b (normal X z) := by
  rw [normal, rot_tangent hr h, rot_tangent hr h, rot_cross]
  rfl

namespace Good
variable {j' d' j'' d'' : Coord → 𝓡} {r s : 𝓡}
variable (g : Good L X j d) (g' : Good L X j' d') (g'' : Good L X j'' d'')
variable (h : ∀ z, X (z + w) = rot b (X z))
variable (hj : ∀ z, j (z + w) = r • j' z + s • j'' z)
variable (hd : ∀ z, d (z + w) = r • d' z + s • d'' z)
include g g' g'' h hj hd

lemma potential_combo (hp : p ∈ vacuum X) :
    potential L X j d (rot b p) = r • potential L X j' d' p + s • potential L X j'' d'' p := by
  have e := (g'.pf_regular hp).ni
  have f := (g''.pf_regular hp).ni
  unfold potential
  rw [smul_comm r, smul_comm s, ← smul_add]
  refine congrArg (mass⁻¹ • ·) ?_
  refine (IntEq.shifted (g.pf_regular (rot_mem h hp)).ni g.per_pf w).compare
    (((IntEq.self L e).smul r).add ((IntEq.self L f).smul s)) fun z => ?_
  rw [add_comm w, pf, h, rot_normal g.rx h, ← map_sub, rot_P, rot_colForce, ← map_smul,
    rot_dot, hj, hd]
  simp [pf, dotProduct_smul]
  ring

/-- Velocity respects the same relation. Differentiate the potential identity;
test with rotated vectors. -/
lemma velocity_combo (hp : p ∈ vacuum X) :
    velocity L X j d (rot b p) = rot b (r • velocity L X j' d' p + s • velocity L X j'' d'' p) := by
  apply dotProduct_eq
  have onto : Function.Surjective (rot b) := (O2.proper _).surjective_act
  intro a
  obtain ⟨a, rfl⟩ := onto a
  rw [rot_dot, add_dotProduct, smul_dotProduct, smul_dotProduct,
    ← g.grad (rot_mem h hp), ← g'.grad hp, ← g''.grad hp]
  have u := g.reg_potential.regAt (g.isOpen.mem_nhds (rot_mem h hp))
  have m := g.isOpen.mem_nhds hp
  rw [← ((HasRegularDerivAlongAt.id (x := p) (v := a)).clm (rot b) |>.after _ u).eqn]
  have eq := Filter.eventually_of_mem m fun _ hp => g.potential_combo g' g'' h hj hd hp
  refine (cds_congr_nhds eq [a]).trans (HasRegularDerivAlongAt.eqn ?_)
  refine HasRegularDerivAlongAt.of_eq
    (((HasRegularDerivAlongAt.const r).smul ((g'.reg_potential.regAt m).cdat a)).add
    ((HasRegularDerivAlongAt.const s).smul ((g''.reg_potential.regAt m).cdat a))) ?_
  simp

omit g' g'' hj hd in
lemma rot_invariant (ja : ∀ z, j (z + w) = j z) (da : ∀ z, d (z + w) = d z)
    (hp : p ∈ vacuum X) :
    potential L X j d (rot b p) = potential L X j d p ∧
      velocity L X j d (rot b p) = rot b (velocity L X j d p) := by
  rw [g.potential_combo g g h (r := 1) (s := 0) (by simp [ja]) (by simp [da]) hp,
    g.velocity_combo g g h (r := 1) (s := 0) (by simp [ja]) (by simp [da]) hp]
  simp

end Good
end HarmonicTransfer.LayerPotential

end

end OAI.MathematicalPhysics.NavierStokes
