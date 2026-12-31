module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Impulse.Texture
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Volume
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Pages
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EmissionCurve.JumpOperatorOnFields
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Over
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-! # The impulse field algebras -/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Impulse
open Analysis.AsymptoticField Set Filter Topology TrigonometricField StackParts
open scoped FastPack

/-!
## Parts of the stack integral

Two decompositions. The last incomplete strip is tiny; the remainder
only uses totals on strips. On each block we can discard the Euler–
Maclaurin correction up to tiny errors.
-/

section

lemma cost_parts {E : Type} [NormedAddCommGroup E] [IsUltrametricDist E]
    {x y : E} {C : ℝ} (hy : ‖y‖ ≤ C) : ‖x + y‖ ≤ C ↔ ‖x‖ ≤ C :=
  ⟨fun h => add_sub_cancel_right x y ▸ um_sub h hy, fun h => um_add h hy⟩

namespace Stack

variable [Scale] {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] {a : Tile X} [CellCap a]

variable (f : a.FVol)

open IsUltrametricDist

lemma line_le (b) : ‖line f b‖ ≤ ‖f‖ :=
  norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun _ _ =>
    (a.qBand.norm_total _).trans (FiberEquations.strip_norm_le f _ _)

lemma corrected_le (b) : ‖corrected f b‖ ≤ ‖f‖ :=
  (yBand.norm_em eta_short _).trans_le (line_le f b)

lemma tip_le (b i) : ‖tip f b i‖ ≤ ‖f‖ := by
  rw [tip]
  refine um_add ?_ ?_
  · rw [norm_fst]
    exact norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun _ _ =>
      (a.qBand.norm_total _).trans (FiberEquations.strip_norm_le f _ _)
  split
  · exact (a.qBand.norm_upper _).trans (FiberEquations.strip_norm_le f _ _)
  · exact (a.qBand.norm_prim _).trans (FiberEquations.strip_norm_le f _ _)

def crest (b : Block) := if b.edge then 0 else yBand.prim (line f b)

def error := ‖eta‖ / yBand.radius

lemma eta_le : ‖eta‖ ≤ error :=
  le_div_self (norm_nonneg _) yBand.radius_pos yBand.radius_lt.le

lemma error_nonneg : 0 ≤ error := (norm_nonneg _).trans eta_le

lemma half_gap (b) : ‖half f b - crest f b‖ ≤ error * ‖f‖ := by
  rw [half, crest]
  split
  · rw [sub_zero, norm_zero]; exact mul_nonneg error_nonneg (norm_nonneg _)
  rw [← map_sub]
  exact (yBand.norm_prim _).trans ((yBand.norm_em_sub eta_short _).trans
    (mul_le_mul_of_nonneg_left (line_le f b) error_nonneg))

variable {f : a.FVol} {C : ℝ} (err : error * ‖f‖ ≤ C)
include err

lemma half_iff (b) : ‖half f b‖ ≤ C ↔ ‖crest f b‖ ≤ C := by
  have := cost_parts (x := crest f b) ((half_gap f b).trans err)
  rwa [add_sub_cancel] at this

lemma plate_iff (b i) : ‖mountF f b i‖ ≤ C ↔ ‖plate f b‖ ≤ C := by
  rw [mount_eq, cost_parts _, norm_fst]
  rw [norm_smul]
  exact (mul_le_mul eta_le (tip_le f b i) (norm_nonneg _) error_nonneg).trans err

lemma full_of_half (b : Block) (h : ‖half f b‖ ≤ C) : ‖full f b‖ ≤ C := by
  cases e : b.edge with
  | true =>
    refine (yBand.norm_integ_le zero_mem_yBand b.len_mem _).trans ?_
    rw [sub_zero, b.len_eq_eta e]
    exact (mul_le_mul eta_le (corrected_le f b) (norm_nonneg _) error_nonneg).trans err
  | false =>
    apply TrigonometricField.norm_le
    intro x hx
    have he := ((half f b).norm_apply_le (x, b.len)).trans h
    rw [half, ite_eq_right (by simp [e]), yBand.prim_apply _ hx b.len_mem] at he
    rw [full, yBand.integ_apply _ zero_mem_yBand b.len_mem hx]
    exact he

lemma cost (h : ∀ b, ‖half f b‖ ≤ C) :
    ‖mountF f‖ ≤ C ∧ ‖totalF f‖ ≤ C := by
  have sum (s : Finset Block) : ‖∑ j ∈ s, full f j‖ ≤ C :=
    norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (h .inner))
      fun _ _ => full_of_half err _ (h _)
  constructor
  · refine FiberEquations.norm_le_of_strip fun b i => (plate_iff err b i).mpr
      ((cost_parts (h b)).mpr ?_)
    rw [norm_fst]
    exact sum _
  · rw [total_eq]; exact sum _

omit err in
lemma cost_norm (f : a.FVol) :
    ‖mountF f‖ ≤ ‖f‖ ∧ ‖totalF f‖ ≤ ‖f‖ := by
  have h (b i) x : ‖f b i x‖ ≤ ‖f‖ := (norm_apply_le ..).trans (FiberEquations.strip_norm_le ..)
  exact ⟨FiberEquations.norm_le_of_strip fun b
    i => TrigonometricField.norm_le fun _ hx => point_mountF _ hx.1.1
      (fun _ _ _ _ _ _ => h ..) b i hx.1.2 hx.2,
    TrigonometricField.norm_le fun _ hx => point_totalF _ hx (fun _ _ _ _ _ _ => h ..)⟩

omit err in
lemma half_of_plate (b : Block) (h : ‖plate f b‖ ≤ C) : ‖half f b‖ ≤ C := by
  apply TrigonometricField.norm_le
  rintro ⟨x, y⟩ hx
  have e : half f b (x, 0) = 0 := by
    rw [half]; split
    · rfl
    rw [yBand.prim_apply _ hx.1 zero_mem_yBand]
    exact intervalIntegral_same _ _
  have d := ((plate f b).norm_apply_le (x, 0)).trans h
  have p := ((plate f b).norm_apply_le (x, y)).trans h

  have hx₀ : (x, 0) ∈ a.ySlab.dom := ⟨hx.1, zero_mem_yBand⟩
  rw [plate, TrigonometricField.add_apply, fst_apply _ hx₀, e, add_zero] at d
  rw [plate, TrigonometricField.add_apply, fst_apply _ hx, add_comm] at p
  exact (cost_parts d).mp p

lemma crest_of_mount (h : ‖mountF f‖ ≤ C) (b) : ‖crest f b‖ ≤ C :=
  (half_iff err b).mp (half_of_plate b ((plate_iff err b (Classical.arbitrary Strip)).mp
    ((FiberEquations.strip_norm_le ..).trans h)))

end Stack

end

/-!
## Thin mass through all mount integrals

With positive mass density, thinness as measured by bare mount
implies a thin-factor bound through mount. Here total variation
is handled via domination for ordinary integrals; the other costs are
already negligible.
-/

namespace Stack
variable [Scale]

private def Under (C : ℝ) (f g : 𝓒) := 0 ≤ cre g ∧ ‖f‖ ≤ C * ‖cre g‖

variable {C : ℝ} (hc : 0 ≤ C)
include hc

private lemma under_sum {ι : Type} [Fintype ι] {f g : ι → 𝓒}
    (h : ∀ i, Under C (f i) (g i)) : Under C (∑ i, f i) (∑ i, g i) := by
  rw [Under, map_sum]
  exact ⟨Finset.sum_nonneg fun i _ => (h i).1,
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hc (norm_nonneg _))
      fun i hi => (h i).2.trans (mul_le_mul_of_nonneg_left
        (norm_mono (h i).1 (Finset.single_le_sum (fun j _ => (h j).1) hi)) hc)⟩

private lemma under_intervalIntegral {x y : 𝓡} {f g : 𝓡 → 𝓒} (hf : NearlyInternalOn f (uIcc x y))
    (hg : NearlyInternalOn g (uIcc x y)) (h : ∀ t ∈ uIcc x y, Under C (f t) (g t)) :
    (x ≤ y → 0 ≤ cre (intervalIntegral x y g)) ∧
      ‖intervalIntegral x y f‖ ≤ C * ‖cre (intervalIntegral x y g)‖ := by
  rw [← intervalIntegral_clm hg cre]
  constructor
  · intro hx
    rw [uIcc_of_le hx] at hg h
    exact intervalIntegral_nonneg hx (hg.clm cre) (fun _ ht => (h _ ht).1)
  · exact norm_intervalIntegral_le_norm_intervalIntegral hf (hg.clm cre)
      (fun _ ht => (h _ ht).1) hc (fun _ ht => (h _ ht).2)

omit hc
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] {a : Tile X} [CellCap a]

structure Sunny (m : a.FVol) : Prop where
  real (b i) : star (m b i) = m b i
  pos (b i) : ∀ s ∈ a.qSlab.dom, 0 ≤ cre (m b i s)

variable {m : a.FVol} (p : Sunny m) (f : a.FVol)
include p

private lemma under_line (b) {x} (hx : x ∈ a.ySlab.dom) :
    Under ‖f‖ (line (m * f) b x) (line m b x) := by
  rw [line, line, TrigonometricField.sum_apply, TrigonometricField.sum_apply]
  apply under_sum (norm_nonneg _)
  intro i
  rw [a.qBand.total_apply _ hx, a.qBand.total_apply _ hx]
  let l := a.qBand.lo
  let r := a.qBand.hi
  have h (q) (hq : q ∈ uIcc l r) : Under ‖f‖ ((m * f) b i (x, q)) (m b i (x, q)) := by
    refine ⟨p.pos _ _ _ ⟨hx, a.qBand.uIcc_dom hq⟩, ?_⟩
    have e : star (m b i (x, q)) = m b i (x, q) := by rw [← star_apply, p.real]
    change ‖m b i (x, q) * f b i (x, q)‖ ≤ _
    rw [norm_mul, norm_eq_max (m b i (x, q)), star_eq_iff.mp e, norm_zero,
      max_eq_left (norm_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((norm_apply_le ..).trans (FiberEquations.strip_norm_le ..)) (norm_nonneg _)
  have k := under_intervalIntegral (norm_nonneg f)
    (a.qBand.ni_interval _ hx a.qBand.lo_mem a.qBand.hi_mem)
    (a.qBand.ni_interval _ hx a.qBand.lo_mem a.qBand.hi_mem) h
  exact ⟨k.1 a.qBand.lo_le, k.2⟩

lemma Sunny.crest_le (b) : ‖crest (m * f) b‖ ≤ ‖crest m b‖ * ‖f‖ := by
  rw [crest, crest]; split
  · simp
  rw [mul_comm (b := ‖f‖)]
  apply TrigonometricField.norm_le
  rintro ⟨x, y⟩ hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((norm_cre_le ((yBand.prim (line m b)) (x, y))).trans (norm_apply_le ..)) (norm_nonneg f))
  rw [yBand.prim_apply _ hx.1 hx.2, yBand.prim_apply _ hx.1 hx.2]
  exact (under_intervalIntegral (norm_nonneg f)
    (yBand.ni_interval _ hx.1 yBand.lo_mem hx.2)
    (yBand.ni_interval _ hx.1 yBand.lo_mem hx.2)
    (fun z hz => under_line p f b
      ⟨hx.1, yBand.ordConnected.uIcc_subset yBand.lo_mem hx.2 hz⟩)).2

lemma Sunny.thin (h : ‖mountF m‖ ≤ C) (err : error * ‖m‖ ≤ C) :
    ‖mountF (m * f)‖ ≤ C * ‖f‖ ∧ ‖totalF (m * f)‖ ≤ C * ‖f‖ := by
  have err' : error * ‖m * f‖ ≤ C * ‖f‖ := by
    apply (mul_le_mul_of_nonneg_left (norm_mul_le ..) error_nonneg).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right err (norm_nonneg _)
  exact cost err' fun b => (half_iff err' b).mpr ((p.crest_le f b).trans
    (mul_le_mul_of_nonneg_right (crest_of_mount err h b) (norm_nonneg _)))

end Stack

/-!
## Layer field class from textures

Select a class on each strip. This gives us a closed algebra,
periodic subclass, and moods. The vertical primitives preserve them;
macro rates apply to total primitives and the complete-block part
of mount, with tiny error times raw rates on the remainder.
-/

section

open Cloth

variable [Scale] [Params] {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] {a : Tile X} [CellCap a]

abbrev Cloth.y (c : Cloth a) := c.left yBand.tile
abbrev Cloth.q (c : Cloth a) := c.y.left a.qBand.tile

/-- Micro algebra for the stack: a texture for each block and strip. -/
structure Spine (c : Cloth a) where
  one : Block → Strip → Texture c.y a.qBand

namespace Spine

variable {c : Cloth a}
abbrev weave (s : Spine c) (b : Block) (i : Strip) : Weave c.q := (s.one b i).toWeave

def Member (s : Spine c) (f : a.FVol) : Prop := ∀ b i, f b i ∈ (s.weave b i).alg

open Stack

namespace Member

variable {s : Spine c} {f : a.FVol} (h : s.Member f)

lemma line_mild (h : s.Member f) (b) : c.y.Mild (line f b) :=
  c.y.major.alg.sum_mem fun i _ => (s.one b i).total (h b i)

include h

lemma corrected_mild (b) : c.y.Mild (corrected f b) :=
  (h.line_mild b).map _ fun _ _ => (yBand.em_pd eta_short ..).symm

lemma full_mild (b) : c.Mild (full f b) :=
  (h.corrected_mild b).map _ fun _ _ => (yBand.integ_pd ..).symm

lemma total : c.Mild (totalF f) := by
  rw [total_eq]
  exact c.major.alg.sum_mem fun b _ => h.full_mild b

lemma plate_mild (b) : c.y.Mild (plate f b) := by
  refine Mild.add (Mild.fst (c.major.alg.sum_mem fun j _ => h.full_mild j)) ?_
  rw [half]
  split
  · exact Mild.const 0
  · exact (h.corrected_mild b).map _ (fun _ _ => (yBand.prim_pd ..).symm)

lemma tip_mem (b i) : tip f b i ∈ (s.weave b i).alg := by
  apply (s.weave b i).alg.add_mem
  · exact (s.one b i).lift (c.y.major.alg.sum_mem fun j _ => (s.one b j).total (h _ _))
  · split
    · exact (s.one b i).upper (h b i)
    · exact (s.one b i).vertical (h b i)

lemma mount : s.Member (mountF f) := by
  intro b i
  rw [mount_eq]
  apply (s.weave b i).alg.add_mem ((s.one b i).lift (h.plate_mild b))
  rw [← IsScalarTower.algebraMap_smul 𝓒 eta]
  exact (s.weave b i).alg.toSubmodule.smul_mem _ (h.tip_mem ..)

lemma tame (j : Bool) (bound : ∀ g, ‖pd (c.q.dir j) g‖ ≤ raw * ‖(g : TrigonometricField a.qSlab)‖) :
    ‖FiberEquations.stripMap (pd (c.q.dir j)) (mountF f)‖ ≤
      max (‖K‖ * ‖mountF f‖) (scalePowerNorm (-1) * ‖f‖) := by
  refine FiberEquations.norm_le_of_strip fun b i => ?_
  have t : ‖eta • tip f b i‖ ≤ ‖eta‖ * ‖f‖ :=
    (norm_smul ..).trans_le (mul_le_mul_of_nonneg_left (tip_le ..) (norm_nonneg _))
  let p := (fst (plate f b) : TrigonometricField a.qSlab)
  have n : ‖p‖ ≤ max ‖mountF f‖ (‖eta‖ * ‖f‖) := by
    apply (cost_parts (t.trans (le_max_right ..))).mp
    rw [show p + _ = mountF f b i from (mount_eq ..).symm]
    exact (FiberEquations.strip_norm_le ..).trans (le_max_left ..)
  have m : c.q.Mild p := (h.plate_mild b).fst
  rw [FiberEquations.stripMap_apply, mount_eq, map_add]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
  · apply (m.bound j).trans
    have hp : 0 ≤ ‖K‖ := by tfast
    apply (mul_le_mul_of_nonneg_left n hp).trans
    rw [mul_max_of_nonneg _ _ hp, ← mul_assoc]
    exact max_le_max le_rfl (mul_le_mul_of_nonneg_right (by tfast) (norm_nonneg _))
  · apply (bound _).trans
    apply (mul_le_mul_of_nonneg_left t (show 0 ≤ raw by tfast)).trans
    rw [← mul_assoc]
    exact le_max_of_le_right (mul_le_mul_of_nonneg_right (by tfast) (norm_nonneg _))

end Member

def mood [FarApart] (s : Spine c) : Mood a.FVol where
  alg := {
    carrier := {f | ∀ b i, (fun k => f k b i) ∈ (s.weave b i).mood.alg}
    algebraMap_mem' x b i := (s.weave b i).mood.alg.algebraMap_mem x
    add_mem' := fun h k b i => (s.weave b i).mood.alg.add_mem (h b i) (k b i)
    mul_mem' := fun h k b i => (s.weave b i).mood.alg.mul_mem (h b i) (k b i)
  }
  closed := by
    change IsClosed {f : Bool → a.FVol | ∀ b i, (fun k => f k b i) ∈ (s.weave b i).mood.alg}
    simp_rw [ofPred_forall]
    exact isClosed_iInter fun b => isClosed_iInter fun i =>
      (s.weave b i).mood.closed.preimage (f := fun (f : Bool → a.FVol) k => f k b i) (by fun_prop)

variable {s : Spine c}

def Fits (s : Spine c) (f : a.FVol) : Prop := ∀ b i, (s.weave b i).Fits (f b i)
def Pair (s : Spine c) (f : Bool → a.FVol) : Prop :=
  ∀ b i, (s.weave b i).Pair (fun k => f k b i)

lemma Pair.fits {f} (h : s.Pair f) (k) : s.Fits (f k) := fun b i => (h b i).fits k

lemma Pair.mem [FarApart] {f} (h : s.Pair f) : f ∈ s.mood.alg := fun b i => (h b i).mem

lemma pair [FarApart] {f} (h : f ∈ s.mood.alg) : s.Pair f := fun b i => Weave.pair (h b i)

lemma Fits.member {f} (h : s.Fits f) : s.Member f := fun b i => (h b i).mem

lemma Fits.real {f} (h : s.Fits f) : star f = f := by
  funext b i
  exact (h b i).real

lemma Fits.pair {f} (h : s.Fits f) : s.Pair (fun _ => f) :=
  fun b i => (h b i).pair

namespace Fits
variable {f : a.FVol} (h : s.Fits f)
include h

private lemma lap (j) {x} (hx : x ∈ a.dom) (hy : x + c.lap j ∈ a.dom) :
    OverCell.EqF (x + c.lap j) x f f := by
  intro b i y hy' q hq
  have e : ((x + c.lap j, y), q) = ((x, y), q) + c.q.lap j :=
    Prod.ext (Prod.ext rfl (add_zero _).symm) (add_zero _).symm
  rw [e]
  exact (h b i).turns j ⟨⟨hx, hy'⟩, hq⟩ (by rw [← e]; exact ⟨⟨hy, hy'⟩, hq⟩)

lemma total : c.major.Fits (totalF f) where
  mem := h.member.total
  turns j _ hx hy := (h.lap j hx hy).totalF hy hx
  real := by rw [← totalF_star, h.real]
  pace := rate_totalF (fun _ _ => (rate_pos _).le) (fun _ _ => (h _ _).pace)

lemma mount : s.Fits (mountF f) := by
  intro b i
  refine ⟨h.member.mount b i, ?_, ?_, ?_⟩
  · rintro j ⟨⟨x, y⟩, q⟩ hx hy
    have e : ((x, y), q) + c.q.lap j = ((x + c.lap j, y), q) :=
      Prod.ext (Prod.ext rfl (add_zero _)) (add_zero _)
    rw [e] at hy ⊢
    exact (h.lap j hx.1.1 hy.1.1).mountF hy.1.1 hx.1.1 b i y hx.1.2 q hx.2
  · change star (mountF f) b i = _
    rw [← mountF_star, h.real]
  · exact rate_mountF (r := fun x => rate (c.time.coord x))
      (fun _ _ => (rate_pos _).le) (fun _ _ => (h _ _).pace) b i

end Fits

namespace Pair
variable {f : Bool → a.FVol} (h : s.Pair f)
include h

private lemma early {x} (hx : x ∈ a.dom) (ht : c.time.coord x < start) :
    OverCell.EqF x x (f false) (f true) :=
  fun b i _ hy _ hq => (h b i).seam _ ⟨⟨hx, hy⟩, hq⟩ ht

lemma total : c.major.Pair (fun k => totalF (f k)) :=
  ⟨fun k => (h.fits k).total, fun _ hx ht => (h.early hx ht).totalF hx hx⟩

lemma mount : s.Pair (fun k => mountF (f k)) :=
  fun b i => ⟨fun k => (h.fits k).mount b i,
    fun _ hx ht => (h.early hx.1.1 ht).mountF hx.1.1 hx.1.1 b i _ hx.1.2 _ hx.2⟩

end Pair

variable [FarApart] (s : Spine c)

lemma total : Works s.mood c.major.mood totalF 1 :=
  Works.clm ((totalF (a := a)).restrictScalars 𝓡)
    (fun _ h => (pair h).total.mem)
    (fun _ _ _ => (cost_norm _).2.trans_eq (one_mul _).symm) zero_le_one

lemma mount : Works s.mood s.mood mountF 1 :=
  Works.clm ((mountF (a := a)).restrictScalars 𝓡)
    (fun _ h => (pair h).mount.mem)
    (fun _ _ _ => (cost_norm _).1.trans_eq (one_mul _).symm) zero_le_one

omit [FarApart] in
lemma lift_pair {f} (h : c.major.Pair f) : s.Pair (fun k => liftF (f k)) := by
  intro b i
  simp only [liftF_apply]
  have k := Weave.pair_fst (b := yBand.tile) h
  exact k.fst fun j => (s.one b i).lift (k.fits j).mem

omit [Params] [FarApart] in
lemma lift_le (f : TrigonometricField a) : ‖liftF f‖ ≤ ‖f‖ :=
  FiberEquations.norm_le_of_strip fun _ _ => by rw [liftF_apply, norm_fst, norm_fst]

lemma lift : Works c.major.mood s.mood liftF 1 :=
  Works.clm ((liftF (a := a)).restrictScalars 𝓡)
    (fun _ h => (s.lift_pair (Weave.pair h)).mem)
    (fun _ _ _ => (lift_le _).trans_eq (one_mul _).symm) zero_le_one

open FiberEquations

omit [Params] [FarApart] in
lemma strip_le {r : ℝ} (hr : 0 ≤ r) {d : TrigonometricField a.qSlab →L[𝓒] TrigonometricField a.qSlab}
    (hb : ∀ f, ‖d f‖ ≤ r * ‖f‖) (f : a.FVol) :
    ‖stripMap d f‖ ≤ r * ‖f‖ := by
  apply FiberEquations.norm_le_of_strip
  intro b i
  rw [stripMap_apply]
  exact (hb _).trans (mul_le_mul_of_nonneg_left (FiberEquations.strip_norm_le ..) hr)

lemma derivative {r : ℝ} (hr : 0 ≤ r) (v : (X × 𝓡) × 𝓡)
    (hb : ∀ f : TrigonometricField a.qSlab, ‖pd v f‖ ≤ r * ‖f‖) :
    Works s.mood s.mood (stripMap (pd v)) r := by
  refine Works.clm ((stripMap (pd (b := a.qSlab) v)).restrictScalars 𝓡) ?_
    (fun g _ i => strip_le hr hb (g i)) hr
  intro f h
  apply Pair.mem
  intro b i
  change (s.weave b i).Pair (fun j => stripMap (pd v) (f j) b i)
  simp only [stripMap_apply]
  exact (pair h b i).pd _

abbrev back (c : Cloth a) : a.FVol →L[𝓒] a.FVol :=
  stripMap (c.q.time.prim start)

lemma back_le (c : Cloth a) (f) : ‖back c f‖ ≤ duration * ‖f‖ :=
  strip_le (by tfast) (fun _ => c.q.time.norm_prim_le (c.q.span.symm ▸ start_mem) _
    (by rw [c.q.span]; exact length start_mem)) _

lemma back_works : Works s.mood s.mood (back c) duration := by
  refine Works.clm ((back c).restrictScalars 𝓡) ?_
    (fun _ _ _ => back_le c _) (by tfast)
  intro f h
  apply Pair.mem
  intro b i
  change (s.weave b i).Pair (fun j => stripMap (c.q.time.prim start) (f j) b i)
  simp only [stripMap_apply]
  exact (pair h b i).ret

lemma fresh {f} (h : f ∈ s.mood.alg) :
    back c (stripMap (pd c.q.time.dir) (f true - f false)) = f true - f false := by
  funext b i
  rw [back, stripMap_apply, stripMap_apply]
  exact Weave.fresh (f := fun k => f k b i) (A := (s.weave b i)) (h b i)

end Spine

end

/-!
## Platform for the kick

The `Setup` for actual use. Narrow horizontal caps for all algebras;
temporarily wide for the jump operator.
-/

namespace Dock

open FiberEquations
open EmissionCurve.Shoal (et ex ea)

variable [Scale]

abbrev Node := (𝓡 × 𝓡) × 𝓡

abbrev lane : Bool → Node
  | false => ex
  | true => ea

abbrev lap [EmissionCurve] : Bool → Node
  | false => EmissionCurve.per • ex
  | true => (0, 2 * cpi)

variable [Params]

lemma narrow : tile.cap ⊆ wide.cap :=
  prod_mono (prod_mono Subset.rfl (fun _ hv =>
    (show _ ≤ ‖physK‖⁻¹ from hv).trans (by tfast))) (fun _ hv =>
    (show _ ≤ ‖physK‖⁻¹ from hv).trans (by tfast))

abbrev Ground := TrigonometricField tile

abbrev Layer := tile.FVol

abbrev Cloud := TrigonometricField tile.sky

abbrev page := fld tile et ex ea

abbrev col := Column.fld tile et ex ea

/-- Base fields for jump data after widening (not the ports between generations). -/
abbrev port := TrigonometricField wide

def widen (f : Ground) : port := build wide f

def narrowB : port →L[𝓒] Ground := TrigonometricField.restrict Subset.rfl narrow

def narrowC : TrigonometricField wide.sky →L[𝓒] Cloud :=
  TrigonometricField.restrict Subset.rfl (prod_mono narrow Subset.rfl)

variable [EmissionCurve]

def pair (j x a : Ground) : port × port :=
  (widen j, pd ex ((EmissionCurve.surface wide).R * widen x) + pd ea (widen a))

def jump (j x a : Ground) (s : Side) : Air Cloud :=
  (EmissionCurve.solve s (pair j x a)).via narrowC

variable [FarApart]

def loom : Cloth tile where
  time := axis
  span := rfl
  dir := lane
  lap := lap
  cross i := by cases i <;> rfl
  across i := by
    cases i
    · exact mul_zero _
    · rfl
  step i _ hx t := by
    rw [mem_tile]
    simpa only [Prod.fst_add, Prod.smul_fst, show (lane i).1.1 = 0 by cases i <;> rfl,
      smul_zero, add_zero] using (mem_tile.mp hx)

abbrev highLoom := loom.left Column.heightTile

/-- Concrete equation setup (ground: base; cloud: vacuum collar). -/
abbrev platform : Setup where
  X := Node
  B := ⟨Ground⟩
  L := ⟨Layer⟩
  C := ⟨Cloud⟩
  p := page
  c := col
  w := EmissionCurve.surface tile
  ri := EmissionCurve.ri tile
  gi := EmissionCurve.gi tile
  ei := algebraMap 𝓡 Ground (EmissionCurve.c ^ 2)⁻¹
  ret := axis.prim start
  retL := Spine.back loom
  jump := jump

end Dock

end HarmonicTransfer.Impulse

end

end OAI.MathematicalPhysics.NavierStokes
