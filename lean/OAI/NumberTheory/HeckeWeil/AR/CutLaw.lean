module

public import OAI.NumberTheory.HeckeWeil.AR.Cut
public import OAI.NumberTheory.HeckeWeil.AR.CallLaw
public import OAI.NumberTheory.HeckeWeil.AR.Present

/-!
# Reading levels (calculus): interfaces

Interface organizing key properties of any `Flags` presentation for downstream
use. `CutAPI` proved in `CutProof`.

Note on names: the elementary identities `len_ind`, `size_sq_ind`, `ind_inf`,
`ind_sup`, `total_obj` here are also available separately in module `Ind`
as `ind_len`, `ind_size_sq`, `ind_meet`, `ind_join`, `obj_total`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped Topology

/-- Cut calculus for any given flag presentation. In particular, lattice
compatibility, intrinsic indicators, displacement tails, and naturality via the
left zoom formula. -/
class CutTheory (X : Type*) [Flags X] : Prop where
  /- Sufficient condition to construct. -/
  isFil_bounded (f : ℝ → Obj X) (ha : Antitone f)
      (hl : ∀ t, ContinuousWithinAt f (Iic t) t)
      (l u : ℝ) (h₁ : ∀ t ≤ l, f t = ⊤) (h₂ : ∀ t, u < t → f t = ⊥) :
    IsFil f
  /- Regularity and convergence. -/
  countable_cut (x : X) : {t | ¬ ContinuousAt (cut x) t}.Countable
  measurable_cut (x : X) : StronglyMeasurable (cut x)
  tendsto_cut_top (x : X) : Tendsto (cut x) atTop (𝓝 ⊥)
  tendsto_cut_bot (x : X) : Tendsto (cut x) atBot (𝓝 ⊤)
  /- Continuity in the flag at continuity cuts. -/
  continuousAt_cut {x : X} {t : ℝ} (h : ContinuousAt (cut x) t) :
    ContinuousAt (fun p : X × ℝ => cut p.1 p.2) (x, t)
  /- Lattice. -/
  cut_inf (x y : X) (t : ℝ) : cut (x ⊓ y) t = cut x t ⊓ cut y t
  cut_sup (x y : X) (t : ℝ) : cut (x ⊔ y) t = cut x t ⊔ cut y t
  cut_clip (x : X) (a b t : ℝ) :
    cut (clip x a b) t = if t ≤ a then ⊤ else if t ≤ b then cut x t else ⊥
  ind_inf (U V : Obj X) : ind (U ⊓ V) = ind U ⊓ ind V
  ind_sup (U V : Obj X) : ind (U ⊔ V) = ind U ⊔ ind V

  /- Indicators. -/
  len_ind (U : Obj X) : len (ind U) = len U
  size_sq_ind (U : Obj X) : size (ind U) ^ 2 = len U
  pair_ind (U V : Obj X) : pair (ind U) (ind V) = len (U ⊓ V)
  dist_sq_ind (U V : Obj X) : dist (ind U) (ind V) ^ 2 = dist U V
  gap_ind (U V : Obj X) : gap (ind U) (ind V) = gap U V
  continuous_ind : Continuous (ind : Obj X → X)
  isInd_ind (U : Obj X) : IsInd (ind U)
  ind_cut_one {x : X} (hx : IsInd x) : ind (cut x 1) = x

  /- Integrals. -/
  total_obj : total (Obj X) = rate X
  tail_displ (x : X) (t : ℝ) : (displ 0 x).real (Ici t) = len (cut x t)
  integrable_tail (x : X) : Integrable (tailLen (cut x))
  integrable_gap_cut (x y : X) : Integrable (fun t => gap (cut x t) (cut y t))
  integral_gap_cut (x y : X) : (∫ t, gap (cut x t) (cut y t)) = gap x y
  integrable_dist_cut (x y : X) : Integrable (fun t => dist (cut x t) (cut y t))
  integral_dist_cut (x y : X) : (∫ t, dist (cut x t) (cut y t)) = d1 x y
  /-- Indicator recovery via left zoom, useful for naturality of cuts. -/
  tendsto_clip_cut (x : X) (t : ℝ) :
    Tendsto (fun r : ℝ => clip (shift (dil r x) (1 - r * t)) 0 1) atTop (𝓝 (ind (cut x t)))

export CutTheory (isFil_bounded countable_cut measurable_cut tendsto_cut_top tendsto_cut_bot
  continuousAt_cut cut_inf cut_sup cut_clip ind_inf ind_sup len_ind size_sq_ind
  pair_ind dist_sq_ind gap_ind continuous_ind isInd_ind ind_cut_one total_obj tail_displ
  integrable_tail integrable_gap_cut integral_gap_cut integrable_dist_cut
  integral_dist_cut tendsto_clip_cut)

attribute [fun_prop] CutTheory.continuous_ind
-- Keep lattice lemmas manual to avoid overlaps.
attribute [simp] CutTheory.len_ind CutTheory.size_sq_ind

universe u

/-- Cut calculus on all `Flags`. -/
class CutAPI : Prop where
  cuts (X : Type u) [Flags X] : CutTheory X
attribute [instance] CutAPI.cuts

end OAI.NumberTheory.HeckeWeil.AR
