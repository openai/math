module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APISlotsCuts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIDiagOptics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag.Trace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIBlocks

/-!
# Point-distribution kernels at low exchange

These will be used to construct the scalar potentials and to
recognize and estimate the soft source in the effective action.
Compare ADS Xray.

We give the size and Lipschitz estimates (in units of the tile).
Also localization in time, and narrow streaming bandwidth for the
field representing a point-distribution probe.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag

set_option autoImplicit false
noncomputable section

section

open Ultra RM Years Action

variable [Request] [Design]

section

variable [Moment]

def softTax : ℝ := N ^ (1 / (c 5.65 : ℝ))

def queryDist (e : Event) (y : ESU) (a : S2) (z : ESU) (a' : S2) : ℝ :=
  cdist y z / e.tile.R + dist a a'

structure QueryLip (e : Event) (g : ESU → S2 → ℂ) (A : ℝ) : Prop where
  size (y a) : ‖g y a‖ ≤ A
  diff (y a z a') : ‖g y a - g z a'‖ ≤ A * queryDist e y a z a'

structure QueryPair (e f : Event) (g : ESU → S2 → ESU → S2 → ℂ) (A : ℝ) : Prop where
  left (z a') : QueryLip e (fun y a => g y a z a') A
  right (y a) : QueryLip f (g y a) A

variable [Horizon] [KitPt] [StagePt] [RawKit] [TieSym]

def seedA (e : Event) (x : RunField) (y : ESU) (a : S2) : ℂ :=
  e.probe .actual y a (injectPair x)

def seedF (e : Event) (F : RawField) (y : ESU) (a : S2) : ℂ :=
  cbra (e.response .actual y a) F

def seedB (e f : Event) (y : ESU) (a : S2) (z : ESU) (a' : S2) : ℂ :=
  e.current .actual y a (f.response .actual z a')

def seedC (e f : Event) (y : ESU) (a : S2) (z : ESU) (a' : S2) : ℂ :=
  cbra (f.response .actual z a') (opK (e.response .actual y a))

end

variable [Scene] [Mosaic]

structure CheapEvent (e : Hy Event) : Prop where
  event : Ev (e ∈ events)
  low : Ev (Low e)

variable [Kit] [Stage] [RawKit] [TieSym]

structure PointProbe [Span] (e : Hy Event) : Prop where
  coarse_lip {x : Hy RunField} (hx : Motif 8 x) :
    ∃ A : Hy ℝ, (A ≲[coarse] 1) ∧ Ev (QueryLip e (seedA e x) A)

  agree {i : HPane} (hi : arc (mark i) e.center.1 ≲ d ^ (-0.5 : ℝ))
      {x : Hy RunField} (hx : Motif 8 x) (ha : Agree x 0 i) :
    ∃ A : Hy ℝ, (A ≺[coarse] 1) ∧ Ev (QueryLip e (seedA e x) A)

  beacon (y : Hy ESU) (a : Hy S2) :
    ∃ z : Hy RunField, Leak.Bw N e.k z ∧
      ∀ {x : Hy RunField}, Motif 8 x → Ev (seedA e x y a = cbra x z)

  player {i : HPane} {x : Hy RunField} (hx : Player i x) :
    Ev (QueryLip e (seedA e x) (softTax / e.tile.R))

  medium (hk : Ev (e.k ≤ lowRadius)) {i : HPane} {x : Hy RunField} (hx : Player i x)
      (hi : Confined (fun j => -(lam j)) (-(N ^ (zed / 75))) x)
      (y : Hy ESU) (a : Hy S2) :
    ‖seedA e x y a‖ ≲[faint] N ^ (-zed / 500)

class KernelAPI [Pace] : Prop where
  probe [Span] [GoodSpan] {e : Hy Event} (he : CheapEvent e) : PointProbe e

  coarse_force [Span] [GoodSpan] {e : Hy Event} (he : CheapEvent e)
      {F : Hy RawField} (hF : Motif 8 F) :
    ∃ A : Hy ℝ, (A ≲[coarse] 1) ∧ Ev (QueryLip e (seedF e F) A)

  force [Span] [GoodSpan] {e : Hy Event} (he : CheapEvent e)
      {F : Hy RawField} (hF : GoodForce F) :
    Ev (QueryLip e (seedF e F) (m * softTax / e.tile.R))

  linkB [Span] [GoodSpan] {e f : Hy Event} (he : CheapEvent e) (hf : CheapEvent f)
      (h : Ev (MaskB e f)) :
    Ev (QueryPair e f (seedB e f) (softTax / (e.tile.R * f.tile.R)))
  linkC [Span] [GoodSpan] {e f : Hy Event} (he : CheapEvent e) (hf : CheapEvent f)
      (h : Ev (MaskC e f)) :
    Ev (QueryPair e f (seedC e f) (softTax / (e.tile.R * f.tile.R)))

end

/-! ## Net algebra and emission -/

open Micro MeasureTheory

namespace Net

variable (n : Net) (g h : ESU → S2 → ℂ)

lemma integral_add : n.integral (fun y a => g y a + h y a) = n.integral g + n.integral h := by
  simp only [integral, Strand.integral, mul_add, ←Pi.add_def, map_add]
  exact List.sum_map_add

lemma integral_smul (c : ℂ) :
    n.integral (fun y a => c • g y a) = c • n.integral g := by
  simp only [integral, Strand.integral, mul_smul_comm, ←Pi.smul_def, map_smul]
  rw [List.smul_sum, List.map_map]; rfl

/-- Testing against a net as a linear functional. -/
def functional : (ESU → S2 → ℂ) →ₗ[ℂ] ℂ where
  toFun := n.integral
  map_add' := n.integral_add
  map_smul' c g := n.integral_smul g c

lemma integral_zero : n.integral (fun _ _ => 0) = 0 :=
  map_zero n.functional

lemma integral_neg : n.integral (fun y a => -g y a) = -n.integral g :=
  map_neg n.functional g

lemma integral_sub : n.integral (fun y a => g y a - h y a) = n.integral g - n.integral h :=
  map_sub n.functional g h

lemma integral_congr {g h : ESU → S2 → ℂ} (he : ∀ y a, g y a = h y a) :
    n.integral g = n.integral h := congrArg _ (funext fun y => funext (he y))

lemma integral_sum {I : Type} (s : Finset I) (f : I → ESU → S2 → ℂ) :
    n.integral (fun y a => ∑ i ∈ s, f i y a) = ∑ i ∈ s, n.integral (f i) := by
  simp only [←Finset.sum_apply]
  exact map_sum n.functional f s

end Net

open Years RM Action

variable [Request] [Design] [Moment] [Horizon] [KitPt] [StagePt] [RawKit] [TieSym]
variable [CutAPI] {e : Event} (hk : 1 ≤ e.k) (ho : Optics e .actual)
include hk ho

/-- Emission is through the cutoff, and linear maps pass through the net integral. -/
private lemma emission_preimage (n : Net) :
    ∃ v : RawField, ∀ L : RawField → ℂ, IsLinearMap ℂ (fun z => L (cut e.k z)) →
      L (cut e.k v) = n.integral (fun y a => L (e.response .actual y a)) := by
  classical
  let s := (cut_laws hk).finite.cols.toFinset
  choose v hv using ho.response_range
  let B (i : CIdx × RawIx) : RawField := Pi.single i 1
  have resp y a :
      cut e.k (∑ i ∈ s, v y a i • B i) = e.response .actual y a := by
    rw [← hv]
    funext j
    by_contra h
    obtain ⟨i, hi, hi'⟩ := exists_of_ap_ne (show
        cut e.k ((∑ i ∈ s, v y a i • B i) - v y a) j ≠ 0 by
      rw [map_sub, Pi.sub_apply]
      exact sub_ne_zero.mpr h)
    have mem : i ∈ s := Set.Finite.mem_toFinset _ |>.mpr ⟨j, hi⟩
    exact hi' (by simp [B, Finset.sum_apply, Pi.single_apply, mem])
  refine ⟨∑ i ∈ s, n.integral (fun y a => v y a i) • B i, fun L h => ?_⟩
  let F := h.mk' _
  change F _ = _
  simp only [← resp]
  change _ = n.integral (fun y a => F (∑ i ∈ s, v y a i • B i))
  simp only [map_sum, map_smul, n.integral_sum]
  exact Finset.sum_congr rfl fun i _ => by
    simpa only [smul_eq_mul, mul_comm (F (B i))] using
      (n.integral_smul (fun y a => v y a i) (F (B i))).symm

private lemma emission_eq (n : Net) :
    (∃ v : RawField, cut e.k v = emit e n) ∧
    ∀ L : RawField → ℂ, IsLinearMap ℂ (fun z => L (cut e.k z)) →
      L (emit e n) = n.integral (fun y a => L (e.response .actual y a)) := by
  obtain ⟨v, h⟩ := emission_preimage hk ho n
  have eq : cut e.k v = emit e n := by
    funext i
    exact h (fun x => x i) ((LinearMap.proj i).comp (cut e.k).run).isLinear
  rw [← eq]
  exact ⟨⟨v, rfl⟩, h⟩

lemma emit_range (n : Net) : ∃ v : RawField, cut e.k v = emit e n :=
  (emission_eq hk ho n).1

lemma emit_through_cut (n : Net) (L : RawField → ℂ) (h : IsLinearMap ℂ (fun z => L (cut e.k z))) :
    L (emit e n) = n.integral (fun y a => L (e.response .actual y a)) :=
  (emission_eq hk ho n).2 L h

lemma emit_through (n : Net) (L : RawField → ℂ) (h : IsLinearMap ℂ L) :
    L (emit e n) = n.integral (fun y a => L (e.response .actual y a)) :=
  emit_through_cut hk ho n L (((h.mk' _).comp (cut e.k).run).isLinear)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag
