module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Turn.Gate
import OAI.MathematicalPhysics.NewtonianGravity.Corner.TwoCutTheorem
import OAI.MathematicalPhysics.NewtonianGravity.Convergence

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Turn
open Real Filter Transmission Triple
open scoped Topology ContDiff OAI.MathematicalPhysics.NewtonianGravity.Pair FastNormed FastBox
set_option maxSynthPendingDepth 3

/-- Offset `i` from left: decay of the spin-scale / radius ratio. -/
def fromLeft (Δ : ℝ) (i : ℕ) (v : ℝ) : ℝ :=
  exp (-Δ * i) * v

/-- Offset `j` from right: decay of outer variables. (`τ` is positive.) -/
def fromRight (Δ τ : ℝ) (j : ℕ) (a : Pair) : Pair :=
  (exp (-(Δ/2) * j) * a.1, exp (-τ * j) * a.2)

/-- Inputs to the step: spin multiplier u; outer variables a; inner variable v;
normalized variation. -/
abbrev StepInput := ℝ × Pair × ℝ × State

structure Step where
  domain : Set StepInput
  next : StepInput → State

def Step.run (F : Step) (u : ℝ) (a : Pair) (v : ℝ) (x : State) : State :=
  F.next (u, a, v, x)

/-- On either axis we have unrestricted size and affine state dependence. -/
structure Step.Axis (F : Step) (u : ℝ) (a : Pair) (v : ℝ) : Prop where
  mem x : (u, a, v, x) ∈ F.domain
  mixes : Mixes (F.run u a v)
  zero : a.2 = 0 → F.run u a v 0 = 0
  flip : v = 0 → ∀ x, F.run u a v (stateFlip x) = stateFlip (F.run u a v x)

structure Step.Good (F : Step) : Prop where
  isOpen : IsOpen F.domain
  smooth : ∀ t ∈ F.domain, ContDiffAt ℝ ∞ F.next t
  axes : ∀ᶠ t in 𝓝 ((1, 0, 0) : ℝ × Pair × ℝ),
    t.2.1 = 0 ∨ t.2.2 = 0 → F.Axis t.1 t.2.1 t.2.2
  corner : ∃ (S : Pair ≃L[ℝ] Pair) (g : ℝ), 0 < g ∧
    ∀ᶠ u in 𝓝 1, ∀ x,
      (F.run u 0 0 x).1 = x.1 ∧
      S (F.run u 0 0 x).2 =
        (exp g * (S x.2).1, exp (-g) * (S x.2).2)

/-- Limiting endpoint laws. For each end the arguments are

* spin multiplier u
* corresponding input variable (v for left, a for right)
* (corner bend state, longitudinal boundary datum). -/
structure Response where
  left : ℝ → ℝ → Bend × ℝ → State
  right : ℝ → Pair → Bend × ℝ → State

namespace Response

structure LeftAt (d : Response) (F : Step) (Δ u v : ℝ) : Prop where
  linear : IsLinearMap ℝ (d.left u v)
  datum {x} : d.left u v x = 0 → x.2 = 0
  trail x :
    ∃ z : ℕ → State, z 0 = d.left u v x ∧
      (∀ i, F.run u 0 (fromLeft Δ i v) (z i) = z (i+1)) ∧
      Tendsto z atTop (𝓝 (x.1, 0))

structure RightAt (d : Response) (F : Step) (Δ τ u : ℝ) (a : Pair) : Prop where
  smooth x : ContDiffAt ℝ ∞ (fun t : (ℝ × Pair) × _ => d.right t.1.1 t.1.2 t.2) ((u, a), x)
  linear : a.2 = 0 → IsLinearMap ℝ (d.right u a)
  split : SplitBend (fun x => (d.right u a (x, 0)).1)
  datum {x} : d.right u a x = 0 → x.2 = 0
  trail x :
    ∃ z : ℕ → State, z 0 = d.right u a x ∧
      (∀ j, F.run u (fromRight Δ τ (j+1) a) 0 (z (j+1)) = z j) ∧
      Tendsto z atTop (𝓝 (x.1, 0))

/-- Connecting the endpoints through long bridges. -/
def ConnectAt (d : Response) (F : Step) (Δ τ : ℝ) (s : ℝ × Pair × ℝ) : Prop :=
  ∀ ⦃P : Type⦄ [FastBox P] {p : P}
    {u : P → ℝ} {a : P → Pair} {v : ℝ}
    {x : P → Bend} {l r : P → ℝ} {k : ℕ → ℕ},
    CAt ∞ u p → CAt ∞ a p → (u p, a p, v) = s →
    CAt ∞ x p → CAt ∞ l p → CAt ∞ r p →
    Tendsto k atTop atTop →
    ∃ z : ℕ → ℕ → P → State,
      CConv ∞ atTop p (fun n => z n 0)
        (fun t => d.left (u t) v (x t, l t)) ∧
      CConv ∞ atTop p (fun n => z n (k n))
        (fun t => d.right (u t) (a t) (x t, r t)) ∧
      ∀ᶠ t in atTop ×ˢ 𝓝 p, ∀ i, i < k t.1 →
        ContinuousAt (z t.1 i) t.2 ∧
        let h := (u t.2, fromRight Δ τ (k t.1 - i) (a t.2), fromLeft Δ i v, z t.1 i t.2)
        h ∈ F.domain ∧ F.next h = z t.1 (i+1) t.2

structure Valid (d : Response) (F : Step) (Δ τ : ℝ) : Prop where
  left : ∀ᶠ t in 𝓝 (1, 0), d.LeftAt F Δ t.1 t.2
  right : ∀ᶠ t in 𝓝 (1, 0), d.RightAt F Δ τ t.1 t.2
  connect : ∀ᶠ t in 𝓝 (1, 0, 0), d.ConnectAt F Δ τ t

end Response

end OAI.MathematicalPhysics.NewtonianGravity.Two.Turn
end
end

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Turn
open Real Filter Transmission
open scoped Topology ContDiff OAI.MathematicalPhysics.NewtonianGravity.Pair FastNormed FastBox
set_option maxSynthPendingDepth 3

namespace BridgeProof
open Corner

/-! ### Contractions -/

def shrink (d : ℝ) : ℝ →L[ℝ] ℝ :=
  exp (-d) • ContinuousLinearMap.id ℝ ℝ

def shrinkPair (Δ τ : ℝ) : Pair →L[ℝ] Pair :=
  (shrink (Δ/2)).prodMap (shrink τ)

variable {Δ τ : ℝ}

theorem norm_shrink (h : 0 < Δ) : ‖shrink Δ‖ < 1 := by
  rw [shrink, norm_smul, Real.norm_of_nonneg (exp_pos _).le, ContinuousLinearMap.norm_id, mul_one]
  exact exp_lt_one_iff.mpr (neg_neg_of_pos h)

theorem norm_shrinkPair (hΔ : 0 < Δ) (hτ : 0 < τ) :
    ‖shrinkPair Δ τ‖ < 1 := by
  refine lt_of_le_of_lt ?_ (max_lt (norm_shrink (half_pos hΔ)) (norm_shrink hτ))
  exact (shrinkPair Δ τ).opNorm_le_bound ((norm_nonneg _).trans (le_max_left ..))
    fun x => max_le
      ((shrink _).le_of_opNorm_le_of_le (le_max_left ..) (le_max_left ‖x.1‖ ‖x.2‖))
      ((shrink _).le_of_opNorm_le_of_le (le_max_right ..) (le_max_right ‖x.1‖ ‖x.2‖))

def expand (d : ℝ) : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.equivOfInverse
    (exp d • ContinuousLinearMap.id ℝ ℝ) (shrink d)
    (fun x => by
      change exp (-d) * (exp d * x) = x
      rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul])
    (fun x => by
      change exp d * (exp (-d) * x) = x
      rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul])

theorem fromLeft_eq (d : ℝ) (i : ℕ) (v : ℝ) :
    fromLeft d i v = (shrink d ^ i) v := by
  unfold fromLeft
  induction i with
  | zero =>
    rw [Nat.cast_zero, mul_zero, exp_zero, one_mul, pow_zero]
    rfl
  | succ i ih =>
    rw [Nat.cast_succ, mul_add, mul_one, add_comm, exp_add, mul_assoc, ih, pow_succ']
    rfl

theorem fromRight_eq (Δ τ : ℝ) (j : ℕ) (a : Pair) :
    fromRight Δ τ j a = (shrinkPair Δ τ ^ j) a := by
  change (fromLeft _ _ _, fromLeft _ _ _) = _
  rw [fromLeft_eq, fromLeft_eq]
  induction j with
  | zero =>
    rw [pow_zero, pow_zero, pow_zero]
    rfl
  | succ j ih =>
    rw [pow_succ', pow_succ', pow_succ', mul_apply_eq_comp (shrinkPair _ _),
      ← ih]
    rfl

end BridgeProof

open BridgeProof

public theorem norm_fromLeft_le {d : ℝ} (hd : 0 < d) (i : ℕ) (v : ℝ) :
    ‖fromLeft d i v‖ ≤ ‖v‖ := by
  rw [fromLeft_eq]
  exact Corner.norm_decay_apply_le (norm_shrink hd).le i v

public theorem norm_fromRight_le {Δ τ : ℝ} (hΔ : 0 < Δ) (hτ : 0 < τ) (j : ℕ) (a : Pair) :
    ‖fromRight Δ τ j a‖ ≤ ‖a‖ := by
  rw [fromRight_eq]
  exact Corner.norm_decay_apply_le (norm_shrinkPair hΔ hτ).le j a

namespace BridgeProof
open Corner

/-! ### Obtain a two-cut solution -/

abbrev X := ℝ × ℝ × Bend
abbrev Input := ℝ × Pair × ℝ × X

def readInput (E : State ≃L[ℝ] X) (t : Input) : StepInput :=
  (t.1, t.2.1, t.2.2.1, E.symm t.2.2.2)

def conjugate (F : Step) (E : State ≃L[ℝ] X) (t : Input) : X :=
  E (F.next (readInput E t))

structure Engine (F : Step) (Δ τ : ℝ) where
  E : State ≃L[ℝ] X
  center x : E (x, 0) = (0, 0, x)
  flip x : (E (stateFlip x)).2.1 = (E x).2.1
  W : Set ℝ
  r : ℝ
  one : 1 ∈ W
  cut : TwoCut (conjugate F E) (readInput E ⁻¹' F.domain)
    (shrinkPair Δ τ) (shrink Δ) W r
  axes {u a v} : u ∈ W → ‖a‖ < r → ‖v‖ < r → (a = 0 ∨ v = 0) → F.Axis u a v
  fixes x : F.run 1 0 0 (x, 0) = (x, 0)
  hΔ : 0 < Δ
  hτ : 0 < τ

variable {F : Step} {Δ τ : ℝ}

open ContinuousLinearEquiv in
def coord (S : Pair ≃L[ℝ] Pair) : State ≃L[ℝ] X :=
  (prodComm ℝ Bend Pair).trans (((S.trans (prodComm ℝ ℝ ℝ)).prodCongr (.refl ℝ Bend)).trans
    (prodAssoc ℝ ℝ ℝ Bend))

theorem coord_apply (S : Pair ≃L[ℝ] Pair) (x : State) :
    coord S x = ((S x.2).2, (S x.2).1, x.1) := rfl

theorem diagonalize (h : F.Good) :
    ∃ (E : State ≃L[ℝ] X) (g : ℝ), 0 < g ∧
      (∀ x, E (x, 0) = (0, 0, x)) ∧
      (∀ x, (E (stateFlip x)).2.1 = (E x).2.1) ∧
      ∀ᶠ u in 𝓝 1, ∀ x, conjugate F E (u, 0, 0, x) =
        (shrink g x.1, expand g x.2.1, x.2.2) := by
  obtain ⟨S, g, hg, hc⟩ := h.corner
  refine ⟨coord S, g, hg, fun x => ?_, fun _ => rfl, hc.mono fun u hu => ?_⟩
  · simp only [coord_apply, map_zero, Prod.fst_zero, Prod.snd_zero]
  intro x
  obtain ⟨y, rfl⟩ := (coord S).surjective x
  change coord S (F.run u 0 0 ((coord S).symm (coord S y))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply, coord_apply, (hu y).1, (hu y).2]
  rfl

theorem smooth_read (E : State ≃L[ℝ] X) : ContDiff ℝ ∞ (readInput E) :=
  contDiff_fst.prodMk (contDiff_snd.fst.prodMk (contDiff_snd.snd.fst.prodMk
    (E.symm.contDiff.comp contDiff_snd.snd.snd)))

theorem engine (h : F.Good) (hΔ : 0 < Δ) (hτ : 0 < τ) :
    Nonempty (Engine F Δ τ) := by
  obtain ⟨E, g, hg, hc, hf, hd⟩ := diagonalize h
  obtain ⟨r, hr, ha⟩ := Metric.eventually_nhds_iff.mp h.axes
  obtain ⟨V, hV, hVo, hV1⟩ := mem_nhds_iff.mp (hd.and (Metric.ball_mem_nhds 1 hr))
  have ax {u a v} (hu : u ∈ V) (ha' : ‖a‖ < r) (hv : ‖v‖ < r)
      (he : a = 0 ∨ v = 0) : F.Axis u a v :=
    @ha (u, a, v) (max_lt (hV hu).2
      (max_lt ((dist_zero_right _).trans_lt ha') ((dist_zero_right _).trans_lt hv))) he
  have cd : CutData (conjugate F E) (readInput E ⁻¹' F.domain)
      (shrinkPair Δ τ) (shrink Δ) (shrink g) (expand g) V r := {
    isOpen := h.isOpen.preimage (smooth_read E).continuous
    smooth := fun t ht =>
      E.contDiff.contDiffAt.comp t
        ((h.smooth _ ht).comp t (smooth_read E).contDiffAt)
    ha := norm_shrinkPair hΔ hτ
    hb := norm_shrink hΔ
    hs := norm_shrink hg
    hu := norm_shrink hg
    open_V := hVo
    r_pos := hr
    axes := fun _ hu _ _ ha' hv he _ => (ax hu ha' hv he).mem _
    affine := fun _ hu _ _ ha' hv he =>
      ((mixes_clm E.toContinuousLinearMap).comp ((ax hu ha' hv he).mixes.comp
        (mixes_clm E.symm.toContinuousLinearMap))).affine
    split := fun _ hu => (hV hu).1
  }
  obtain ⟨W, hW, hWV, s, hs, ⟨cut⟩⟩ :=
    cd.twoCut isCompact_singleton (Set.singleton_subset_iff.mpr hV1)
  refine ⟨⟨E, hc, hf, W, s, hW rfl, cut,
    fun hu a v => ax (hWV hu) (a.trans hs) (v.trans hs), ?_, hΔ, hτ⟩⟩
  intro x
  have hx := hd.self_of_nhds (0, 0, x)
  change E (F.run 1 0 0 (E.symm (0, 0, x))) = (shrink g 0, expand g 0, x) at hx
  rw [map_zero, map_zero, ← hc, E.symm_apply_apply] at hx
  exact E.injective hx

/-! ### Linearity and symmetry on an infinite edge -/

structure Edge where
  go : ℕ → State → State
  src : ℕ → ℕ
  dst : ℕ → ℕ
  boundary : State →L[ℝ] ℝ

abbrev Label := Bend × ℝ

namespace Edge

structure Trail (e : Edge) (x : Label) (z : ℕ → State) : Prop where
  step i : e.go i (z (e.src i)) = z (e.dst i)
  far : Tendsto z atTop (𝓝 (x.1, 0))
  near : e.boundary (z 0) = x.2

structure Law (e : Edge) (f : Label → State) : Prop where
  trail x : ∃ z, e.Trail x z
  value {x z} : e.Trail x z → z 0 = f x
  mixes i : Mixes (e.go i)

namespace Law

variable {e : Edge} {f : Label → State} (h : e.Law f)
include h

theorem datum {x} (h0 : f x = 0) : x.2 = 0 := by
  obtain ⟨_, hx⟩ := h.trail x
  rw [← hx.near, h.value hx, h0, map_zero]

theorem affine : Mixes f := by
  intro a x y w
  obtain ⟨u, hx⟩ := h.trail x
  obtain ⟨v, hy⟩ := h.trail y
  obtain ⟨z, hw⟩ := h.trail w
  rw [← h.value hx, ← h.value hy, ← h.value hw]
  refine (h.value (z := fun i => mix a (u i) (v i) (z i)) ⟨?_, ?_, ?_⟩).symm
  · intro i
    rw [h.mixes i, hx.step, hy.step, hw.step]
  · let L : Label →L[ℝ] State := (ContinuousLinearMap.fst ℝ Bend ℝ).prod 0
    change Tendsto _ _ (𝓝 (L (mix a x y w)))
    rw [mixes_clm L]
    exact hx.far.add ((hy.far.sub hw.far).const_smul _)
  · rw [mixes_clm e.boundary, hx.near, hy.near, hw.near]; rfl

theorem linear (hz : ∀ i, e.go i 0 = 0) : IsLinearMap ℝ f :=
  h.affine.linear (h.value (x := 0) (z := fun _ => 0) ⟨hz, tendsto_const_nhds, map_zero _⟩).symm

theorem slice : Mixes (fun x => (f (x, 0)).1) :=
  (mixes_clm (ContinuousLinearMap.fst ℝ Bend Pair)).comp
    (h.affine.comp (mixes_clm (.inl ℝ Bend ℝ)))

theorem flip (hb : ∀ x, e.boundary (stateFlip x) = e.boundary x)
    (hg : ∀ i x, e.go i (stateFlip x) = stateFlip (e.go i x)) (x : Bend) :
    (f (bendFlip x, 0)).1 = bendFlip (f (x, 0)).1 := by
  obtain ⟨z, hz⟩ := h.trail (x, 0)
  have ht : e.Trail (bendFlip x, 0) (fun i => stateFlip (z i)) :=
    ⟨fun i => by rw [hg, hz.step], (stateFlip.continuous.tendsto _).comp hz.far,
      (hb _).trans hz.near⟩
  rw [← h.value ht, ← h.value hz]
  rfl

end Law
end Edge

namespace Engine
variable (d : Engine F Δ τ) {u v : ℝ} {a : Pair}

def node (t : Input) (k : K) : State :=
  d.E.symm (d.cut.sol t k)

def answer : Response where
  left u v x := d.node (u, 0, v, x.2, 0, x.1) (0, ⊤)
  right u a x := d.node (u, a, 0, 0, x.2, x.1) (⊤, 0)

theorem small₁ : ‖(0 : Pair)‖ < d.r := norm_zero.trans_lt d.cut.r_pos
theorem small₂ : ‖(0 : ℝ)‖ < d.r := norm_zero.trans_lt d.cut.r_pos

def left (u v : ℝ) : Edge where
  go i := F.run u 0 (fromLeft Δ i v)
  src := id
  dst := (·+1)
  boundary := (.fst ℝ _ _) ∘L d.E.toContinuousLinearMap

def right (u : ℝ) (a : Pair) : Edge where
  go j := F.run u (fromRight Δ τ (j+1) a) 0
  src := (·+1)
  dst := id
  boundary := (.fst ℝ _ _) ∘L (.snd ℝ _ _) ∘L d.E.toContinuousLinearMap

theorem encoded (t : Input) (k : K) : d.E (d.node t k) = d.cut.sol t k :=
  d.E.apply_symm_apply _

theorem node_step {t : Input} {i j : K}
    (h : conjugate F d.E (u, a, v, d.cut.sol t i) = d.cut.sol t j) :
    F.run u a v (d.node t i) = d.node t j :=
  d.E.injective (h.trans (d.encoded t j).symm)

theorem encode_step {x y}
    (h : F.run u a v x = y) : conjugate F d.E (u, a, v, d.E x) = d.E y := by
  change d.E (F.run u a v (d.E.symm (d.E x))) = _
  rw [d.E.symm_apply_apply, h]

theorem node_far {t : Input} {k : ℕ → K} {x : Bend}
    (h : Tendsto (fun i => d.cut.sol t (k i)) atTop (𝓝 (0, 0, x))) :
    Tendsto (fun i => d.node t (k i)) atTop (𝓝 (x, 0)) := by
  have he := d.E.symm.continuous.tendsto (d.E (x, 0))
  rw [d.E.symm_apply_apply, d.center] at he
  exact he.comp h

theorem encode_far {x : Bend} {z : ℕ → State}
    (h : Tendsto z atTop (𝓝 (x, 0))) :
    Tendsto (fun i => d.E (z i)) atTop (𝓝 (0, 0, x)) :=
  (d.center x) ▸ (d.E.continuous.tendsto _).comp h

variable (hu : u ∈ d.W) (ha : ‖a‖ < d.r) (hv : ‖v‖ < d.r)

include hu ha hv in
theorem left_trail (x : X) : (d.left u v).Trail (x.2.2, x.1)
    (fun i => d.node (u, a, v, x) (i, ⊤)) where
  step i := by
    change F.run u 0 (fromLeft Δ i v) (d.node _ _) = _
    rw [fromLeft_eq]
    exact d.node_step (d.cut.left_step hu ha hv x i)
  far := d.node_far (d.cut.left_limit hu ha hv x)
  near := by
    change (d.E (d.node _ (0, ⊤))).1 = x.1
    rw [d.encoded, d.cut.init hu ha hv]

include hu ha hv in
theorem right_trail (x : X) : (d.right u a).Trail (x.2.2, x.2.1)
    (fun j => d.node (u, a, v, x) (⊤, j)) where
  step j := by
    change F.run u (fromRight Δ τ (j+1) a) 0 (d.node _ _) = _
    rw [fromRight_eq]
    exact d.node_step (d.cut.right_step hu ha hv x j)
  far := d.node_far (d.cut.right_limit hu ha hv x)
  near := by
    change (d.E (d.node _ (⊤, 0))).2.1 = x.2.1
    rw [d.encoded, d.cut.final hu ha hv]

section
include hu hv

theorem left_axis (i) : F.Axis u 0 (fromLeft Δ i v) :=
  d.axes hu d.small₁ ((norm_fromLeft_le d.hΔ i v).trans_lt hv) (.inl rfl)

theorem left_law : (d.left u v).Law (d.answer.left u v) where
  trail x := ⟨_, d.left_trail hu d.small₁ hv (x.2, 0, x.1)⟩
  value {x z} hz := by
    change z 0 = d.node _ _
    apply d.E.injective
    rw [d.encoded]
    exact (d.cut.left_unique hu d.small₁ hv (x.2, 0, x.1)
      (fun i => d.E (z i))
      (fun i => by rw [← fromLeft_eq]; exact d.encode_step (hz.step i))
      hz.near (d.encode_far hz.far) 0).symm
  mixes i := (d.left_axis hu hv i).mixes

theorem leftAt : d.answer.LeftAt F Δ u v where
  linear := (d.left_law hu hv).linear fun i => (d.left_axis hu hv i).zero rfl
  datum := (d.left_law hu hv).datum
  trail x :=
    let h := d.left_law hu hv
    (h.trail x).imp fun _ hz => ⟨h.value hz, hz.step, hz.far⟩

end

section
include hu ha

theorem right_axis (j) : F.Axis u (fromRight Δ τ j a) 0 :=
  d.axes hu ((norm_fromRight_le d.hΔ d.hτ j a).trans_lt ha) d.small₂ (.inr rfl)

theorem right_law : (d.right u a).Law (d.answer.right u a) where
  trail x := ⟨_, d.right_trail hu ha d.small₂ (0, x.2, x.1)⟩
  value {x z} hz := by
    change z 0 = d.node _ _
    apply d.E.injective
    rw [d.encoded]
    exact (d.cut.right_unique hu ha d.small₂ (0, x.2, x.1)
      (fun j => d.E (z j))
      (fun j => by rw [← fromRight_eq]; exact d.encode_step (hz.step j))
      hz.near (d.encode_far hz.far) 0).symm
  mixes j := (d.right_axis hu ha (j+1)).mixes

end

include hu ha hv in
theorem cd_node (x : X) (k : K) :
    ContDiffAt ℝ ∞ (fun t => d.node t k) (u, a, v, x) :=
  d.E.symm.contDiff.contDiffAt.comp _ (d.cut.cd_eval_sol hu ha hv x k)

include hu ha in
theorem cd_right (x) :
    ContDiffAt ℝ ∞ (fun t : (ℝ × Pair) × _ => d.answer.right t.1.1 t.1.2 t.2) ((u, a), x) :=
  (d.cd_node hu ha d.small₂ (0, x.2, x.1) (⊤, 0)).comp
    (f := fun t : (ℝ × Pair) × Label => (t.1.1, t.1.2, 0, 0, t.2.2, t.2.1)) ((u, a), x)
    (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk
      (contDiffAt_const.prodMk (contDiffAt_const.prodMk
        (contDiffAt_snd.snd.prodMk contDiffAt_snd.fst)))))

theorem right_base (x : Bend) : d.answer.right 1 0 (x, 0) = (x, 0) := by
  have hz : (d.right 1 0).Trail (x, 0) (fun _ => (x, 0)) := {
    step j := by
      change F.run 1 (fromRight Δ τ (j+1) 0) 0 (x, 0) = _
      rw [fromRight_eq, map_zero, d.fixes]
    far := tendsto_const_nhds
    near := by
      change (d.E (x, 0)).2.1 = 0
      rw [d.center]
  }
  exact ((d.right_law d.one d.small₁).value hz).symm

theorem param {P : Type} [TopologicalSpace P] {p : P} {u : P → ℝ}
    (hu : Tendsto u (𝓝 p) (𝓝 1)) : ∀ᶠ t in 𝓝 p, u t ∈ d.W :=
  hu.eventually (d.cut.open_V.mem_nhds d.one)

theorem eventually_right :
    ∀ᶠ t in 𝓝 (1, 0), d.answer.RightAt F Δ τ t.1 t.2 := by
  let f (t : ℝ × Pair) (x : Bend) := (d.answer.right t.1 t.2 (x, 0)).1
  have hf : ContDiffAt ℝ ∞ (Function.uncurry f) ((1, 0), 0) :=
    ((d.cd_right d.one d.small₁ (0, 0)).comp
      (f := fun z => (z.1, z.2, 0)) ((1, 0), 0)
      (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))).fst
  have hi := injective_near_id hf fun x => congrArg Prod.fst (d.right_base x)
  filter_upwards [hi, d.param continuousAt_fst,
    continuousAt_snd.norm.eventually (gt_mem_nhds d.small₁)] with t hit hut hat
  have h := d.right_law hut hat
  exact {
    smooth := d.cd_right hut hat
    linear := fun hz => h.linear fun j => (d.right_axis hut hat (j+1)).zero (by
      change _ * t.2.2 = 0
      exact mul_eq_zero_of_right _ hz)
    split := ⟨h.slice, h.flip d.flip
      (fun j => (d.right_axis hut hat (j+1)).flip rfl), hit h.slice⟩
    datum := h.datum
    trail x := (h.trail x).imp fun _ hz => ⟨h.value hz, hz.step, hz.far⟩
  }

/-! ### Through the finite bridge -/

def posn (k i : ℕ) : K := (i, (k-i : ℕ))

theorem posn_left {k : ℕ → ℕ} (h : Tendsto k atTop atTop) :
    Tendsto (fun n => posn (k n) 0) atTop (𝓝 (0, ⊤)) :=
  tendsto_const_nhds.prodMk_nhds (ENat.tendsto_natCast_nhds_top.comp h)

theorem posn_right {k : ℕ → ℕ} (h : Tendsto k atTop atTop) :
    Tendsto (fun n => posn (k n) (k n)) atTop (𝓝 (⊤, 0)) := by
  simp only [posn, Nat.sub_self, Nat.cast_zero]
  exact (ENat.tendsto_natCast_nhds_top.comp h).prodMk_nhds tendsto_const_nhds

theorem steps (R : ℝ) :
    ∀ᶠ k in atTop, ∀ {u a v}, u ∈ d.W → ‖a‖ < d.r → ‖v‖ < d.r →
      ∀ x : X, ‖x‖ ≤ R → ∀ i, i < k →
        let h := (u, fromRight Δ τ (k-i) a, fromLeft Δ i v, d.node (u, a, v, x) (posn k i))
        h ∈ F.domain ∧ F.next h = d.node (u, a, v, x) (posn k (i+1)) := by
  obtain ⟨N, h⟩ := d.cut.steps R
  filter_upwards [eventually_gt_atTop N] with k hk u a v hu ha hv x hx i hi
  let j := k-(i+1)
  have hn : N ≤ i+j := by unfold j; omega
  have hs := h hu ha hv x hx i j (by rw [← Nat.cast_add]; exact ENat.natCast_le_natCast.mpr hn)
  rw [← Nat.cast_succ j, show j.succ = k - i by unfold j; omega,
    decay_nat, decay_nat, ← Nat.cast_succ i] at hs
  rw [fromRight_eq, fromLeft_eq]
  exact ⟨hs.1, d.node_step hs.2⟩

theorem connect {s : ℝ × Pair × ℝ} (hs : s.1 ∈ d.W) (ha : ‖s.2.1‖ < d.r)
    (hv : ‖s.2.2‖ < d.r) : d.answer.ConnectAt F Δ τ s := by
  intro P _ p u a v x l r k hu hca he hx hl hr hk
  subst s
  let b (t : P) : X := (l t, r t, x t)
  let inp (t : P) : Input := (u t, a t, v, b t)
  have hb : CAt ∞ b p := hl.prodMk (hr.prodMk hx)
  have hi : CAt ∞ inp p := hu.prodMk (hca.prodMk (CAt.const.prodMk hb))
  have hev : ∀ᶠ t in 𝓝 p, u t ∈ d.W ∧ ‖a t‖ < d.r :=
    (hu.continuousAt.eventually (d.cut.open_V.mem_nhds hs)).and
      (hca.continuousAt.norm.eventually (gt_mem_nhds ha))
  have conv {kn : ℕ → K} {k₀} (h : Tendsto kn atTop (𝓝 k₀)) :
      CConv ∞ atTop p (fun n t => d.node (inp t) (kn n)) (fun t => d.node (inp t) k₀) :=
    (conv_comp (d.cut.conv_sol hs ha hv (b p) h) (cConv_fixed hi) rfl).clm
      d.E.symm.toContinuousLinearMap
  refine ⟨fun n i t => d.node (inp t) (posn (k n) i),
    conv_limit (conv (posn_left hk)) (hev.mono fun t h =>
      (d.left_law h.1 hv).value (d.left_trail h.1 h.2 hv (b t))),
    conv_limit (conv (posn_right hk)) (hev.mono fun t h =>
      (d.right_law h.1 h.2).value (d.right_trail h.1 h.2 hv (b t))), ?_⟩
  have hbound : ∀ᶠ t in 𝓝 p, ‖b t‖ ≤ ‖b p‖ + 1 :=
    hb.continuousAt.norm.eventually (ge_mem_nhds (lt_add_one _))
  filter_upwards [(hk.comp tendsto_fst).eventually (d.steps (‖b p‖ + 1)),
    tendsto_snd.eventually ((hev.and hbound).and hi)]
    with t hh ⟨⟨⟨hu', ha'⟩, hb'⟩, hi'⟩ i hik
  exact ⟨(d.cd_node hu' ha' hv (b t.2) (posn (k t.1) i)).continuousAt.comp_of_eq
    hi'.continuousAt rfl, hh hu' ha' hv (b t.2) hb' i hik⟩

theorem valid : d.answer.Valid F Δ τ where
  left := by
    filter_upwards [d.param continuousAt_fst,
      continuousAt_snd.norm.eventually (gt_mem_nhds d.small₂)]
      with t h k using d.leftAt h k
  right := d.eventually_right
  connect := by
    filter_upwards [d.param continuousAt_fst,
      continuousAt_snd.fst.norm.eventually (gt_mem_nhds d.small₁),
      continuousAt_snd.snd.norm.eventually (gt_mem_nhds d.small₂)]
      with t h k g using d.connect h k g

end Engine
end BridgeProof

/-- Boundary problem for bridges. -/
public theorem Step.Good.response {F : Step} (h : F.Good)
    {Δ τ : ℝ} (hΔ : 0 < Δ) (hτ : 0 < τ) : ∃ d : Response, d.Valid F Δ τ := by
  obtain ⟨d⟩ := engine h hΔ hτ
  exact ⟨_, d.valid⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Turn
