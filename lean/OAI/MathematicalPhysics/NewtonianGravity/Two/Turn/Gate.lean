module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Turn.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.FastBox
public import OAI.MathematicalPhysics.NewtonianGravity.CAt
import OAI.MathematicalPhysics.NewtonianGravity.Hop
import OAI.MathematicalPhysics.NewtonianGravity.ImplicitConv

/-!
# Matching repeated turns

We use the implicit function theorem at seams. We formulate the argument somewhat
abstractly. Each end of an arc (e.g. outer or inner end of a long half-passage) is
represented by a `Gate`. It declares what coordinates we use at this end and the law
to which they should converge. This law depends on:

* spin multiplier `u`;
* an amplitude `a` (only used at the very first and last outer ends);
* a center coordinate `x`, which will propagate by rotations;
* a scalar `l` for the longitudinal boundary condition.

`Ready` means the laws at two gates are jointly achievable, smoothly, as limits of actual
passages. `Ready.join` glues across a seam, given linear conditions.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Turn
open Real Filter Transmission Triple
open scoped Topology ContDiff OAI.MathematicalPhysics.NewtonianGravity.Pair FastNormed FastBox
set_option maxSynthPendingDepth 3

abbrev Bend := Pair × Pair

structure Gate where
  point : ℕ → ℝ → ℝ → State → RPt 3
  law : ℝ → ℝ → Bend × ℝ → State

variable {m : M} {h R : ℝ} {P : Type} [FastBox P]

/-- Families of actual passages. -/
def Travels (m : M) (h : ℝ) (p : P) (x y : ℕ → P → RPt 3) : Prop :=
  FlowsAlong (atTop ×ˢ 𝓝 p) (fun _ => m) (fun _ => h)
    (Function.uncurry x) (Function.uncurry y)

/-- Limiting arc with prescribed end data, in any smooth family. -/
def Ready (m : M) (h R : ℝ) (A B : Gate) (ψ : ℝ → Pair) : Prop :=
  ∀ ⦃P : Type⦄ [FastBox P] {p : P}
    {u : P → ℝ} {x : P → Bend} {a b l r : P → ℝ},
    CAt ∞ u p → u p = 1 → CAt ∞ x p →
    CAt ∞ a p → |a p| < R → CAt ∞ b p → |b p| < R →
    CAt ∞ l p → CAt ∞ r p →
      ∃ y z,
        CConv ∞ atTop p y (fun t => A.law (u t) (a t) (x t, l t)) ∧
        CConv ∞ atTop p z (fun t => B.law (u t) (b t) (rotate (ψ (u t)) (x t), r t)) ∧
        Travels m h p
          (fun n t => A.point n (u t) (a t) (y n t))
          (fun n t => B.point n (u t) (b t) (z n t))

/-- Clean linear interface at fixed multiplier. -/
structure Clean (L K : Bend × ℝ → State) (T : State → State) (θ : Pair) : Prop where
  left : IsLinearMap ℝ L
  right : IsLinearMap ℝ K
  linear : IsLinearMap ℝ T
  rule {x y : Bend} {l r : ℝ} : T (L (x, l)) = K (y, r) →
    y = rotate θ x ∧ (x = 0 → l = 0 ∧ r = 0)

/-- The map `T` is available as a limit of actual passages. -/
def Connector (m : M) (h : ℝ) (B C : Gate) (T : ℝ × State → State) : Prop :=
  ∀ z : State, ∃ f,
    CConv ∞ atTop (1, z) f T ∧
    Travels m h (1, z)
      (fun n t => B.point n t.1 0 t.2)
      (fun n t => C.point n t.1 0 (f n t))

def Seam (m : M) (h : ℝ) (B C : Gate) (θ : ℝ → Pair) : Prop :=
  ∃ T, Connector m h B C T ∧
    ∀ᶠ u in 𝓝 1, Clean (B.law u 0) (C.law u 0) (fun z => T (u, z)) (θ u)

theorem rotate_nil (x : Bend) : rotate 0 x = x := by
  rw [rotate, Prod.fst_zero, Prod.snd_zero, Pair.rot_zero]
  rfl

private theorem rotate_comp (φ ψ : Pair) (x : Bend) :
    rotate (φ + ψ) x = rotate φ (rotate ψ x) := by
  rw [rotate, Prod.fst_add, Prod.snd_add, Pair.rot_add, Pair.rot_add]
  rfl

private theorem rotate_origin (ψ : Pair) : rotate ψ 0 = 0 := by
  rw [rotate, Prod.fst_zero, Prod.snd_zero, map_zero, map_zero]
  rfl

section Linear

variable {E : Type} [FastBox E]

private def Regular (f : E → E) (w : E) : Prop :=
  f w = 0 ∧ (fderiv ℝ f w).IsInvertible

private theorem regular_slice {F : P × E → E} (hF : IsLinearMap ℝ F)
    (hz : ∀ w, F (0, w) = 0 → w = 0) (p : P) :
    ∃ w, Regular (fun v => F (p, v)) w := by
  let L := (hF.mk' F).comp (LinearMap.inr ℝ P E)
  have hi : Function.Injective L := (injective_iff_map_eq_zero L).mpr hz
  have hs := LinearMap.surjective_of_injective hi
  let e := (LinearEquiv.ofBijective L ⟨hi, hs⟩).toContinuousLinearEquiv
  have he : (fun v => F (p, v)) = fun v => F (p, 0) + e v := by
    funext v
    exact Eq.trans (congrArg F (by ext <;> simp)) (hF.map_add (p, 0) (0, v))
  rw [he]
  refine ⟨e.symm (-F (p, 0)), ?_, ?_⟩
  · beta_reduce
    rw [e.apply_symm_apply, add_neg_cancel]
  · rw [(e.hasFDerivAt.const_add _).fderiv]
    exact ⟨e, rfl⟩

private theorem Clean.regular {L K : Bend × ℝ → State} {T : State → State} {θ : Pair}
    (h : Clean L K T θ) (x : Bend) :
    ∃ w : State, Regular (fun v => T (L (x, v.2.1)) - K (v.1, v.2.2)) w := by
  let l : Bend × State →ₗ[ℝ] Bend × ℝ :=
    ⟨⟨fun w => (w.1, w.2.2.1), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let k : Bend × State →ₗ[ℝ] Bend × ℝ :=
    ⟨⟨fun w => (w.2.1, w.2.2.2), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let F := (h.linear.mk' T).comp ((h.left.mk' L).comp l) - (h.right.mk' K).comp k
  refine regular_slice F.isLinear ?_ x
  intro w hw
  change T (L (0, w.2.1)) - K (w.1, w.2.2) = 0 at hw
  obtain ⟨he, hz⟩ := h.rule (sub_eq_zero.mp hw)
  exact Prod.ext (he.trans (rotate_origin _)) (Prod.ext (hz rfl).1 (hz rfl).2)

end Linear

section Families

variable {E F : Type} [FastBox E] [FastBox F]
  {p : P}
  {x y z : ℕ → P → RPt 3}

theorem fiber_continuousAt {Q X : Type*} [TopologicalSpace Q] [TopologicalSpace X]
    {f : ℕ → Q → X} {t : ℕ × Q} (hf : ContinuousAt (f t.1) t.2) :
    ContinuousAt (fun s => f s.1 s.2) t := by
  refine (hf.comp_of_eq continuousAt_snd rfl).congr ?_
  have he : ∀ᶠ s in 𝓝 t, s.1 = t.1 :=
    continuousAt_fst.eventually (show ∀ᶠ i in 𝓝 t.1, i = t.1 by simp [nhds_discrete])
  exact he.mono fun s h => congrArg (fun i => f i s.2) h.symm

private theorem Travels.trans (h₁ : Travels m h p x y) (h₂ : Travels m h p y z) (hm : m.Pos) :
    Travels m h p x z :=
  FlowsAlong.trans h₁ h₂ (Eventually.of_forall fun _ => hm) (.inr rfl)

private theorem Travels.comp (hxy : Travels m h p x y)
    {g : ℕ → E → P} {l : E → P} {e : E}
    (hg : CConv ∞ atTop e g l) (he : l e = p) :
    Travels m h e (fun n t => x n (g n t)) (fun n t => y n (g n t)) := by
  subst p
  exact FlowsAlong.comp hxy (tendsto_fst.prodMk hg.tendsto)
    (hg.eventually_contDiffAt.mono fun _ h => continuousAt_fst.prodMk
      (fiber_continuousAt h.continuousAt))

theorem conv_comp {g : ℕ → E → F} {r} {e} {f : ℕ → P → E} {l}
    (hg : CConv ∞ atTop e g r) (hf : CConv ∞ atTop p f l) (he : l p = e) :
    CConv ∞ atTop p (fun n t => g n (f n t)) (fun t => r (l t)) := by
  subst e; exact hg.comp hf

private theorem solve_match {e : E} {y z : ℕ → P × E → E} {Y Z}
    (hy : CConv ∞ atTop (p, e) y Y) (hz : CConv ∞ atTop (p, e) z Z)
    (hr : Regular (fun v => Y (p, v) - Z (p, v)) e) :
    ∃ g : ℕ → P → E, ∃ G : P → E,
      CConv ∞ atTop p (fun n t => (t, g n t)) (fun t => (t, G t)) ∧
      (p, G p) = (p, e) ∧
      (∀ᶠ t in 𝓝 p, Y (t, G t) = Z (t, G t)) ∧
      ∀ᶠ t in atTop ×ˢ 𝓝 p, y t.1 (t.2, g t.1 t.2) = z t.1 (t.2, g t.1 t.2) := by
  have h := (hy.sub hz).implicit (by simp) hr.1 hr.2
  exact ⟨_, _, cConv_id.prodMk h.conv, Prod.ext rfl h.center,
    h.limit.mono fun _ => sub_eq_zero.mp, h.solves.mono fun _ => sub_eq_zero.mp⟩

private theorem Travels.join {w : ℕ → P → RPt 3}
    (h₁ : Travels m h p x y) (h₂ : Travels m h p w z) (hm : m.Pos)
    (e : ∀ᶠ t in atTop ×ˢ 𝓝 p, y t.1 t.2 = w t.1 t.2) :
    Travels m h p x z :=
  h₁.trans (FlowsAlong.congr h₂ (e.mono fun _ h => h.symm) .rfl) hm

private theorem Connector.follow {B C : Gate} {T} (hT : Connector m h B C T)
    {u : P → ℝ} {w : ℕ → P → State} {W}
    (hu : CAt ∞ u p) (he : u p = 1) (hw : CConv ∞ atTop p w W) :
    ∃ z,
      CConv ∞ atTop p z (fun t => T (u t, W t)) ∧
      Travels m h p
        (fun n t => B.point n (u t) 0 (w n t))
        (fun n t => C.point n (u t) 0 (z n t)) := by
  obtain ⟨_, hf, hh⟩ := hT (W p)
  have hc := (cConv_fixed hu).prodMk hw
  exact ⟨_, conv_comp hf hc (Prod.ext he rfl), hh.comp hc (Prod.ext he rfl)⟩

theorem conv_limit {f : ℕ → P → E} {g g' : P → E}
    (h : CConv ∞ atTop p f g) (e : g =ᶠ[𝓝 p] g') :
    CConv ∞ atTop p f g' :=
  h.congr (.of_forall fun _ => rfl) e.symm

end Families

variable {A B C D : Gate} {ψ θ φ : ℝ → Pair}

private theorem cat_fst {E F : Type} [FastBox E] [FastBox F]
    {p : P} (e : E) {u : P → F} (hu : CAt ∞ u p) :
    CAt ∞ (fun q => u q.1) (p, e) :=
  CAt.fun_comp (f := Prod.fst) (p, e) hu CAt.id.fst

/-- Glue two arcs through a seam. We solve for the two facing longitudinal boundary
data, and the second arc's center input. -/
theorem Ready.join (hm : m.Pos) (hR : 0 < R)
    (hab : Ready m h R A B ψ) (hbc : Seam m h B C θ)
    (hcd : Ready m h R C D φ) :
    Ready m h R A D (fun u => φ u + (θ u + ψ u)) := by
  intro P _ p u x a d l r hu he hx ha ha' hd hd' hl hr
  have h0 : |(0 : ℝ)| < R := abs_zero.trans_lt hR
  obtain ⟨T, hT, hcl⟩ := hbc
  rw [← he] at hcl

  -- A regular limiting match, then two arcs linked to the seam.
  obtain ⟨v, hv⟩ := hcl.self_of_nhds.regular (rotate (ψ (u p)) (x p))
  have huf := cat_fst v hu
  obtain ⟨α, β, hα, hβ, h₁⟩ := hab huf he (cat_fst v hx)
    (cat_fst v ha) ha' .const h0 (cat_fst v hl) CAt.id.snd.snd.fst
  obtain ⟨β', hβ', h₂⟩ := hT.follow huf he hβ
  obtain ⟨γ, δ, hγ, hδ, h₃⟩ := hcd huf he CAt.id.snd.fst
    .const h0 (cat_fst v hd) hd' CAt.id.snd.snd.snd (cat_fst v hr)

  -- Solve β' = γ.
  obtain ⟨g, G, hg, hge, hG, hsol⟩ := solve_match hβ' hγ hv
  refine ⟨_, _, conv_comp hα hg hge, conv_limit (conv_comp hδ hg hge) ?_, ?_⟩
  · -- read the limiting phase
    filter_upwards [hu.continuousAt.eventually hcl, hG] with t ht hs
    rw [(ht.rule hs).1, rotate_comp, rotate_comp]
  · have hleft := (h₁.trans h₂ hm).comp hg hge
    have hright := h₃.comp hg hge
    exact hleft.join hright hm
      (hsol.mono fun t ht => congrArg (C.point t.1 (u t.2) 0) ht)

/-! ### Half passages -/

/-- A passage with signed time and a continuous fee. -/
structure Stride (m : M) (h : ℝ) (s : Side) (p : P) (x y : RPt 3)
    (f : P → Pair) : Prop where
  hop : Hop m h x y (f p)
  sign : 0 < s.time (f p).1
  continuousAt : ContinuousAt f p

section
variable {s : Side} {p : P}

theorem Stride.trans {x y z : RPt 3} {f g : P → Pair}
    (h₁ : Stride m h s p x y f) (h₂ : Stride m h s p y z g) (hm : m.Pos) :
    Stride m h s p x z (f + g) where
  hop := h₁.hop.trans h₂.hop hm (.inr rfl)
  sign := by
    have e (a b) : s.time (a+b) = s.time a + s.time b := by
      cases s
      · rfl
      · exact neg_add a b
    rw [Pi.add_apply, Prod.fst_add, e]
    exact add_pos h₁.sign h₂.sign
  continuousAt := h₁.continuousAt.add h₂.continuousAt

theorem Stride.chain (hm : m.Pos) (x : ℕ → RPt 3) {f : ℕ → P → Pair}
    {k : ℕ} (hk : 0 < k) (hf : ∀ i < k, Stride m h s p (x i) (x (i+1)) (f i)) :
    Stride m h s p (x 0) (x k) (∑ i ∈ Finset.range k, f i) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using hf 0 (by decide)
  | succ k _ ih =>
    rw [Finset.sum_range_succ]
    exact (ih (fun i hi => hf i (by omega))).trans (hf k (by omega)) hm

theorem Travels.of_stride {x y : ℕ → P → RPt 3} (f : ℕ → P → Pair)
    (hf : ∀ᶠ t in atTop ×ˢ 𝓝 p,
      Stride m h .future t.2 (x t.1 t.2) (y t.1 t.2) (f t.1)) :
    Travels m h p x y :=
  ⟨fun t => f t.1 t.2, hf.mono fun _ g =>
    ⟨fiber_continuousAt g.continuousAt, g.hop, g.sign⟩⟩

end

/-- Half passage from inner `I` to outer `O` with time sign `s`. -/
def Half (m : M) (h R : ℝ) (s : Side) (I O : Gate) : Prop :=
  ∀ ⦃P : Type⦄ [FastBox P] {p : P}
    {u : P → ℝ} {x : P → Bend} {a b l r : P → ℝ},
    CAt ∞ u p → u p = 1 → CAt ∞ x p →
    CAt ∞ b p → |b p| < R →
    CAt ∞ l p → CAt ∞ r p →
      ∃ y z, ∃ f : ℕ → P → Pair,
        CConv ∞ atTop p y (fun t => I.law (u t) (a t) (x t, l t)) ∧
        CConv ∞ atTop p z (fun t => O.law (u t) (b t) (x t, r t)) ∧
        ∀ᶠ t in atTop ×ˢ 𝓝 p, Stride m h s t.2
          (I.point t.1 (u t.2) (a t.2) (y t.1 t.2))
          (O.point t.1 (u t.2) (b t.2) (z t.1 t.2))
          (f t.1)

private theorem Half.forward (hf : Half m h R .future A B) :
    Ready m h R A B (fun _ => 0) := by
  intro P _ p u x a b l r hu he hx _ _ hb hb' hl hr
  obtain ⟨_, _, _, hy, hz, hh⟩ := hf (a := a) hu he hx hb hb' hl hr
  simp only [rotate_nil]
  exact ⟨_, _, hy, hz, Travels.of_stride _ hh⟩

private theorem Half.backward (hf : Half m h R .past A B) (hm : m.Pos) :
    Ready m h R B A (fun _ => 0) := by
  intro P _ p u x a b l r hu he hx ha ha' _ _ hl hr
  obtain ⟨_, _, f, hy, hz, hh⟩ := hf (a := b) hu he hx ha ha' hr hl
  simp only [rotate_nil]
  exact ⟨_, _, hz, hy, Travels.of_stride (fun n t => -(f n t)) (hh.mono fun _ g =>
    ⟨g.hop.symm hm (.inr rfl), g.sign, g.continuousAt.neg⟩)⟩

/-- Join through the two seams any finite number of times. Here A,B
are outer and inner on the incoming side, C,D inner and outer on the outgoing. -/
theorem repeat_ready (hm : m.Pos) (hR : 0 < R)
    (hin : Half m h R .past B A) (hout : Half m h R .future C D)
    (ht : Seam m h B C (fun _ => 0)) (hr : Seam m h D A θ)
    (k : ℕ) :
    Ready m h R A D (fun u => (k : ℝ) • θ u) := by
  have h0 : Ready m h R A D (fun _ => 0) := by
    simpa only [add_zero] using Ready.join hm hR (hin.backward hm) ht hout.forward
  induction k with
  | zero => simpa only [Nat.cast_zero, zero_smul] using h0
  | succ k ih =>
    simpa only [Nat.cast_succ, add_smul, one_smul, add_zero] using Ready.join hm hR h0 hr ih

/-! ### Read the outer gates in physical units -/

local instance boxCenter : FastBox (Center 3) := inferInstanceAs (FastBox Bend)

variable {σ : ℕ → ℝ} {J : Profile}

/-- Compatibility with outer gate coordinates.
`L` converts a normalized variation into port variation per unit spin scale. -/
structure Reads (σ : ℕ → ℝ) (R : ℝ) (J : Profile) (s : Side) (A : Gate)
    (L : State →L[ℝ] Port 3) : Prop where
  arm {a} : |a| < R → CAt ∞ (J.arm s) a
  point (n u a z) :
    A.point n u a z = J.cut s (σ n * u, (0, J.arm s a) + σ n • L z)
  limit {a} : |a| < R → ∀ᶠ p in 𝓝 (1, a), ∀ x,
    (L (A.law p.1 p.2 (x, 0))).1 = action (J.frame s p) x

variable {L : State →L[ℝ] Port 3}

private theorem Reads.render {s} (g : Reads σ R J s A L)
    (hs : Tendsto σ atTop (𝓝 0))
    {p : P} {u a : P → ℝ} (x : P → Bend)
    (hu : Tendsto u (𝓝 p) (𝓝 1)) (ha : CAt ∞ a p) (ha' : |a p| < R)
    {y} (hy : CConv ∞ atTop p y (fun t => A.law (u t) (a t) (x t, 0))) :
    ∃ w,
      CConv ∞ atTop p w (fun t => J.endpoint s (u t) (x t) (a t)) ∧
      ∀ n t, A.point n (u t) (a t) (y n t) = J.point s (σ n) (u t) (w n t) := by
  have hc := hy.clm L
  have har := (g.arm ha').fun_comp p ha
  refine ⟨_, conv_limit
    (hc.fst.prodMk ((cConv_fixed har).add ((cConv_const hs).smul hc.snd))) ?_, ?_⟩
  · exact ((hu.prodMk_nhds ha.continuousAt).eventually (g.limit ha')).mono fun t ht =>
      Prod.ext (ht (x t)) (by simp only [Profile.endpoint, zero_smul, add_zero])
  · intro n t
    rw [g.point, Profile.point]
    exact congrArg (fun w => J.cut s (_, w)) (Prod.ext (zero_add _) rfl)

theorem Ready.available {w : Euler.Wedge} (hs : Tendsto σ atTop (𝓝 0))
    (h₁ : Reads σ R J .past A L) (h₂ : Reads σ R J .future B L)
    (hr : Ready w h R A B ψ) :
    Available w h σ R J ψ := by
  intro x a b ha hb p
  have hc : CAt ∞ (fun t => t) p := CAt.id
  have hu := hc.fst
  have hca := hc.snd.snd.fst
  have hcb := hc.snd.snd.snd
  have hz : CAt ∞ (fun _ => (0 : ℝ)) p := .const
  obtain ⟨_, _, hy, hz', hh⟩ := hr hu rfl hc.snd.fst hca ha hcb hb hz hz
  obtain ⟨_, hw, e⟩ := h₁.render hs (fun t : Param => t.2.1)
    hu.continuousAt hca ha hy
  obtain ⟨_, hv, f⟩ := h₂.render hs (fun t : Param => rotate (ψ t.1) t.2.1)
    hu.continuousAt hcb hb hz'
  exact ⟨_, _, hw, hv, FlowsAlong.congr hh
    (.of_forall fun t => e t.1 t.2) (.of_forall fun t => f t.1 t.2)⟩

/-! ### Auxiliary: extracting the outer bend frame -/

section Affine

variable {E F G : Type} [FastBox E] [FastBox F] [FastBox G]

/-- Three-term affine combination. -/
def mix (a : ℝ) (x y z : E) : E :=
  x + a • (y - z)

/-- Affinity test convenient on the infinite edges. -/
def Mixes (f : E → F) : Prop :=
  ∀ a x y z, f (mix a x y z) = mix a (f x) (f y) (f z)

variable {f : E → F}

theorem Mixes.comp {g : F → G} (hg : Mixes g) (hf : Mixes f) :
    Mixes (fun x => g (f x)) := by
  intro a x y z; beta_reduce; rw [hf, hg]

theorem mixes_clm (L : E →L[ℝ] F) : Mixes L := by
  intro a x y z; rw [mix, map_add, map_smul, map_sub, mix]

theorem mixes_affine (b : F) (L : E →L[ℝ] F) : Mixes (fun x => b + L x) := by
  intro a x y z; beta_reduce; rw [mixes_clm L, mix, mix, add_sub_add_left_eq_sub, add_assoc]

theorem Mixes.linear (hf : Mixes f) (h : f 0 = 0) : IsLinearMap ℝ f where
  map_add x y := by simpa only [mix, h, sub_zero, one_smul] using hf 1 x y 0
  map_smul a x := by simpa only [mix, h, sub_zero, zero_add] using hf a 0 x 0

theorem Mixes.affine (hf : Mixes f) : ∃ L : E →L[ℝ] F, ∀ x, f x = f 0 + L x := by
  have hg : Mixes (fun x => -f 0 + f x) :=
    (mixes_affine (-f 0) (.id ℝ F)).comp hf
  have hl := hg.linear (neg_add_cancel _)
  exact ⟨(hl.mk' _).toContinuousLinearMap, fun _ => (add_neg_cancel_left _ _).symm⟩

private theorem Mixes.deriv (hf : Mixes f) (x : E) :
    f x = f 0 + fderiv ℝ f 0 x := by
  obtain ⟨L, h⟩ := hf.affine
  have hd : HasFDerivAt f L 0 :=
    (L.hasFDerivAt.const_add (f 0)).congr_of_eventuallyEq (.of_forall h)
  rw [hd.fderiv]
  exact h x

/-- Near identity slice, all affine slices are injective. -/
theorem injective_near_id {f : P → E → E} {p : P}
    (hf : ContDiffAt ℝ ∞ (Function.uncurry f) (p, 0))
    (hid : ∀ x, f p x = x) :
    ∀ᶠ t in 𝓝 p, Mixes (f t) → Function.Injective (f t) := by
  have hd : ContDiffAt ℝ ∞ (fun t => fderiv ℝ (f t) 0) p :=
    hf.fderiv contDiffAt_const le_rfl
  have hi : Function.Injective (fderiv ℝ (f p) 0) := by
    rw [show f p = id from funext hid, fderiv_id]
    exact fun _ _ h => h
  have he : ∀ᶠ t in 𝓝 p, Function.Injective (fderiv ℝ (f t) 0) :=
    hd.continuousAt.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds hi)
  filter_upwards [he] with t ht hm x y hxy
  rw [hm.deriv x, hm.deriv y] at hxy
  exact ht (add_left_cancel hxy)

end Affine

def bendFlip : Bend →L[ℝ] Bend :=
  Center.equator 3

def stateFlip : State →L[ℝ] State :=
  bendFlip.prodMap (.id ℝ Pair)

theorem bendFlip_apply (x : Bend) : bendFlip x = (x.1, -x.2) := rfl

/-- Injective affine map of the bend pairs with equatorial symmetry. -/
structure SplitBend (f : Bend → Bend) : Prop where
  mix : Mixes f
  flip x : f (bendFlip x) = bendFlip (f x)
  inj : Function.Injective f

variable {f : Bend → Bend}

theorem SplitBend.comp {g} (hg : SplitBend g) (hf : SplitBend f) :
    SplitBend (fun x => g (f x)) where
  mix := hg.mix.comp hf.mix
  flip x := by rw [hf.flip, hg.flip]
  inj := hg.inj.comp hf.inj

open ContinuousLinearMap in
def toFrame (f : Bend → Bend) : BendFrame :=
  let L := fderiv ℝ f 0
  ((f 0).1, fst ℝ Pair Pair ∘L (L ∘L inl ℝ Pair Pair),
    snd ℝ Pair Pair ∘L (L ∘L inr ℝ Pair Pair))

private theorem diagonal (L : Bend →L[ℝ] Bend)
    (hf : ∀ x, L (bendFlip x) = bendFlip (L x)) (x : Bend) :
    L x = ((L (x.1, 0)).1, (L (0, x.2)).2) := by
  let a : Bend := (x.1, 0)
  let b : Bend := (0, x.2)
  have ha := hf a
  have hb := hf b
  rw [show bendFlip a = a by exact Prod.ext rfl (neg_zero)] at ha
  rw [show bendFlip b = -b by exact Prod.ext neg_zero.symm rfl, map_neg] at hb
  have h₁ : (L a).2 = 0 := neg_eq_self.mp (congrArg Prod.snd ha.symm)
  have h₂ : (L b).1 = 0 := neg_eq_self.mp (congrArg Prod.fst hb)
  calc
    L x = L (a+b) := congrArg _ (Prod.ext (add_zero _).symm (zero_add _).symm)
    _ = _ := by
      rw [map_add]
      apply Prod.ext
      · rw [Prod.fst_add, h₂, add_zero]
      · rw [Prod.snd_add, h₁, zero_add]

theorem SplitBend.eq (hf : SplitBend f) (x : Bend) :
    f x = action (toFrame f) x := by
  have h := hf.flip 0
  rw [map_zero] at h
  have hz : (f 0).2 = 0 := neg_eq_self.mp (congrArg Prod.snd h.symm)
  let L := fderiv ℝ f 0
  have hd : ∀ y, L (bendFlip y) = bendFlip (L y) := by
    intro y
    have e := hf.flip y
    rw [hf.mix.deriv (bendFlip y), hf.mix.deriv y, map_add, ← h] at e
    exact add_left_cancel e
  rw [hf.mix.deriv x, diagonal L hd]
  exact Prod.ext (add_comm _ _) (by rw [Prod.snd_add, hz, zero_add]; rfl)

private theorem onto {L : Pair.End} (h : Function.Injective L) :
    Function.Bijective L :=
  ⟨h, LinearMap.surjective_of_injective (f := L.toLinearMap) h⟩

theorem SplitBend.bij (hf : SplitBend f) :
    Function.Bijective (toFrame f).2.1 ∧ Function.Bijective (toFrame f).2.2 := by
  have h : Function.Injective (fun x : Bend => action (toFrame f) x) := by
    intro x y he; exact hf.inj (by rw [hf.eq x, hf.eq y]; exact he)
  constructor
  · apply onto
    intro x y he
    exact congrArg Prod.fst (@h (x, 0) (y, 0) (Prod.ext (congrArg (· + (toFrame f).1) he) rfl))
  · apply onto
    intro x y he
    exact congrArg Prod.snd (@h (0, x) (0, y) (Prod.ext rfl he))

theorem cd_toFrame {g : P → Bend → Bend} {p : P}
    (hg : ContDiffAt ℝ ∞ (Function.uncurry g) (p, 0)) :
    ContDiffAt ℝ ∞ (fun t => toFrame (g t)) p := by
  have h : ContDiffAt ℝ ∞ (fun t => g t 0) p :=
    hg.comp (f := fun t => (t, (0 : Bend))) p (contDiffAt_id.prodMk contDiffAt_const)
  have hd : ContDiffAt ℝ ∞ (fun t => fderiv ℝ (g t) 0) p :=
    hg.fderiv contDiffAt_const le_rfl
  exact h.fst.prodMk
    ((contDiffAt_const.clm_comp (hd.clm_comp contDiffAt_const)).prodMk
      (contDiffAt_const.clm_comp (hd.clm_comp contDiffAt_const)))

end OAI.MathematicalPhysics.NewtonianGravity.Two.Turn
