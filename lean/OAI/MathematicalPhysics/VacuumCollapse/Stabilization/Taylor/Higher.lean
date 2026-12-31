module

public import OAI.MathematicalPhysics.VacuumCollapse.IVTaylorAPI
import all OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Taylor.Proof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManHessian
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVMixedGround
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Taylor

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Higher mixed variations

This file handles second and higher derivatives on fields on all
of spacetime, in the periodic setting. Provider of `API`.

* Smoothness as maps on gauge spaces.
* Identification of first and second derivatives via the Banach
  space chain rule.
* Restriction to cyclic fields.
* Slot formula at all orders: compose the local and linear
  feedback operations.
-/

set_option autoImplicit false

noncomputable section

section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Ultra Stabilization.Branching.Ultra
open scoped ENat ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "U" => Ground G

section Smooth

/-!
## Smooth maps on fields in isotropic gauges
-/

open Stabilization.Branching.EAlg.Reduced (Param)

theorem smooth_of_boxes {E F : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {p : Gauge E} {q : Gauge F}
    (hp : p.Valid) (hq : q.Valid) {d : ℕ} {x : E} (hx : p.mem x) {f : E → F}
    (h : ∀ b : Hy Box, Std 0 b.dim → ∀ y : HC E,
      y ≲g[p.box b] 1 → f y ≲g[q.box b] 1) :
    p.SmoothNear q d f x where
  src := hp
  tgt := hq
  mem := hx
  boxes A := by
    obtain ⟨C, -, -, hc⟩ := gbound_uniform (R := Budget.Bound .base)
      (fun z : Box × Cu E => z.1.dim ≤ d ∧ p.box z.1 z.2 A)
      (fun z => q.box z.1) (fun z => f z.2) (fun _ => 1)
      (.of_forall fun _ _ => hq.box _)
      (fun _ hz => h _ ((Std.const d).of_le (hz.mono fun h => h.1)) _
        ⟨A, hz.mono fun h => h.2, Budget.bound_base.mpr (.const _)⟩)
    obtain ⟨i, hi⟩ := hc.exists
    exact ⟨1, one_pos, _, fun b hb y _ hy => hi (b, y) ⟨hb, hy⟩⟩

variable {k : ℕ}

theorem class2 (hk : 1 ≤ k) {u : U} (h : (Iso (k+2) univ).mem u) : u.Class 2 univ :=
  (Iso_class (k := k+1) h.choose_spec isOpen_univ).of_le (by omega)

theorem boxInput {b : Hy Box} (hk : 1 ≤ k) {y : HC U}
    (hy : y ≲g[(Iso (k+2) univ).box b] 1) :
    BoxInput k univ b y 1 where
  iso := hy
  cd := hy.mem.mono fun h _ hi => class2 hk (Iso_valid.box_mem_iff.mp h hi)

variable {s : Scene} {P : ℝ}

theorem Estimates.smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Scene → U → Ground E} {d : Scene → U → U → Ground E}
    {d2 : Scene → U → U → U → Ground E} (h : Estimates F d d2)
    (hs : Shape (k+1 : ℕ∞) s) (hp : s.Periodic P) (hk : 1 ≤ k)
    (n : ℕ) {u : U} (hu : (Iso (k+2) univ).mem u) :
    (Iso (k+2) univ).SmoothNear (Iso k univ) n (F s) u :=
  smooth_of_boxes Iso_valid Iso_valid hu fun _ hb _ hy =>
    (h.box (.fixed hb hs hp) (.of_forall .univ)).value (boxInput hk hy)

theorem smooth [ClipAPI] [Wiring.API] (γ : ℕ)
    (hs : Shape (k+1 : ℕ∞) s) (hp : s.Periodic P) (hk : 1 ≤ k) :
    SmoothSystem (Iso (k+2) univ) (Iso k univ) (Iso k univ) (Iso k univ) (clip γ) s where
  wave := (wave_est γ).smooth hs hp hk
  gauge := (gauge_est γ).smooth hs hp hk
  env _ {_} hu := smooth_of_boxes Iso_valid Iso_valid hu fun _ hb _ hy =>
    BoxSetting.env ⟨.fixed hb hs hp, .of_forall .univ, ClipAPI.C_cd γ⟩ (boxInput hk hy)

end Smooth

section Chain

/-!
## Chain rule on slot pairs

Here the set of available slots need not be finite.
-/

open Filter
open scoped Topology ContDiff SmoothBranching.FastInstances

variable {α P E F : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {f : P → E} {x : P}

private theorem two {s : Finset α} {n : ℕ} (e : Fin n ≃ s) (hn : n = 2)
    {i j : α} (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) (v : α → P)
    (hf : ContDiffAt ℝ 2 f x) :
    iteratedFDeriv ℝ n f x (fun a => v (e a)) = fderiv ℝ (fderiv ℝ f) x (v i) (v j) := by
  subst n
  rw [iteratedFDeriv_two_apply]
  obtain ⟨a, ha⟩ := e.surjective ⟨i, hi⟩
  obtain ⟨b, hb⟩ := e.surjective ⟨j, hj⟩
  have ha' : (e a).val = i := congrArg Subtype.val ha
  have hb' : (e b).val = j := congrArg Subtype.val hb
  have h : a ≠ b := by rintro rfl; exact hne (ha'.symm.trans hb')
  rcases (show a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 by omega) with ⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;>
    rw [ha', hb']
  exact hf.isSymmSndFDerivAt (by simp) _ _

theorem mixD_pair [DecidableEq α] {i j : α} (h : i ≠ j) (v : α → P)
    (hf : ContDiffAt ℝ 2 f x) :
    mixD v f x {i, j} = fderiv ℝ (fderiv ℝ f) x (v i) (v j) :=
  two (indices {i, j}) (by simp [h]) (by simp) (by simp) h v hf

theorem pair_comp [DecidableEq α] {i j : α} (h : i ≠ j) (v : α → P)
    (hg : ContDiffAt ℝ 2 g (f x)) (hf : ContDiffAt ℝ 2 f x) :
    mixD v (g ∘ f) x {i, j} =
      fderiv ℝ g (f x) (mixD v f x {i, j}) +
      fderiv ℝ (fderiv ℝ g) (f x) (mixD v f x {i}) (mixD v f x {j}) := by
  rw [mixD_pair h v (hg.comp x hf), fderiv_fderiv_comp hg hf, mixD_pair h v hf,
    mixD_singleton, mixD_singleton]

theorem singleton_comp (i : α) (v : α → P)
    (hg : ContDiffAt ℝ 1 g (f x)) (hf : ContDiffAt ℝ 1 f x) :
    mixD v (g ∘ f) x {i} = fderiv ℝ g (f x) (mixD v f x {i}) := by
  rw [mixD_singleton, mixD_singleton,
    fderiv_comp x (hg.differentiableAt one_ne_zero) (hf.differentiableAt one_ne_zero)]
  rfl

end Chain

section Pair

/-!
## Actual second derivatives

The finite rules identify derivatives pointwise along lines.
Here we combine them with smoothness to identify second mixed
variations along nonlinear families.
-/

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Lines (g : X → E) (d : X → X → E) (d2 : X → X → X → E) : Prop where
  cd (x : X) : ContDiffAt ℝ 2 g x
  line (x v : X) : HasDerivAt (fun a : ℝ => g (x+a • v)) (d x v) 0
  line2 (x v w : X) : HasDerivAt (fun a : ℝ => d (x+a • v) w) (d2 x v w) 0

namespace Lines

variable {g : X → E} {d : X → X → E} {d2 : X → X → X → E}
    (h : Lines g d d2)
include h

omit h in
theorem ray (x v : X) : HasDerivAt (fun a : ℝ => x+a • v) v 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x

theorem first (x v : X) : fderiv ℝ g x v = d x v := by
  have hg := (h.cd (x+(0 : ℝ) • v)).differentiableAt (by decide)
  simpa using (hg.hasFDerivAt.comp_hasDerivAt _ (ray x v)).unique (h.line _ _)

theorem second (x v w : X) :
    fderiv ℝ (fderiv ℝ g) x v w = d2 x v w := by
  have hg := ((h.cd (x+(0 : ℝ) • v)).fderiv_right (by decide)).differentiableAt one_ne_zero
  have hc := (hg.hasFDerivAt.comp_hasDerivAt _ (ray x v)).clm_apply (hasDerivAt_const _ w)
  simp only [Function.comp_apply, h.first _ w, zero_smul, add_zero, map_zero] at hc
  exact hc.unique (h.line2 ..)

end Lines

theorem mix_two [CompleteSpace E] {g : U → Ground E} {d : U → U → Ground E}
    {d2 : U → U → U → Ground E}
    (h : ∀ n {u}, (Iso 3 univ).mem u → (Iso 3 univ).SmoothNear (Iso 1 univ) n g u)
    (ha : ∀ u : U, u.Class 2 univ → AtBase univ u g d d2) :
    MixTwo g d d2 := by
  have hs : (Iso (E := G) 3 univ).Strong := Iso_strong
  let := hs.normed
  let val := fun y : hs.valid.Space => y.val
  have cd (y) : (val y).Class 2 univ := class2 (k := 1) le_rfl y.mem
  have hl (t x) : Lines (fun y => g (val y) t x)
      (fun y v => d (val y) (val v) t x)
      (fun y v w => d2 (val y) (val v) (val w) t x) := by
    refine ⟨fun y => ?_, fun y v => ?_, fun y v w => ?_⟩
    · have hv : (Iso 3 univ).CdAt 2 val y :=
        hs.of_lift contDiffAt_id (.of_forall fun _ => rfl)
      simpa using (hv.through Iso_strong (h 3 y.mem) (by decide)).Iso_contDiffAt t x
    · exact (ha _ (cd y)).line (cd v) (mem_univ t) x
    · exact (ha _ (cd y)).line2 (cd v) (cd w) (mem_univ t) x
  constructor
  · intro α P _ _ f x hf v i
    rw [← hf.Iso_mixG (by simp), hs.mixG_eq]
    let k := hs.valid.up ∘ f
    have hcd : ContDiffAt ℝ 1 k x := hf.cd
    have hx : val (k x) = f x := hf.lifts.self_of_nhds
    funext t z
    have he := mixD_congr (v := v) (s := {i})
      (show (fun y => g (f y) t z) =ᶠ[nhds x] (fun y => g (val y) t z) ∘ k from
        hf.lifts.mono fun _ hy => (congrArg (fun u => g u t z) hy).symm)
    rw [singleton_comp i v (((hl t z).cd _).of_le (by decide)) hcd, (hl t z).first, hx] at he
    exact he
  · intro α P _ _ _ f x hf v i j hne
    rw [← hf.Iso_mixG (by simp [hne]), ← hf.Iso_mixG (by simp),
      ← hf.Iso_mixG (by simp)]
    simp only [hs.mixG_eq]
    let k := hs.valid.up ∘ f
    have hcd : ContDiffAt ℝ 2 k x := hf.cd
    have hx : val (k x) = f x := hf.lifts.self_of_nhds
    funext t z
    have he := mixD_congr (v := v) (s := {i, j})
      (show (fun y => g (f y) t z) =ᶠ[nhds x] (fun y => g (val y) t z) ∘ k from
        hf.lifts.mono fun _ hy => (congrArg (fun u => g u t z) hy).symm)
    rw [pair_comp hne v ((hl t z).cd _) hcd, (hl t z).first, (hl t z).second, hx] at he
    exact he

theorem based_univ {s : Scene} (hs : Shape 2 s) (u : U) (hu : u.Class 2 univ) :
    Based univ univ s u :=
  ⟨hs.of_le (by decide), .univ, hu, fun _ _ _ => trivial⟩

end Pair

section SendBound

/-! ## Bounds for the linear feedback -/

local notation "X" => Vec ℝ

open Stabilization.Branching.Ha.Wiring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem iso_cont {v : Ground E} (h : (Iso 1 univ).mem v) : Continuous v.uncurry :=
  continuous_iff_continuousAt.mpr fun _ =>
    ((Iso_class (k := 0) h.choose_spec isOpen_univ).at (mem_univ _)).continuousAt

private theorem contact (b : Hy Box) {v : Hy (Ground E)} {A : Hy ℝ} (h : Ev (Iso 1 univ v A)) :
    Contact .base b {z | z 0 ∈ (univ : Set ℝ)} v A where
  cont := h.mono fun h _ _ _ _ => (iso_cont ⟨_, h⟩).continuousAt
  value _ hz := by
    have hu : v ≲g[(Iso 1 univ).box b] A :=
      ⟨_, h.mono fun h => Iso_valid.box_const h _, Budget.bound_base.mpr (.refl _)⟩
    exact box_value hu hz

variable [Wiring.API] {k : ℕ} {s : Scene} {P : ℝ}

set_option synthInstance.maxSize 2048 in -- instance for `Param`
private theorem collect (hs : Shape (k+1 : ℕ∞) s) (hp : s.Periodic P) :
    ∃ C, ∀ (u : U) (v : Ground X) (A : ℝ), Iso 1 univ u A → Iso 1 univ v A →
      Iso k univ (s.act (s.collect u v)) (C*A) := by
  let b : Box := default
  have mix : Mix .base b k s.setup s := .fixed (Std.const _) hs hp
  obtain ⟨C, -, -, hc⟩ := gbound_uniform (R := Budget.Bound .base)
    (fun z : U × Ground X × ℝ => Iso 1 univ z.1 z.2.2 ∧ Iso 1 univ z.2.1 z.2.2)
    (fun _ => Iso k univ) (fun z => s.act (s.collect z.1 z.2.1)) (fun z => z.2.2)
    (.of_forall fun _ _ => Iso_valid)
    (fun _ h => (mix.bounds.act (.of_forall .univ)
      (mix.bounds.collect .full (contact b (h.mono fun h => h.1))
        (contact b (h.mono fun h => h.2)))).of_const_box)
  obtain ⟨i, hi⟩ := hc.exists
  exact ⟨C, fun u v A hu hv => by simpa [abs_of_nonneg hu.1] using hi (u, v, A) ⟨hu, hv⟩⟩

theorem usend_bound (hs : Shape (k+1 : ℕ∞) s) (hp : s.Periodic P) :
    ∃ C : ℝ, ∀ u A, Iso 1 univ u A → Iso k univ (s.usend u) (C*A) :=
  let ⟨C, h⟩ := collect hs hp
  ⟨C, fun u A hu => by
    rw [← Scene.act_collect_left]
    exact h u 0 A hu (Iso_valid.mono Iso_valid.zero hu.1)⟩

theorem csend_bound (hs : Shape (k+1 : ℕ∞) s) (hp : s.Periodic P) :
    ∃ C : ℝ, ∀ v A, Iso 1 univ v A → Iso k univ (s.csend v) (C*A) :=
  let ⟨C, h⟩ := collect hs hp
  ⟨C, fun v A hv => by
    rw [← Scene.act_collect_right]
    exact h 0 v A (Iso_valid.mono Iso_valid.zero hv.1) hv⟩

end SendBound

section Cyclic

/-! ## Cyclic API by restriction -/

variable {k : ℕ} {s : Scene} {P : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem restrict {f : U → Ground E}
    (h : ∀ n {u}, (Iso (k+2) univ).mem u → (Iso (k+2) univ).SmoothNear (Iso k univ) n f u)
    (he : ∀ y a, Cyclic P (k+2) y a → (f y).Per univ ∧ Function.Periodic (f y) P)
    (n : ℕ) {x : U} (hx : (Cyclic P (k+2)).mem x) :
    (Cyclic P (k+2)).SmoothNear (Cyclic P k) n f x := by
  have h' : (Cyclic P (k+2)).SmoothNear (Iso k univ) n f x :=
    (h n (cyclic_mem.mp hx).2.2).pre .id cyclic_valid hx
      ⟨1, zero_le_one, fun _ _ hy => by simpa using hy.2⟩
  refine h'.pullOn cyclic_valid ?_
  filter_upwards [h'.eventually] with y hy
  exact he y _ hy.mem.choose_spec

theorem cyclic_base (hs : Shape (k+1 : ℕ∞) s) (hk : 1 ≤ k)
    {u : U} {a} (hu : Cyclic P (k+2) u a) : Based univ univ s u where
  shape := hs.of_le (by simp)
  time := .univ
  cd := class2 hk ⟨_, hu.2⟩
  good _ _ _ := trivial

end Cyclic

section SlotOps

/-!
## Operations on mixed jets of fields
-/

open Stabilization.Branching.EAlg.Reduced (Param)
open SmoothBranching.WJ Stabilization.Branching.WJ

variable {α P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {v : α → P} {x : P} {n : ℕ} {S : Finset α}

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A linear map of finite-order gauge spaces. -/
structure FieldMap (k l : ℕ) (L : Ground E → Ground F) : Prop where
  add : ∀ ⦃u w⦄, (Iso k univ).mem u → (Iso k univ).mem w → L (u+w) = L u + L w
  smul : ∀ u (a : ℝ), L (a • u) = a • L u
  bounded : ∃ C, ∀ u A, Iso k univ u A → Iso l univ (L u) (C*A)

namespace FieldMap

variable {k l : ℕ} {f : P → Ground E} {L : Ground E → Ground F}
  (h : FieldMap k l L) (hf : (Iso k univ).CdAt n f x)

theorem op (h : FieldMap k l L) : ((Iso k univ).op (Iso l univ)).mem L :=
  let ⟨C, hC⟩ := h.bounded
  ⟨|C|, abs_nonneg _, fun u A hu => Iso_valid.mono (hC u A hu)
    (mul_le_mul_of_nonneg_right (le_abs_self _) hu.1)⟩

include h hf
variable [CompleteSpace F]

theorem cd : (Iso l univ).CdAt n (fun y => L (f y)) x :=
  hf.mapOn Iso_strong L h.add (fun _ _ _ => h.smul _ _) h.op

theorem mix (hs : S.card ≤ n) :
    mixMap₂ v (fun y => L (f y)) x S = L (mixMap₂ v f x S) := by
  rw [← (h.cd hf).Iso_mixG hs, ← hf.Iso_mixG hs]
  exact hf.mixG_mapOn Iso_strong L h.add (fun _ _ _ => h.smul _ _) h.op hs

end FieldMap

theorem jet2Map : FieldMap 3 1 (fun u : U => u.j2) where
  add _ _ hu hw := funext fun _ =>
    (class2 (k := 1) le_rfl hu).j2_add (class2 (k := 1) le_rfl hw) (mem_univ _)
  smul _ _ := j2_smul ..
  bounded := ⟨1, fun _ _ hu => by
    rw [one_mul]
    exact Iso_j2 hu (class2 le_rfl ⟨_, hu⟩) .univ⟩

section

variable {f : P → U} (hf : (Iso 3 univ).CdAt n f x)
include hf

theorem cd_jet1 (t z) : ContDiffAt ℝ n (fun y => (f y).j1 t z) x :=
  ((jet2Map.cd hf).Iso_contDiffAt t z).fst

theorem mix_jet1 (hs : S.card ≤ n) (t z) :
    mixD v (fun y => (f y).j1 t z) x S = Ground.j1 (mixMap₂ v f x S) t z := by
  have e := mixD_clm (v := v) (.fst ℝ _ _) (((jet2Map.cd hf).of_le hs).Iso_contDiffAt t z)
  exact e.trans (congrArg (fun j => (j t z).1) (jet2Map.mix hf hs))

end

section

variable [Wiring.API] {s : Scene} {p : ℝ} (hs : Shape 2 s) (hp : s.Periodic p)
include hs hp

theorem usendMap : FieldMap 1 1 s.usend where
  add _ _ hu hw := hs.smooth.usend_add (iso_cont hu) (iso_cont hw)
  smul _ _ := Scene.usend_smul ..
  bounded := usend_bound hs hp

theorem csendMap : FieldMap 1 1 s.csend where
  add _ _ hu hw := hs.smooth.csend_add (iso_cont hu) (iso_cont hw)
  smul _ _ := Scene.csend_smul ..
  bounded := csend_bound hs hp

theorem local_smooth {D : Doctrine} (hc : ContDiff ℝ ∞ D.C)
    (d : ℕ) {u : U} (hu : (Iso 3 univ).mem u) :
    (Iso 3 univ).SmoothNear (Iso 1 univ) d (D.localC s) u := by
  refine smooth_of_boxes Iso_valid Iso_valid hu fun b hb y hy => ?_
  have jet := (boxInput (k := 1) le_rfl hy).jet1 (.of_forall .univ)
  have mix : Wiring.Mix .base b 1 s.setup s := .fixed hb hs hp
  exact BoxSize.comp (mix.bounds.envBase.box_iso_prod jet) hb hc

end

end SlotOps

section Slot

/-!
## Verifying the slot formula

The calculation has three stages: local constraints; the linear
feedback; and the local evaluation with full environment.
-/

open SmoothBranching.WJ Stabilization.Branching.WJ

variable {α P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {v : α → P} {x : P} {n : ℕ} {S : Finset α}

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem mix_pair {f : P → E} {g : P → F} (hf : ContDiffAt ℝ S.card f x)
    (hg : ContDiffAt ℝ S.card g x) :
    mixD v (fun y => (f y, g y)) x S = (mixD v f x S, mixD v g x S) :=
  Prod.ext (mixD_clm (.fst ℝ _ _) (hf.prodMk hg)).symm
    (mixD_clm (.snd ℝ _ _) (hf.prodMk hg)).symm

variable [Fintype α]

theorem compose {f : P → E} {g : E → F}
    (hf : ContDiffAt ℝ S.card f x) (hg : ContDiff ℝ ∞ g)
    (hS : S.Nonempty) (w : Finset α → E)
    (hw : ∀ T : Finset α, T.Nonempty → T.card ≤ S.card → mixD v f x T = w T) :
    mixD v (fun y => g (f y)) x S =
      fderiv ℝ g (f x) (w S) + Slots.mixSrc g (f x) w S := by
  have hc : ContDiffAt ℝ S.card g (f x) := hg.contDiffAt.of_le
    (WithTop.coe_le_coe.mpr (show (S.card : ℕ∞) ≤ ⊤ from le_top))
  rw [mixD_comp' hf hc hS, hw S hS le_rfl]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun p hp => ?_)
  have h := Cc.mem_parts.mp hp
  exact congrArg _ (funext fun i => hw _ (h.nonempty i) (Finset.card_le_card (h.subset i)))

theorem mix_affine {f g : P → Ground E} (hf : (Iso 1 univ).CdAt S.card f x)
    (hg : (Iso 1 univ).CdAt S.card g x) (hS : S.Nonempty) (a : Ground E) :
    mixMap₂ v (fun y => a + f y + g y) x S = mixMap₂ v f x S + mixMap₂ v g x S := by
  funext t z
  have h₁ := hf.Iso_contDiffAt t z
  have h₂ := hg.Iso_contDiffAt t z
  simp only [mixMap₂, Pi.add_apply]
  rw [mixD_add (contDiffAt_const.add h₁) h₂, mixD_add contDiffAt_const h₁,
    mixD_const_of_nonempty hS, zero_add]

end

variable [Fintype α] {s : Scene} {D : Doctrine} {f : P → U}

theorem mix_local (hc : ContDiff ℝ ∞ D.C) (hf : (Iso 3 univ).CdAt S.card f x)
    (hS : S.Nonempty) :
    mixMap₂ v (fun y => D.localC s (f y)) x S =
      D.dlocalC s (f x) (mixMap₂ v f x S) + Slots.cSrc D s (f x) (mixMap₂ v f x) S := by
  funext t z
  refine compose ((contDiffAt_const (c := s.envBase t z)).prodMk (cd_jet1 hf t z))
    hc hS (fun T => (0, Ground.j1 (mixMap₂ v f x T) t z)) (fun T hT ht => ?_)
  rw [mix_pair contDiffAt_const (cd_jet1 (hf.of_le ht) t z), mixD_const_of_nonempty hT,
    mix_jet1 hf ht]

omit [Fintype α] in
theorem cont_dlocal (hc : ContDiff ℝ ∞ D.C) (hs : Shape 2 s)
    {u w : U} (hu : u.Class 2 univ) (hw : w.Class 2 univ) :
    Continuous (D.dlocalC s u w).uncurry := by
  have hg := (hc.fderiv_right (show ∞ + 1 ≤ ∞ from le_rfl)).continuous
  have he := (hs.smooth.envBase (k := 1)).cd.continuous
  apply continuous_iff_continuousAt.mpr
  intro z
  have hj := ((hu.j1 (k := 1)).at (z := z) (mem_univ _)).continuousAt
  have h' := ((hw.j1 (k := 1)).at (z := z) (mem_univ _)).continuousAt
  exact (hg.continuousAt.comp (he.continuousAt.prodMk hj)).clm_apply
    (continuousAt_const.prodMk h')

omit [Fintype α] in
theorem csend_split (hs : Shape 2 s) {a b c : Ground (Vec ℝ)} (h : a = b+c)
    (ha : Continuous a.uncurry) (hb : Continuous b.uncurry) :
    s.csend a = s.csend b + s.csend c := by
  have hc : Continuous c.uncurry := by
    rw [show c = a - b from by rw [h]; abel]
    exact ha.sub hb
  rw [h]
  exact hs.smooth.csend_add hb hc

variable [Wiring.API] {p : ℝ} (hs : Shape 2 s) (hp : s.Periodic p)
include hs hp

theorem mix_env (hc : ContDiff ℝ ∞ D.C) (hf : (Iso 3 univ).CdAt S.card f x)
    (hS : S.Nonempty) :
    mixMap₂ v (fun y => D.env s (f y)) x S =
      Slots.env D s (f x) (mixMap₂ v f x) S := by
  have hu := hf.Iso_weaken (show 1 ≤ 3 by decide)
  have hl := hf.through Iso_strong (local_smooth hs hp hc (S.card+1) hf.mem) (Nat.lt_succ_self _)
  have hsplit := csend_split hs (mix_local (v := v) (s := s) hc hf hS)
    (iso_cont (by rw [← hl.Iso_mixG le_rfl]; exact Iso_strong.mixG_mem))
    (cont_dlocal hc hs (class2 (k := 1) le_rfl hf.mem) (class2 (k := 1) le_rfl
      (by rw [← hf.Iso_mixG le_rfl]; exact Iso_strong.mixG_mem)))
  simp only [Doctrine.env_send]
  rw [mix_affine ((usendMap hs hp).cd hu) ((csendMap hs hp).cd hl) hS,
    (usendMap hs hp).mix hu le_rfl, (csendMap hs hp).mix hl le_rfl, hsplit,
    ← add_assoc, Slots.env, Doctrine.denv_send]
  rfl

omit hs hp [Wiring.API] in
theorem split (D : Doctrine) (s : Scene) (u) (w : Finset α → U) (S) (t z) :
    fderiv ℝ D.form.resid (D.state s u t z) (Slots.state D s u w S t z) +
      Slots.wSrc D s u w S t z =
    D.deval s u (w S) t z + Slots.src D s u w S t z := by
  have he : Slots.state D s u w S t z =
      (D.denv s u (w S) t z, (w S).j2 t z) +
      (Slots.actC s (Slots.cSrc D s u w S) t z, 0) := by
    rw [Prod.mk_add_mk, add_zero]
    rfl
  rw [he, map_add, add_assoc]
  exact congrArg (_ + ·) (add_comm ..)

theorem mix_eval [ClipAPI] (γ : ℕ)
    (hf : (Iso 3 univ).CdAt S.card f x) (hS : S.Nonempty) :
    mixMap₂ v (fun y => (clip γ).eval s (f y)) x S =
      (clip γ).deval s (f x) (mixMap₂ v f x S) + Slots.src (clip γ) s (f x) (mixMap₂ v f x) S := by
  have he := hf.through Iso_strong
    ((smooth γ (k := 1) hs hp le_rfl).env _ hf.mem) (Nat.lt_succ_self _)
  have hj := jet2Map.cd hf
  funext t z
  refine Eq.trans (compose ((he.Iso_contDiffAt t z).prodMk (hj.Iso_contDiffAt t z))
    (ClipAPI.resid_cd γ) hS (fun T => Slots.state (clip γ) s (f x) (mixMap₂ v f x) T t z)
    (fun T hT ht => ?_)) (split ..)
  rw [mix_pair ((he.of_le ht).Iso_contDiffAt t z) ((hj.of_le ht).Iso_contDiffAt t z)]
  exact Prod.ext
    (congrArg (fun w => w t z) (mix_env hs hp (ClipAPI.C_cd γ) (hf.of_le ht) hT))
    (congrArg (fun w => w t z) (jet2Map.mix hf ht))

end Slot

/-! ## Full Taylor API -/

public theorem api [ClipAPI] [Wiring.API] : API where
  wave := wave
  gauge := gauge
  wave_actual := Model.wave_actual.rules
  gauge_actual := Model.gauge_actual.rules
  wave_est := wave_est
  gauge_est := gauge_est
  clip_eq := clip_eq
  gauge_path := gauge_path
  mix_wave γ _ _ hs hp :=
    mix_two (smooth (k := 1) γ hs hp le_rfl).wave fun u hu =>
      (wave γ).atBase (based_univ hs u hu)
  mix_gauge γ _ _ hs hp :=
    mix_two (smooth (k := 1) γ hs hp le_rfl).gauge fun u hu =>
      (gauge γ).atBase (based_univ hs u hu)
  smooth_cyclic γ _ _ _ hs hp hk :=
    let h := smooth γ hs hp hk
    { wave := restrict h.wave fun _ _ hy =>
          ⟨(wave γ).per (cyclic_base hs hk hy) hy.1.1, hp.eval _ hy.1.2⟩
      gauge := restrict h.gauge fun _ _ hy =>
          ⟨(gauge γ).per (cyclic_base hs hk hy) hy.1.1, hp.Cfull _ hy.1.2⟩
      env := restrict h.env fun _ _ hy =>
          ⟨fun t _ => (hs.env _ _).per t, hp.env _ hy.1.2⟩ }
  csend_bound hs hp :=
    let ⟨C, h⟩ := csend_bound hs hp
    ⟨C, fun _ _ hv => ⟨⟨fun t _ => (hs.act _).per t, hp.csend hv.1.2⟩, h _ _ hv.2⟩⟩
  usend_bound hs hp :=
    let ⟨C, h⟩ := usend_bound hs hp
    ⟨C, fun _ _ hv => ⟨⟨fun t _ => (hs.act _).per t, hp.usend hv.1.2⟩, h _ _ hv.2⟩⟩
  mix γ _ _ hs hp _ _ _ _ _ _ _ _ _ hS hf := mix_eval hs hp γ hf hS

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Taylor.api

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Taylor
