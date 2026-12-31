module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal.Optic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal.Fan.Fan
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Prepared slab geometry

Setup for applying optical launch estimates on a finite rear chord. We
put the short-link argument on three kinds of slab: around a regular reader,
near infinity in shifted time, or in zoom coordinates around a near-simultaneous
emission. Constants are site-local.

Here set up hypotheses `Sound`, `Marked` on
the slab, and conclusions `Heard`, `Amplified`. Work out the local geometry
of labels; in particular `along`, `clear`, `touch` are hypotheses for
`Shard.API`. Then the log calculus consequence `Tuned.ring`. Arc will use
these with density results from Shard.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Bichar EAlg Stab.Port Ultra Filter Set MeasureTheory
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

open Shard (Scene Test Tame Exits)

/-- Parameters near zero. In particular, can include sender label and zoom scale. -/
abbrev Dial := V 3 × ℝ

/-- `Shard.Scene` data (`p` acts on tests, `w` the field with source on `path`).
Also the reader fan `f` and reference fan data (`e` exit time,
`q` vertex momentum). -/
structure Stage where
  Ω : Set (V 4)
  terminal : Set (V 4)
  g : Met
  p : Hy (Dial × V 4 → WJ.LC (Fin 10) ℂ)
  w : Hy (Dial → (V 4 → Ten ℂ) → ℂ)
  lo : Hy (Dial → ℝ)
  hi : Hy (Dial → ℝ)
  path : Hy (Dial → ℝ → V 4)
  src : Hy (Dial → ℝ → Ten ℂ)
  f : Hy (Dial → Fan)
  f₀ : Dial → Fan
  e : ℝ
  q : V 3

/-- Real tests are promoted to complex ones. -/
def up : Ten ℝ →L[ℝ] Ten ℂ :=
  ContinuousLinearMap.pi fun i ↦ Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

def axis (t : ℝ) : V 4 := tx t 0

namespace Stage

variable (s : Stage)

def scene (z : V 4) (A : Set Dial := univ) : Scene Dial (Fin 10) :=
  ⟨s.Ω, s.terminal, s.g, z, A, 0, s.p, s.w, s.lo, s.hi, s.path, s.src⟩

def W : Hy (Dial → Fan.Tester) :=
  fun θ f ↦ (s.w θ (up ∘ f)).re

def stop : ℝ := (s.f₀ 0).stop 0

def place (t : ℝ) : V 4 := (s.f₀ 0).x (axis t)

@[simp] lemma place_time (t : ℝ) : s.place t 0 = t := (s.f₀ 0).time_x _

def J (y : V 4) : V 4 →L[ℝ] V 4 := fderiv ℝ (s.f₀ 0).x y

def ray (q : V 3) (r : ℝ) : Phase :=
  Bichar.ray s.g s.stop (sp (s.place s.stop), q) r

/-- Geometry of the central rear chord down to time `e`. -/
structure Rear (e : ℝ) (q : V 3) : Prop where
  exit : Exits s.g s.Ω s.terminal (s.place s.stop) q e
  transverse : (s.scene (s.place s.stop)).Transverse q e
  path (t : ℝ) : t ∈ Icc e s.stop → s.place t = tx t (s.ray q t).1
  lit (t : ℝ) : t ∈ Ico e s.stop →
    Lit (s.g (s.place t)) (s.ray q t).2 (s.J (axis t))
  optical (t : ℝ) : t ∈ Ico e s.stop →
    ∀ᶠ y in 𝓝 (axis t), ∃ p, Lit (s.g ((s.f₀ 0).x y)) p (s.J y)

/-- Regularity for estimates through `k` given crude test derivative cost `d`. -/
def high (k d : ℕ) : ℕ := max (Shard.loss k d) k + 2

/-- Wave and geometry hypotheses common to all configurations. -/
structure Sound (k d : ℕ) : Prop where
  high_k : 5 ≤ k
  good : ∃ D ∈ 𝓝 (0 : Dial), ∀ A, IsOpen A → 0 ∈ A → A ⊆ D →
    ∀ z ∈ s.Ω, (s.scene z A).Good k d
  linear : Cloud 0 (fun θ ↦ Fan.Linear (s.W θ))
  vertex : (s.scene (s.place s.stop)).FromVertex
  rear : s.Rear s.e s.q
  lt_lo : s.e < (s.f₀ 0).lo
  lt_hi : (s.f₀ 0).lo < (s.f₀ 0).hi
  lt_stop : (s.f₀ 0).hi < s.stop
  lo : Strong (high k d) (fun θ ↦ (s.f θ).lo) (fun θ ↦ (s.f₀ θ).lo) 0
  hi : Strong (high k d) (fun θ ↦ (s.f θ).hi) (fun θ ↦ (s.f₀ θ).hi) 0
  stop : Strong (high k d) (fun z ↦ (s.f z.1).stop z.2) (fun z ↦ (s.f₀ z.1).stop z.2) (0, 0)
  x (t : ℝ) : t ∈ Icc s.e s.stop →
    Strong (high k d) (fun z ↦ (s.f z.1).x z.2) (fun z ↦ (s.f₀ z.1).x z.2) (0, axis t)
  amp (t : ℝ) : t ∈ Icc s.e s.stop →
    Rich (high k d) (fun z ↦ (s.f z.1).amp z.2) (0, axis t)

/-- No contact here, even in shadow. -/
def Miss (t : ℝ) : Prop :=
  ∀ (θ : Hy Dial), Near (𝓝 0) θ → ∀ r : Hy ℝ, Ev (r ∈ Icc (s.lo θ) (s.hi θ)) →
    ¬Near (𝓝 (s.place t)) (s.path θ r)

def Clean : Prop :=
  ∀ t ∈ Icc (s.f₀ 0).lo s.stop, s.Miss t

/-! ## Precise contact -/

structure Mark where
  t : ℝ
  c : Stats
  ε : Hy ℝ
  path : V 4 → V 4

variable (m : Mark)

/-- Limit contact and actual detuning with nonzero scaled impact.

Here dial's first component is the source label; the limit source path depends on
this label and is given jointly in `(time, label)`, as for the limit reader.
-/
structure Marked (k d : ℕ) : Prop where
  interior : m.t ∈ Ioo (s.f₀ 0).hi s.stop
  only (t : ℝ) : t ∈ Icc (s.f₀ 0).lo s.stop → t ≠ m.t → s.Miss t
  conf : m.c.G = s.g (s.place m.t)
  rx : m.c.J = s.J (axis m.t)
  txJ : m.c.I = fderiv ℝ m.path (axis m.t)
  meets : m.path (axis m.t) = s.place m.t
  lit : m.c.Good
  diff : DifferentiableAt ℝ m.path (axis m.t)
  path : Strong (high k d) (Function.uncurry s.path) (fun z ↦ m.path (tx z.2 z.1.1)) (0, m.t)
  src : Rich (high k d) (Function.uncurry s.src) (0, m.t)
  actual_lit : Cloud ((0 : Dial), axis m.t) (fun z ↦ ∃ G p',
    (s.p (z.1, (s.f z.1).x z.2)).a = symbol G ∧ Lit G p' (fderiv ℝ (s.f z.1).x z.2))
  principal : Strong (high k d) (fun z ↦ (s.p z).a) (fun z ↦ symbol (s.g z.2))
    (0, s.place m.t)
  time : Cloud 0 (fun θ ↦ ∀ r ∈ Icc (s.lo θ) (s.hi θ), s.path θ r 0 = r)
  inside : Cloud ((0 : Dial), m.t) (fun z ↦ z.2 ∈ Ioo (s.lo z.1) (s.hi z.1))
  fixed (θ : Dial) : (s.f₀ θ).x = (s.f₀ 0).x
  receive {y : Hy (V 4)} : Near (𝓝 (axis m.t)) y →
    Near (𝓝 (Coeff.read m.c.G m.c.p)) ((s.f 0).amp y)
  send {r : Hy ℝ} : Near (𝓝 m.t) r →
    Near (𝓝 (up (Coeff.sendOut m.c.G m.c.q m.c.offset))) (s.src 0 r)
  small : Near (𝓝[>] 0) m.ε
  target : ∃ (r : Hy ℝ), Near (𝓝 m.t) r ∧ ∃ a, complex (m.c.screen a)^4 = m.c.aim ∧
    Near (𝓝 a) (m.ε⁻¹ • ((s.f 0).x (axis r) - s.path 0 r))

/-! ## Kernel estimates -/

/-- Regular kernel estimate near zero: smooth read-off with bounded jets,
and a separate uniform bound on truncations. -/
def Heard (k : ℕ) : Prop :=
  ∃ K : Hy (Dial × V 3 → ℝ), Rich k K 0 ∧
  ∃ C : ℝ, 0 < C ∧
    Cloud (0,0) (fun z ↦ (s.f z.1).Probe (s.W z.1) z.2 (K z) ∧
      (s.f z.1).Bounded (s.W z.1) z.2 C)

/-- Insert pure angular variations. -/
def pure : Pair →L[ℝ] Dial × V 3 :=
  let emb := (txCLE 2).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ _ _)
  let f : Pair →L[ℝ] V 2 := .fst ℝ _ _
  let g : Pair →L[ℝ] V 2 := .snd ℝ _ _
  ((emb.comp g).prod 0).prod (emb.comp f)

lemma pure_apply (z : Pair) : pure z = ((tx 0 z.2, 0), tx 0 z.1) := rfl

/-- Kick estimate using a germ at zero, with no uniform neighborhood. -/
def Amplified : Prop :=
  ∃ K : Hy (Dial × V 3 → ℝ),
    Ev (∀ᶠ z in 𝓝 (0 : Dial × V 3), (s.f z.1).Probe (s.W z.1) z.2 (K z)) ∧
    Near (𝓝 (-m.c.spark)) (m.ε ^ 4 * quad (K ∘ pure))

end Stage

/-! ## Patching -/

section

variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {x : E} {y : F}

/-- Small open sets about `x`. -/
def patches (x : E) : Filter (Set E) :=
  (𝓝 x).smallSets ⊓ 𝓟 {s | IsOpen s ∧ x ∈ s}

instance : (patches x).NeBot :=
  frequently_iff_neBot.mp fun he ↦
    let ⟨_, hs, hs'⟩ := eventually_smallSets.mp he
    let ⟨t, ht, ho, hx⟩ := mem_nhds_iff.mp hs
    hs' t ht ⟨ho, hx⟩

lemma patches_center (x : E) : ∀ᶠ s in patches x, IsOpen s ∧ x ∈ s :=
  eventually_inf_principal.mpr (Eventually.of_forall fun _ h ↦ h)

lemma patches_subset {s : Set E} (hs : s ∈ 𝓝 x) : ∀ᶠ t in patches x, t ⊆ s :=
  (eventually_smallSets_subset.mpr hs).filter_mono inf_le_left

lemma patches_prod {s : Set (E × F)} (hs : s ∈ 𝓝 (x, y)) :
    ∀ᶠ B in patches y, ∀ᶠ A in patches x, A ×ˢ B ⊆ s := by
  obtain ⟨U, hU, V, hV, he⟩ := mem_nhds_prod_iff.mp hs
  exact (patches_subset hV).mono fun _ hB ↦ (patches_subset hU).mono fun _ hA ↦
    (prod_mono hA hB).trans he

lemma Cloud.patches₂ [FirstCountableTopology E] [FirstCountableTopology F]
    {P : Hy (E × F → Prop)} (h : Cloud (x, y) P) :
    ∀ᶠ B in patches y, ∀ᶠ A in patches x, Ev (∀ z ∈ A ×ˢ B, P z) :=
  let ⟨_, hs, he⟩ := h.patch
  (patches_prod hs).mono fun _ hB ↦ hB.mono fun _ hAB ↦
    he.mono fun hi z hz ↦ hi z (hAB hz)

end

section

variable {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ} {f : Hy (E → F)} {x : E} {y : F} {U : Hy (Set E)}

lemma tame_iff : Tame k U f ↔ ∀ z : Hy E, Ev (z ∈ U) → Fresh k f z :=
  ⟨fun h z hz ↦ ⟨hz.mp (h.cd.all z), h.bound z hz⟩,
   fun h ↦ ⟨ev_forall.mpr fun z ↦ ev_imp.mpr fun hz ↦ (h z hz).cd, fun z hz ↦ (h z hz).bound⟩⟩

lemma rich_of_tame {A : Set E} (h : Tame k A f) (hA : A ∈ 𝓝 x) : Rich k f x :=
  fun z hz ↦ tame_iff.mp h z (hz.mem hA)

lemma Rich.patches₂ {g : Hy (E × F → G)} (h : Rich k g (x, y)) :
    ∀ᶠ B in patches y, ∀ᶠ A in patches x, Tame k (A ×ˢ B) g := by
  obtain ⟨C, hC⟩ := h.uniform
  filter_upwards [hC.patches₂] with B hB
  filter_upwards [hB] with A hA
  refine tame_iff.mpr fun z hz ↦ ?_
  have hb := hz.mp (hA.all z)
  exact ⟨hb.left, (Bound.of_le (.of_forall (jnorm_nonneg ..)) hb.right).trans (.const C)⟩

end

/-! ## Angular relabeling -/

structure Shear where
  o : ℝ → V 2
  S : ℝ → (V 2 →L[ℝ] V 2)

namespace Shear

def run (a : Shear) (l : V 3) : V 3 := tx (l 0) (a.S (l 0) (sp l - a.o (l 0)))

def cost (a : Shear) (l : V 3) : ℝ := |(a.S (l 0)).det|

def plain : Shear := ⟨fun _ ↦ 0, fun _ ↦ .id ℝ _⟩

@[simp] lemma plain_run (l : V 3) : plain.run l = l :=
  show tx _ (sp l - 0) = _ by rw [sub_zero, tx_sp]

lemma normal {a : Shear} {l : V 4 → V 3} {A : Mat 4 4}
    {J : V 4 →L[ℝ] V 4} {v x : V 4}
    (hl : HasFDerivAt l (labels J) x)
    (hd : DifferentiableAt ℝ a.S (l x 0))
    (ho : HasDerivAt a.o (tilt J v) (l x 0))
    (he : sp (l x) = a.o (l x 0)) (hs : a.S (l x 0) = stretch A J) :
    DifferentiableAt ℝ (a.run ∘ l) x ∧
      ∀ w, fderiv ℝ (a.run ∘ l) x w = tx (labels J w 0) (lens A J v w) := by
  let f : V 3 →L[ℝ] ℝ := .proj 0
  have hf := f.hasFDerivAt.comp x hl
  have ht := ((spCLM 2).hasFDerivAt.comp x hl).sub (ho.hasFDerivAt.comp x hf)
  have h := (hd.hasFDerivAt.comp x hf).clm_apply ht
  rw [show (spCLM 2 ∘ l - a.o ∘ f ∘ l) x = 0 from sub_eq_zero.mpr he,
    map_zero, add_zero, show (a.S ∘ f ∘ l) x = _ from hs] at h
  have hw := (txCLE 2).hasFDerivAt.comp x (hf.prodMk h)
  exact ⟨hw.differentiableAt, DFunLike.congr_fun hw.fderiv⟩

end Shear

structure Ink where
  b : Hy (Dial → Shear)
  b₀ : Dial → Shear

namespace Ink

def plain : Ink := ⟨fun _ ↦ .plain, fun _ ↦ .plain⟩

structure Good (i : Ink) (k : ℕ) : Prop where
  S : Strong k (fun z ↦ (i.b z.1).S z.2) (fun z ↦ (i.b₀ z.1).S z.2) (0 : Dial × ℝ)
  o : Strong k (fun z ↦ (i.b z.1).o z.2) (fun z ↦ (i.b₀ z.1).o z.2) (0 : Dial × ℝ)
  center : (i.b₀ 0).run 0 = 0
  inv : ((i.b₀ 0).S 0).IsInvertible

lemma plain_good (k : ℕ) : plain.Good k :=
  ⟨.const (.const _), .const (.const _), Shear.plain_run _, ⟨.refl .., rfl⟩⟩

namespace Good

variable {i : Ink} {k : ℕ} (h : i.Good k)
include h

lemma of_le {j : ℕ} (hj : j ≤ k) : i.Good j :=
  ⟨h.S.of_le hj, h.o.of_le hj, h.center, h.inv⟩

lemma run :
    Strong k (fun z ↦ (i.b z.1).run z.2) (fun z ↦ (i.b₀ z.1).run z.2) (0 : Dial × V 3) :=
  let hz := Strong.id (k := k) (x := (0 : Dial × V 3))
  let hf := hz.snd.clm (.proj 0)
  let ht := hz.fst.pair hf
  (hf.pair ((ht.post h.S).clm_apply ((hz.snd.clm (spCLM 2)).sub (ht.post h.o)))).clm
    (txCLE 2).toContinuousLinearMap

lemma cost :
    Strong k (fun z ↦ (i.b z.1).cost z.2) (fun z ↦ (i.b₀ z.1).cost z.2) (0 : Dial × V 3) :=
  let hz := Strong.id (k := k) (x := (0 : Dial × V 3))
  ((hz.fst.pair (hz.snd.clm (.proj 0))).post h.S).post
    (.analytic (cd_abs cd_det.contDiffAt (invertible_iff_det.mp h.inv)))

end Good

end Ink

/-! ## Optical labels throughout the rear chord -/

lemma Unwind.label {X Y : V 4 → V 4} {y x : V 4} (h : Unwind X Y y x) :
    HasFDerivAt (fun z ↦ sp (Y z)) (labels (fderiv ℝ X y)) x := by
  have hl := (spCLM 3).hasFDerivAt.comp x h.gd.hasFDerivAt
  rw [h.inverse] at hl
  exact hl

lemma pair_grad {l : V 4 → V 3} {x : V 4} (hl : DifferentiableAt ℝ l x) (ξ : V 3) (v : V 4) :
    grad (fun z ↦ ξ ⬝ᵥ l z) x ⬝ᵥ v = ξ ⬝ᵥ fderiv ℝ l x v := by
  rw [grad_dot]
  exact DFunLike.congr_fun ((dotProductB ξ).hasFDerivAt.comp x hl.hasFDerivAt).fderiv v

namespace Stage

variable (s : Stage)

def X : Hy (Dial → V 4 → V 4) := fun θ ↦ (s.f θ).x
def X₀ (θ : Dial) := (s.f₀ θ).x
def Y : Hy (Dial → V 4 → V 4) := undo s.X (fun z ↦ axis (z 0))
def Y₀ := undo s.X₀ (fun z ↦ axis (z 0))

/-- Inverse fan labels adjusted by the shear `i`. -/
def L (i : Ink) : Hy (Dial × V 4 → V 3) :=
  fun z ↦ (i.b z.1).run (sp (s.Y z.1 z.2))

def L₀ (i : Ink) (z : Dial × V 4) : V 3 :=
  (i.b₀ z.1).run (sp (s.Y₀ z.1 z.2))

def label (i : Ink) (x : V 4) := s.L₀ i (0, x)

def phase (x : V 4) : ℝ := sp (s.Y₀ 0 x) 0

lemma grad_phase {y x : V 4} {p : V 3}
    (hu : Unwind (s.X₀ 0) (s.Y₀ 0) y x) (hl : Lit (s.g x) p (s.J y)) :
    grad s.phase x = wav (s.g x) p := by
  let f : V 3 →L[ℝ] ℝ := .proj 0
  refine tr_ext fun v ↦ ?_
  rw [grad_dot, ← hl.optical]
  exact DFunLike.congr_fun (f.hasFDerivAt.comp x hu.label).fderiv v

variable {s} {k d : ℕ} {t : ℝ} {i : Ink}

def mid (k d : ℕ) := max (Shard.loss k d) k

lemma loss_mid : Shard.loss k d ≤ mid k d := le_max_left ..
lemma k_mid : k ≤ mid k d := le_max_right ..
lemma mid_high : mid k d ≤ high k d := Nat.le_add_right ..
lemma two_high : 2 ≤ high k d := Nat.le_add_left ..
lemma one_high : 1 ≤ high k d := (by decide : 1 ≤ 2).trans two_high

namespace Sound

variable (h : s.Sound k d)
include h

lemma duplex (ht : t ∈ Ico s.e s.stop) :
    Duplex (high k d) s.X s.X₀ s.Y s.Y₀ 0 (axis t) (s.place t) := by
  refine duplex_undo (h.x _ (Ico_subset_Icc_self ht)) rfl one_high (h.rear.lit _ ht).inv ?_
  have hc : Continuous (fun z : V 4 ↦ axis (z 0)) :=
    (txCLE 3).continuous.comp (f := fun z : V 4 ↦ (z 0, 0))
      ((continuous_apply 0).prodMk continuous_const)
  simpa only [ContinuousAt, place_time] using hc.continuousAt (x := s.place t)

lemma back (ht : t ∈ Ico s.e s.stop) : s.Y₀ 0 (s.place t) = axis t :=
  (h.duplex ht).1.pair.backward

lemma label_center (ht : t ∈ Ico s.e s.stop) (hi : i.Good (mid k d)) :
    s.label i (s.place t) = 0 := by
  simp only [label, L₀, h.back ht, axis, sp_tx, hi.center]

lemma label_strong (ht : t ∈ Ico s.e s.stop) (hi : i.Good (mid k d)) :
    Strong (mid k d) (s.L i) (s.L₀ i) (0, s.place t) := by
  have hl := (h.duplex ht).2.forth.of_le mid_high
  refine (Strong.id.fst.pair (hl.clm (spCLM 3))).post (u := fun z ↦ (i.b z.1).run z.2)
    (u₀ := fun z ↦ (i.b₀ z.1).run z.2) ?_
  change Strong _ _ _ (0, sp (s.Y₀ 0 (s.place t)))
  rw [h.back ht, axis, sp_tx]
  exact hi.run

lemma optical (ht : t ∈ Ico s.e s.stop) :
    ∀ᶠ x in 𝓝 (s.place t), ContDiffAt ℝ 2 s.phase x ∧ Optical s.g s.phase x := by
  have hw := (h.duplex ht).2
  have hc := (Strong.const (k := 2) (.const (0 : Dial)) |>.pair (Strong.id (x := s.place t)))
  have hf := hc.post (hw.forth.of_le two_high)
  let f : V 4 →L[ℝ] ℝ := (ContinuousLinearMap.proj 0).comp (spCLM 3)
  have hd : ContDiffAt ℝ 2 s.phase (s.place t) := by
    exact_mod_cast (hf.clm f).cd₀
  have hy : Tendsto (s.Y₀ 0) (𝓝 (s.place t)) (𝓝 (axis t)) := by
    rw [← h.back ht]
    exact hw.pair.fd.continuousAt
  filter_upwards [hd.eventually (by decide),
    hc.cd₀.continuousAt.eventually hw.motion₀, hy.eventually (h.rear.optical t ht)]
    with x hd hu hl
  obtain ⟨p, hp⟩ := hl
  change Unwind _ _ x _ at hu
  change Lit (s.g (s.X₀ 0 (s.Y₀ 0 x))) _ _ at hp
  rw [hu.backward] at hp
  have hv := wav_spec hp.sliced hp.ne
  refine ⟨hd, ?_⟩
  rw [Optical, s.grad_phase hu.rev hp]
  exact ⟨hv.null, hv.neg⟩

lemma e_lt : s.e < s.stop := h.lt_lo.trans (h.lt_hi.trans h.lt_stop)

lemma through :
    Through s.g s.Ω s.stop (sp (s.place s.stop), s.q) s.e ∧
    tx s.e (s.ray s.q s.e).1 ∈ s.terminal := by
  have he := h.rear.exit.2
  rw [place_time] at he
  exact he

lemma sub (ht : t ∈ Icc s.e s.stop) :
    Through s.g s.Ω s.stop (sp (s.place s.stop), s.q) t :=
  h.through.1.sub (by rw [uIcc_of_ge h.e_lt.le]; exact ht)

lemma mem (ht : t ∈ Icc s.e s.stop) : s.place t ∈ s.Ω := by
  rw [h.rear.path _ ht]
  exact h.through.1.mem _ (by rw [uIcc_of_ge h.e_lt.le]; exact ht)

lemma patches_good (ht : t ∈ Icc s.e s.stop) :
    ∀ᶠ A in patches 0, (s.scene (s.place t) A).Good k d := by
  obtain ⟨D, hD, hg⟩ := h.good
  filter_upwards [patches_subset hD, patches_center _] with A hs ha
  exact hg A ha.1 ha.2 hs _ (h.mem ht)

lemma along (ht : t ∈ Ioo s.e s.stop) (hi : i.Good (mid k d))
    (hg : ∀ ξ : V 3, sp ξ ≠ 0 →
      let n := grad (fun x ↦ ξ ⬝ᵥ s.label i x) (s.place t)
      0 < bil (s.g (s.place t))⁻¹ n n) :
    ∀ᶠ A in patches 0, (s.scene (s.place t) A).Along k d (s.L i) (s.label i) := by
  have ht' := Ioo_subset_Ico_self ht
  have ht'' := Ico_subset_Icc_self ht'
  have hl := (h.label_strong ht' hi).of_le loss_mid
  obtain ⟨U, ⟨⟨ho, hx⟩, htame⟩, hlim⟩ :=
    (((patches_center _).and hl.rich.patches₂).and (patches_prod hl.eventually)).exists
  filter_upwards [htame, hlim, patches_center _] with A htame' hlim' ha
  refine ⟨⟨U, ho, hx, htame', ?_⟩, hg, ?_⟩
  · intro x hxu
    have hf := (show Strong _ _ _ _ from hlim' (a := (0, x)) ⟨ha.2, hxu⟩).near (.const _)
    simpa only [dist_eq_norm] using! near_nhds_iff.mp hf
  · have hp : (fun x ↦ s.label i x 0) = s.phase := rfl
    simp only [hp, scene, s.grad_phase (h.duplex ht').1.pair (h.rear.lit _ ht'), sp_wav,
      place_time]
    have er : (sp (s.place t), (s.ray s.q t).2) = s.ray s.q t := by
      rw [h.rear.path _ ht'', sp_tx]
    have hr {r} (hr : r ∈ Icc s.e t) :
        Bichar.ray s.g t (s.ray s.q t) r = s.ray s.q r :=
      (h.sub ht'').lives.comp (h.sub ⟨hr.1, hr.2.trans ht''.2⟩).lives
    refine ⟨s.e, ?_, ?_, ?_⟩
    · rw [Exits, place_time, er, hr (left_mem_Icc.mpr ht'.1)]
      exact ⟨ht.1, (h.sub ht'').changeStart h.through.1, h.through.2⟩
    · have hv := h.rear.transverse
      simp only [Scene.Transverse, scene, place_time] at hv ⊢
      intro r hre
      rw [er, hr hre]
      exact hv r ⟨hre.1, hre.2.trans ht''.2⟩
    · let D := {x | ContDiffAt ℝ 2 s.phase x ∧ Optical s.g s.phase x}
      refine ⟨interior D, isOpen_interior, ?_,
        fun x hx ↦ (show x ∈ D from interior_subset hx).1.contDiffWithinAt,
        fun x hx ↦ (show x ∈ D from interior_subset hx).2⟩
      intro r hre
      rw [er, hr hre, ← h.rear.path r ⟨hre.1, hre.2.trans ht''.2⟩]
      exact mem_interior_iff_mem_nhds.mpr (h.optical ⟨hre.1, hre.2.trans_lt ht.2⟩)

lemma along_plain (ht : t ∈ Ioo s.e s.stop) :
    ∀ᶠ A in patches 0,
      (s.scene (s.place t) A).Along k d (s.L .plain) (s.label .plain) := by
  apply h.along ht (Ink.plain_good _)
  have ht' := Ioo_subset_Ico_self ht
  intro ξ hξ
  have hd : HasFDerivAt (s.label .plain) (labels (s.J (axis t))) (s.place t) := by
    unfold label
    simp only [L₀, Ink.plain, Shear.plain_run]
    exact (h.duplex ht').1.pair.label
  apply (h.rear.lit _ ht').plain ξ hξ
  intro v
  rw [pair_grad hd.differentiableAt, hd.fderiv]

end Sound

lemma eqn_local {x : V 4} {A : Set Dial} (hg : (s.scene x A).Good k d)
    {U : Set (V 4)} (hU : U ⊆ s.Ω) :
    Ev (∀ θ ∈ A, ∀ f, Test U f →
      s.w θ (Shard.act (fun z ↦ s.p (θ, z)) f) =
        ∫ r in Icc (s.lo θ) (s.hi θ), s.src θ r ⬝ᵥ f (s.path θ r)) := by
  refine ev_forall.mpr fun θ ↦ ev_imp.mpr fun hθ ↦ ?_
  have he := hθ.mp (hg.eqn.all θ)
  refine (he.and (hg.arc _ hθ).1).mono ?_
  rintro i ⟨he', hl⟩ f hf
  refine (he' f ⟨hf.cd, hf.compact, hf.supp.trans hU⟩).trans ?_
  rw [intervalIntegral.integral_of_le hl, integral_Icc_eq_integral_Ioc]
  rfl

lemma Sound.clear (h : s.Sound k d) (ht : t ∈ Icc s.e s.stop) (hm : s.Miss t) :
    ∀ᶠ A in patches 0, (s.scene (s.place t) A).Clear := by
  have hn : Cloud (0, s.place t) (fun z : Dial × V 4 ↦
      ∀ r ∈ Icc (s.lo z.1) (s.hi z.1), z.2 ≠ s.path z.1 r) :=
    fun _ hz ↦ ev_forall.mpr fun _ ↦ ev_imp.mpr fun hr ↦ ev_not.mpr fun he ↦
      hm _ hz.fst _ hr (hz.snd.congr he)
  obtain ⟨U, ⟨ho, hx⟩, he⟩ := ((patches_center _).and hn.patches₂).exists
  filter_upwards [he, h.patches_good ht] with A he' hg
  refine ⟨U ∩ s.Ω, ho.inter hg.open_Ω, ⟨hx, hg.launch⟩, ?_⟩
  refine (he'.and (eqn_local hg (U := U ∩ s.Ω) inter_subset_right)).mono ?_
  rintro i ⟨hv, hq⟩ θ hθ f hf
  refine (hq θ hθ f hf).trans ?_
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro r hr
  have hz : f (s.path θ r) = 0 := by
    by_contra hne
    have hu := (hf.supp (subset_tsupport f hne)).1
    exact hv (θ, _) ⟨hθ, hu⟩ r hr rfl
  rw [hz, dotProduct_zero]

end Stage

/-! ## Contact normalization -/

section
variable {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ} {f : Hy (E → F)} {f₀ : E → F} {x : E} {y : F}

@[elab_without_expected_type]
lemma Strong.to {g : Hy (F → G)} {g₀ : F → G}
    (hf : Strong k f f₀ x) (hg : Strong k g g₀ y) (he : f₀ x = y) :
    Strong k (fun z ↦ g (f z)) (fun z ↦ g₀ (f₀ z)) x := by
  subst y
  exact hf.post hg

lemma Strong.nears {z : Hy E} (hf : Strong k f f₀ x) (hz : Near (𝓝 x) z) (he : f₀ x = y) :
    Near (𝓝 y) (f z) :=
  he ▸ hf.near hz

end

lemma invertible_deriv {f : ℝ → ℝ} {x c : ℝ} (h : HasDerivAt f c x) (hc : c ≠ 0) :
    (fderiv ℝ f x).IsInvertible := by
  rw [h.hasFDerivAt.fderiv]
  exact ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (.mk0 _ hc), rfl⟩

lemma Unwind.deriv {f g : ℝ → ℝ} {x y c : ℝ} (h : Unwind f g x y)
    (hf : HasDerivAt f c x) : HasDerivAt g c⁻¹ y := by
  obtain rfl := h.backward
  have he := (hf.comp y h.gd.hasDerivAt).unique ((hasDerivAt_id y).congr_of_eventuallyEq h.right)
  rw [inv_eq_of_mul_eq_one_right he]
  exact h.gd.hasDerivAt

lemma Shear.path_run {a : Shear} {l : V 4 → V 3}
    {p : ℝ → V 4} {τ : ℝ → ℝ} {r y : ℝ}
    (ht : Unwind (fun r ↦ l (p r) 0) τ r y)
    (ho : a.o y = sp (l (p (τ y)))) :
    a.run (l (p r)) = tx y 0 := by
  have he : l (p r) 0 = y := ht.forward
  rw [run, he, ho, ht.backward, sub_self, map_zero]

lemma Shear.path_deriv {a : Shear} {l : V 4 → V 3}
    {p : ℝ → V 4} {τ : ℝ → ℝ} {r y : ℝ} {x v : V 4} {J : V 4 →L[ℝ] V 4} {A : Mat 4 4}
    (ht : Unwind (fun r ↦ l (p r) 0) τ r y)
    (hp : HasDerivAt p v r) (hx : p r = x)
    (hl : HasFDerivAt l (labels J) x)
    (hd : DifferentiableAt ℝ a.S y)
    (ho : a.o = fun z ↦ sp (l (p (τ z))))
    (hS : a.S y = stretch A J) :
    DifferentiableAt ℝ (a.run ∘ l) x ∧
      ∀ w, fderiv ℝ (a.run ∘ l) x w = tx (labels J w 0) (lens A J v w) := by
  subst x
  have e : l (p r) 0 = y := ht.forward
  apply Shear.normal hl
  · exact e.symm ▸ hd
  · rw [e, ho]
    obtain rfl := ht.backward
    have h := hl.comp_hasDerivAt _ hp
    let f : V 3 →L[ℝ] ℝ := .proj 0
    have ht' := ht.deriv (f.hasFDerivAt.comp_hasDerivAt _ h)
    exact ((spCLM 2).hasFDerivAt.comp_hasDerivAt _ h).scomp y ht'
  · simp only [e, ho, ht.backward]
  · rw [e, hS]

namespace Stage

open Function (uncurry)

variable (s : Stage) (m : Mark)

def path₀ (m : Mark) (θ : Dial) (r : ℝ) := m.path (tx r θ.1)

def tag : Hy (Dial → ℝ → ℝ) := fun θ r ↦ sp (s.Y θ (s.path θ r)) 0
def tag₀ (θ : Dial) (r : ℝ) := sp (s.Y₀ θ (path₀ m θ r)) 0

def τ : Hy (Dial → ℝ → ℝ) := undo s.tag (fun _ ↦ m.t)
def τ₀ := undo (s.tag₀ m) (fun _ ↦ m.t)

/-- Source path reparameterized by optical label. -/
def edge : Hy (Dial × ℝ → V 4) := fun z ↦ s.path z.1 (s.τ m z.1 z.2)
def edge₀ (z : Dial × ℝ) := path₀ m z.1 (s.τ₀ m z.1 z.2)

def b : Hy (Dial × ℝ → Ten ℂ) :=
  fun z ↦ deriv (s.τ m z.1) z.2 • s.src z.1 (s.τ m z.1 z.2)

/-- Shear aligning the source path and normalizing transverse angles. -/
def ink : Ink where
  b θ := {
    o := fun y ↦ sp (sp (s.Y θ (s.edge m (θ, y))))
    S := fun y ↦
      let x := s.edge m (θ, y)
      stretch (s.p (θ, x)).a (fderiv ℝ (s.X θ) (s.Y θ x)) }
  b₀ θ := {
    o := fun y ↦ sp (sp (s.Y₀ θ (s.edge₀ m (θ, y))))
    S := fun y ↦
      let x := s.edge₀ m (θ, y)
      stretch (symbol (s.g x)) (fderiv ℝ (s.X₀ θ) (s.Y₀ θ x)) }

structure Tuned (k d : ℕ) : Prop where
  sound : s.Sound k d
  mark : s.Marked m k d

namespace Tuned

variable {s m} {k d : ℕ} (h : s.Tuned m k d)
include h

lemma interior : m.t ∈ Ioo s.e s.stop :=
  ⟨(h.sound.lt_lo.trans h.sound.lt_hi).trans h.mark.interior.1, h.mark.interior.2⟩

lemma on : m.t ∈ Ico s.e s.stop := Ioo_subset_Ico_self h.interior

lemma cross : path₀ m 0 m.t = s.place m.t := h.mark.meets

lemma path : Strong (high k d) (uncurry s.path) (uncurry (path₀ m)) (0, m.t) :=
  h.mark.path

lemma path_deriv : HasDerivAt (path₀ m 0) m.c.v m.t := by
  have hv : m.c.v = fderiv ℝ m.path (axis m.t) (axis 1) := by
    rw [← h.mark.txJ]
    exact h.mark.lit.sender.step.symm
  have ha : HasDerivAt axis (axis 1) m.t :=
    (txCLE 3).hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
  rw [hv]
  exact h.mark.diff.hasFDerivAt.comp_hasDerivAt _ ha

lemma leaf : HasFDerivAt (fun x ↦ sp (s.Y₀ 0 x)) (labels m.c.J) (s.place m.t) := by
  rw [h.mark.rx]
  exact (h.sound.duplex h.on).1.pair.label

lemma tag_deriv : HasDerivAt (s.tag₀ m 0) (labels m.c.J m.c.v 0) m.t := by
  let f : V 3 →L[ℝ] ℝ := .proj 0
  have hd := h.leaf
  rw [← h.cross] at hd
  exact f.hasFDerivAt.comp_hasDerivAt _ (hd.comp_hasDerivAt _ h.path_deriv)

lemma clock : Duplex (high k d) s.tag (s.tag₀ m) (s.τ m) (s.τ₀ m) 0 m.t 0 := by
  refine duplex_undo ?_ ?_ one_high (invertible_deriv h.tag_deriv h.mark.lit.rate.ne')
    tendsto_const_nhds
  · exact (((Strong.id.fst.pair h.path).to (h.sound.duplex h.on).2.forth
      (Prod.ext rfl h.cross)).clm (spCLM 3)).clm (.proj 0)
  · rw [tag₀, h.cross, h.sound.back h.on, axis, sp_tx]; rfl

lemma dτ : deriv (s.τ₀ m 0) 0 = (labels m.c.J m.c.v 0)⁻¹ :=
  (h.clock.1.pair.deriv h.tag_deriv).deriv

omit h in
lemma mid_succ : mid k d + 1 ≤ high k d := Nat.le_succ _

lemma rate : Strong (mid k d)
    (fun z ↦ deriv (s.τ m z.1) z.2) (fun z ↦ deriv (s.τ₀ m z.1) z.2) (0 : Dial × ℝ) :=
  (h.clock.2.forth.diff₂ mid_succ).clm (ContinuousLinearMap.apply ℝ ℝ 1)

lemma edge : Strong (high k d) (s.edge m) (s.edge₀ m) 0 :=
  (Strong.id.fst.pair h.clock.2.forth).to h.path (Prod.ext rfl h.clock.1.pair.backward)

lemma edge_eq : s.edge₀ m 0 = s.place m.t :=
  (congrArg (path₀ m 0) h.clock.1.pair.backward).trans h.cross

lemma edge_Y : s.Y₀ 0 (s.edge₀ m 0) = axis m.t := by rw [h.edge_eq, h.sound.back h.on]

lemma b : Rich (mid k d) (s.b m) 0 := by
  have hc := h.mark.src
  rw [← h.clock.1.pair.backward] at hc
  exact h.rate.rich.smul (((Strong.id.fst.pair h.clock.2.forth).pull hc).of_le mid_high)

lemma b_limit :
    Near (𝓝 ((labels m.c.J m.c.v 0)⁻¹ • up (Coeff.sendOut m.c.G m.c.q m.c.offset))) (s.b m 0) :=
  (h.rate.nears (.const 0) h.dτ).smul
    (h.mark.send (h.clock.2.forth.nears (.const _) h.clock.1.pair.backward))

lemma A_eq : symbol (s.g (s.edge₀ m 0)) = symbol m.c.G := by rw [h.edge_eq, h.mark.conf]
lemma J_eq : fderiv ℝ (s.X₀ 0) (s.Y₀ 0 (s.edge₀ m 0)) = m.c.J := by
  rw [h.edge_Y, h.mark.rx]; rfl

lemma S_eq : ((s.ink m).b₀ 0).S 0 = stretch (symbol m.c.G) m.c.J :=
  congrArg₂ stretch h.A_eq h.J_eq

lemma ink : (s.ink m).Good (mid k d) := by
  have hd := h.sound.duplex h.on
  have he := Strong.id.fst.pair h.edge
  have hY := he.to hd.2.forth (Prod.ext rfl h.edge_eq)
  constructor
  · have hJ := ((Strong.id.fst.pair hY).of_le mid_high).to (hd.1.forth.diff₂ mid_succ)
      (Prod.ext rfl h.edge_Y)
    have hA := he.to h.mark.principal (Prod.ext rfl h.edge_eq)
    exact ((hA.of_le mid_high).pair hJ).to (.analytic (cd_stretch h.mark.lit.reader))
      (Prod.ext h.A_eq h.J_eq)
  · exact ((hY.of_le mid_high).clm (spCLM 3)).clm (spCLM 2)
  · have hz : ((s.ink m).b₀ 0).o 0 = 0 := by
      change sp (sp (s.Y₀ 0 (s.edge₀ m 0))) = 0
      rw [h.edge_Y, axis, sp_tx, sp_zero]
    rw [Shear.run, Pi.zero_apply, hz, sp_zero, sub_self, map_zero, tx_zero_zero]
  · rw [h.S_eq]
    exact h.mark.lit.reader.stretch_inv

lemma mid_five : 5 ≤ mid k d := h.sound.high_k.trans k_mid

omit h in
lemma slice {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n : ℕ∞ω} {f : E × F → G} {x : E × F}
    (hf : ContDiffAt ℝ n f x) : ContDiffAt ℝ n (fun y ↦ f (x.1, y)) x.2 :=
  hf.comp (f := fun y ↦ (x.1, y)) _ (contDiffAt_const.prodMk contDiffAt_id)

lemma screen :
    DifferentiableAt ℝ (s.label (s.ink m)) (s.place m.t) ∧
    ∀ w, fderiv ℝ (s.label (s.ink m)) (s.place m.t) w =
      tx (labels m.c.J w 0) (m.c.screen w) :=
  Shear.path_deriv (a := (s.ink m).b₀ 0) h.clock.1.pair h.path_deriv h.cross h.leaf
    ((slice (h.ink.S.of_le h.mid_five).cd₀).differentiableAt (by simp)) rfl h.S_eq

lemma along : ∀ᶠ A in patches 0,
    (s.scene (s.place m.t) A).Along k d (s.L (s.ink m)) (s.label (s.ink m)) := by
  apply h.sound.along h.interior h.ink
  intro ξ hξ n
  rw [← h.mark.conf]
  apply h.mark.lit.reader.normed_pos (v := m.c.v) ξ hξ
  intro w
  unfold n
  rw [pair_grad h.screen.1, h.screen.2]
  rfl

lemma straight : Cloud (0 : Dial × ℝ) (fun z ↦
    let x := s.edge m z
    let l := fun y ↦ s.L (s.ink m) (z.1, y)
    l x = tx z.2 0 ∧ ∀ ξ : V 3,
      let n := grad (fun y ↦ ξ ⬝ᵥ l y) x
      bil (s.p (z.1, x)).a n n = sp ξ ⬝ᵥ sp ξ) := by
  intro z hz
  have ht := hz.fst.prodMk (h.clock.2.forth.nears hz h.clock.1.pair.backward)
  have hx := hz.fst.prodMk (h.edge.nears hz h.edge_eq)
  have hd := (h.sound.duplex h.on).2
  have hy := hz.fst.prodMk (hd.forth.nears hx (h.sound.back h.on))
  filter_upwards [h.clock.2.motion hz, h.path.cd ht, hd.motion hx,
    h.mark.actual_lit hy, h.ink.S.cd hz] with i hu hp hw hl hs
  intro x l
  let θ := z.1
  let r := s.τ m θ z.2
  let v := deriv (s.path θ) r
  let f := fun y ↦ sp (s.Y θ y)
  let a := (s.ink m).b θ
  refine ⟨Shear.path_run (a := a) (l := f) (p := s.path θ) hu.rev rfl, ?_⟩
  obtain ⟨G, _, he, hG⟩ := hl
  change (s.p (z.1, s.X z.1 (s.Y z.1 (s.edge m z)))).a = _ at he
  rw [hw.backward] at he
  have hp' : HasDerivAt (s.path θ) v r :=
    ((slice hp).differentiableAt (by decide)).hasDerivAt
  have he' : (s.p (z.1, x)).a = symbol G := he
  have hn := Shear.path_deriv (a := a) (l := f) (x := x) hu.rev hp' rfl hw.rev.label
    ((slice hs).differentiableAt (by decide)) rfl (A := symbol G) (by rw [← he']; rfl)
  intro ξ n
  rw [he']
  apply hG.normed (v := v)
  intro w
  exact (pair_grad hn.1 ξ w).trans (congrArg (ξ ⬝ᵥ ·) (hn.2 w))

lemma edge_box : Cloud (0 : Dial × ℝ) (fun z ↦
    let f := s.τ m z.1
    s.tag z.1 (f z.2) = z.2 ∧
      DifferentiableAt ℝ f z.2 ∧ 0 < deriv f z.2 ∧ f z.2 ∈ Icc (s.lo z.1) (s.hi z.1)) := by
  intro z hz
  have hu := h.clock.2.forth.nears hz h.clock.1.pair.backward
  have hp := (h.rate.nears hz h.dτ).mem (lt_mem_nhds (inv_pos.mpr h.mark.lit.rate))
  filter_upwards [h.clock.2.motion hz, hp, h.mark.inside (hz.fst.prodMk hu)] with i hw hp' hi
  exact ⟨hw.backward, hw.fd, hp', Ioo_subset_Icc_self hi⟩

lemma cover {I : Set ℝ} (hI : I ∈ 𝓝 (0 : ℝ)) :
    Cloud (0, s.place m.t) (fun z : Dial × V 4 ↦
      ∀ r ∈ Icc (s.lo z.1) (s.hi z.1), s.path z.1 r = z.2 → r ∈ s.τ m z.1 '' I) := by
  intro z hz
  refine ev_forall.mpr fun r ↦ ev_imp.mpr fun hr ↦ ev_imp.mpr fun he ↦ ?_
  have hn : Near (𝓝 m.t) r := by
    have hn := hz.snd.apply 0
    change Near (𝓝 (s.place m.t 0)) _ at hn
    rw [place_time] at hn
    refine hn.congr ?_
    filter_upwards [h.mark.time hz.fst, hr, he] with i a b c
    rw [← c, a _ b]
  have ht := hz.fst.prodMk hn
  have hi := h.clock.1.forth.nears ht h.clock.1.pair.forward
  exact ((h.clock.1.motion ht).and (hi.mem hI)).mono fun a ↦ ⟨_, a.2, a.1.backward⟩

lemma touch : ∃ I, IsOpen I ∧ 0 ∈ I ∧
    ∀ᶠ A in patches 0, (s.scene (s.place m.t) A).Touch k d
      (s.L (s.ink m)) (s.label (s.ink m)) I (s.edge m) (s.b m) := by
  obtain ⟨I, ⟨ho, h0⟩, he, hb, hs, hx⟩ := ((patches_center _).and
    (((h.edge.of_le (Nat.le_trans loss_mid mid_high)).rich.patches₂).and
    (((h.b.of_le loss_mid).patches₂).and (h.straight.patches₂.and h.edge_box.patches₂)))).exists
  obtain ⟨V, ⟨hv, hp⟩, hc⟩ :=
    ((patches_center _).and (h.cover (ho.mem_nhds h0)).patches₂).exists
  refine ⟨I, ho, h0, ?_⟩
  filter_upwards [h.sound.patches_good (Ico_subset_Icc_self h.on), he, hb, hs, hx, hc]
    with A hg he' hb' hs' hx' hc'
  have hz : s.label (s.ink m) (s.scene (s.place m.t) A).z = 0 :=
    h.sound.label_center h.on h.ink
  refine ⟨ho, by rw [hz]; exact h0, by rw [hz, sp_zero], he', hb', ?_, ?_⟩
  · exact ⟨V, hv, hp, hs'.mono fun hi _ hθ _ hy _ ↦ hi (_, _) ⟨hθ, hy⟩⟩
  refine ⟨V ∩ s.Ω, hv.inter hg.open_Ω, ⟨hp, hg.launch⟩, ?_⟩
  have heq := eqn_local hg (U := V ∩ s.Ω) inter_subset_right
  filter_upwards [heq, hx', hc'] with i hi hw hcov θ hθ f hf
  have hl : LeftInvOn (s.tag θ) (s.τ m θ) I :=
    fun r hr ↦ (hw (θ, r) ⟨hθ, hr⟩).1
  have hd : ∀ r ∈ I, HasDerivWithinAt (s.τ m θ) (deriv (s.τ m θ) r) I r :=
    fun r hr ↦ (hw (θ, r) ⟨hθ, hr⟩).2.1.hasDerivAt.hasDerivWithinAt
  have hsI : s.τ m θ '' I ⊆ Icc (s.lo θ) (s.hi θ) :=
    image_subset_iff.mpr fun r hr ↦ (hw (θ, r) ⟨hθ, hr⟩).2.2.2
  refine (hi θ hθ f hf).trans ?_
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc hsI]
  · rw [integral_image_eq_integral_abs_deriv_smul ho.measurableSet hd hl.injOn]
    refine setIntegral_congr_fun ho.measurableSet (fun r hr ↦ ?_)
    have hp' : 0 < deriv (s.τ m θ) r := (hw (θ, r) ⟨hθ, hr⟩).2.2.1
    rw [abs_of_pos hp', ← smul_dotProduct]
    rfl
  · rintro r ⟨hr, hn⟩
    have hv' : f (s.path θ r) = 0 := by
      by_contra hne
      exact hn (hcov (θ, _) ⟨hθ, (hf.supp (subset_tsupport f hne)).1⟩ r hr rfl)
    rw [hv', dotProduct_zero]

end Tuned

/-! ## Impact and detuning -/

def toComplex : V 3 →L[ℝ] ℂ := complex.comp (spCLM 2)

lemma toComplex_tx (y : ℝ) (z : V 2) : toComplex (tx y z) = complex z :=
  congrArg complex (sp_tx y z)

/-- Transverse coordinate after the shear, in the complex plane. -/
def impact : Hy (Dial × V 3 → ℂ) := fun z ↦ toComplex (((s.ink m).b z.1).run z.2)
def impact₀ (z : Dial × V 3) := toComplex (((s.ink m).b₀ z.1).run z.2)

private lemma separation {a : Shear} {Y : V 4 → V 4} {p : ℝ → V 4} {τ : ℝ → ℝ}
    {l : V 3} {r y : ℝ} {x : V 4}
    (hx : sp (Y x) = l) (ht : Unwind (fun t ↦ sp (Y (p t)) 0) τ r y)
    (ho : a.o y = sp (sp (Y (p (τ y))))) :
    toComplex (a.run l) = toComplex (a.run (sp (Y x)) - a.run (sp (Y (p r)))) := by
  have he := Shear.path_run (a := a) (l := fun x ↦ sp (Y x)) (p := p) ht ho
  rw [he, map_sub, toComplex_tx, map_zero, sub_zero, hx]

namespace Tuned

variable {s m} {k d : ℕ} (h : s.Tuned m k d)
include h

lemma little : Near (𝓝 0) m.ε := h.mark.small.mono nhdsWithin_le_nhds

lemma pos : Ev (0 < m.ε) := h.mark.small.mem self_mem_nhdsWithin

lemma impact : Strong 5 (s.impact m) (s.impact₀ m) 0 :=
  ((h.ink.of_le h.mid_five).run).clm toComplex

lemma detune : ∃ z : ℂ, z^4 = m.c.aim ∧
    Near (𝓝 z) (m.ε⁻¹ • s.impact m 0) := by
  obtain ⟨r, hr, a, ha, hv⟩ := h.mark.target
  have hc := (Near.const (0 : Dial)).prodMk hr
  have hl := h.sound.label_strong h.on h.ink
  have hf : Strong 5 (fun x ↦ s.L (s.ink m) (0, x)) (s.label (s.ink m)) (s.place m.t) :=
    ((Strong.const (.const (0 : Dial))).pair (Strong.id (x := s.place m.t))).post
      (hl.of_le h.mid_five)
  have hx : Near (𝓝 (s.place m.t)) (s.path 0 r) := h.path.nears hc h.cross
  have hn := hf.difference (by decide) h.little (h.pos.mono fun hi ↦ hi.ne') hx hv
  have hz := hn.map_nhds toComplex.continuous.continuousAt
  rw [h.screen.2, toComplex_tx] at hz
  refine ⟨_, ha, hz.congr ?_⟩
  have hy : Near (𝓝 (axis m.t)) (axis r) :=
    (hr.prodMk (.const 0)).map_nhds (txCLE 3).continuous.continuousAt
  filter_upwards [(h.sound.duplex h.on).1.motion ((Near.const _).prodMk hy),
    h.clock.1.motion hc] with i hu ht
  rw [map_smul]
  have hp : sp (s.Y 0 ((s.f 0).x (axis r))) = 0 :=
    (congrArg sp hu.backward).trans (sp_tx r _)
  exact congrArg (m.ε⁻¹ • ·) (separation (a := (s.ink m).b 0) (p := s.path 0) hp ht rfl).symm

omit h in
private lemma pair_diff
    {p : Dial × V 3 → ℂ} {L : Dial × V 4 → V 3}
    {X Y : Dial × V 3 → V 4} {A B : Dial × V 3 →L[ℝ] V 4} {x : V 4}
    (he : p =ᶠ[𝓝 0] (fun z ↦ toComplex (L (z.1, X z) - L (z.1, Y z))))
    (hx : X 0 = x) (hy : Y 0 = x)
    (ha : HasFDerivAt X A 0) (hb : HasFDerivAt Y B 0)
    (hd : DifferentiableAt ℝ L (0, x)) (u : Dial × V 3) :
    fderiv ℝ p 0 u = toComplex (fderiv ℝ (fun y ↦ L (0, y)) x (A u - B u)) := by
  let D := fderiv ℝ L (0, x)
  have hx' : HasFDerivAt L D (0, X 0) := by rw [hx]; exact hd.hasFDerivAt
  have hy' : HasFDerivAt L D (0, Y 0) := by rw [hy]; exact hd.hasFDerivAt
  have hf := (hx'.comp 0 (hasFDerivAt_fst.prodMk ha)).sub (hy'.comp 0 (hasFDerivAt_fst.prodMk hb))
  rw [((toComplex.hasFDerivAt.comp _ hf).congr_of_eventuallyEq he).fderiv]
  rw [fderiv_slice2 hd]
  change toComplex (D (u.1, A u) - D (u.1, B u)) = toComplex (D (0, A u - B u))
  rw [← map_sub, Prod.mk_sub_mk, sub_self]

lemma angular (w : Pair) :
    fderiv ℝ (s.impact₀ m) 0 (pure w) = complex (m.c.span w) := by
  let X := fun z : Dial × V 3 ↦ (s.f₀ 0).x (tx m.t z.2)
  let Y := fun z : Dial × V 3 ↦ path₀ m z.1 m.t
  let L := s.L₀ (s.ink m)
  have ha := (txCLE 3).hasFDerivAt.comp (0 : Dial × V 3)
    ((hasFDerivAt_const m.t _).prodMk hasFDerivAt_snd)
  have hb := (txCLE 3).hasFDerivAt.comp (0 : Dial × V 3)
    ((hasFDerivAt_const m.t _).prodMk (hasFDerivAt_fst.fst))
  have hw := (h.sound.duplex h.on).1
  have he : s.impact₀ m =ᶠ[𝓝 0] (fun z ↦ toComplex (L (z.1, X z) - L (z.1, Y z))) := by
    have h₁ := continuousAt_fst.prodMk_nhds ha.continuousAt
    have h₂ := (continuousAt_fst (p := (0 : Dial × V 3))).prodMk_nhds
      (tendsto_const_nhds (x := m.t))
    filter_upwards [h₁.eventually hw.motion₀, h₂.eventually h.clock.1.motion₀] with z hu ht
    have hx : sp (s.Y₀ z.1 (X z)) = z.2 := by
      unfold X
      rw [← h.mark.fixed z.1]
      exact (congrArg sp hu.backward).trans (sp_tx m.t z.2)
    exact separation (a := (s.ink m).b₀ z.1) (p := path₀ m z.1) hx ht rfl
  have hd := ((h.sound.label_strong h.on h.ink).of_le h.mid_five).cd₀.differentiableAt (by simp)
  rw [pair_diff he (show X 0 = s.place m.t from rfl) h.cross
    (hw.pair.fd.hasFDerivAt.comp (f := fun z : Dial × V 3 ↦ tx m.t z.2) 0 ha)
    (h.mark.diff.hasFDerivAt.comp (f := fun z : Dial × V 3 ↦ tx m.t z.1.1) 0 hb) hd]
  change toComplex (fderiv ℝ (s.label (s.ink m)) _ _) = _
  rw [h.screen.2, toComplex_tx, Stats.span, h.mark.rx, h.mark.txJ]
  rfl

lemma detune' : ∃ z : ℂ, z ≠ 0 ∧ z^4 = m.c.aim ∧
    Near (𝓝 z) (m.ε⁻¹ • s.impact m 0) := by
  obtain ⟨z, he, hn⟩ := h.detune
  exact ⟨z, fun hz ↦ h.mark.lit.aim_ne (by rw [← he, hz]; norm_num), he, hn⟩

lemma offset_bound : m.ε ≲ ‖sp (((s.ink m).b 0).run 0)‖ := by
  obtain ⟨z, hz, _, hn⟩ := h.detune'
  obtain ⟨c, hc, hcz⟩ := exists_between (norm_pos_iff.mpr hz)
  have hc' : 0 < ‖complex‖ + 1 := by positivity
  refine ⟨c⁻¹ * (‖complex‖ + 1), mul_pos (inv_pos.mpr hc) hc', ?_⟩
  filter_upwards [hn.norm.mem (lt_mem_nhds hcz), h.pos] with i hi hp
  change c < ‖_‖ at hi
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le, lt_inv_mul_iff₀ hp] at hi
  rw [abs_of_pos hp, abs_norm, mul_assoc, le_inv_mul_iff₀ hc, mul_comm c]
  exact hi.le.trans ((complex.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)))

lemma offset_ne : Ev (sp (((s.ink m).b 0).run 0) ≠ 0) := by
  obtain ⟨_, _, hb⟩ := h.offset_bound
  filter_upwards [hb, h.pos] with i hi hp
  intro he
  rw [he, norm_zero, abs_zero, mul_zero, abs_of_pos hp] at hi
  exact hp.not_ge hi

lemma ring {K : Hy (Dial × V 3 → ℝ)}
    (hb : Bell m.ε (s.impact m) K (m.c.spark / 6)) :
    Near (𝓝 (-m.c.spark)) (m.ε ^ 4 * quad (K ∘ pure)) := by
  obtain ⟨z, hz, he, hn⟩ := h.detune'
  have ha : ∏ j, fderiv ℝ (s.impact₀ m) 0 ((pure ∘ beams) j) = z ^ 4 := by
    simp only [Function.comp_apply, h.angular, he, Stats.aim]
  obtain ⟨hd, hv⟩ := Bell.law _ hb h.impact h.mark.small hz hn ha
  rw [show -6 * (m.c.spark / 6) = -m.c.spark by ring] at hv
  exact hv.congr (hd.mono fun hi ↦ by rw [quad_clm pure hi])

end Tuned

end Stage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal
