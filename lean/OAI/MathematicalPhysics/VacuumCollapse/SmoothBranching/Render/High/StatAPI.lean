module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High.Patch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.HighMacroAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.CapAPI

/-!
# Linearized parametrix with corrected commutator criterion

Internal API of the C-method solver, for use in the statistical construction.
Cf. V.D11. The error estimate is given in a mixed gauge, suitable for
both a priori bounds and contraction, with the prescription working at all
requested levels simultaneously.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Micro Cyl Chart Set
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix
open scoped ModuleShortcut

/-- Arrays of torus fields in Fourier representation. -/
abbrev Tiles := ℤ → Wave

/-- Synthesis to physical representation (real part). -/
def realize : Wave →ₗ[ℝ] Tensor where
  toFun u x i := (vsynth u x i).re
  map_add' u v := by
    funext x i
    simp
  map_smul' a u := by
    funext x i
    simp

theorem realize_apply (u : Wave) (x : V 4) (i : Pol) :
    realize u x i = (vsynth u x i).re := rfl

/-- Lift with the indicated factor. -/
def lay (χ : V 4 → ℝ) : Tiles →ₗ[ℝ] Tensor :=
  patchSum χ ∘ₗ realize.compLeft ℤ

theorem lay_apply (χ : V 4 → ℝ) (u : Tiles) :
    lay χ u = patchSum χ (fun j => realize (u j)) := rfl

theorem loops_lay {χ : V 4 → ℝ} (h : Mask χ) {p : ℕ} {u : Tiles}
    (hu : Function.Periodic u (p : ℤ)) : Loops p (lay χ u) :=
  (loops_field _).mpr (echo_patchSum h.annular (fun j => congrArg realize (hu j)))

/-- Injection for the high part. -/
def inject : Tensor × Tensor →ₗ[ℝ] Ctrl where
  toFun v := ((v.1, 0), v.2, 0)
  map_add' := by simp
  map_smul' := by simp

theorem inject_apply (v : Tensor × Tensor) :
    inject v = ((v.1, 0), v.2, 0) := rfl

/-- A parametrix kit for any patch changes passing the finite criterion. -/
structure Kit where
  cfg : Config
  pipe : VField →ₗ[ℝ] Tensor
  low : Data → Force →ₗ[ℝ] Ctrl
  z : Data → (ℤ → Change) → Force →ₗ[ℝ] Tiles
  /-- Smallness threshold. -/
  τ : ℝ
  /-- Cost constant. -/
  C : ℝ

namespace Kit

variable (K : Kit) (d : Data) (Δ : ℤ → Change)

/-- Full output. -/
def full : Force →ₗ[ℝ] Ctrl :=
  K.low d + inject ∘ₗ (lay (γ K.cfg.w) ∘ₗ K.z d Δ).prod (K.pipe ∘ₗ LinearMap.snd ..)

theorem full_apply (f : Force) :
    K.full d Δ f = K.low d f +
      inject (lay (γ K.cfg.w) (K.z d Δ f), K.pipe f.2) := rfl

/-- Image of the output tiles under the modified operator. -/
def lz (f : Force) : Tiles :=
  fun j => (page d 0 j).L K.cfg (Δ j) (K.z d Δ f j)

/-- Error (with change in the operator subtracted). -/
def errWith (K : Kit) (op : Data → Ctrl → Force) (d : Data) (Δ : ℤ → Change)
    (f : Force) : Force :=
  f - op d (K.full d Δ f) -
    (lay (ret K.cfg.w) (fun j => (Δ j).1 (K.z d Δ f j)), 0)

abbrev err := K.errWith linOp d Δ

/-- Pass the criterion at all requested levels. -/
def Pass (m : ℕ) (S : Finset ℝ) : Prop :=
  ∀ j : ℤ, ∀ s ∈ S, Check (page d 0 j) K.cfg m s K.τ (Δ j)

end Kit

/-- Sobolev gauge on arrays. -/
def tilesH (s : ℝ) : Gauge Tiles :=
  Gauge.pi fun _ => wg (vsob s)

theorem tilesH_ball {s r : ℝ} {u : Tiles} :
    tilesH s u r ↔ ∀ j, Ball (vsob s) (u j) r := ⟨And.right, fun h => ⟨(h 0).nonneg, h⟩⟩

theorem tilesH_valid {s : ℝ} : (tilesH s).Valid :=
  Gauge.pi_valid fun _ => wg_valid _

/-- Laws at requested levels `S` and regularity index `m` for the commutator
criterion. `l` controls desired smoothness of auxiliary outputs.
Include level 20 among `S` to allow regular physical interpretation even when
estimating in a lower norm. We measure errors with an extra small parameter
`δ` in the high slot of the gauge. One can specialize to a nonperiodic
single datum (`p = 0` switches off periodicity), and also vary
the operator (e.g., conjugated by a weight); the changes in the
patch operators and the commutator criterion are still measured with
respect to the original page. -/
structure KitLawWith (op : Data → Ctrl → Force) (c : Mode) (p k : ℕ)
    (K : Set Data) (S : Finset ℝ)
    (l m : ℕ) (ε : ℝ) (Q : Kit) : Prop where
  valid : Q.cfg.Valid
  pos : 0 < Q.τ
  budget : 0 < Q.C
  pipe : Cap.Pipe c.α Q.pipe
  loops_low {n : ℕ} (hn : p ∣ n) {d : Data} (hd : Loops n d) {f : Force} (hf : Loops n f) :
    Loops n (Q.low d f)
  loops_z {n : ℕ} (hn : p ∣ n) {d : Data} (hd : Loops n d) {Δ : ℤ → Change}
    (hΔ : Function.Periodic Δ (n : ℤ)) {f : Force} (hf : Loops n f) :
    Function.Periodic (Q.z d Δ f) (n : ℤ)
  real (d Δ f j) : vflipConj (Q.z d Δ f j) = Q.z d Δ f j
  support {d : Data} (hd : d ∈ K) {Δ} (hp : Q.Pass d Δ m S)
    {f : Force} (hf : (forceH c 20).mem f) (j : ℤ)
    {x : V 4} (hx : η Q.cfg.w (wrap x) = 0) :
    realize (Q.z d Δ f j) x = 0
  bound_low {d : Data} (hd : d ∈ K) {s} (hs : s ∈ S)
    {f : Force} {r} (hf : forceH c s f r) :
    ctrlC c l (Q.low d f) (Q.C * r)
  bound {d : Data} (hd : d ∈ K) {Δ} (hp : Q.Pass d Δ m S)
    {s} (hs : s ∈ S) {f : Force} (hm : (forceH c 20).mem f)
    {r} (hf : forceH c s f r) :
    tilesH (s+1) (Q.z d Δ f) (Q.C * r) ∧
    tilesH s (Q.lz d Δ f) (Q.C * r) ∧
    ctrlH c l s (Q.full d Δ f) (Q.C * r)
  contract {d : Data} (hd : d ∈ K) {Δ} (hp : Q.Pass d Δ m S)
    {a s δ : ℝ} (ha : a ∈ S) (hs : s ∈ S)
    (ha' : a ≤ baseLevel) (hs' : (baseLevel : ℝ) ≤ s)
    (hδ : δ ∈ Ioc 0 Q.τ)
    {f : Force} {r} (hf : forceMix c δ a s f r) :
    forceMix c δ a s (Q.errWith op d Δ f) (ε * r)
  lip_low {d d' : Data} (hd : d ∈ K) (hd' : d' ∈ K)
    {s} (hs : s ∈ S)
    {h} (hdiff : dataC c (3000+k) (d - d') h)
    {f : Force} {r} (hf : forceH c s f r) :
    ctrlC c l (Q.low d f - Q.low d' f) (Q.C * h * r)
  lip {d d' : Data} (hd : d ∈ K) (hd' : d' ∈ K)
    {Δ Δ'} (hp : Q.Pass d Δ m S) (hp' : Q.Pass d' Δ' m S)
    {s} (hs : s ∈ S)
    {h} (hdiff : dataC c (3000+k) (d - d') h)
    (hΔ : ∀ j, Small s h (Δ j - Δ' j))
    {f : Force} (hm : (forceH c 20).mem f) {r} (hf : forceH c (s+1) f r) :
    tilesH (s+1) (Q.z d Δ f - Q.z d' Δ' f) (Q.C * h * r) ∧
    tilesH s (Q.lz d Δ f - Q.lz d' Δ' f) (Q.C * h * r) ∧
    ctrlH c l s (Q.full d Δ f - Q.full d' Δ' f) (Q.C * h * r)
  lip_err {d : Data} (hd : d ∈ K)
    {Δ Δ'} (hp : Q.Pass d Δ m S) (hp' : Q.Pass d Δ' m S)
    {s} (hs : s ∈ S) {h}
    (hΔ : ∀ j, Small s h (Δ j - Δ' j))
    {f : Force} (hm : (forceH c 20).mem f) {r} (hf : forceH c (s+1) f r) :
    forceH c s (Q.errWith op d Δ f - Q.errWith op d Δ' f) (Q.C * h * r)

abbrev KitLaw := KitLawWith linOp

class StatAPI : Prop where
  parametrix {c : Mode} {p k : ℕ} {K : Set Data}
    (hs : Setup c p k K) (hc : (dataC c (3000+k)).Compact K)
    (st : Stencil 4)
    (S : Finset ℝ) (hS : ∀ s ∈ S, s ∈ Icc (1/2 : ℝ) (k : ℝ)) (h20 : (20 : ℝ) ∈ S)
    (l m : ℕ) (hm : 1000000 ≤ m) (hk : m ≤ k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : Kit, Q.cfg.stencil = st ∧ KitLaw c p k K S l m ε Q

theorem KitLawWith.loops {op : Data → Ctrl → Force}
    {c : Mode} {p k : ℕ} {K : Set Data} {S : Finset ℝ} {l m : ℕ} {ε : ℝ} {Q : Kit}
    (h : KitLawWith op c p k K S l m ε Q)
    {n : ℕ} (hn : p ∣ n) {d : Data} (hd : Loops n d) {Δ : ℤ → Change}
    (hΔ : Function.Periodic Δ (n : ℤ)) {f : Force} (hf : Loops n f) :
    Loops n (Q.full d Δ f) := by
  rw [Q.full_apply]
  refine (h.loops_low hn hd hf).add (.prod (.prod ?_ .zero) (.prod ?_ .zero))
  · exact loops_lay (mask_γ _) (h.loops_z hn hd hΔ hf)
  · rw [Loops, ← h.pipe.scroll_eq, hf.snd.eq]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High
