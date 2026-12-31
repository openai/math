module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.PreserveBasics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.VIJointTipEscape
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalCanonicalFull
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Fan.Expands
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalEmission

/-!
# Visible conclusions, and preservation under changing black data

See VI §21.
In particular (`Visible`) we record:

* a `Signal` collar valid on a large future portion of spacetime;
* separation and causal properties for this null attachment on
  *full* spacetime; comparison with competitors there;
* timelike and null falling emitters, with precise conclusions on
  their incomplete futures and on messages from them reaching
  every generator, uniformly approaching the last cut;
* horizon completeness and Cauchy section area results.

The visible future is preserved in the sense of `Match`.
`Preserve.Payload` suffices to provide the visible conclusions in
both the original and altered spacetimes, with this matching.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching
open Set Filter Topology SmoothBranching.Lor
open scoped ContDiff

open SmoothBranching.Cau.Plus Physical

structure Account (X : Mission) where
  N : Mfd 4
  sky : Attachment X.M N
  /-- Starts of intervals; launch parameter strictly inside. -/
  start : Bool → ℝ
  launch : Bool → ℝ
  γ : Bool → ℝ → Tangent X.M

namespace Account

variable {X Y : Mission} (a : Account X)

/-- Visibility in full spacetime. -/
def vis := a.sky.visibleFrom X.g X.U

def eh := frontier a.vis ∩ X.U

/-- Closed black region (non-visible, includes EH). -/
def black := X.U \ a.vis

/-- Exhibited visible future, including EH. -/
def exhibit := closure a.vis ∩ X.after

def emit (d : Bool) (t : ℝ) := (a.γ d t).base

def tail (d : Bool) := map (a.emit d) (𝓝[<] (0 : ℝ))

structure Visible : Prop where
  signal : ∃ R, Tail X.g X.U R ∧ a.sky.Signal X.g R
  separated : a.sky.Separated X.U
  polished : Polished a.sky.toCollar
  round : a.sky.scale = fun _ => 1
  total : a.sky.Total X.g X.U
  cut : ∃ l, Creased l ∧ ∀ θ, a.sky.last θ = l θ
  /-- After the slice, all causal arrivals are described in this collar. -/
  sends {x p} : x ∈ X.after → p ∈ a.sky.dom →
    (a.sky.toCollarPoint X.g X.U x (a.sky.e p) ↔ a.sky.sends x p)

  emission : Emission X.g X.U a.start a.γ
  launches (d) : a.launch d ∈ Ioo (a.start d) 0 ∧ a.emit d (a.launch d) ∈ X.slice
  escape (d) : X.g.ConEscape X.U (a.tail d)
  exposes (d) : ∀ t ∈ Ico (a.launch d) 0,
    a.emit d t ∈ X.after ∩ a.vis ∧ ∀ θ, ∃ u, a.sky.first (a.emit d t) θ u
  light (x θ u) : a.sky.first x θ u → a.sky.light x (u, θ)
  /-- Arrivals eventually beyond any compact cut — in particular
  beyond last minus any tolerance, uniformly in angle. -/
  approach (d) : ∀ K ⊆ a.sky.dom, IsCompact K →
    ∀ᶠ t in 𝓝[<] (0 : ℝ), ∀ p ∈ K, ∀ u, a.sky.sends (a.emit d t) (u, p.2) → p.1 < u

  open_vis : IsOpen a.vis
  past : X.g.PastSet X.U a.vis
  generators : Generators X.g X.U a.eh
  compact : IsCompact (X.σ ⁻¹' a.black)
  frontier : frontier (X.σ ⁻¹' a.black) ⊆ X.σ ⁻¹' a.eh
  cofinal : Area.Cofinal X.g X.U
  finite : Area.MiddleUpper X.g X.U a.eh
  grows : Area.MiddleLower X.g X.U a.eh

/-- K black and missing all data shadows of the exhibited future. -/
def Room (K : Set (V 3)) : Prop :=
  a.exhibit ⊆ X.domain Kᶜ ∧ K ⊆ X.σ ⁻¹' a.black

/-- Identification of visible futures.

An isometry of open neighborhoods covers the exhibits on both
sides, respecting visibility, EH, emissions and marking. The
attachments are literally identified: the second sky uses
the first with interior map composed with f.
Thus also same arrivals (and rays) from exhibited visible events.
-/
def Match (b : Account Y) : Prop :=
  ∃ E f g, IsOpen E ∧ X.Links Y E f g ∧
    a.exhibit ⊆ X.domain E ∧ b.exhibit ⊆ Y.domain E ∧
    f '' (a.vis ∩ X.after) = b.vis ∩ Y.after ∧
    f '' (a.eh ∩ X.after) = b.eh ∩ Y.after ∧
    (MapsTo a.sky.map a.sky.P (X.domain E) ∧
      ∃ e : b.N = a.N, (e ▸ b.sky : Attachment Y.M a.N) =
        { a.sky with map := f ∘ a.sky.map }) ∧
    b.launch = a.launch ∧
    ∀ d, ∀ t ∈ Ico (a.launch d) 0, tangentMap X.M Y.M f (a.γ d t) = b.γ d t

lemma Visible.uniform {a : Account X} (h : a.Visible) :
    ∃ l, Creased l ∧ (∀ θ, a.sky.last θ = l θ) ∧
      ∀ d, ∀ ε > 0, ∀ᶠ t in 𝓝[<] (0 : ℝ), ∀ θ u,
        a.sky.first (a.emit d t) θ u → l θ - ε < u ∧ u < l θ := by
  obtain ⟨l, c, e⟩ := h.cut
  have hl : Continuous l := by
    refine continuous_iff_continuousAt.mpr fun x => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    obtain ⟨C, k⟩ := c.1 x
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually k) ?_
    have p := ((sph 2).chart x).continuousAt ((sph 2).mem x)
    simpa only [sub_self, norm_zero, mul_zero] using!
      ((p.tendsto.sub_const ((sph 2).chart x x)).norm.const_mul C)
  have m θ u : (u, θ) ∈ a.sky.dom ↔ u < l θ := by
    change _ < a.sky.last θ ↔ _
    rw [e, WithTop.coe_lt_coe]
  refine ⟨l, c, e, fun d ε pos => ?_⟩
  have s := h.approach d (range (fun θ => (l θ - ε, θ)))
    (range_subset_iff.mpr fun _ => (m _ _).mpr (sub_lt_self _ pos))
    (isCompact_range ((hl.sub continuous_const).prodMk continuous_id))
  exact s.mono fun t ht θ u f =>
    ⟨ht _ (mem_range_self θ) u f.1, (m _ _).mp f.1.1⟩

end Account

namespace Preserve

/-- Spacelike complement in a spacetime. -/
def exterior (X : Region) (K : Set X.M) : Set X.M :=
  X.U \ (X.g.past X.U K ∪ X.g.future X.U K)

/-- Certificate on the original spacetime.

`D` is an open black region where a compact change of data is safe
even for protecting auxiliary cut neighborhoods, and for the
non-accumulation conclusions at the tip. The original spacetime
itself acts as the interior of the collar, i.e., the identification
uses ambient coordinates directly.

Crucially no choice of Cauchy slice is needed here. -/
structure Certificate (X : Region) (D : Set X.M)
    (a : Attachment X.M X.M) (A W : Set X.M)
    (s : Bool → ℝ) (γ : Bool → ℝ → Tangent X.M) : Prop where
  id_map : a.map = id
  interior : a.P = X.U
  equal : EqOn a.g.cone X.g.cone X.U
  polished : Polished a.toCollar
  frame : a.toBondi.Frame a.toCollar
  round : a.scale = fun _ => 1
  cut : ∃ l, Creased l ∧ ∀ θ, a.last θ = l θ
  gh : a.h.GH a.D

  generators : Generators X.g X.U a.hor
  expands : Fan.Expands X.g X.U a.hor
  /-- Capture: all black points causally related to a compactum. -/
  capture : ∃ K ⊆ X.U, IsCompact K ∧ exterior X K ⊆ a.seen
  shield : a.Shield X.g X.U
  extra : a.Extra X.U A W

  open_D : IsOpen D
  dark : D ⊆ X.U \ a.seen
  protected_face : ∀ y ∈ a.scri ∪ ((A \ W) ∩ closure a.seen), ∀ K ⊆ D, IsCompact K →
    exterior X K ∈ 𝓝[X.U] y

  emission : Emission X.g X.U s γ
  access (d θ) : ∃ᶠ t in 𝓝[<] (0 : ℝ), ∃ u, a.sends (γ d t).base (u, θ)
  escape (d) : ∀ K ⊆ D, IsCompact K →
    X.g.ConEscape (exterior X K) (map (fun t => (γ d t).base) (𝓝[<] (0 : ℝ)))

def Payload (X : Region) (D : Set X.M) : Prop :=
  ∃ a A W s γ, Certificate X D a A W s γ

class API : Prop where
  expose {X : Mission} {D a A W s γ} :
    X.Valid → Certificate X.toRegion D a A W s γ →
    ∃ b : Account X, b.Visible ∧ b.vis = a.seen
  resolve {X : Mission} {D : Set X.M} {K B : Set (V 3)} :
    X.Valid → Payload X.toRegion D → MapsTo X.σ K D →
    B ⊆ K → IsCompact B → IsConnected Bᶜ →
    ∃ a : Account X, a.Visible ∧ a.Room K ∧
      ∀ {Y : Mission}, Y.Valid → EqOn X.data Y.data Bᶜ →
        ∃ b : Account Y, b.Visible ∧ b.Room K ∧ a.Match b

end Preserve

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint
