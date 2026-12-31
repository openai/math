module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Rays.Cov

/-!
# Box symmetries

We chose patch coordinates so that important reflections and shifts in
ADS qecho act by orthogonal maps (on frequencies as well as positions).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Rays

section

variable [Zoom] (L : K → K) (p : ℝ) (x : KESU)

/-- Part of the patch sensed in the `Saw` criterion. -/
def sensed : Set KESU :=
  {y | Adj L p x y ∧ (Rim L p x → χ y = χ x)}

/-- How a symmetry `g` acts at `x` on the patch, on covectors, and on views. -/
structure Match (g : KESU → KESU) (m : Patch → Patch) (c : Cov → Cov) (v : View → View) :
    Prop where
  width : Width L
  pos : 0 < p
  add (u w) : m (u + w) = m u + m w
  smul (t : K) (u) : m (t • u) = t • m u
  pair (u w) : pairZ (m u) (m w) = pairZ u w
  price_iff (q : ℝ) (u) : Price q (m u) ↔ Price q u
  bij : Function.Bijective m
  core_iff : Core L (g x) ↔ Core L x
  rim_iff : Rim L p (g x) ↔ Rim L p x
  chart_eq {u} : Price 0 u → chart L p (g x) (m u) = g (chart L p x u)
  mute_eq (u) : mute L p (g x) (m u) = m (mute L p x u)
  tan {ξ} : Tan x ξ → Tan (g x) (c ξ)
  pull_eq {ξ} : Tan x ξ → pull L p (g x) (c ξ) = m (pull L p x ξ)
  dual_eq (u) : dual L p (g x) (m u) = v (dual L p x u)

open Classical

def mirrorPatch (u : Patch) : Patch :=
  if Core L x then u
  else if Rim L p x then (-u.1, u.2)
  else
    let a := n x ⬝ᵥ u.2
    (a, u.2 + (u.1 - a) • n x)

def inversionPatch (L : K → K) (x : KESU) (u : Patch) : Patch :=
  (u.1, if Core L x then -u.2 else u.2 - (2 * (n x ⬝ᵥ u.2)) • n x)

namespace Match

variable {L p x}
variable {g : KESU → KESU} {m : Patch → Patch} {c : Cov → Cov} {v : View → View}
variable (h : Match L p x g m c v)
include h

def linear : Patch →ₗ[K] Patch where
  toFun := m
  map_add' := h.add
  map_smul' := h.smul

theorem price {u q} (hu : Price q u) : Price q (m u) := (h.price_iff ..).mpr hu

theorem trans {g' m' c' v'} (h' : Match L p (g x) g' m' c' v') :
    Match L p x (g' ∘ g) (m' ∘ m) (c' ∘ c) (v' ∘ v) where
  width := h.width
  pos := h.pos
  add u w := (congrArg m' (h.add u w)).trans (h'.add ..)
  smul t u := (congrArg m' (h.smul t u)).trans (h'.smul ..)
  pair u w := (h'.pair ..).trans (h.pair u w)
  price_iff q u := (h'.price_iff q _).trans (h.price_iff q u)
  bij := h'.bij.comp h.bij
  core_iff := h'.core_iff.trans h.core_iff
  rim_iff := h'.rim_iff.trans h.rim_iff
  chart_eq hu := (h'.chart_eq (h.price hu)).trans (congrArg g' (h.chart_eq hu))
  mute_eq u := (h'.mute_eq _).trans (congrArg m' (h.mute_eq u))
  tan hξ := h'.tan (h.tan hξ)
  pull_eq hξ := (h'.pull_eq (h.tan hξ)).trans (congrArg m' (h.pull_eq hξ))
  dual_eq u := (h'.dual_eq _).trans (congrArg v' (h.dual_eq u))

end Match
end

local macro "∀match " L:ident p:ident x:ident g:ident m:ident c:ident v:ident ", " e:term : term =>
  `(∀ [Zoom] {$L $p $x $g $m $c $v}, Match $L $p $x $g $m $c $v → $e)

class SymmTheory : Prop where
  match_mirror : ∀ [Zoom] {L p}, Width L → 0 < p →
    ∀ x, Match L p x KESU.mirror (mirrorPatch L p x) mirrorCov mirrorView

  match_inversion : ∀ [Zoom] {L p}, Width L → 0 < p →
    ∀ x, Match L p x KESU.inversion (inversionPatch L x) inversionCov inversionView

  match_shift : ∀ [Zoom] {L p t}, Width L → 0 < p → K.sin t = 0 →
    ∀ x, Match L p x (KESU.shift t) id id id

  wf_iff : ∀match L p x g m c v, ∀ {f}, LiftsOn f (patchSet L p (g x)) →
    ∀ ξ, WF (f ∘ g ∘ chart L p x) ξ ↔ WF (f ∘ chart L p (g x)) (m ξ)

  saw_iff : ∀match L p x g m c v, ∀ {f}, LiftsOn f (sensed L p (g x)) →
    ∀ ξ, Saw L p x (f ∘ g) ξ ↔ Saw L p (g x) f (m ξ)

  saw_congr : ∀ [Zoom] {L p}, Width L → 0 < p →
    ∀ {x f g}, Set.EqOn f g (sensed L p x) → ∀ ξ, Saw L p x f ξ ↔ Saw L p x g ξ

  saw_shift : ∀ [Zoom] {L p t}, Width L → 0 < p → K.sin t = 0 →
    ∀ x f ξ, Saw L p x (f ∘ KESU.shift t) ξ ↔ Saw L p (KESU.shift t x) f ξ

export SymmTheory (match_mirror match_inversion match_shift saw_congr saw_shift)

namespace Match

export SymmTheory (wf_iff saw_iff)

end Match

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box
