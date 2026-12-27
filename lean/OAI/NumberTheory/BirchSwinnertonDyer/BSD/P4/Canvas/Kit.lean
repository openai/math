module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Stock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Dip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canvas.Atlas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Raw

/-!
# From arithmetic palettes to matrix packets

A palette supplies ready raw quivers for every placement. It suffices
to produce *one* raw over AQ; then clip to vertices and restrict
support as needed. Strong tests over the smaller support ring required.

Here the palette input is abstract to keep dependencies light.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Canvas

open Rect SharedCat Env

variable {B : Basin} {p : Cfg} {M : Type} {C : Context}

abbrev districtRing (A : C.District) : Subring C.R.AQ := C.supply.R A.s

abbrev regionMat (A : C.AxisRegion) :
    Log.RawOver A.ring ⥤ MatP A.ring :=
  Log.RawOver.restrict _ ⋙ Log.Raw.toMatP _

/-- For a given placement, which clipped quivers are valid over
the support of the given region. -/
structure Fits (D : Backdrop C) (A : C.AxisRegion) (u : Set ℝ) : Prop where
  live : D.live ⊆ A.axes
  axes : u ⊆ A.axes

def Flat (D : Backdrop C) (u : Set ℝ) : Prop :=
  ∃ k : ℝ, 0 < k ∧ ∀ x ∈ u, D.factor x = k

structure Palette (B : Basin) (p : Cfg) (M : Type) where
  ink {D : Backdrop B.toContext} (h : D.Standard) : Inks p M (Log.Raw B.R.AQ)
  rate (D : Backdrop B.toContext) : Rate p
  over {D : Backdrop B.toContext} (h : D.Standard) {A u} (f : Fits D A u) :
    (ink h).OverOn (onAxes u) A.ring
  ready {D : Backdrop B.toContext} (h : D.Standard) {A u} (f : Fits D A u) :
    Ready ((over h f).within.post (regionMat A ⋙ free _)) (rate D) u
  uniform {D : Backdrop B.toContext} (h : D.Standard) {A u} (f : Fits D A u) (g : Flat D u) :
    Ready ((over h f).within.post (regionMat A ⋙ free _)) (rate (.nominal _)) u

lemma fits_region (A : C.AxisRegion) : Fits (.nominal C) A A.axes where
  live := by simp
  axes := Set.Subset.refl _

lemma fits_nominal (A : C.District) : Fits (.nominal C) (C.areaRegion A) (C.area A) :=
  fits_region _

section

variable {R : Type*} [Ring R] {s t : Subring R}
    {X : Inks p M (Log.Raw R)} {u v : Set ℝ}

@[instance_reducible]
def boarded (h : X.OverOn (onAxes u) s) :=
  h.within.post (Log.RawOver.restrict s ⋙ Log.Raw.toMatP _)

lemma boarded_enlarge (h : X.OverOn (onAxes u) s) (e : s ≤ t) :
    boarded (h.enlarge e) = (boarded h).post (MatP.prolong (Subring.inclusion e)) := rfl

variable (h : X.OverOn (onAxes u) s) (k : X.OverOn (onAxes v) t)
  (e : s ≤ t) (d : u ⊆ v)

lemma onAxes_w (d : u ⊆ v) (i : Ink p M) : onAxes u i → onAxes v i := (·.trans d)

def stair (d : u ⊆ v) :
    boarded k ⟶ (boarded h).post (MatP.prolong (Subring.inclusion e)) :=
  (k.narrow (onAxes_w d) (onAxes_down _)).post _

lemma stair_clear : Clear u (stair h k e d) :=
  Clear.post (s := u) (f := k.narrow (onAxes_w d) (onAxes_down _))
    (fun _ hi => k.narrow_iso (onAxes_w d) _ _ hi) _

end

namespace Palette

variable (T : Palette B p M)
    {D : Backdrop B.toContext} (h : D.Standard) {A A' : B.toContext.AxisRegion} {u v : Set ℝ}

/-- Canvas at a placement, clipped to u and supported on a fixed region. -/
@[instance_reducible]
def panel (f : Fits D A u) : Panel p M u A.ring where
  ink := boarded (T.over h f)
  sound := ⟨_, T.ready h f⟩

lemma panel_ready (f : Fits D A u) (g : Flat D u) :
    Ready ((T.panel h f).ink.post (free _)) (T.rate (.nominal _)) u :=
  T.uniform h f g

lemma onto (f : Fits D A u) (g : Fits D A v) (e : v ⊆ u) :
    ∃ a : (T.panel h f).ink ⟶ (T.panel h g).ink, Clear v a := by
  let w : ∀ i : Ink p M, onAxes v i → onAxes u i := fun _ h => h.trans e
  refine ⟨((T.over h f).narrow w (onAxes_down _)).post (regionMat A), ?_⟩
  exact Clear.post (s := v) (f := (T.over h f).narrow w (onAxes_down _))
    (fun _ hi => (T.over h f).narrow_iso w _ _ hi) (regionMat A)

local notation "B₀" => Backdrop.nominal_standard_basin B

@[instance_reducible]
def gate (A : B.toContext.AxisRegion) : Door p M A.axes A.ring where
  panel := T.panel B₀ (fits_region A)
  infinite := A.inf

/-- Restriction of support and axes. -/
def regionHinge (e : A.axes ⊆ A'.axes) :
    (T.gate A).Hinge (T.gate A') (Subring.inclusion (Context.AxisRegion.ring_mono e)) where
  le := e
  edge := stair (T.over B₀ (fits_region A)) (T.over B₀ (fits_region A')) (Context.AxisRegion.ring_mono e) e
  clear := stair_clear _ _ _ _

abbrev door (A : B.toContext.District) :
    Door p M (B.toContext.area A) (districtRing A) :=
  T.gate (B.toContext.areaRegion A)

abbrev overGate (A : B.toContext.District) := T.over B₀ (fits_nominal A)

@[instance_reducible]
def atlas : Atlas p M B.toContext.area B.toContext.supply where
  door := T.door
  hinge e := T.regionHinge (B.toContext.area_mono e)

abbrev system [Finite M] := T.atlas.system

end Palette
end BSD.P4.Canvas

end OAI.NumberTheory.BirchSwinnertonDyer
