module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Change
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.GentleDefs

/-!
# Nonconjugacy

API for `Geometry.Lens`, transversality of initial and terminal verticals.
Includes the quantitative short-segment result in weak comparison
(visible-paper B3.6).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar

set_option autoImplicit false

open Set Filter
open Geometry (Lens)
open scoped Matrix Topology

/-- Secant velocity, including at zero elapsed time. -/
def secVel (g : Met) (s : ℝ) (e : Phase) (t : ℝ) : V 3 :=
  if s = t then vel (g (tx s e.1)) e.2
  else (t - s)⁻¹ • ((ray g s e t).1 - e.1)

/-- Existence and nonconjugacy for all directions, and uniqueness,
from complete sky through a specified event. -/
structure AllLens (g : Met) (s : ℝ) (x : V 3) (t : ℝ) : Prop where
  lives {p} : p ≠ 0 → Lives g s (x, p) t
  lens {p} : p ≠ 0 → Lens g s (x, p) t
  uniq {p q} : p ≠ 0 → q ≠ 0 →
    (ray g s (x, p) t).1 = (ray g s (x, q) t).1 → normed (x, p) = normed (x, q)

class LensAPI : Prop where
  lens_rev {g : Met} {s t : ℝ} {e : Phase} (h : Lives g s e t) :
      Lens g t (ray g s e t) s ↔ Lens g s e t

  lens_rescale {g : Met} {s t : ℝ} {e : Phase} (h : Lives g s e t)
      {r : ℝ} (hr : 0 < r) :
      Lens g s (rescale r e) t ↔ Lens g s e t

  lens_fderiv_iff {g : Met} {s t : ℝ} {e : Phase} (h : Lives g s e t) :
      Lens g s e t ↔ ∀ v, e.2 ⬝ᵥ v = 0 →
        fderiv ℝ (fun p => (ray g s (e.1, p) t).1) e.2 v = 0 → v = 0

  lens_radial_iff {g : Met} {s t : ℝ} {e : Phase} (h : Lives g s e t) :
      Lens g s e t ↔ ∀ v, (phaseD (ray g) s e t (0, v)).1 = 0 → ∃ r : ℝ, v = r • e.2

  lens_surj_iff {g : Met} {s t : ℝ} {e : Phase} (h : Lives g s e t) :
      Lens g s e t ↔ ∀ y, (ray g s e t).2 ⬝ᵥ y = 0 →
        ∃ v, (phaseD (ray g) s e t (0, v)).1 = y

  eventually_lens {g : Met} {s t : ℝ} {e : Phase} (h : Lives g s e t)
      (hl : Lens g s e t) :
      ∀ᶠ y in 𝓝 (s, e, t), Lens g y.1 y.2.1 y.2.2

  lens_ne {g : Met} {s t : ℝ} {e : Phase} (h : Lives g s e t)
      (hl : Lens g s e t) :
      s ≠ t

  lens_punctured {g : Met} {s t : ℝ} {e : Phase} (h : Lives g s e t) :
      ∀ᶠ u in 𝓝[≠] t, Lens g s e u

  lens_map_iff {C : Change} {g h : Met} {U : Set (V 4)} {s t : ℝ} {e : Phase}
      (ht : Through g U s e t) (ha : ∀ z ∈ U, C.At g h z) :
      Lens h (C.time (tx s e.1)) (C.phase g s e) (C.time (tx t (ray g s e t).1)) ↔
        Lens g s e t

  vertical {ι : Type} {l : Filter ι} {gi : ι → Met} {ci : ι → Corr}
      {g : Met} {U : Set (V 4)} (hw : Weak l gi ci g U)
      {s t : ℝ} {e : Phase} (ht : Through g U s e t)
      {si ti : ι → ℝ} (hs : Tendsto si l (𝓝 s)) (ht' : Tendsto ti l (𝓝 t))
      {xi : ι → V 3} (hx : Tendsto xi l (𝓝 e.1)) :
      TendsCAt 1 l (fun i p => (ray (gi i) (si i) (xi i, p) (ti i)).1)
        (fun p => (ray g s (e.1, p) t).1) e.2

  secant {ι : Type} {l : Filter ι} {gi : ι → Met} {ci : ι → Corr}
      {g : Met} {U : Set (V 4)} (hw : Weak l gi ci g U)
      {s t : ℝ} {e : Phase} (ht : Through g U s e t)
      {si ti : ι → ℝ} (hs : Tendsto si l (𝓝 s)) (ht' : Tendsto ti l (𝓝 t))
      {xi : ι → V 3} (hx : Tendsto xi l (𝓝 e.1)) :
      TendsCAt 1 l (fun i p => secVel (gi i) (si i) (xi i, p) (ti i))
        (fun p => secVel g s (e.1, p) t) e.2

  lens {ι : Type} {l : Filter ι} {gi : ι → Met} {ci : ι → Corr}
      {g : Met} {U : Set (V 4)} (hw : Weak l gi ci g U)
      {s t : ℝ} {e : Phase} (ht : Through g U s e t)
      {si ti : ι → ℝ} (hs : Tendsto si l (𝓝 s)) (ht' : Tendsto ti l (𝓝 t))
      {ei : ι → Phase} (he : Tendsto ei l (𝓝 e))
      (hl : Lens g s e t ∨ s = t) :
      ∀ᶠ i in l, si i ≠ ti i → Lens (gi i) (si i) (ei i) (ti i)

  lens_unique {ι : Type} {l : Filter ι} {gi : ι → Met} {ci : ι → Corr}
      {g : Met} {U : Set (V 4)} (hw : Weak l gi ci g U)
      {s t : ℝ} {e : Phase} (ht : Through g U s e t) (hl : Lens g s e t)
      {si ti : ι → ℝ} {ei ei' : ι → Phase}
      (hs : Tendsto si l (𝓝 s)) (ht' : Tendsto ti l (𝓝 t))
      (he : Tendsto ei l (𝓝 e)) (he' : Tendsto ei' l (𝓝 e)) :
      ∀ᶠ i in l, (ei i).1 = (ei' i).1 →
        (ray (gi i) (si i) (ei i) (ti i)).1 = (ray (gi i) (si i) (ei' i) (ti i)).1 →
        normed (ei i) = normed (ei' i)

  allLens {ι : Type} {l : Filter ι} {gi : ι → Met} {ci : ι → Corr}
      {g : Met} {U : Set (V 4)} (hw : Weak l gi ci g U)
      {s : ℝ} {x : V 3} (hx : tx s x ∈ U) :
      ∀ᶠ y in l ×ˢ 𝓝 (s, x, s),
        y.2.1 ≠ y.2.2.2 → AllLens (gi y.1) y.2.1 y.2.2.1 y.2.2.2

  allLens_short {g : Met} {s : ℝ} {x : V 3} (hx : Regular g (tx s x)) :
      ∀ᶠ y in 𝓝 (s, x, s), y.1 ≠ y.2.2 → AllLens g y.1 y.2.1 y.2.2

namespace Lives
export LensAPI (lens_rev lens_rescale lens_fderiv_iff lens_radial_iff lens_surj_iff
  eventually_lens lens_ne lens_punctured)
end Lives

namespace Through
export LensAPI (lens_map_iff)
end Through

namespace Weak
export LensAPI (vertical secant lens lens_unique allLens)
end Weak

namespace Regular
export LensAPI (allLens_short)
end Regular

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar
