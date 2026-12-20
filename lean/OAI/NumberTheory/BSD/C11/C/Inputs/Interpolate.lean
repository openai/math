module

public import OAI.NumberTheory.BSD.C11.C.Curve.Setup
public import OAI.NumberTheory.BSD.C11.C.Axis.API
import OAI.NumberTheory.BSD.C11.C.Surf.Fabric

/-!
# Interpolation assembly
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C11.Weave

open AG AuxGeom ShaFiniteness Stage Finset Filter
open scoped AuxFast

namespace Setup

variable {C : Stage} {W : C.Obj} {ℓ : Type} (s : Setup C W ℓ)

def family (t : basePt) (w : letterDir) (n : ℕ) :=
  s.paths t w (standard n)

def rows (y : Tors) := s.family ![0,y] ![1,0]
def cols (x : Tors) := s.family ![x,0] ![0,1]

variable [C.Strict] [Finite ℓ] [Geometry] [GaugeAPI]

lemma families {w} (hw : Prim w) :
    ∀ᶠ B in atTop, ∀ t, Axis.AxisCodes s.k B (s.family t w) := by
  obtain ⟨n,hn⟩ := eventually_atTop.1
    ((tendsto_natCast_atTop_atTop (R := ℤ)).eventually (s.eventually_high w))
  filter_upwards [eventually_ge_atTop n] with B hB t
  have ready (m) (hm : B ≤ m) {I : Finset Tors} (hI : #I = m) :=
    s.ready_paths t hw (deg_standard m) (hn m (hB.trans hm)) (I := I) (by rw [hI])
  refine ⟨?_, fun hm I hi => (ready _ hm hi).fill, ?_⟩
  · intro m hm
    obtain ⟨I,hI⟩ := Infinite.exists_subset_card_eq Tors m
    exact (ready m hm hI).admissible
  · intro m hm d f hf x hx
    exact s.paths_mul (deg_standard m) (hn m (hB.trans hm))
      (deg_standard (m+d)) (hn _ ((hB.trans hm).trans (Nat.le_add_right m d)))
      (by simpa [standard, add_smul] using hf) hx

lemma axis_square :
    ∀ᶠ B in atTop, Axis.Square s.k B s.rows s.cols := by
  filter_upwards [eventually_gt_atTop 0, s.families prim_hor, s.families prim_ver,
    eventually_testable s.T s.symm] with B hB hor ver ht
  refine ⟨hB, fun _ => hor _, fun _ => ver _, ?_⟩
  intro I J hI hJ f
  obtain ⟨z,v,h⟩ := s.fabric I J (fun l => ht l _ hI _ hJ)
    (fun t => f ⟨_, (mem_rect.mp t.property).1⟩ ⟨_, (mem_rect.mp t.property).2⟩)
  change s.AllLines z #I #J at h
  exact ⟨fun x y => z ![x,y], h.hor, h.ver, fun i j =>
    v ⟨![i,j], mem_rect.mpr ⟨i.property,j.property⟩⟩⟩

lemma result [Axis.Reconstruction] : ∃ G, s.AxisResult G := by
  obtain ⟨B,hB⟩ := s.axis_square.exists
  obtain ⟨G,hg,h⟩ := Axis.Reconstruction.reconstruct hB
  exact ⟨G,
    hg,
    fun a hs hc => h.acts a
      (fun _ _ _ _ => s.stable_paths hs hc)
      (fun _ _ _ _ => s.stable_paths hs hc),
    (eventually_ge_atTop B).mono fun m hm y => (h.hor y m hm).le,
    (eventually_ge_atTop B).mono fun n hn x => (h.ver x n hn).le⟩

end Setup

public theorem interpolate [GaugeAPI] [Geometry] [Axis.Reconstruction] : Interpolate where
  letter := by
    intro C₀ strict₀ W₀ C _ W ℓ _ G₀ k k₀ u g T e initial good diag stable symm mean mean_det projects
    let s : Setup C W ℓ := { C₀, strict₀, W₀, k, k₀, u, G₀, g, T, e,
                               initial, good, diag, stable, symm, mean, mean_det, projects }
    obtain ⟨G,h⟩ := s.result
    exact ⟨G,h.letter⟩

end OAI.NumberTheory.BSD.C11.Weave
