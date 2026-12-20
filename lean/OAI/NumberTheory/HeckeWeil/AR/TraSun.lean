module

public import OAI.NumberTheory.HeckeWeil.AR.Tra

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Filter OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped Topology unitInterval
namespace Tra

section
variable {X Y : Type*} [Cone X] [Cat Y]

/-- The fee along D, t ≥ 0. -/
def fee (R : X → Y) (d x : X) (t : ℝ) : ℝ :=
  charge R x (R (dil t d)) - t * pair x d

/-- Finite-fee condition. -/
def Lit (R : X → Y) (d x : X) : Prop :=
  ∃ C, ∀ t : ℝ, 0 ≤ t → fee R d x t ≤ C

/-- Correction term: limiting fee on lit directions. -/
def corr (R : X → Y) (d x : X) : ℝ :=
  limUnder atTop (fee R d x)

variable {R : X → Y} (hR : IsSolar R) (d : X)

/-- Graph extended to the closure of the projected and translated lit locus. -/
def sunGraph : Set (Tra (rad d) × Tra (hR.dir d)) :=
  closure {p | ∃ x s, Lit R d x ∧
    slide (proj (rad d) x) s = p.1 ∧
    slide (point (hR.dir d) (fun t => flow (hR.dir x) (R (dil t d)) 1)) s = p.2}

/-- Transverse solar map. Outside the closed projected-translated locus, zero. -/
def sun (a : Tra (rad d)) : Tra (hR.dir d) := by
  classical
  exact if h : ∃ b, (a, b) ∈ sunGraph hR d then h.choose else 0

end

/-- Geometry of the longitudinal slides (glides). -/
class LongitudeTheory {X : Type*} [Cat X] (D : Tits X) : Prop where
  longitude_lim {p : ℝ → X} {a : Tra D} (hp : Lim p a) :
    Tendsto (fun t => rayPair D (p t) - t * size (D 1) ^ 2) atTop (𝓝 (longitude a))
  longitude_proj (x : X) : longitude (proj D x) = rayPair D x
  longitude_slide (a : Tra D) (s : ℝ) :
    longitude (slide a s) = longitude a + s * size (D 1) ^ 2
  dist_sq_slide (a b : Tra D) (s : ℝ) :
    dist (slide a s) b ^ 2 =
      dist a b ^ 2 + 2 * s * (longitude a - longitude b) + s ^ 2 * size (D 1) ^ 2
  pair_slide (a b : Tra D) (s : ℝ) :
    pair (slide a s) b = pair a b + s * longitude b

export LongitudeTheory (longitude_lim longitude_proj longitude_slide dist_sq_slide pair_slide)

/-- Solar structure at the transverse space: when the lit points are dense,
the map `sun` between the corresponding transverse spaces is itself solar,
with charge rebasing formula on lit directions. -/
class SunTheory (X Y : Type*) [Cone X] [Cat Y] : Prop where
  gain_le {R : X → Y} (hR : IsSolar R) (d x : X) (y : Y) {s : ℝ} (hs : 0 ≤ s) :
      s * pair x d ≤ charge R x (flow (hR.dir d) y s) - charge R x y
  fee_nonneg {R : X → Y} (hR : IsSolar R) (d x : X) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fee R d x s
  fee_mono {R : X → Y} (hR : IsSolar R) (d x : X) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
      fee R d x s ≤ fee R d x t
  lit_dil {R : X → Y} (hR : IsSolar R) {d x : X} (hx : Lit R d x) (r : ℝ) : Lit R d (dil r x)
  lit_zero {R : X → Y} (hR : IsSolar R) (d : X) : Lit R d 0
  lit_self {R : X → Y} (hR : IsSolar R) (d : X) : Lit R d d
  tendsto_fee {R : X → Y} (hR : IsSolar R) {d x : X} (hx : Lit R d x) :
      Tendsto (fee R d x) atTop (𝓝 (corr R d x))
  corr_nonneg {R : X → Y} (hR : IsSolar R) {d x : X} (hx : Lit R d x) : 0 ≤ corr R d x
  lim_sun {R : X → Y} (hR : IsSolar R) {d x : X} (hx : Lit R d x) {s : ℝ} (hs : 0 ≤ s) :
      Lim (fun t => flow (hR.dir x) (R (dil t d)) s)
        (sun hR d (dil s (proj (rad d) x)))
  tendsto_charge {R : X → Y} (hR : IsSolar R) {d x : X} (hx : Lit R d x)
      {z : ℝ → Y} {b : Tra (hR.dir d)} (hz : Lim z b) :
      Tendsto (fun t => charge R x (z t) - t * pair x d)
        atTop (𝓝 (charge (sun hR d) (proj (rad d) x) b + corr R d x))
  isSolar_sun {R : X → Y} (hR : IsSolar R) {d : X}
      (hd : Dense {x | Lit R d x}) : IsSolar (sun hR d)
  lim_sun_dense {R : X → Y} (hR : IsSolar R) {d : X}
      (hd : Dense {x | Lit R d x}) (x : X) {s : ℝ} (hs : 0 ≤ s) :
      Lim (fun t => flow (hR.dir x) (R (dil t d)) s)
        (sun hR d (dil s (proj (rad d) x)))
  sun_slide {R : X → Y} (hR : IsSolar R) {d : X}
      (hd : Dense {x | Lit R d x}) (a : Tra (rad d)) (s : ℝ) :
      sun hR d (slide a s) = slide (sun hR d a) s
  longitude_sun {R : X → Y} (hR : IsSolar R) {d : X}
      (hd : Dense {x | Lit R d x}) (a : Tra (rad d)) :
      longitude (sun hR d a) = longitude a
  charge_sun_slide {R : X → Y} (hR : IsSolar R) {d : X}
      (hd : Dense {x | Lit R d x}) (a : Tra (rad d)) (s : ℝ) (b : Tra (hR.dir d)) :
      charge (sun hR d) (slide a s) b = charge (sun hR d) a b + s * longitude b
  charge_sun_slide_right {R : X → Y} (hR : IsSolar R) {d : X}
      (hd : Dense {x | Lit R d x}) (a : Tra (rad d)) (b : Tra (hR.dir d)) (s : ℝ) :
      charge (sun hR d) a (slide b s) = charge (sun hR d) a b + s * longitude a

export SunTheory (gain_le fee_nonneg fee_mono lit_dil lit_zero lit_self
  tendsto_fee corr_nonneg lim_sun tendsto_charge isSolar_sun lim_sun_dense
  sun_slide longitude_sun charge_sun_slide charge_sun_slide_right)

end Tra

open Tra

universe v

class TransverseAPI : Prop where
  longitude {X : Type v} [Cat X] (D : Tits X) : LongitudeTheory D
  solar (X Y : Type v) [Cone X] [Cat Y] : SunTheory X Y
  axialSolar_sun {X Y : Type v} [AxialCone X] [Axial Y] {R : X → Y}
      (hR : AxialSolar R) {d : X} (hd : Dense {x | Lit R d x}) :
    AxialSolar (sun hR.toIsSolar d)
  slide_eq_cadd {X : Type v} [Cone X] {D : Tits X} (a : Tra D) (s : ℝ) :
    slide a s = cadd a (slide 0 s)
  tendsto_pair_tra {X : Type v} [Cone X] {d : X} {p : ℝ → X} {a : Tra (rad d)}
      (hp : Lim p a) (x : X) :
    Tendsto (fun t => pair x (p t) - t * pair x d) atTop (𝓝 (pair (proj (rad d) x) a))

attribute [instance] TransverseAPI.longitude TransverseAPI.solar

namespace Tra
export TransverseAPI (axialSolar_sun slide_eq_cadd tendsto_pair_tra)
end Tra

end OAI.NumberTheory.HeckeWeil.AR
