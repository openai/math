module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Incandescent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.GridGlow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Grant.Sailed.SailSky

/-!
# Defrosting observations of illuminated grants
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Filter Measurements Lantern Drawer
open scoped Topology

variable {U : UFrame ℕ} {p : Nat.Primes}
variable {E : Finset Nat.Primes} {s : ChainShelf} {x : Grant s} {a b c : ℝ}

namespace Grant

def defrost (x : Grant s) (p : Nat.Primes) (m h : ℝ) : Gleam p s :=
  fun j => j.w.mark j.k _ (x j.n j.ear.listener (j.m + m) h)

lemma defrost_zero (x : Grant s) (p : Nat.Primes) (h : ℝ) :
    x.defrost p 0 h = x.glimpse p h := by
  funext j; rw [defrost, add_zero]; rfl

namespace Illum
variable (g : Illum E U.f x a b) (hp : p ∈ E)
include g hp

lemma red (m : ℝ) :
    ∀ᶠ j in sky U p, x.defrost p m 0 j = Gleam.red p s m j := by
  obtain ⟨_,_,_,_,k⟩ := g
  filter_upwards [(sky_n U p).eventually k] with j kj
  rw [defrost,(kj j.ear.listener hp).zero]; rfl

variable {h h' : ℝ}

lemma snow (m m' : ℝ) (hh : 0 ≤ h) (hh' : 0 ≤ h') :
    ∀ᶠ j in sky U p, Snow (x.defrost p m h j) (x.defrost p m' h' j) := by
  obtain ⟨_,_,_,_,k⟩ := g
  filter_upwards [(sky_n U p).eventually k,sky_big U p m,sky_big U p m',sky_shines U p]
    with j kj hm hm' J
  exact J.snow ((kj j.ear.listener hp).white hm hh hm' hh')


variable (hc : Tendsto (fun n => inertia (s n)) U.f (𝓝 c))
include hc

lemma price (m m' : ℝ) (hh : 0 ≤ h) (hh' : 0 ≤ h') :
    Tendsto (fun j => dist (x.defrost p m h j) (x.defrost p m' h' j)^2)
      (sky U p) (𝓝 (warmth a b c (m - m') (h - h'))) := by
  obtain ⟨u,v,hu,hv,k⟩ := g
  have t : Tendsto (fun n => warmth (u n) (v n) (inertia (s n)) (m-m') (h-h')) U.f
      (𝓝 (warmth a b c (m-m') (h-h'))) :=
    ((hu.const_mul _).add ((hv.const_mul _).const_mul _)).add (hc.const_mul _)
  refine (t.comp (sky_n U p)).congr' ?_
  filter_upwards [(sky_n U p).eventually k,sky_big U p m,sky_big U p m',sky_shines U p]
    with j kj hm hm' J
  have kj := kj j.ear.listener hp
  have law := kj.law hm hh hm' hh'
  rw [add_sub_add_left_eq_sub] at law
  exact (J.scans.dist_sq (j.L.sensorRow (s j.n)) (kj.tame hm hh) (kj.tame hm' hh') law).symm

lemma affordable [VerticalSystem] (l : x.Listed) (m : ℝ) (hh : 0 ≤ h) :
    Affordable U (x.defrost p m h) := by
  have e := g.red hp 0
  rw [red_zero] at e
  constructor
  · filter_upwards [e,g.snow hp 0 m le_rfl hh] with j ej k
    rwa [ej] at k
  · refine ⟨warmth a b c (0-m) (0-h)+1,?_⟩
    filter_upwards [e,(g.price hp hc 0 m le_rfl hh).eventually
      (ge_mem_nhds (lt_add_one _))] with j ej k
    rwa [ej] at k
  · obtain ⟨z,rfl⟩ := l.named
    exact ⟨fun j n => z n p (j+m) h,.of_forall fun _ => rfl⟩

lemma amount (z : ℝ) (hh : 0 ≤ h) :
    Tendsto (fun j => dist (x.glimpse p h j) (Gleam.red p s z j)^2)
      (sky U p) (𝓝 (warmth a b c (-z) h)) := by
  have k := g.price hp hc 0 z hh le_rfl
  rw [defrost_zero, zero_sub, sub_zero] at k
  exact k.congr' ((g.red hp z).mono (fun _ ej => by rw [ej]))

end Illum
end Grant
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
