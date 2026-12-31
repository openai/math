module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Loom.BoltWidth

/-!
# Loom: the price observed on ordinary fixed layouts
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


namespace Loom

variable {rawFog : UFrame ℕ} [RawFree rawFog]
open Arith Measurements Filter Patchwork _root_.MeasureTheory Conservatory
open scoped Ac PF.PrimeCentral _root_.Topology Classical

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] [Full B.R]
variable {D : Type}
variable {c : Conservatory B} {p : Nat.Primes} {L : LabelCat B.R.Bs (Shelf D)} [L.Law]
variable {A A' : Row L.cat}

abbrev Platform := ℕ → Finset ℝ

def Floats (m : Platform) : Prop :=
  ∀ᶠ s in haze.f, ∀ x ∈ m s, |x| ≤ reach s

lemma Floats.fixed (m : Finset ℝ) : Floats (fun _ => m) := by
  obtain ⟨t,ht⟩ := ((m.finite_toSet).image (fun x => |x|)).bddAbove
  exact ((reach_top.mono_left haze_free).eventually (eventually_ge_atTop t)).mono
    (fun s hs x hx => (ht (Set.mem_image_of_mem _ hx)).trans hs)

namespace Bolt

variable {K J : Type} [Finite K] [Finite J]

def sew (x : Bolt c p L A K) (m : Platform) : Frock c p L A :=
  fun s => (x s).showpiece (c.ceiling s) ((m s).image (rail c))

variable [VerticalSystem] [TestAPI]
variable {x : Bolt c p L A K} {y : Bolt c p L A' J} {a : c.Cloud p L A} {b : c.Cloud p L A'}

lemma Used.equidress (hx : x.Used a) {m} (hm : Floats m)
    (hv : ∀ i : c.Sky p, ((c.harp i).film L).Lawful) :
    Equidress a.patch (x.sew m) := by
  refine ⟨Nat.card K, fun i => ?_⟩
  filter_upwards [a.covers i, hx.fits, hm, (hv i).valid, (a.chart i).good (hv i)]
    with s eq hf hc hs hg
  rw [← hx.raw]
  refine hf.bind ?_ ?_ hs ?_


  · exact (c.harp i).r.fence_center _
  · intro t ht
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ht
    exact rail_stitchable c p s (hc z hz)
  · rw [hx.raw,eq]
    exact hg

theorem layout (hx : x.Used a) (hy : y.Used b)
    (hv : ∀ i : c.Sky p, ((c.harp i).film L).Lawful)
    {m n} (hm : Floats m) (hn : Floats n) (f : Mor A.obj A'.obj) {t} (ht : 0 < t) :
    haze.ObsLim (price (x.sew m) f (y.sew n) t) (a.val f b t) :=
  obs a b hv (hx.equidress hm hv) (hy.equidress hn hv) f ht

end Bolt
end Loom
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
