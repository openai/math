module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Tone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Jewel

/-!
# License over horizons and degrees

Decomposition of the panoramic perturbation into traversals.
It will be enough to construct the license.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
open P4 OpenPort Invariant _root_.CategoryTheory CategoryTheory BSD.Bound Depth P3.Vol Log

variable {I J : Type} {C : Context}

open Rope

abbrev FleetPlan (B : Basin) := ∀ (d : Port) (n : ℤ), Panorama B d n

variable {B : Basin} (p : FleetPlan B) (Y : Primary)

@[reducible] def FleetPlan.braid (d : Port) (n : ℤ) (i : Center n) : Braid B.toContext :=
  ⟨_,(p d n).valid i⟩

abbrev annual (d : I → Port) (n : I → ℤ) (i) :=
  (d i).T + |(n i : ℝ)|

def Season (d : I → Port) (n : I → ℤ) : Prop :=
  ∀ i, |(n i : ℝ)| ≤ (d i).T ^ 2

structure License (p : FleetPlan B) (Y : Primary) where
  A : Type
  [finite : Fintype A]
  m : A → Shades Y
  a (d : Port) (n : ℤ) (i j : Center n) (t : d.Tags) : ℝ
  b (d : Port) (n : ℤ) (i j : Center n) (t : d.Tags) : ℝ
  lower (d n i j t) : 0.08 * d.T ≤ a d n i j t
  upper (d n i j t) : b d n i j t ≤ 2 * d.T
  ray (d : Port) (y : Entry d.S Y) (n : ℤ) (i j : Center n) (t : d.Tags) :
    Prism Y m d (p.braid d n i) (p.braid d n j)
  whole (d y n i j) : ∑ t, (ray d y n i j t).coeff.port = (p d n).entry ⟨Y,y⟩ i j

  bright {K : Type} {d : K → Port} {n : K → ℤ} (h : Season d n)
    (i : ∀ k, Center (n k)) :
    Bright d (annual d n) (fun k => p.braid (d k) (n k) (i k))
  tone {K : Type} {d : K → Port} {n : K → ℤ} (h : Season d n)
    (y : ∀ k, Entry (d k).S Y) (i j : ∀ k, Center (n k)) (t : ∀ k, (d k).Tags) :
    Tone (fun k => (n k : ℝ))
      (fun k => a (d k) (n k) (i k) (j k) (t k))
      (fun k => b (d k) (n k) (i k) (j k) (t k))
      1 (fun k => ray (d k) (y k) (n k) (i k) (j k) (t k))

attribute [instance] License.finite

variable {p Y}

lemma License.beam (l : License p Y) (d y n i j) :
    ∑ t, (l.ray d y n i j t).beam = (p d n).inkEntry ⟨Y,y⟩ i j := by
  apply (InkCat.entU _).map_injective
  rw [Functor.map_sum]
  change (∑ t, (OpenPort.beam _).map ((l.ray d y n i j t).coeff.port)) =
    (OpenPort.beam _).map _
  rw [← Functor.map_sum,l.whole]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
