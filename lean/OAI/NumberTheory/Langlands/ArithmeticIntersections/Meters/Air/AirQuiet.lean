module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Air.AirTransmit
public import OAI.NumberTheory.Langlands.MovesBasic

/-!
# Locally constant across all prices
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace Air

open Real Set
open scoped NNReal
open Measurements Digit BLine Filter
open scoped Topology

variable {p : ℕ} [Fact p.Prime] {D : Type} [AddCommGroup D] {r : Range}
local notation "Gr" => Tilt p (Cp p)
variable {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}

variable (S V) in
def Analytic (x : Note p D Gr r) := ∀ i : DA p D, S.MRegOn V (fun z => x.row z i)

open Measurements.Reading
variable {N : Type} [Nontrivial N] [VerticalSystem] [TestAPI] [Finite D]

lemma quiet (x : Note p D Gr r) (hy : Analytic S V x) (h : V ⊆ S.region)
    {z} (hz : pt z ∈ V) :
    ∀ᶠ y in 𝓝 z, ∀ (c : LocalScene p N) a,
      c.test a 0 (x.wire y) (fun q => x.w.cut q.re) =
      c.test a 0 (x.wire z) (fun q => x.w.cut q.re) := by
  obtain ⟨B,hB⟩ := x.w.cut_upper
  obtain ⟨b,hb⟩ := exists_rat_gt (B / logP p)
  let M := DA p (ZMod (p^x.k))
  let k (z : Gr) (i : D) := x.row z (DA.ι p i)
  have g : ∀ᶠ y in 𝓝 z, ∀ i,
      inc p M (k y i - k z i) ∈ qshift b (std p M) :=
    eventually_all.mpr fun _ => (hy _).eventually_sub_mem_qshift h hz _
  filter_upwards [g] with y gy c a
  have balls (q : Plane) :
      (x.wire y).ball (x.w.cut q.re) = (x.wire z).ball (x.w.cut q.re) := by
    let C := Digit.shift (x.w.cut q.re) (std p M)
    have hi : qshift b (std p M) ≤ C :=
      qshift_le_shift ((hB _).trans ((div_le_iff₀ (logP_pos p)).mp hb.le))
    apply Submodule.ext; intro u
    let v (w : Gr) := inc p M (combine p (k w) u)
    change v y ∈ C ↔ v z ∈ C
    have hd : v y - v z ∈ C := by
      let _ := Fintype.ofFinite D
      unfold v
      rw [← map_sub,combine_apply,combine_apply,finsum_eq_sum_of_fintype,
        finsum_eq_sum_of_fintype, ← Finset.sum_sub_distrib,map_sum]
      exact C.sum_mem fun i _ => by
        rw [← smul_sub,map_smul]; exact C.smul_mem _ (hi (gy i))
    constructor
    · intro hx; simpa using C.sub_mem hx hd
    · intro hx; simpa using C.add_mem hd hx
  have ok v : (x.wire v).Valid := Digit.Row.valid_reading _
  apply eq_of_forall_ge_iff; intro s
  rw [← State.pull_id (c.test _ _ (x.wire y) _),
    ← State.pull_id (c.test _ _ (x.wire z) _),
    c.test_le_iff (ok y) x.w.cut_depth, c.test_le_iff (ok z) x.w.cut_depth]
  simp only [Spectrum.Accepts,Spectrum.le_profile _ (ok _),balls]

lemma packet_quiet (xs : List (Note p D Gr r)) (hy : ∀ x ∈ xs, Analytic S V x)
    (h : V ⊆ S.region) {z} (hz : pt z ∈ V) :
    ∀ᶠ y in 𝓝 z, ∀ (c : LocalScene p N) a,
      c.packet a 0 (packet xs y) = c.packet a 0 (packet xs z) := by
  filter_upwards [(eventually_all_finite xs.finite_toSet).mpr
    (fun x hx => quiet (N := N) x (hy x hx) h hz)] with y ky c a
  rw [← air, ← air, cutRows, cutRows]
  congr 1
  exact iSup_congr fun x => iSup_congr fun hx => ky x hx c a

end Air
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
