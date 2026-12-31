module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.ReceiptSoft

/-!
# Against a tent at a physical drawer
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog] {stockN : Counts} [StackBook stockN]

open Measurements Filter Lantern Arith
open scoped _root_.Topology

variable [VerticalSystem] [TestAPI] [Pricing]

open Drawer Epoch

lemma swell_curve (l : Listener) (x : Reading) (σ : Rise) {m t} (hm : 0 ≤ m) (ht : 0 ≤ t) :
    l.r.Curve (fun _ => 1)
      (l.r.physical l.e x Crest.sharp.σ m t) (l.r.physical l.e x (Crest.tent σ).σ m t)
      (t^2 * deficit σ x.a x.b) := by
  have g := (x.beam .sharp (fun s => (l.e s).ang _)).soft_error l.r σ rfl (Beam.ok_mode hm ht)
  rw [← Beam.sound_eq, ← Beam.sound_eq] at g
  rw [← one_mul (t^2 * _)]
  exact g

namespace Drum

variable {o : OrdFrame} (d : Drum o)
variable (K : ℕ → Type) [∀ n, Finite (K n)]

lemma swell (x : Reading) (σ : Rise) (n) (l : Listener) {m t} (hm : 0 ≤ m) (ht : 0 ≤ t) :
    l.r.Curve norming (d.shotPhys K x .sharp n l m t) (d.shotPhys K x (.tent σ) n l m t)
      (d.weight n * Nat.card (K n) * (t^2 * deficit σ x.a x.b)) := by
  unfold shotPhys
  let c := Nat.card (d.I n) * (Nat.card (K n) * (t^2 * deficit σ x.a x.b))
  rw [show d.weight n * _ * _ = ∑ᶠ i, ((d.phys n).spool i).rate * (fun _ : Drawer n.factorial => c) i by
    rw [phys_sum,spool_rate (d.nonneg n),weight]; dsimp only [c]; ring]
  exact Curve.belt _ _ fun _ => ((swell_curve l x σ hm ht).echo (K n)).echo (d.I n)

lemma sky_swell [ReadingGlow] {a}
    (h : Tendsto (fun n => Nat.card (K n) / o.R n) o.U.f (𝓝 a))
    (x : Reading) (σ : Rise) (p : Nat.Primes) {t} (ht : 0 ≤ t) :
    Tendsto (fun j => dist ((d.shotPhys K x .sharp).glimpse p t j)
      ((d.shotPhys K x (.tent σ)).glimpse p t j)^2) (sky o.U p)
      (𝓝 (t^2 * (d.rate * a * deficit σ x.a x.b))) := by
  obtain ⟨_,_,_,_,u⟩ := d.illum_phys K h x .sharp {p}
  obtain ⟨_,_,_,_,v⟩ := d.illum_phys K h x (.tent σ) {p}
  rw [mul_left_comm]
  refine (((d.spread h).mul_const _).comp (sky_n o.U p)).congr' ?_
  filter_upwards [sky_shines o.U p, (sky_n o.U p).eventually u, (sky_n o.U p).eventually v]
    with j hj uj vj
  have hm : (0 : ℝ) ≤ j.m := by positivity
  have hp : p ∈ ({p} : Finset _) := by simp
  exact (hj.scans.dist_sq (j.L.sensorRow _) ((uj j.ear.listener hp).tame hm ht)
    ((vj j.ear.listener hp).tame hm ht) (d.swell K x σ _ j.ear.listener hm ht)).symm

end Drum
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
