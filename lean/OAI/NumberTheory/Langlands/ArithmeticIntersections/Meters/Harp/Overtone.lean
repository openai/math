module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Harp.Ballad

/-!
# Reading the charge of an old chart
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Filter
open scoped Ac PF.PrimeCentral Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {p : Nat.Primes} {N : Type}
open Patchwork

namespace Harp

variable [Full B.R] {D : Type} (h : Harp B p N)
variable (L : LabelCat B.R.Bs (Shelf D)) [L.Law]
variable {A A' : Row B.R.Bs}

def staff (r : Strings p A) : (h.film L).charts (L.inclR.row A) :=
  (h.stand L).frame (h.string L r)

lemma staff_zero (A : Row B.R.Bs) :
    h.staff L (song (silent p A)) = (h.film L).charts.origin _ := by
  unfold staff
  change (h.stand L).frame (h.lyre L (silent p A)) = _
  rw [h.lyre_silent, Stand.frame]
  split <;> rfl

variable {h} {r t : Strings p A} {c d : Chord p A}
variable [Nontrivial N] [LMS.RevalueAPI.{0}] [BFSingAPI (B.prime p).Tors]

namespace Ballad

open Geometry.Langlands Probability.Langlands

variable (cal : h.Harmonious)
include cal

lemma strip (hr : h.Ballad c r) :
    (h.staff L r).strip = h.string L r :=
  congrArg Film.Chart.strip ((h.stand L).frame_exact (hr.admissible L cal))

lemma tune (hr : h.Ballad c r) (ht : h.Ballad d t) {J} (hJ : 0 < J) :
    Tendsto (fun s => thermalZ (h.tune c d s) J) haze.f
      (𝓝 ((h.film L).price.Q (h.staff L r) (h.staff L t) J)) := by
  obtain ⟨z,hz,tz,e⟩ := hr.law L cal ht hJ
  have g : (h.film L).price.Q (h.staff L r) (h.staff L t) J = z := by
    change (expAt J ((h.staff L r).strip.val (aid _) (h.staff L t).strip J)).toReal / A.dim = z
    have p := mul_pos A.dim_pos hz
    rw [hr.strip L cal, ht.strip L cal, e, expAt.coe, mul_div_cancel_left₀ _ hJ.ne',
      Real.exp_log p, ENNReal.toReal_ofReal p.le, mul_div_cancel_left₀ _ A.dim_ne_zero]
  rwa [g]

variable (k : (h.film L).price.Recovery)

lemma limits (hr : h.Ballad c r) (ht : h.Ballad d t) :
    Tendsto (fun s => rk ((h.sample s).pt (c s).x) - rk ((h.sample s).pt (d s).x))
      haze.f (𝓝 (rk (k.map (h.staff L r)) - rk (k.map (h.staff L t)))) ∧
    Tendsto (fun s => dist ((h.sample s).pt (c s).x) ((h.sample s).pt (d s).x) ^ 2)
      haze.f (𝓝 (dist (k.map (h.staff L r)) (k.map (h.staff L t)) ^ 2)) := by
  obtain ⟨_,b⟩ := hr.sound.boxed ht.sound
  obtain ⟨u,v⟩ := Expand.frame (k.expansion _ _) haze _ b (fun _ => hr.tune L cal ht)
  constructor
  · exact u.congr (fun s => integral_displacement ..)
  · apply v.congr
    intro s
    rw [dist_comm, BTMetric.dist_eq_d₂]
    exact integral_sq_displacement ..

lemma rank (hr : h.Ballad c r) :
    Tendsto (fun s => rk ((h.sample s).pt (c s).x)) haze.f
      (𝓝 (rk (k.map (h.staff L r)))) := by
  have u := (hr.limits L cal k (h.ballad_silent _)).1
  rw [staff_zero, k.map_origin] at u
  simpa [silent, Crate.origin] using u

end Ballad

lemma Tight.price {m n : ℝ} (hc : h.Tight m c) (hd : h.Tight n d)
    (cal : h.Harmonious) {J} (hJ : 0 < J) :
    (h.film L).price.Q (h.staff L (song c)) (h.staff L (song d)) J ≤
      Real.exp ((m+n)/J) :=
  le_of_tendsto ((Sound.song ⟨_,hc⟩).tune L cal (Sound.song ⟨_,hd⟩) hJ)
    ((hc.boxed hd).mono fun _ hs => (hs.heat hJ).2)

lemma Tight.mild {m} (hc : h.Tight m c) (cal : h.Harmonious) :
    (h.film L).price.Mild (fun J => Real.exp (m/J)) (h.strum L c) := by
  intro J hJ
  rw [← h.staff_zero]
  constructor
  · simpa only [add_zero] using! hc.price L (h.tight_silent _) cal hJ
  · simpa only [zero_add] using! (h.tight_silent _).price L hc cal hJ

end Harp
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
