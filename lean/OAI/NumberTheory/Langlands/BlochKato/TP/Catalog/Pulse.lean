module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Knot
import OAI.NumberTheory.Langlands.BlochKato.TP.Shoal

/-!
# Sharpness on pulses, via knots

A pulse guard relation is one of an entire family of guards between two
chains, sharing prior. Put the chains on knots. Then on high band the
family means inclusion in a triangle, namely the joint shape of the
two knots. This one inclusion transports to pulse. The triangle gives
all the split bounds, even the endpoints, by cone continuity.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Catalog

open scoped NNReal
open Pad
variable {P D R : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P] [CommRing R]
variable [AddCommMonoid D] [Module ℝ≥0 D]

variable {B : Budget R (Cost P)} {E : Point} [Module E.R R]
  [B.Resonates E] [B.FiniteLength E] [IsReduced R] [RadAPI]

variable {A : Chart P} {w : Widths}
variable {c : Catalog D P} (hc : c.Triangular) (hw : c.width = A.width)
variable (hx : Excellent A w B E)
variable (G : Type) [AddCommGroup G] [Finite G]
variable {i : Bool ↪ ℕ} {s : Cost P} {p : Bool → P}
variable {d : D}

include hc hx

theorem seam_sync (x y : ℕ) (hd : c.Good d) (a : Cost P) :
    B.Sync E (c.seam (B.ray .high) x y d a) (c.seam (B.pulse G) x y d a) := by
  have h := hx.radial.sync_shape G (hc.sound hx.radial x y hd) a 1
  rwa [(hc.woven hx.radial).cone_one _ _ hd,
    hc.seam_pulse hx.radial hx.shimmers _ _ hd, Real.toNNReal_one, one_smul] at h

theorem z_sync (i : Bool ↪ ℕ) (s : Cost P) (hd : c.Good d) (p : Bool → P) :
    B.Sync E (c.z (fun q => B.ray .high (s + seat i q)) d p)
      (c.z (fun q => B.pulse G (s + seat i q)) d p) := by
  rw [z_seat, z_seat]
  exact seam_sync hc hx G _ _ hd _

include hw

private theorem guard_pulse {L M N : Fee D P} {r f : ℝ}
    (h : c.Seated (B.ray .high) E.dime i s f)
    (hL : r < c.width (p false)) (hR : r < c.width (p true))
    (hg : c.PulseGuard L M N r) :
    let z := c.z (fun q => B.pulse G (s + seat i q))
    bid z p N ≤ bid z p L ⊔ bid z p M := by
  obtain ⟨O, U, V, α, β, ho, hu, hv, hn, hab, rfl, rfl, g⟩ := hg
  obtain ⟨X, a, x, u⟩ := knot hc hw hx G i s p ho hu
  obtain ⟨Y, b, y, v⟩ := knot hc hw hx G i s p ho hv
  dsimp only
  have k := hx.radial.sync_shape G (a.joint hx.radial b) (s + seat i p) (1, 1)
  rw [a.joint_cone b.toRegular (a.zip b), a.joint_pulse hx.radial b hx.shimmers] at k
  have m := z_sync hc hx G i s hn.1 (p-N.2)
  refine le_trans (m.le k (Sharp.bid_le_tri h hc ho hu hv hn g hL hR ?_ x y)) ?_
  · exact fun _ _ e => a.cone_mono le_rfl le_rfl ⟨le_rfl, e⟩
  · rw [← u, ← v]
    exact (a.coast_pulse G (.last 1) _).split
      (b.coast_pulse G (.last 1) _) (by exact_mod_cast hab.le)

theorem seated_pulse {f : ℝ} (h : c.Seated (B.ray .high) E.dime i s f) :
    c.pulse.Seated (B.pulse G) E.dime i s (Label.factor G * f) := by
  suffices c.pulse.Sharp (fun q => B.pulse G (s + seat i q))
      (c.z (fun q => B.pulse G (s + seat i q))) E.dime (Label.factor G * f) by exact this
  constructor
  · intro d p q hd hle
    exact ((hx.radial.sync G _).inf (z_sync hc hx G i s hd q)).eq
      (z_sync hc hx G i s hd p) (h.pull hd hle)
  · intro d _ _ _ _ p hd hr hl hk
    rw [(z_sync hc hx G i s hd p).dime hx.radial hx.shimmers, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.lower hd hr hl hk) (Label.factor_nonneg G)
  · intro d _ _ _ _ p hd hr
    rw [(z_sync hc hx G i s hd p).dime hx.radial hx.shimmers,
      mul_left_comm _ (Label.factor G) f]
    exact mul_le_mul_of_nonneg_left (h.upper hd hr) (Label.factor_nonneg G)
  · intro d _ _ _ _ p hd hr hl hk
    rw [(z_sync hc hx G i s hd p).dime hx.radial hx.shimmers,
      mul_left_comm _ (Label.factor G) f]
    exact congrArg _ (h.high hd hr hl hk)
  · intro L M N r p hg _ _ _ hl hk
    exact guard_pulse hc hw hx G h hl hk hg

theorem Front.pulse
    (h : c.Front (B.ray .high) A w E.dime (Band.high.mass 0)) :
    c.pulse.Front (B.pulse G) A w E.dime (Real.log (Nat.card G)) := by
  intro i s hs
  rw [← Label.factor_mass, mul_left_comm]
  exact seated_pulse hc hw hx G (h i s hs)

end OAI.NumberTheory.Langlands.BlochKato.TP.Catalog
