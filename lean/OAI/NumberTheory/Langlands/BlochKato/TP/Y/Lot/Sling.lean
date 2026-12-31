module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Runway
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Back

/-!
# Retracting to a quarter box
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lot

open ED Pad Triangle
open Cap hiding Cost

variable {R : Type} [CommRing R] [Algebra K0 R] [IsReduced R]
variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
variable {A : Chart P} {w : Widths} {B : Budget R (Cost P)}
variable {E : Point} [Module E.R R]
variable [B.toSpectrum.Resonates E] [B.FiniteLength E] [B.Scalar]
variable [SMulCommClass K0 E.R R]
variable {M : ℕ} [NeZero M] {H r : ℝ}

variable [Quartic] [Package] [RadAPI]
variable (pack : Pack.Statement) (h : Excellent A w B E)
include pack h

private lemma swivel {p a : P} {x : ℕ} {d e : Cost P} (hp : Apart p a)
    (hw : A.width p = A.wide w (.inl x) d)
    (he : d + poi x a = e)
    (hH : 1 < H) (hr : 0 < r) {c : ℝ} {z : Pulse B (J M)}
    (hz : z ∈ B.slot E (J M) e)
    (radius : E.Force c (fun g => B.Gauge e r (g • z))) :
    ∃ y ∈ B.slot E (J M) d,
      z - y ∈ B.slot E (J M) (e - poi x p) ∧
      E.Force (c + 32 * A.vol w d / H) (fun g => B.Gauge d (100 * H * r) (g • y)) := by
  subst e
  obtain ⟨y, hy, v, hv, rfl⟩ := Submodule.mem_sup.mp
    ((screen_slot h (J M)).stair hp hw.le hz)
  exact ⟨y, hy, by simpa, back pack h hp hw hH hr hy (by simpa) radius⟩

lemma sling {L : Lot P} {q : P} {D : Set (Cost P)}
    (m : L.Double A w D q)
    (hH : 1 < H) (hr : 0 < r) {z : Pulse B (J M)}
    (hz : z ∈ B.slot E (J M) L.d)
    (radius : E.Force (32 * A.vol w L.d / H) (fun g => B.Gauge L.d (100 * H * r) (g • z))) :
    ∃ y ∈ B.slot E (J M) L.cutback,
      z - y ∈ twin (B.slot E (J M)) L.d (poi L.x (portion L.p)) (poi L.y (portion q)) ∧
      E.Force (1000 * A.vol w L.cutback / H)
        (fun g => B.Gauge L.cutback ((100 * H)^3 * r) (g • y)) := by
  have hH0 := one_pos.trans hH
  have wx : A.width (portion L.p) = A.wide w (.inl L.x) (L.box quarter 1) := by
    rw [portion, map_smul, smul_eq_mul, m.toProper.wide_x]
  have wy : A.width (portion q) = A.wide w (.inl L.y) L.cutback := by
    rw [portion, map_smul, smul_eq_mul, cutback, m.toProper.wide_y, m.match_y]
  obtain ⟨v, hv, hx, rv⟩ := swivel pack h (apart m.pa) wx ((L.box_add_x ..).trans L.box_one)
    hH (by positivity) hz radius
  obtain ⟨y, hy, hq, ry⟩ := swivel pack h (apart m.qb) wy (L.box_add_y ..)
    hH (by positivity) hv rv
  rw [show (100 * H)^3 * r = 100 * H * (100 * H * (100 * H * r)) by ring]
  refine ⟨y, hy, ?_, ry.mono ?_⟩
  · rw [← sub_add_sub_cancel z v y]
    exact Submodule.add_mem_sup hx ((screen_slot h (J M)).mono
      (sub_le_sub (m.toProper.bound quarter 1) le_rfl) hq)
  · rw [← add_div, ← add_div, m.toProper.vol, cutback, m.toProper.vol]
    apply div_le_div_of_nonneg_right _ hH0.le
    change 32 * _ + 32 * ((1/4) * 1 * _) + 32 * ((1/4) * (1/4) * _) ≤ 1000 * ((1/4) * (1/4) * _)
    linarith only [A.vol_nonneg w L.d]

end OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lot
