module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lot.Double.Mend
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Both
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lot.Hoist

/-!
# Piecing together a rectangular mask
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lot.Mosaic

open ED Pad Triangle
open Cap hiding Cost

variable {R : Type} [CommRing R] [Algebra K0 R] [IsReduced R]
variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
variable {A : Chart P} {w : Widths} {B : Budget R (Cost P)}
variable {E : Point} [Module E.R R]
variable [B.toSpectrum.Resonates E] [B.FiniteLength E] [B.Scalar]
variable [SMulCommClass K0 E.R R] [Quartic] [Package] [RadAPI]
variable {M : ℕ} [NeZero M] {H r : ℝ}
variable {L : Lot P} {ι κ : Type}

variable [Fintype ι] [Fintype κ] {p : ι → P} {q : κ → P}

lemma quilt (pack : Pack.Statement) (h : Excellent A w B E) (m : L.Mosaic A w p q)
    (hH : 1 < H) (hr : 0 < r)
    (z : ι → κ → Pulse B (J M)) (hz : ∀ i j, B.Gauge L.cutback r (z i j)) :
    ∃ y ∈ B.slot E (J M) L.cutback,
      (∀ i j, z i j - y ∈ twin (B.slot E (J M)) L.cutback
        (poi L.x (portion (p i))) (poi L.y (portion (q j)))) ∧
      E.Force (1000 * A.vol w L.cutback / H)
        (fun g => B.Gauge L.cutback ((100 * H)^3 * (r / 2)) (g • y)) := by
  let T (j : ι × κ) (_ : Unit) := both B L.x L.y (p j.1) (q j.2)
  have hc := h.radial.closed
  have s := screen_slot h (J M)
  have eq : (fun i n => slotRead B E (J M) (T i n)) = piece L (B.slot E (J M)) p q :=
    funext fun _ => funext fun _ => s.both_eq (m.fx.nonneg _) (m.fy.nonneg _)
  obtain ⟨y, hy, fy, v, hv, fit⟩ := hoist pack h m.double T
    (fun _ _ => both_sound h (m.fx.nonneg _) (m.fy.nonneg _)) (fun I hi => by
      have t := screen_aura h hi
      simp only [T, t.both_eq (m.fx.nonneg _) (m.fy.nonneg _)]
      exact m.tile t.toDock)
    (by rw [eq]; exact m.tile s.toDock)
    hH hr m.double.base (fun i => z i.1 i.2) (fun _ => (hz _ _).larger hc (m.toProper.bound ..))
  refine ⟨y, hy, fun i j => ?_, fy⟩
  refine m.double.mend s.toDock (m.fx.nonneg _) (m.fy.nonneg _)
    ((m.fx.le _).trans m.pin.le) (m.fy.le _)
    (sub_mem ((Budget.mem_slot hc).mpr (hz i j).mem) hy) hv ?_
  have hs : (quarter : ℝ) + quarter < 3/4 := by norm_num [quarter]
  apply cell hs i j
  rw [← eq]
  exact fit (i,j) ()

end OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lot.Mosaic
