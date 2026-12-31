module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Knot
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lot.Hoist

/-!
# Ghost mask estimate on the quarter lift
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lot

open ED Pad
open Cap hiding Cost

variable {R : Type} [CommRing R] [Algebra K0 R] [IsReduced R]
variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
variable {A : Chart P} {w : Widths} {B : Budget R (Cost P)}
variable {E : Point} [Module E.R R]
variable [B.toSpectrum.Resonates E] [B.FiniteLength E] [B.Scalar]
variable [SMulCommClass K0 E.R R] [Quartic] [Package] [RadAPI]
variable {M : ℕ} [NeZero M] {H r : ℝ}
variable {L : Lot P} {D : Set (Cost P)} {ι κ : Type}

lemma shadow (pack : Pack.Statement) (h : Excellent A w B E)
    {q : P} (m : L.Double A w D q)
    {σ : Type} [Finite σ]
    (X : ι → κ → σ → Shape B ℝ) (ht : ∀ i n j, (X i n j).Sound E)
    (ta : ∀ I : Band, I.Pos →
      L.Phantom D (B.aura E I) (nick (B.aura E I) L.y q)
        (fun i n j => auraRead B E I (X i n j)))
    (tp : L.Phantom D (B.slot E (J M)) (nick (B.slot E (J M)) L.y q)
      (fun i n j => slotRead B E (J M) (X i n j)))
    (hH : 1 < H) (hr : 0 < r) {d : Cost P} (hd : d ∈ D)
    (x : ι → Pulse B (J M)) (hx : ∀ i, B.Gauge d r (x i)) :
    ∃ y ∈ B.slot E (J M) L.cutback,
      (∀ i, x i - y ∈ L.ghost D (B.slot E (J M)) (nick (B.slot E (J M)) L.y q)
        (fun i n j => slotRead B E (J M) (X i n j)) quarter quarter i) ∧
      E.Force (1000 * A.vol w L.cutback / H)
        (fun g => B.Gauge L.cutback ((100 * H)^3 * (r / 2)) (g • y)) := by
  let := Fintype.ofFinite σ
  have hall (j : σ) : j ∈ Finset.univ.toList := by simp
  have hp := m.pa.fst
  have hq := m.qb.fst
  have s := screen_slot h (J M)
  obtain ⟨y, hy, fy, v, hv, fit⟩ := hoist pack h m _
    (fun i n => knot_sound h (both_sound (x := L.x) (y := L.y) h hp hq) (ht i n) _)
    (fun I hi => tile_knot (screen_aura h hi) hp hq ht (ta I hi) hall)
    (tile_knot s hp hq ht tp hall) hH hr hd x hx
  simp only [knot_spell s hp hq ht] at fit
  refine ⟨y, hy, fun i => ?_, fy⟩
  rw [← sub_add_cancel (x i - y) v]
  refine add_mem (tp.read (by norm_num [quarter]) (fit i)) ?_
  rw [ghost, slot_nick, Submodule.mem_iInf]
  exact fun _ => Submodule.mem_sup_left (widen.reach
    (fun e => twin (B.slot E (J M)) e (poi L.x (portion L.p)) (poi L.y (portion q))) m.base hv)

end OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lot
