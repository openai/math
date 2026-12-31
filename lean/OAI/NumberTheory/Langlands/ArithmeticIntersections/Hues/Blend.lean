module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Paint
public import OAI.NumberTheory.Langlands.Digit.API

/-!
# Real-depth convention checks

The lemmas compose: coordinate boxes for profiles within a uniform depth error
are blended (mutually containing the shifted others), so are the assembled
sets by comap/map/intersection/sum; hence the same window up to small widening,
and fiber rank errors tend to zero. This verifies the fiber interpretation
as real-depth limits. At value-group depths the boxes are fg; so are these
assemblies, by coherence.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

open Digit BLine

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
local notation "A" => AinfC p
variable {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}
variable {D E : Type} [AddCommGroup D] [AddCommGroup E]

def Blend (r : ℝ) (X Y : DRaw p D) : Prop :=
  shift r X ≤ Y ∧ shift r Y ≤ X

variable {r : ℝ} {X X' Y Y' : DRaw p D}

lemma Blend.map (h : Blend r X Y) (f : DLoc p D →ₗ[A] DLoc p E) :
    Blend r (X.map f) (Y.map f) := by
  rw [Blend, ← map_shift, ← map_shift]
  exact ⟨Submodule.map_mono h.1, Submodule.map_mono h.2⟩

lemma Blend.comap (h : Blend r X Y) (f : DLoc p E →ₗ[A] DLoc p D) :
    Blend r (X.comap f) (Y.comap f) := by
  rw [Blend, ← comap_shift, ← comap_shift]
  exact ⟨Submodule.comap_mono h.1, Submodule.comap_mono h.2⟩

lemma Blend.inf (h : Blend r X Y) (h' : Blend r X' Y') :
    Blend r (X ⊓ X') (Y ⊓ Y') := by
  rw [Blend, shift_inf, shift_inf]
  exact ⟨inf_le_inf h.1 h'.1, inf_le_inf h.2 h'.2⟩

lemma Blend.sup (h : Blend r X Y) (h' : Blend r X' Y') :
    Blend r (X ⊔ X') (Y ⊔ Y') := by
  rw [Blend, shift_sup, shift_sup]
  exact ⟨sup_le_sup h.1 h'.1, sup_le_sup h.2 h'.2⟩

lemma blend_box (R : Rack p) {d e : R.index → ℝ} (h : ∀ i, |d i - e i| ≤ r) :
    Blend r (R.box d) (R.box e) := by
  rw [Blend, Rack.box, Rack.box, ← dPi_shift, ← dPi_shift]
  constructor <;> refine dPi_mono fun i => (shift_shift_le ..).trans (shift_anti ?_)
  all_goals linarith [abs_le.mp (h i)]

lemma Blend.between (h : Blend r X Y) {a b} (hx : Between a b X)
    (q : ℚ) (hq : r ≤ q * logP p) :
    Between (- (q : ℝ) * logP p + a) (q * logP p + b) Y := by
  have hu := (hx.qshift (-q)).2
  push_cast at hu
  exact ⟨(hx.qshift q).1.trans ((qshift_le_shift hq).trans h.1),
    (qshift_le_iff.mp ((qshift_le_shift hq).trans h.2)).trans hu⟩

lemma Blend.lat (h : Blend r X Y) (hx : IsLat X) : IsLat Y := by
  obtain ⟨q,hq⟩ := exists_lt_depth p r
  obtain ⟨_,_,hb⟩ := hx
  exact (h.between hb q hq.le).isLat

lemma Blend.rank [Finite D] [PPower p D] [FiberAPI]
    (h : Blend r X Y) (hr : 0 ≤ r) (hx : IsLat X) :
    (fiber p _).rank X Y ≤ 2 * (r * (fiber p (DA p D)).mass) := by
  let g := fiber p (DA p D)
  have key {x y} (hx : g.valid x) (hy : g.valid y) (he : g.delta r x ≤ y) :
      g.gap x y ≤ r * g.mass := by
    have hs := g.valid_delta r hx
    refine (g.gap_triangle hx hs hy).trans ?_
    have e := g.gap_delta_delta_same hx 0 r
    rw [g.delta_zero, sub_zero, max_eq_left hr] at e
    rw [g.gap_of_le hs hy he, add_zero, e]
  rw [two_mul]
  exact add_le_add (key hx (h.lat hx) h.1) (key (h.lat hx) hx h.2)

lemma Rack.box_fg (R : Rack p) (d : R.index → ℝ)
    (h : ∀ i, ∃ q : ℚ, d i = q * logP p) : (R.box d).FG := by
  refine Submodule.fg_iSup _ (fun i => Submodule.FG.map _ ?_)
  obtain ⟨q,hq⟩ := h i
  beta_reduce
  rw [hq, shift_q]
  exact fg_qshift fg_std q

lemma Pane.cell_fg (P : Pane p D) (u : ℝ) (z : K)
    (h : ∀ i, ∃ q : ℚ, P.depth u i = q * logP p) :
    (P.cell u z).FG := by
  rw [Pane.cell, comap_locMap_equiv]
  exact (Rack.box_fg _ _ h).map _

lemma Pane.cell_lat (P : Pane p D) (u : ℝ) (z : K) : IsLat (P.cell u z) := by
  obtain ⟨_,hl⟩ := (Set.finite_range (P.depth u)).bddBelow
  obtain ⟨_,hu⟩ := (Set.finite_range (P.depth u)).bddAbove
  exact (pane_between P u z (Rack.box_between _ _
    (fun _ => hl (Set.mem_range_self _)) (fun _ => hu (Set.mem_range_self _)))).isLat

lemma Page.row_fg [Finite E] [PPower p E] [API]
    (P : Page p D E) (u : ℝ) (z : K)
    (hs : ∀ i, ∃ q : ℚ, P.src.depth u i = q * logP p)
    (ht : ∀ i, ∃ q : ℚ, P.tar.depth u i = q * logP p) :
    (P.src.cell u z ⊓ (P.tar.cell u z).comap (P.arrow u z)).FG :=
  Coherent.fg_inf_comap (Pane.cell_lat ..) (Pane.cell_fg _ _ _ ht)
    (Pane.cell_fg _ _ _ hs) _

lemma Page.gen_fg (P : Page p D E) (u : ℝ) (z : K)
    (hs : ∀ i, ∃ q : ℚ, P.src.depth u i = q * logP p)
    (ht : ∀ i, ∃ q : ℚ, P.tar.depth u i = q * logP p) :
    (P.tar.cell u z ⊔ (P.src.cell u z).map (P.arrow u z)).FG :=
  (Pane.cell_fg _ _ _ ht).sup ((Pane.cell_fg _ _ _ hs).map _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues
