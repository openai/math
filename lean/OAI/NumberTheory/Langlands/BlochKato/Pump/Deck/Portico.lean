module

public import OAI.NumberTheory.Langlands.BlochKato.Pump.Deck.Jet
public import OAI.NumberTheory.Langlands.BlochKato.Pump.Tunnel
import Mathlib.Tactic.LinearCombination

/-!
# The contact portico

For each belt, the portico has

* a roof line;
* two principal windows, each from the sill (roof down-twisted
  by band width) to the roof;
* the tunnel from join of these sills (raw, not model join) to roof;
* a swatch sending x to the corresponding tile on the roof.

From the jets and stamps we have finite length and sharp upper budget.
Here also define more general windows at width d (not necessarily
principal). Later files: mixed-area lower bound; and comparisons
between readings across the windows (using wind) and through the
tunnel (using jets).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Section Section.Fam

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {F : Fam B.D}

namespace Deck

variable (D : Deck F)
  {s : Scale} {b a o : Band B} (w : Belt b a)

open _root_.Filter hiding map_sup map_inf map_top
open scoped ENNReal

def roofProfile : B.D := if w.low then b.D else b.D + a.D

def sillProfile (d) := roofProfile w - d

def roof := D.line (roofProfile w)

def sill (d) := D.line (sillProfile w d)

/-- View an upgrade from the sill. -/
def showAt (d) := D.tw (sillProfile w d)

def base : F :=
  (D.sill w b.D).val ⊔ (D.sill w a.D).val

def tile (x) := (D.roof w).val ⊓ F.rep x

def tunnel (k : Sky G) : Tunnel F := ⟨D.jet k, D.base w, (D.roof w).val⟩

def span (k) := (D.tunnel w k).len

def alpha (k) := D.span w k - w.rho k

def poster : Patch w F.Generic where
  color k := ⟨fun x y => (D.tunnel w k).over (D.tile w x) (D.tile w y)⟩

lemma span_nn (k) : 0 ≤ D.span w k := Tunnel.len_nn _

lemma tile_le (x) : D.tile w x ≤ (D.roof w).val := inf_le_left

lemma tile_top : D.tile w ⊤ = (D.roof w).val := by simp [tile]

lemma tile_mono : Monotone (D.tile w) :=
  fun _ _ h => inf_le_inf_left _ (F.rep_mono h)

lemma total (k) (fin : (D.tunnel w k).Finite) :
    ((D.poster w).color k).total = D.span w k := by
  change (D.tunnel w k).over _ _ = _
  rw [tile_top]
  exact fin.total

lemma Valid.poster_invariant {D : Deck F} (h : D.Valid)
    {k : Sky G} (hk : k.p ∈ B.good) {σ} (m : D.radar.symm σ) (x y) :
    ((D.poster w).color k).over (σ.generic x) (σ.generic y) = ((D.poster w).color k).over x y := by
  have t z : σ (D.tile w z) = D.tile w (σ.generic z) := by
    rw [tile, roof, map_inf, line_symm, σ.rep]
    rfl
  change (D.tunnel w k).over (D.tile w _) (D.tile w _) = _
  rw [← t, ← t]
  refine (D.tunnel w k).invariant _ ?_ (D.line_symm ..) (h.jet hk m) _ _
  change σ (D.base w) = D.base w
  rw [base, sill, sill, map_sup, line_symm, line_symm]

variable {w} {d : B.D}

lemma roof_compact (V : w.Valid s) : (B.age (roofProfile w)).Compact := by
  unfold roofProfile
  split
  · exact V.left.compactD
  · rw [map_add]; exact V.left.compactD.add V.right.compactD

lemma sill_compact (V : w.Valid s) (hd : (B.age d).Compact) :
    (B.age (sillProfile w d)).Compact := by
  rw [sillProfile, map_sub]; exact (roof_compact V).sub hd

variable [F.Sound] [VentAPI]

lemma poster_geometry {k} (fin : (D.tunnel w k).Finite) :
    ((D.poster w).color k).Geometry := by
  refine fin.geometry _ _ (D.tile_mono w) ?_ (D.tile_top w) (fun _ _ => rfl)
  simp [tile, F.basic.rep_bot]

lemma base_le (V : w.Valid s) : D.base w ≤ (D.roof w).val :=
  sup_le (D.line_mono (sub_le_self _ V.left.nnD)) (D.line_mono (sub_le_self _ V.right.nnD))

variable (w)

lemma show_free (d) : D.showAt w d F.free = D.sill w d := D.tw_free _

lemma show_line (d) : D.showAt w d (D.line d) = D.roof w := by
  rw [showAt, tw_line, sillProfile, sub_add_cancel]; rfl

lemma lower_roof (d) :
    twist (-D.phys d) (D.roof w) = D.sill w d := D.line_sub _ _

lemma sill_le (hd : 0 ≤ d) : D.sill w d ≤ D.roof w :=
  D.line_mono (sub_le_self _ hd)

def display (d : B.D) (M : F.Model) : F := (D.showAt w d M).val

omit [F.Sound] [VentAPI] in
lemma display_mono (d) : Monotone (D.display w d) :=
  fun _ _ l => (D.showAt w d).monotone l

lemma display_free (d) : D.display w d F.free = (D.sill w d).val := by rw [display, show_free]

lemma display_line (d) : D.display w d (D.line d) = (D.roof w).val := by rw [display, show_line]

lemma Filled.show_le {D : Deck F} {M} (m : D.Filled d M) :
    D.showAt w d M ≤ D.roof w :=
  ((D.showAt w d).monotone m.hi).trans_eq (D.show_line ..)

lemma Filled.display_le {D : Deck F} {M} (m : D.Filled d M) :
    D.display w d M ≤ (D.roof w).val := m.show_le w

lemma Filled.le_display {D : Deck F} {M} (m : D.Filled d M) :
    (D.sill w d).val ≤ D.display w d M :=
  (D.display_free w d).symm.trans_le (D.display_mono w d m.lo)

lemma show_cup (d x) :
    D.showAt w d (D.cup d x) = (D.sill w d).spec (D.roof w) x := by
  rw [←show_free, ← D.show_line w d]
  exact F.ord.spec_twist ..

lemma tile_le_display (d x) : D.tile w x ≤ D.display w d (D.cup d x) := by
  rw [display, show_cup]
  exact Model.inf_rep_le_spec ..

lemma jet_display (hd : 0 ≤ d) (x k) :
    D.jet k (D.display w d (D.cup d x)) ((D.sill w d).val ⊔ D.tile w x) ≤
      D.soot (sillProfile w d) x k := by
  have le : (D.sill w d).val ≤ (D.roof w).val := D.sill_le w hd
  rw [tile, inf_comm, ← sup_inf_assoc_of_le _ le,
      (D.jet k).trim_inf ((D.filled_cup hd x).display_le w)]
  refine (D.jet k).mono_left ?_
  rw [Model.sect_top, display, show_cup, Model.val_spec]
  exact F.bd.monotone (sup_le_sup le_rfl inf_le_right)

variable {D w}

structure Tight (D : Deck F) (w : Belt b a) (s : Scale) : Prop where
  finite : ∀ᶠ k in w.weather, (D.tunnel w k).Finite
  fair : w.Fair (D.span w)
  cost : w.air (D.span w) ≤ 1 + s (-10000)
  fairAlpha : w.Fair (D.alpha w)
  budget : w.air (D.alpha w) ≤ 2 * s (-10000)

lemma Valid.tight [SecondCountableTopology G] (h : D.Valid) (V : w.Valid s) : D.Tight w s := by
  have p := h.price_cross V (roofProfile w)
  have f : w.Fair (D.span w) := p.fair
  have cost : w.air (D.span w) ≤ 1 + s (-10000) :=
    le_of_mul_le_mul_left (p.cost.trans (V.tight.trans_eq (mul_comm ..))) V.prod_pos
  obtain ⟨fr, r⟩ := h.rho_budget V
  refine ⟨p.fin.mono fun _ fin => ⟨D.base_le V, fin⟩, f, cost, f.sub fr, ?_⟩
  unfold alpha
  rw [Belt.air_sub]
  linear_combination cost + r

end Deck
end OAI.NumberTheory.Langlands.BlochKato.Pump
