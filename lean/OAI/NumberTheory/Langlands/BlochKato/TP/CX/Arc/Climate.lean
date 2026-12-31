module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Parcel
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Hearth
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Merit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Hear
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.TuneClean

/-!
# END slot climate

Temperature facts used for projection. If the active axes capture
all exceptions in a stage's bed (such as the single axis disturbed
by a patch), then:

* fees with no seam part float at tree slots;
* at a sufficiently deep root price the slot has no sections,
  and its H¹ tower is flat;
* on the other hand its pin cap has vanishing H¹, useful for
  representing an H¹ class together with a cap primitive.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ENNReal Classical
open OAI.NumberTheory.Langlands.BlochKato.TP
open Studio Scale
open scoped DC
open Twist

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {R : Type} [Ring R]
  {p : ℕ}

open FIN CMP Local

abbrev Tree (U : Finset ℕ) (k : Set (Paint K)) := LoomTree (shortRoad K) U k

def Climate (p : ℕ) (W : Warp R (Paint K)) (U : Finset ℕ) : Prop :=
  W.Flat p ∧ ∃ t, ∀ m, Canopy (W.F m) t U

namespace Climate

variable {W : Warp R (Paint K)} {U : Finset ℕ} {k : Set (Paint K)}
  {P : Packets K} {b : ℕ → ℝ} {x : ℕ}

theorem of_repair [Fact p.Prime] (h : W.Repair p (P.bed b)) (pos : ∀ i, 0 < b i) (U) :
    Climate p W U :=
  ⟨h.flat, _, fun m => ⟨h.loom m, h.boost m, fun i _ => (pos i).le, fun _ => rfl, fun _ => rfl⟩⟩

theorem canopy_bump [Fact p.Prime] {r} (h : W.Repair p ((P.bed b).bump x r))
    (pos : ∀ i, 0 < b i) (hx : x ∈ U) (m) :
    Canopy (W.F m) ((P.bed b).bump x r) U :=
  ⟨h.loom m, h.boost m, fun i hi => by
     simpa [Bed.bump_rug, show i ≠ x from fun e => hi (e.symm ▸ hx)] using (pos i).le, fun _ => rfl, fun _ => rfl⟩

theorem of_patch [Fact p.Prime] {r} (h : W.Repair p ((P.bed b).bump x r))
    (pos : ∀ i, 0 < b i) (hx : x ∈ U) : Climate p W U :=
  ⟨h.flat,_,canopy_bump h pos hx⟩

theorem hearth {t} (f : W.Flat p) (c : ∀ m, Canopy (W.F m) t U) :
    Hearth p W t (shortRoad K) U :=
  ⟨f, fun m => (c m).loom.pos, fun hk m => (c m).loom.reg hk, (c 1).loom, (c 1).rug⟩

theorem silent (h : Climate p W U) (tr : Tree U k) (m) :
    (W.F m).Silent k :=
  tr.silent (h.2.choose_spec m).loom

theorem hot [Fact p.Prime] (h : Climate p W U) (tr : Tree U k) (hx : x ∈ U)
    {d} (hd : Pegs K U d) (m) :
    ((W.F m).cap [timer p (tack K x)] k d).Van 1 :=
  ((h.2.choose_spec m).clean tr hd (tuner p) hx).pure _ (by decide)

theorem tack_monic (h : Climate p W U) (tr : Tree U k) {q : Pin} (hq : 0 ≤ q) (x m : ℕ) :
    (W.F m).Monic k (tack K x q) :=
  (h.2.choose_spec m).monic tr x hq

end Climate

theorem dye_width (S : Finset (Place ℚ)) (d : ℝ) :
    Pin.width (dye S d) = S.card * d := by simp [dye]

theorem slipway_varies {S : Finset (Place ℚ)} (hS : (S.erase archPin).Nonempty)
    (x : ℕ) {e : ℝ → ℝ} {r : ℝ}
    (he : ∀ᶠ d in atTop, r ≤ e d) {t : Season K}
    (ht : ∀ q, t.pole q = Pole.width q)
    {P : Paint K → Prop}
    (h : ∃ C, ∀ q, t.pole q ≤ C → P (mark x q)) :
    ∀ᶠ d in atTop, P (slipway S x d (e d)) := by
  obtain ⟨C,f⟩ := h
  let k : ℝ := (S ∩ {archPin}).card * r
  filter_upwards [eventually_ge_atTop ((-C-k) / (S.erase archPin).card), he] with d hd hb
  rw [slipway,tack_eq,← map_neg]
  apply f
  rw [ht,map_neg,Pole.width_pin,ink,map_add,dye_width,dye_width]
  rw [div_le_iff₀ (by exact_mod_cast Finset.card_pos.mpr hS)] at hd
  dsimp [k] at hd
  linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) (S ∩ {archPin}).card)]

theorem slipway_deep {S : Finset (Place ℚ)} (hS : (S.erase archPin).Nonempty)
    (x : ℕ) (e : ℝ) {t : Season K}
    (ht : ∀ q, t.pole q = Pole.width q)
    {P : Paint K → Prop}
    (h : ∃ C, ∀ q, t.pole q ≤ C → P (mark x q)) :
    ∀ᶠ d in atTop, P (slipway S x d e) :=
  slipway_varies (e := fun _ => e) hS x (Eventually.of_forall fun _ => le_rfl) ht h

variable {W : Warp R (Paint K)} {U : Finset ℕ} {k : Set (Paint K)}

theorem Climate.frozen [Fabric.ForestTheorem] {x : ℕ} {S : Finset (Place ℚ)}
    (h : Climate p W U) (tr : Tree U k) (hx : x ∈ U) (hS : (S.erase archPin).Nonempty) {e : ℝ → ℝ} {r : ℝ}
    (he : ∀ᶠ d in atTop, r ≤ e d) :
    ∀ᶠ d in atTop, Hearth.Frost p W k (slipway S x d (e d)) := by
  obtain ⟨f,t,c⟩ := h
  exact slipway_varies hS x he (c 0).pole ((hearth f c).freeze tr hx)

theorem Climate.frost [Fabric.ForestTheorem] {x : ℕ} {S : Finset (Place ℚ)}
    (h : Climate p W U) (tr : Tree U k) (hx : x ∈ U) (hS : (S.erase archPin).Nonempty) (e : ℝ) :
    ∀ᶠ d in atTop, Hearth.Frost p W k (slipway S x d e) :=
  h.frozen tr hx hS (e := fun _ => e) (Eventually.of_forall fun _ => le_rfl)

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
