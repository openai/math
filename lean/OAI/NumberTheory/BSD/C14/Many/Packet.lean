module

public import OAI.NumberTheory.BSD.C14.Tape.Walk
public import OAI.NumberTheory.BSD.C04.Packet.Fixed
public import OAI.NumberTheory.BSD.C04.Slot.API
import OAI.NumberTheory.BSD.Central.Arith.Selector

/-!
# Packet systems on looms

Given a fixed-width law, any one packet gives an invariant system of stable
cuts. To ask for a good cut system one also needs cheapness (vanishing
low-frequency fee) and crossings; for the latter it suffices that the
label is preserved by relabeling on a sector cover.
-/

@[expose] public noncomputable section

set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter OrderDual
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen Topology

namespace OAI.NumberTheory.BSD.C14.Loom

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes}
    {V : PlaceEnv A pr} {p r : pr} {X : Loom V p r} {B C : Box}

namespace OK

variable (ok : X.OK)

section Crossing
variable [SlotAPI]

include ok in
/-- Verify a red image crossing sectorwise. -/
theorem crossing_of_splits {U : X.Core C} {W : X.Core B} {q : pr} {t w : ℝ}
    {ι : Type} [Fintype ι] {x : ι → A.BarePlace} (sx : (V.place q).Splits x)
    (hc : CrossAt q 1 t B C)
    (h : ∀ i, ((x i).sel _ ∘ₒ X.cross (V.place q) t B C w).dmap
      (X.red q t C w U) ≤ X.red q t B w W) :
    X.redImage q t C w U ≤ X.redImage q t B w W := by
  rw [redImage, ← (ok.hasCross q ⟨_, hc⟩).eval, Hom.comp_dmap, redImage]
  apply Hom.dmap_mono
  rw [Hom.dmap_le_iff_le_dcomap]
  change (X.cross (V.place q) t B C w).map (ofDual (X.red q t B w W)) ≤
    ofDual (X.red q t C w U)
  rw [sx.le_iff]
  intro i
  have hz : ((x i).sel _ ∘ₒ X.cross (V.place q) t B C w).map
      (ofDual (X.red q t B w W)) ≤ ofDual (X.red q t C w U) :=
    Hom.dmap_le_iff_le_dcomap.mp (h i)
  have a := ((V.place q).down (x i) t _).map_mono hz
  rwa [← Hom.comp_map, ← Hom.assoc, (sx.branch i).down_sel, Hom.comp_map] at a

end Crossing

variable {rel : Relabel V} {a : ℝ}
    {y : ∀ B w, Dyad → ℝ → (X.slot B w).DCut}
    (hy : PacketLawOne V rel X.toBDiag a y)

include ok hy

theorem rad_pkt (B : Box) (q : pr) {u w : ℝ} (h : u ≤ w) (g : Dyad) (d : ℝ) :
    (X.srad B q h).fiber.dmap (y B w g d) = y B u g d := by
  apply eq_of_len_eq
  · rw [Hom.dmap_le_iff_le_dcomap]
    exact hy.rad B q h g d
  rw [Hom.len_dmap_of_injective (ok.srad_dbijective B q h).1, (hy.law ..).len_pkt,
    (hy.law ..).len_pkt, ok.slot_rank, ok.slot_rank]

theorem read_pkt (B : Box) (w : ℝ) (g : Dyad) (d : ℝ) :
    X.read B w (y B 0 g d) = y B w g d :=
  ok.read_unique _ (fun u => y B u g d) rfl (fun h => ok.rad_pkt hy B r h g d) w

theorem stable_pkt (B : Box) (g : Dyad) (d : ℝ) :
    X.Stable (y B 0 g d) where
  transport _ := by rw [ok.read_pkt hy, ok.read_pkt hy, ok.rad_pkt hy]
  dgood := (hy.law B 0).good g d

theorem len_pkt (B : Box) (w : ℝ) (g : Dyad) (d : ℝ) :
    len (y B w g d) = X.rho * B.m * min 1 (max d 0 / a) := by
  rw [(hy.law ..).len_pkt, ok.slot_rank]

/-- The raw low-frequency condition (fee on slot) and `Cheap` on the Core. -/
theorem cheap_pkt_iff (g : Dyad) (d : ℝ) :
    X.Cheap (fun B => y B 0 g d) ↔
    ∀ B : Box, Tendsto (fun t =>
      (X.slot (B.shift t) (B.shift t).m).fee (y _ _ g d)) atBot (𝓝 0) := by
  simp only [Cheap, fee, ok.read_pkt hy]

theorem red_cross_pkt (q : pr) {t : ℝ} (ht : 0 < t) (hc : CrossAt q 1 t B C) (w : ℝ)
    {x : A.BarePlace} {g g' : Dyad} (hrel : rel q 1 x g g') (d : ℝ) :
    (x.sel _ ∘ₒ X.cross (V.place q) t B C w).dmap (X.red q t C w (y C 0 g d))
      ≤ X.red q t B w (y B 0 g' d) := by
  rw [Hom.dmap_le_iff_le_dcomap, red, red, ok.read_pkt hy, ok.read_pkt hy]
  exact hy.cross q ht hc w hrel d

theorem good_pkt [SlotAPI] (g : Dyad) (d : ℝ) (hc : X.Cheap (fun B => y B 0 g d))
    (hrel : ∀ q : pr, ∃ (ι : Type) (_ : Fintype ι) (x : ι → A.BarePlace),
      (V.place q).Splits x ∧ ∀ i, rel q 1 (x i) g g) :
    X.Good (fun B => y B 0 g d) (min 1 (max d 0 / a)) where
  stable B := ok.stable_pkt hy B g d
  le_rest h := hy.res h 0 g d
  len_eq B := ok.len_pkt hy B 0 g d
  cheap := hc
  crossing q _ ht h w := by
    obtain ⟨ι, _, x, sx, hrel⟩ := hrel q
    exact ok.crossing_of_splits sx h (fun i => ok.red_cross_pkt hy q ht h w (hrel i) d)

end OK
end OAI.NumberTheory.BSD.C14.Loom
