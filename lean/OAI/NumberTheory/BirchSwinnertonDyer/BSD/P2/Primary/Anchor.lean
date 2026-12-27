module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.World
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FreqBox.Tiling
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Split
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.RoomMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Pair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountCat.Test

/-! # Pure anchors and wire maps
Generic box rules imply the same rules for any prior anchor.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Subobject Filter
open scoped Classical

namespace BSD.P2.Primary

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count SharedCat

variable {σ : Scale} {F : Level}

namespace World

open FreqBox

variable (w : World σ F) (c d : Coords σ) {u v : ℝ} {p q : Pole}

lemma le_anchor {X : Subobject (w.tape c u)} :
    X ≤ w.anchor c u p ↔ ∀ i : Tile F, i.pole ≤ p → X ≤ w.box c u i.slot i.g := by
  simp only [anchor, le_iInf_iff]
  exact ⟨fun h i ↦ h i.slot i.g, fun h B g ↦ h ⟨B,g⟩⟩

lemma anchor_anti (h : p ≤ q) : w.anchor c u q ≤ w.anchor c u p :=
  (le_anchor ..).mpr fun i hp ↦ (le_anchor ..).mp le_rfl i (hp.trans h)

lemma anchor_zero (u) : w.anchor c u 0 = ⊤ := by
  apply top_unique
  refine (w.le_anchor c).mpr fun i hi ↦ ?_
  have H : 0 < i.pole.width := i.slot.width_pole_pos _
  rw [le_antisymm hi i.pole_nonneg] at H
  simp at H

lemma dye_single (B : FreqBox) (g : F.G) :
    w.dye c u B (.single F g) = w.box c u B g := by
  simp [dye]

variable [Good w] (hu : 0 ≤ u)
include hu

lemma anti_box {B C : FreqBox} (h : B ≤ C) (g : F.G) :
    w.box c u C g ≤ w.box c u B g :=
  Good.anti_box c hu h g

lemma box_anti_tile {i j : Tile F} (h : i ≤ j) :
    w.box c u j.slot j.g ≤ w.box c u i.slot i.g := by
  rw [h.1]
  exact w.anti_box c hu h.2 _

lemma size_tiles {s : Finset (Tile F)} (h : Tiling s p) :
    size (⨅ i ∈ s, w.box c u i.slot i.g) = cap F c * (u - p.width)⁺ := by
  rw [Good.size_joint _ hu s Tile.slot Tile.g h.apart, h.eq_sum]
  simp [Tile.width_pole]

lemma box_tiles (i : Tile F) {s} (h : Tiling s i.pole) :
    w.box c u i.slot i.g = ⨅ j ∈ s, w.box c u j.slot j.g := by
  apply eq_of_le_of_size_eq
  · exact le_iInf₂ fun j hj ↦ w.box_anti_tile c hu ((j.pole_le_iff i).mp (h.tile_le hj))
  have hs : Tiling {i} i.pole := ⟨by simp, by simp⟩
  simpa [w.size_tiles c hu h] using w.size_tiles c hu hs

lemma anchor_tiles {s : Finset (Tile F)} (h : Tiling s p) :
    w.anchor c u p = ⨅ i ∈ s, w.box c u i.slot i.g := by
  apply le_antisymm
  · exact le_iInf₂ fun i hi ↦ (w.le_anchor c).mp le_rfl i (h.tile_le hi)
  refine (w.le_anchor c).mpr fun i hi ↦ ?_
  obtain ⟨t,ht,hj⟩ := h.refine i hi
  rw [w.box_tiles c hu i ht]
  refine le_iInf₂ fun k hk ↦ ?_
  obtain ⟨j,hj,hkj⟩ := hj k hk
  exact iInf₂_le_of_le j hj (w.box_anti_tile c hu hkj)

lemma anchor_pole {t : Tint} (ht : t.Good F) (B : FreqBox) :
    w.anchor c u (B.pole t) = w.dye c u B t := by
  rw [w.anchor_tiles c hu (Tint.tiling_tiles ht B)]
  apply eq_of_forall_le_iff
  simp [Tint.tiles, dye]

lemma size_anchor (hp : 0 ≤ p) (ha : p.IsAnchor) (hl : p.AtLevel F) :
    size (w.anchor c u p) = cap F c * (u - p.width)⁺ := by
  obtain ⟨s,h⟩ := exists_tiling hp ha hl
  rw [w.anchor_tiles c hu h, w.size_tiles c hu h]

lemma anchor_sup (hp : 0 ≤ p) (hpF : p.AtLevel F) (hq : 0 ≤ q) (hqF : q.AtLevel F) :
    w.anchor c u (p ⊔ q) = w.anchor c u p ⊓ w.anchor c u q := by
  refine le_antisymm (le_inf (w.anchor_anti c le_sup_left) (w.anchor_anti c le_sup_right)) ?_
  refine (w.le_anchor c).mpr fun i hi ↦ ?_
  obtain ⟨t,h,hle⟩ := i.split_sup hp hpF hq hqF hi
  rw [w.box_tiles c hu i h]
  refine le_iInf₂ fun j hj ↦ ?_
  obtain hp | hq := hle j hj
  · exact (w.le_anchor c).mp inf_le_left j hp
  · exact (w.le_anchor c).mp inf_le_right j hq

variable {c d} (hv : u ≤ v) {M : Mat c d} (hM : Allowed σ F (v-u) M)
include hv hM

lemma le_pull_anchor (p) :
    w.anchor c u p ≤ (w.anchor d v p).pull (w.through u v M) := by
  simp only [anchor, pull_iInf]
  exact iInf_mono fun B ↦ iInf_mono fun g ↦ iInf_mono fun _ ↦ Good.le_pull_box hu hv hM B g

lemma pull_anchor (hi : Inj σ M) (p) :
    (w.anchor d v p).pull (w.through u v M) = w.anchor c u p := by
  simp only [anchor, pull_iInf, Good.pull_box hu hv hM hi]

end World

/-! ## Generalities on wire maps -/

lemma count_comp {X : CountCat σ} (S : Subobject X) : IsComplemented S := by
  obtain ⟨f,h⟩ := CountCat.split S.arrow
  exact S.exists_ret_iff.mp ⟨f, (cancel_mono S.arrow).mp (by rw [Category.assoc,h,Category.id_comp])⟩

lemma World.comp_fmap (w : World σ F) {X : CountCat σ} (S : Subobject X) :
    IsComplemented (S.fmap w.inc) := by
  obtain ⟨T,hT⟩ := count_comp S
  refine ⟨T.fmap w.inc, ?_⟩
  simp [isCompl_iff, disjoint_iff, codisjoint_iff, ← fmap_inf, ← fmap_sup,
    hT.inf_eq_bot, hT.sup_eq_top]

lemma valH (u : ℝ) : (u • Pole.H).Valid F := Pole.Valid.H.smul _

lemma cap_nonneg (F : Level) (c : Coords σ) : 0 ≤ cap F c :=
  mul_nonneg c.volume_nonneg (Nat.cast_nonneg _)

lemma len_room (c : Coords σ) (F : Level) (p) :
    len (room c F p) = cap F c * p.width⁺ := by
  rw [CountCat.len_eq, weight_room]
  exact ENNReal.toReal_ofReal
    (mul_nonneg (cap_nonneg F c) (posPart_nonneg _))

lemma len_wire (F : Level) (c : Coords σ) (u) :
    len (wire F c u) = cap F c * u⁺ := by simp [wire, len_room]

lemma World.len_tape (w : World σ F) (c : Coords σ) (u) :
    len (w.tape c u) = cap F c * u⁺ :=
  (w.lenPres _).trans (len_wire ..)

variable {u v z : ℝ}

section
variable {A B : ℕ → Type} {M : ∀ n, Matrix (B n) (A n) Qbar}

lemma Allowed.mono (hM : Allowed σ F u M) (h : u ≤ v) : Allowed σ F v M :=
  ⟨hM.bound.mono (smul_le_smul_of_nonneg_right h Pole.H_nonneg), hM.entire⟩

lemma Allowed.mb (hM : Allowed σ F (v-u) M) :
    MatBound σ F (v • Pole.H - u • Pole.H) M := by
  rw [← sub_smul]
  exact hM.bound

lemma Allowed.one [∀ n, DecidableEq (A n)] (hu : 0 ≤ u) :
    Allowed σ F u (1 : ∀ n, Matrix (A n) (A n) Qbar) := by
  refine ⟨MatBound.one.mono (smul_nonneg hu Pole.H_nonneg), Eventually.of_forall ?_⟩
  intro n i j
  simp only [Pi.one_apply, Matrix.one_apply]
  split
  · exact isIntegral_one
  · exact isIntegral_zero

lemma Inj.one [∀ n, DecidableEq (A n)] [∀ n, Fintype (A n)] :
    Inj σ (1 : ∀ n, Matrix (A n) (A n) Qbar) :=
  Eventually.of_forall fun n _ _ e ↦ by simpa using e

end

variable {c d e : Coords σ} {M : Mat c d} {N : Mat d e}

lemma mono_roomMap {p q} (hp : Pole.Valid p F) (hq : Pole.Valid q F)
    (hM : MatBound σ F (q-p) M) (hi : Inj σ M) :
    Mono (roomMap c d F p q M) := by
  refine CountCat.mono_of_app (fun I x y h ↦ ?_)
  obtain ⟨a,ha,rfl⟩ := roomRead_surj hp x
  obtain ⟨b,hb,rfl⟩ := roomRead_surj hp y
  rw [roomMap_read hp hq hM ha, roomMap_read hp hq hM hb,
    roomRead_eq hq (hM.run ha) (hM.run hb)] at h
  rw [roomRead_eq hp ha hb]
  refine nonpos_iff_eq_zero.mp (le_trans (cost_le_of_fibers ?_) h.le)
  filter_upwards [hi] with n hn i j h
  exact hn (by simpa [run, Matrix.mulVec_sub] using h)

lemma mono_feed (hM : Allowed σ F (v-u) M) (hi : Inj σ M) : Mono (feed F u v M) :=
  mono_roomMap (valH _) (valH _) hM.mb hi

lemma feed_comp (hM : Allowed σ F (v-u) M) (hN : Allowed σ F (z-v) N) :
    feed F u v M ≫ feed F v z N = feed F u z (fun n ↦ N n * M n) :=
  roomMap_comp (valH _) (valH _) (valH _) hM.mb hN.mb

lemma feed_one [∀ n, DecidableEq (c n)] :
    feed F u u (1 : Mat c c) = 𝟙 _ := by
  rw [feed, roomMap_one (valH _) (valH _) le_rfl, roomIncl_refl (valH _)]

namespace World

variable (w : World σ F)

lemma mono_through (hM : Allowed σ F (v-u) M) (hi : Inj σ M) :
    Mono (w.through u v M) := by
  have := mono_feed hM hi
  unfold through
  infer_instance

lemma through_comp (hM : Allowed σ F (v-u) M) (hN : Allowed σ F (z-v) N) :
    w.through u v M ≫ w.through v z N = w.through u z (fun n ↦ N n * M n) := by
  simp only [through, ← Functor.map_comp, feed_comp hM hN]

lemma through_one [∀ n, DecidableEq (c n)] :
    w.through u u (1 : Mat c c) = 𝟙 _ := by simp [through, feed_one]

variable (c)

def widen (u v : ℝ) : w.tape c u ⟶ w.tape c v :=
  w.through u v (1 : Mat c c)

lemma mono_widen (h : u ≤ v) : Mono (w.widen c u v) :=
  w.mono_through (.one (sub_nonneg.mpr h)) .one

variable {c}

lemma widen_through (hu : u ≤ v) (hM : Allowed σ F (z-v) M) :
    w.widen c u v ≫ w.through v z M = w.through u z M := by
  rw [widen, through_comp _ (.one (sub_nonneg.mpr hu)) hM]
  simp

lemma through_widen (hM : Allowed σ F (v-u) M) (hz : v ≤ z) :
    w.through u v M ≫ w.widen d v z = w.through u z M := by
  rw [widen, through_comp _ hM (.one (sub_nonneg.mpr hz))]
  simp

variable (c)

variable [Good w]

lemma pull_widen_anchor (hu : 0 ≤ u) (hv : u ≤ v) (p) :
    (w.anchor c v p).pull (w.widen c u v) = w.anchor c u p :=
  w.pull_anchor hu hv (.one (sub_nonneg.mpr hv)) .one p

end World

end BSD.P2.Primary

end OAI.NumberTheory.BirchSwinnertonDyer
