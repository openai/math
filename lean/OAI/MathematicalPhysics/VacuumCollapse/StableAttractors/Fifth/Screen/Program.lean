module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen.PlateKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentToneKit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen.Picard
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.SendAlbum

/-!
# Programs for whole songs

From Picard calibration and single-mode estimates, the album assembled in
`Palette` for a song is valid; and at each seat the signed forces produced by
that spot match the superposition of single-mode sources (`Seated.tone_blend`).
Used in `SeatWave` for the actual emitted wave equation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen

set_option autoImplicit false

noncomputable section

open scoped Dominance Est EvRW Price

open Ep (K)
open scoped Accelerate EstAuto

/-! ## Booking modes -/

variable [Epoch] {c : Tint} {p : ℋ (Canvas c)} {q : ℋ (Seat c)} {s : ℋ Song}

/-- Admissible song for this canvas. -/
@[expose] public def Book (p : ℋ (Canvas c)) (s : ℋ Song) := Song.Valid s p.aim c

public theorem Book.card (hs : Book p s) : K.Bd 100 (Nat.cast (R := ℝ) (terms s).card) := by
  simp only [terms, Finset.card_product, Multiset.card_toEnumFinset, Nat.cast_mul]
  est [Song.Valid.card hs]

public structure Pitch (p : ℋ (Canvas c)) (n : ℋ Term) : Prop where
  wide : Wide p n.k
  coeff : K.Bd 100 n.coeff

variable {n : ℋ Term}

public theorem Ready.pitch (hp : Ready p) (hs : Book p s) (hn : Ev (n ∈ terms s)) : Pitch p n := by
  have hm : Ev (n.1.1 ∈ s) := hn.mono fun h =>
    Multiset.mem_of_mem_toEnumFinset (Finset.mem_product.mp h).1
  exact ⟨hp.wide (Song.Valid.band hs _ hm), (Song.Valid.bound hs _ hm).coord _⟩

section
variable [Ladder]

theorem Wide.factor_bd {k : ℋ (X 3)} (hk : Wide p k) : K.Bd 0 (factor k) := by
  unfold factor
  dominance only [gaps c, hk.ell_mag, hk.ell_pos]

public theorem Pitch.amount (hn : Pitch p n) : K.Bd 100 n.amount := by
  unfold Term.amount
  est [hn.wide.factor_bd, hn.coeff]

theorem Pitch.power (hn : Pitch p n) : K.Bd 101 n.power := by
  unfold Term.power
  est [hn.amount, hn.wide.ell_mag.bd, gaps c]

end

/-! ## Programs -/

omit [Epoch] in
theorem packets_sum {ι : Type} (t : Finset ι) (z : ι → ℂ) (a : ι → FlashAtom) :
    ((packets t z a).map FlashAtom.p).sum = ∑ j ∈ t, z j • (a j).p := by
  simp only [packets, Multiset.map_map]
  rfl

theorem pixel_glyph [Cur] (m : Pixel) (i : Bool) :
    m.spot.glyph i = (m.atom i).p := by
  simp [Spot.glyph, Pixel.spot]

namespace Seat

variable [Cur] (q : Seat c)

/-- Intermediate spot with just one unscaled B atom. -/
def clip (n : Term) : Spot :=
  { q.blank with atoms
      | false => packets mesh (fun j => q.weight j) q.left
      | true => {q.right n} }

/-- One unit pixel under the mesh. -/
def dot (n : Term) (σ : Bool) (j : ℕ) : Pixel :=
  q.sample n.k (q.payload n.k n.2) σ j

theorem clipB (n : Term) : (q.clip n).glyph true = (q.right n).p := by
  simp [clip, Spot.glyph]

theorem spotB (s : Song) :
    (q.spot s).glyph true = ∑ n ∈ terms s, n.power • (q.clip n).glyph true := by
  simp only [clipB]
  exact packets_sum _ _ _

theorem dotB (n : Term) (σ : Bool) (j : ℕ) :
    (q.clip n).glyph true = (q.dot n σ j).spot.glyph true := by
  rw [clipB, pixel_glyph]
  rfl

end Seat

/-! ## Shading single atoms -/

theorem unit_atom {m : ℋ Pixel} (hm : Snippet c m) (i : Bool) :
    FlashAtom.Valid c (m.base.fastDir i) (Ep.spotY m.base i) (m.atom i) :=
  hm.ready.atom i _ (.all (Multiset.mem_singleton.mpr rfl))

theorem shade_amp [Cur] (z : ℂ) (a : FlashAtom) (f : X 3) :
    (shade z a).amp c f = fun y => z • a.amp c f y := by
  funext y
  simp only [FlashAtom.amp, FlashAtom.phase, shade, Pi.smul_apply, smul_eq_mul]
  exact mul_left_comm ..

theorem shade_valid {m : ℋ Pixel} (hm : Snippet c m) (i : Bool)
    {z : ℋ ℂ} (hz : K.Bd 1000 z) :
    FlashAtom.Valid c (m.base.fastDir i) (Ep.spotY m.base i) (shade z (m.atom i)) where
  mag := (unit_atom hm i).mag
  sym y := by
    simp only [shade_amp]
    est [hm.amp i y]
  support y hy a := (hz.smul ((unit_atom hm i).support y hy (a-1000))).mono (by price)

/-! ## Validity of programs -/

def Rack (q : ℋ (Seat c)) (i : Bool) (w : ℋ (Multiset FlashAtom)) : Prop :=
  K.Bd 1000 (Nat.cast (R := ℝ) w.card) ∧
    ∀ a : ℋ FlashAtom, Ev (a ∈ w) →
      FlashAtom.Valid c (q.blank.fastDir i) (Ep.spotY q.blank i) a

theorem rack {ι : Type} [Nonempty ι] {t : ℋ (Finset ι)} {z : ℋ (ι → ℂ)}
    {a : ℋ (ι → FlashAtom)} {i : Bool} (ht : K.Bd 1000 (Nat.cast (R := ℝ) t.card))
    (h : ∀ j : ℋ ι, Ev (j ∈ t) →
      FlashAtom.Valid c (q.blank.fastDir i) (Ep.spotY q.blank i) (shade (z j) (a j))) :
    Rack q i (packets t z a) := by
  refine ⟨?_, fun a' ha' => ?_⟩
  · simpa only [packets, Multiset.card_map, Finset.card] using ht
  obtain ⟨j, he⟩ := Ev.exists_iff.mp (ha'.mono fun hm => Multiset.mem_map.mp hm)
  obtain ⟨hj, he⟩ := Ev.and_iff.mp he
  evrw [← he]
  exact h j hj

omit [Epoch] in
theorem first : Ev (0 ∈ mesh) :=
  .all (Finset.mem_range.mpr (Nat.ceil_pos.mpr K.pos))

namespace Seated

-- Use any valid filler to check the left packets, independent of notes.

variable [PlateKit] (hq : Seated q)
include hq

theorem basis {j : ℋ ℕ} (hj : Ev (j ∈ mesh)) :
    Snippet c (q.sample q.aim.ξ 0 true j) :=
  (PlateKit.mode hq hq.central (b := 0) (by intro; est)).sample true hj

theorem of_rack
    {atoms : ℋ (Bool → Multiset FlashAtom)} (h : ∀ i, Rack q i (atoms i)) :
    Spot.Ready c { q.blank with atoms := atoms } := by
  have h₀ := (hq.basis first).ready
  exact ⟨h₀.tint, h₀.loom, h₀.time, h₀.space, h₀.dir, fun i => (h i).1, fun i => (h i).2⟩

theorem left :
    Rack q false (packets mesh (fun j => q.weight j) q.left) := by
  refine rack (PlateKit.card.mono (by norm_num)) fun j hj => ?_
  have hz : K.Bd 1000 (Complex.ofReal (q.weight j)) := by dominance only [PlateKit.weight hq j]
  exact shade_valid (hq.basis hj) false hz

variable [Ladder] [Ep.PrismWindow]

theorem dot (hn : Pitch q.page n)
    (σ : Bool) {j : ℋ ℕ} (hj : Ev (j ∈ mesh)) :
    Snippet c (q.dot n σ j) :=
  (hq.payload_mode hn.wide _).sample σ hj

public theorem spot_ready (hs : Book q.page s) :
    Spot.Ready c (q.spot s) := by
  apply hq.of_rack
  rintro (_ | _)
  · exact hq.left
  · refine rack (hs.card.mono (by norm_num)) fun n hn => ?_
    have hn := hq.pitch hs hn
    exact shade_valid (hq.dot hn true first) true (hn.power.mono (by norm_num))

theorem clip_ready (hn : Pitch q.page n) :
    Spot.Ready c (q.clip n) := by
  apply hq.of_rack
  rintro (_ | _)
  · exact hq.left
  · change Rack q true {q.right n}
    constructor
    · simp only [Multiset.card_singleton]
      est
    intro a ha
    simp only [Multiset.mem_singleton] at ha
    evrw [ha]
    exact unit_atom (hq.dot hn true first) true

end Seated

/-! ## Album -/

namespace Ready

variable (hp : Ready p)
include hp

theorem dedicated :
    Ev (∀ i ∈ p.aim.slots, ∀ j ∈ p.aim.slots, i ≠ j →
      (p.aim.loom i).sender = true → p.aim.loom i ≠ p.aim.loom j) := by
  by_cases h : c = .act
  · subst c
    evt [hp.trip, hp.distinct rfl] with ht hd
    have hf : ¬ p.aim.trip = true := fun hh => by cases ht hh
    simp only [Aim.slots, ite_eq_right hf, Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl | rfl) _ (rfl | rfl) hn _
    · exact (hn rfl).elim
    · exact hd
    · exact hd.symm
    · exact (hn rfl).elim
  · have hf : c.sender ≠ true := by
      cases c
      · decide
      · decide
      · exact (h rfl).elim
    evt [hp.loom] with hl
    intro i _ _ _ _ hs
    exact (hf ((hl i).2.symm.trans hs)).elim

variable [Ladder] [Ep.PrismWindow] [PlateKit]

theorem ready_slot (hs : Book p s) (j : ℋ (Fin 3)) (hj : Ev (j ∈ p.aim.slots)) :
    Spot.Ready c (p.aim.spot s j) := by
  evrw [hp.spot_eq]
  exact (hp.seat hj).spot_ready hs

public theorem ready (hs : Book p s) (t : ℋ Spot) (ht : Ev (t ∈ p.aim.album s)) :
    Spot.Ready c t := by
  obtain ⟨j, hj⟩ := Ev.exists_iff.mp (ht.mono fun h => Multiset.mem_map.mp h)
  obtain ⟨hj, he⟩ := Ev.and_iff.mp hj
  evrw [← he]
  exact hp.ready_slot hs j hj

public theorem album (hs : Book p s) : Album.Valid (p.aim.album s) := by
  refine Album.Valid.map ?_ (fun j hj => ⟨c, hp.ready_slot hs j hj⟩) ?_
  · obtain ⟨_, he⟩ := Ev.exists_const p.aim.slots
    evrw [he]
    est
  · intro i j
    obtain ⟨i, hi⟩ := Ev.exists_const i
    obtain ⟨j, hj⟩ := Ev.exists_const j
    evrw [hi, hj]
    intro hi hj ne
    constructor
    · exact fun _ => hp.sep i j hi hj (Ev.const_iff.mp ne)
    · evt [hp.dedicated, hi, hj, ne] with hd hi hj ne
      exact hd i hi j hj ne

end Ready

/-! ## Bilinear screen superposition -/

omit [Epoch] in
theorem similar {f g : ℋ Glyph} (h : Ev (f = g)) : K.Similar f g := by
  evrw [h]
  exact fun _ => Scale.Negl.refl

variable [Ladder] [Ep.PrismWindow] [PlateKit]

namespace Seated

variable [Ep.ToneKit] (hq : Seated q) {v : ℋ Low} (hv : Low.Good v) (i : ℋ ℤ)
include hq hv

open Ep (tone)

theorem superB (hs : Book q.page s) (σ : Bool) {x : ℋ (X 4)} (hx : Here x) :
    K.Negl (tone c.sender i v (q.spot s) σ x -
      ∑ n ∈ terms s, n.power • tone c.sender i v (q.clip n) σ x) := by
  have h := (Ep.ToneKit.law (hq.spot_ready hs) i σ).superpose hv true
    (terms s) ⟨_, hs.card⟩ Term.power q.clip
    (fun n hn => ⟨_, (hq.pitch hs hn).power⟩)
    (fun n hn => hq.clip_ready (hq.pitch hs hn))
    (.all fun _ _ => ⟨rfl, rfl⟩)
    (similar (.all (q.spotB s))) (fun _ _ => similar (.all rfl)) hx
  simpa only [Bool.or_true, ↓reduceIte] using h

theorem superA (hn : Pitch q.page n) (σ : Bool) {x : ℋ (X 4)} (hx : Here x) :
    K.Negl (tone c.sender i v (q.clip n) σ x -
      ∑ j ∈ mesh, q.weight j • actual c v i (q.dot n σ j) x) := by
  have hg : Ev ((q.clip n).glyph false =
      ∑ j ∈ mesh, (q.weight j : ℂ) • (q.dot n σ j).spot.glyph false) := by
    have e : Ev (∀ j, (q.dot n σ j).atom false = q.left j) :=
      Ev.forall_iff.mpr fun j => (hq.payload_mode hn.wide n.2).sample_left σ j
    evt [e]
    simp only [pixel_glyph, e]
    exact packets_sum mesh (fun j => q.weight j) q.left
  have hm (j : ℋ ℕ) : K.Modt (Complex.ofReal (q.weight j)) := by
    dominance only [PlateKit.weight hq j]
  have h := (Ep.ToneKit.law (hq.clip_ready hn) i σ).superpose hv false
    mesh ⟨_, PlateKit.card⟩ (fun j => q.weight j) (fun j => (q.dot n σ j).spot)
    (fun j _ => hm j) (fun j hj => (hq.dot hn σ hj).ready)
    (.all fun _ _ => ⟨rfl, rfl⟩)
    (similar hg) (fun j _ => similar (.all (q.dotB n σ j))) hx
  simp only [Complex.star_def, Complex.conj_ofReal, ite_self, Complex.coe_smul] at h
  exact h

theorem clip_blend (hn : Pitch q.page n) {x : ℋ (X 4)} (hx : Here x) :
    K.Negl ((∑ σ, n.power • tone c.sender i v (q.clip n) σ x) -
      n.amount • q.blend n.k (q.payload n.k n.2) (actual c v i) x) := by
  have h : K.Negl ((∑ σ, tone c.sender i v (q.clip n) σ x) -
      ∑ σ, ∑ j ∈ mesh, q.weight j • actual c v i (q.dot n σ j) x) := by
    simp only [← Finset.sum_sub_distrib]
    exact negl_slots fun σ _ => hq.superA hv i hn σ hx
  intro a
  refine ((hn.power.smul (h (a - 101))).mono (by price)).congr (.all ?_)
  intro
  rw [smul_sub, ← Finset.smul_sum]
  unfold Term.power Seat.blend
  rw [smul_comm n.amount, ← smul_assoc]
  rfl

/-- The forcing for our entire program is exactly what we needed:
first split out the program on B as a sum over notes and columns
(`superB`), then recognize the A mesh superposition defining
each single-mode source (`superA`, `clip_blend`). -/
public theorem tone_blend (hs : Book q.page s) {x : ℋ (X 4)} (hx : Here x) :
    K.Negl ((∑ σ, tone c.sender i v (q.spot s) σ x) -
      ∑ n ∈ terms s, n.amount • q.blend n.k (q.payload n.k n.2) (actual c v i) x) := by
  have h : K.Negl ((∑ σ, tone c.sender i v (q.spot s) σ x) -
      ∑ n ∈ terms s, ∑ σ, n.power • tone c.sender i v (q.clip n) σ x) := by
    simp only [Finset.sum_comm (t := (Finset.univ : Finset Bool)), ← Finset.sum_sub_distrib]
    exact negl_slots fun σ _ => hq.superB hv i hs σ hx
  refine h.trans ?_
  simp only [← Finset.sum_sub_distrib]
  exact .hsum ⟨_, hs.card⟩ fun n hn => hq.clip_blend hv i (hq.pitch hs hn) hx

end Seated

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen
