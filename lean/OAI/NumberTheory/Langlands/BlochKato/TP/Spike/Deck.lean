module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Pack
public import OAI.NumberTheory.Langlands.BlochKato.TP.BandBasic
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Ring
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Engine
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone

/-!
# Projective translation in the finite spectrum

A family of multipliers serves to extend plain wires to arithmetic poles.
We need to get the intersection law only on positive bands.
See `Pack.meet`: after translating p ⊓ q to plain position, full meet
reduces to the case of one arithmetic axis over a plain background.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spike

open Pack Pad

variable {P R : Type} [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]
variable [CommRing R] {n : ℕ}

/-- Approximate representation of projective translations.
`T p` is charged `offset p` and shifting costs a zero-box correction. -/
structure Projective (B : Budget R (Flat n)) (T : Local P n → R) : Prop where
  zero : T 0 = 1
  inv (p) : T p * T (-p) = 1
  off (p) : T (offset p) = T p
  cost (p) : T p ∈ B.box (cover (offset p))
  cor (p q) : ∃ z ∈ B.box 0, T p * T q = T (p+q) * z
  static (p) : B.Static (T p)

variable (B : Budget R (Flat n)) (T : Local P n → R)

/-- Extended box candidates (not necessarily correct at zero frequency). -/
def deck (p : Local P n) : AddSubgroup R :=
  (B.box (strip p)).map (AddMonoidHom.mulLeft (T p))

lemma mem_deck {p : Local P n} {x : R} :
    x ∈ deck B T p ↔ ∃ y ∈ B.box (strip p), T p * y = x := Iff.rfl

def line (I : Band) (p : Local P n) : AddSubgroup R :=
  B.part I ⊓ deck B T p

namespace Projective

variable {B T} (h : Projective B T) {p q : Local P n} {x y : R}
include h

lemma mul (hx : x ∈ deck B T p) (hy : y ∈ deck B T q) : x*y ∈ deck B T (p+q) := by
  rw [mem_deck] at hx hy ⊢
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨y, hy, rfl⟩ := hy
  obtain ⟨z, hz, e⟩ := h.cor p q
  exact ⟨z*(x*y), by simpa using B.mul_mem hz (B.mul_mem hx hy),
    by rw [← mul_assoc, ←e, mul_mul_mul_comm]⟩

lemma cut (hx : x ∈ deck B T p) (r) : B.cut r x ∈ deck B T p := by
  rw [mem_deck] at hx
  obtain ⟨x, hx, rfl⟩ := hx
  exact (mem_deck ..).mpr ⟨_, B.cut_mem r hx, (h.static p r x).symm⟩

lemma own (p) : T p ∈ deck B T (offset p) := by
  rw [mem_deck, h.off, strip_offset]
  exact ⟨_, B.one_mem, mul_one _⟩

lemma back (p x) : T (-p) * (T p * x) = x := by
  rw [← mul_assoc, mul_comm (T _), h.inv, one_mul]

lemma line_shift {I : Band} (q) :
    x ∈ line B T I p ↔ T q * x ∈ line B T I (offset q + p) := by
  constructor
  · exact fun hx => ⟨(h.static q).mul_mem_part hx.1, h.mul (h.own q) hx.2⟩
  · intro hx
    rw [←h.back q x]
    exact ⟨(h.static _).mul_mem_part hx.1,
      by simpa using h.mul (h.own (-q)) hx.2⟩

lemma line_image (I : Band) (p) :
    (line B T I p : Set R) = (T p * ·) '' (B.wire I (strip p) : Set R) := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := (mem_deck ..).mp hx.2
    exact ⟨y, ⟨h.back p y ▸ (h.static _).mul_mem_part hx.1, hy⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(h.static p).mul_mem_part hx.1, (mem_deck ..).mpr ⟨_, hx.2, rfl⟩⟩

section
variable {E : Point} [Module E.R R]
variable (he : ∀ p, E.Equivar (T p * ·))
include he

lemma line_compact (I p) (hc : E.Compact (B.wire I (strip p) : Set R)) :
    E.Compact (line B T I p : Set R) := by
  rw [h.line_image]
  exact hc.image (he _)

lemma line_size (I p) :
    E.h (line B T I p : Set R) {0} = E.h (B.wire I (strip p) : Set R) {0} := by
  rw [h.line_image, ←(he _).h_preimage]
  congr 1
  ext x
  exact ⟨fun hx => by
    change T p * x = 0 at hx
    rw [←h.back p x, hx, mul_zero]; rfl,
    by rintro (_ : _ = _); subst x; exact mul_zero _⟩
end

variable [IsOrderedAddMonoid P]

lemma bound (p) : deck B T p ≤ B.box (cover p) := by
  intro x hx
  rw [mem_deck] at hx
  obtain ⟨x, hx, rfl⟩ := hx
  simpa [←cover_add, split] using B.mul_mem (h.cost p) hx

lemma test :
    x ∈ deck B T p ↔ ∀ q, T q * x ∈ B.box (cover (offset q + p)) := by
  refine ⟨fun hx q => h.bound _ (h.mul (h.own q) hx), fun hg => ?_⟩
  have e : offset (-p)+p = box (strip p) := by
    rw [map_neg, neg_add_eq_iff_eq_add]
    exact (split p).symm
  rw [mem_deck]
  exact ⟨_, by simpa only [e, cover_box] using hg (-p),
    by rw [←mul_assoc, h.inv, one_mul]⟩

lemma mono : Monotone (deck B T) := fun _ _ hp _ hx => h.test.mpr fun q =>
  B.box_mono (cover_mono (by gcongr)) (h.test.mp hx q)

lemma line_mono (I) : Monotone (line B T I) :=
  fun _ _ hp => inf_le_inf_left _ (h.mono hp)

lemma plain (b) : deck B T (box b) = B.box b := by
  apply le_antisymm
  · simpa using h.bound (box b)
  · intro x hx
    apply h.test.mpr
    intro q
    rw [cover_add]
    exact B.mul_mem (h.cost q) hx

lemma line_plain (I b) : line B T I (box b) = B.wire I b := by rw [line, h.plain]; rfl

lemma line_meet {I} (hs : SlotInf (line B T I)) (p q) :
    line B T I (p ⊓ q) = line B T I p ⊓ line B T I q :=
  meet p q _ (h.line_mono I)
    (by simp_rw [h.line_plain]; exact B.wire_inf I)
    hs (fun _ => ⟨_, fun _ _ => h.line_shift _⟩)

end Projective

/-- Union of positive bands. -/
def warm : AddSubgroup R where
  carrier := {x | ∃ I : Band, I.Pos ∧ x ∈ B.part I}
  zero_mem' := ⟨_, Band.high_pos, AddSubgroup.zero_mem _⟩
  neg_mem' := by rintro x ⟨I, hi, hx⟩; exact ⟨I, hi, AddSubgroup.neg_mem _ hx⟩
  add_mem' := by
    rintro x y ⟨I, hi, hx⟩ ⟨J, hj, hy⟩
    exact ⟨⟨_, _, (lt_min hi hj).le, (min_le_left ..).trans (I.lo_le_hi.trans (le_max_left _ J.hi)),
      I.hi_pos.trans_le (le_max_left ..)⟩, lt_min hi hj,
      AddSubgroup.add_mem _
        (B.part_mono ⟨min_le_left .., le_max_left ..⟩ hx)
        (B.part_mono ⟨min_le_right .., le_max_right ..⟩ hy)⟩

open Spec

variable {A : Type} {b : A → Flat n} {eqs : Set (Word A)}
variable [IsOrderedAddMonoid P]

/-- Upgrade criterion: slot intersections plus charge costs for actors. -/
lemma upgrade (O : Output (Frame.plain (Axes n)) b eqs False)
    (F : Frame (Axes n) (Local P n)) (charge : A → Local P n)
    (T : Local P n → O.X)
    (hj : F.j = box)
    (hw : ∀ i p, (Frame.plain (Axes n)).width i (strip p) = F.width i p)
    (h : Projective O.M.B T)
    (hs : ∀ I : Band, I.Pos → SlotInf (line O.M.B T I))
    (hc : ∀ t, O.M.actor t ∈ deck O.M.B T (charge t)) :
    Nonempty (Upgrade F charge O) :=
  ⟨{ wide := fun p => warm O.M.B ⊓ deck O.M.B T p
     mono := fun _ _ hp => inf_le_inf_left _ (h.mono hp)
     inf_mem := by
      intro p q x hx hy
      obtain ⟨I, hi, hx'⟩ := hx.1
      have : x ∈ line O.M.B T I (p ⊓ q) := by
        rw [h.line_meet (hs I hi)]
        exact ⟨⟨hx', hx.2⟩, ⟨hx', hy.2⟩⟩
      exact ⟨hx.1, this.2⟩
     mul_mem := by
      rintro p q x y ⟨⟨I, hi, hx⟩, h₁⟩ ⟨⟨J, hj, hy⟩, h₂⟩
      exact ⟨⟨I+J, add_pos hi hj, O.M.B.mul_mem_part hx hy⟩, h.mul h₁ h₂⟩
     cut_mem := by
      rintro p x r ⟨⟨I, hi, hx⟩, h₁⟩
      exact ⟨⟨I, hi, O.M.B.cut_mem_part _ hx⟩, h.cut h₁ _⟩
     kill := by
      intro i p hp x hx
      obtain ⟨y, hy, rfl⟩ := (mem_deck ..).mp hx.2
      rw [O.valid.kill i _ (by rw [hw]; exact hp) _ hy, mul_zero]
     plain := by
      intro I hi x hx p
      rw [hj, h.plain]
      exact ⟨fun h => h.2, fun h => ⟨⟨I, hi, hx⟩, h⟩⟩
     shift := by
      rintro p x t ⟨⟨I, hi, hx⟩, h₁⟩
      exact ⟨⟨I, hi, (O.valid.static t).mul_mem_part hx⟩, h.mul (hc t) h₁⟩ }⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Spike
