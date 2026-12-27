module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Marker.Ops

/-!
# A single marker at real width

Here we split off the *shape* of a single marker's operations and laws,
with aperture generalized to an arbitrary positive real. Same interface
(laws and frequency vocabulary deliberately repeat `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Marker`,
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Marker.Ops` as applicable); this leaves the multi-marker `Ops`/ports layer
lightweight, not needing to know about the generality in which the
phase recovery argument will work.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump

open Marker

/-- Aperture of a console. -/
@[ext]
structure Pitch where
  aperture : ℝ
  aperture_pos : 0 < aperture

def Pitch.ofOri (u : Ori) : Pitch := ⟨u.aperture, u.aperture_pos⟩

instance : Coe Ori Pitch := ⟨Pitch.ofOri⟩
instance : Coe Marker Pitch := ⟨fun m => (m.ori : Pitch)⟩

namespace Pitch

variable (a : Pitch)

def span : NonemptyInterval ℝ := ⟨(0, a.aperture), a.aperture_pos.le⟩

def clip (x : ℝ) := max 0 (min a.aperture x)

def head (x : ℝ) : NonemptyInterval ℝ := ⟨(0, a.clip x), le_max_left ..⟩

def flipI (I : NonemptyInterval ℝ) := NonemptyInterval.pure a.aperture - I

end Pitch

/-- A stereo holds operations of both orientations. -/
structure Stereo (K R : Type*) where
  proj : Bool → NonemptyInterval ℝ → R
  repl : Bool → K → NonemptyInterval ℝ → R

namespace Stereo

variable {K R : Type*}

def tay (s : Stereo K R) (u : Pitch) (b) (a) (d) := s.repl b a (u.head d)

variable [Zero K] [Inv K] [Ring R]

structure Laws (s : Stereo K R) (u : Pitch) (good : K → Prop) : Prop where
  proj_eq (b I) : s.proj b I = s.tay u b 0 I.snd - s.tay u b 0 I.fst
  proj_span (b) : s.proj b u.span = 1
  proj_flip (b I) : s.proj (!b) (u.flipI I) = s.proj b I
  tay_zero (b d) : s.tay u b 0 d = s.proj b (u.head d)
  tay_absorb (b c) {d e} (h : d ≤ e) :
    s.tay u b c d * s.tay u b c e = s.tay u b c d
  proj_repl {b c I} (h : I ≤ u.span) (h' : I.fst = 0 ∨ good c) :
    s.proj b I * s.repl b c I = s.repl b c I
  repl_proj {b c I} (h : I ≤ u.span) (h' : I.fst = 0 ∨ good c) :
    s.repl b c I * s.proj b I = s.proj b I
  repl_tay {b c I} (h : I ≤ u.span) (h' : I.fst = 0 ∨ good c) :
    s.repl b c I * s.tay u b c I.length = s.repl b c I
  tay_repl {b c I} (h : I ≤ u.span) (h' : I.fst = 0 ∨ good c) :
    s.tay u b c I.length * s.repl b c I = s.tay u b c I.length
  repl_flip {b c I} (h : I ≤ u.span) (hc : good c) :
    s.repl (!b) c⁻¹ (u.flipI I) = s.repl b c I
  tay_absorb' (b c) {d e} (h : d ≤ e) :
    s.tay u b c e * s.tay u b c d = s.tay u b c d

def pack (s : Marker → Stereo K R) : Ops K R where
  proj u := (s u.marker).proj u.rev
  repl u := (s u.marker).repl u.rev

def unpack (O : Ops K R) (m : Marker) : Stereo K R where
  proj b := O.proj ⟨m,b⟩
  repl b := O.repl ⟨m,b⟩

theorem pack_laws (s : Marker → Stereo K R) (good) (h : ∀ m, (s m).Laws m good)
    (hcomm : ∀ m n, m ≠ n → ∀ b b' c c' I J, Commute ((s m).repl b c I) ((s n).repl b' c' J)) :
    (pack s).Laws good where
  proj_eq u := (h u.marker).proj_eq u.rev
  proj_span u := (h u.marker).proj_span u.rev
  proj_flip u := (h u.marker).proj_flip u.rev
  tay_zero u := (h u.marker).tay_zero u.rev
  tay_absorb u := (h u.marker).tay_absorb u.rev
  tay_absorb' u := (h u.marker).tay_absorb' u.rev
  proj_repl {u} := (h u.marker).proj_repl (b := u.rev)
  repl_proj {u} := (h u.marker).repl_proj (b := u.rev)
  repl_tay {u} := (h u.marker).repl_tay (b := u.rev)
  tay_repl {u} := (h u.marker).tay_repl (b := u.rev)
  repl_flip {u} := (h u.marker).repl_flip (b := u.rev)
  repl_comm {u v} ne := hcomm _ _ ne u.rev v.rev

theorem unpack_laws {O : Ops K R} {good} (h : O.Laws good) (m) :
    (unpack O m).Laws m good where
  proj_eq b := h.proj_eq ⟨m, b⟩
  proj_span b := h.proj_span ⟨m, b⟩
  proj_flip b := h.proj_flip ⟨m, b⟩
  tay_zero b := h.tay_zero ⟨m, b⟩
  tay_absorb b := h.tay_absorb ⟨m, b⟩
  tay_absorb' b := h.tay_absorb' ⟨m, b⟩
  proj_repl {b} := h.proj_repl (u := ⟨m, b⟩)
  repl_proj {b} := h.repl_proj (u := ⟨m, b⟩)
  repl_tay {b} := h.repl_tay (u := ⟨m, b⟩)
  tay_repl {b} := h.tay_repl (u := ⟨m, b⟩)
  repl_flip {b} := h.repl_flip (u := ⟨m, b⟩)

end Stereo
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump
