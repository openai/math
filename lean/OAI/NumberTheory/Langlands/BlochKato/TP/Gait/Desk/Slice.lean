module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Valid.Hinge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Sounds
import Mathlib.Tactic.Abel

/-!
# Prefix operations via slice

Singleton port prefixes, replacement intermediate model
(compare LAU and AV).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable {D : Cadre K} {dye : D.Pigment} {B : Braid D dye} {T : TanShift D.E}
variable {d : Desk K} {u v w : Pole K}

namespace Valid

variable (h : d.Valid) (e : D.b = d.b) (he : B.Endorsed T)
include h e he

/-- A larger pulse has the smaller pulse as prefix iff they differ
(up to rise) by a chamber pulse. -/
lemma slicer_eq_iff (x : ℕ) (hu : d.Nice u) (le : u ≤ v)
    (y : B.Plot T (d.pad x v)) (z : B.Plot T (d.pad x u)) :
    d.slicer (B.cut T) x u v y = z ↔
    y - B.rise T _ _ z ∈ LinearMap.range (B.rise T (d.chamber x u v) _) :=
  he.cut_iff (h.slice_split e x hu le) y z

lemma slicer_rise (x : ℕ) (hu : d.Nice u) (le : u ≤ v)
    (y : B.Plot T (d.pad x u)) :
    d.slicer (B.cut T) x u v (B.rise T _ _ y) = y := by
  rw [h.slicer_eq_iff e he x hu le, sub_self]
  exact Submodule.zero_mem _

lemma slicer_refl (x : ℕ) (hu : d.Nice u)
    (y : B.Plot T (d.pad x u)) :
    d.slicer (B.cut T) x u u y = y := by
  simpa only [he.rise_refl (h.pad_high e x hu.1)] using h.slicer_rise e he x hu le_rfl y

omit h e in
private lemma rise_square {a b c d' : ℕ →₀ Pole K} (ha : BoxHigh D.b a)
    (ab : a ≤ b) (bd : b ≤ d') (ac : a ≤ c) (cd : c ≤ d') (y) :
    B.rise T b d' (B.rise T a b y) = B.rise T c d' (B.rise T a c y) :=
  (he.rise_trans ha ab bd y).trans (he.rise_trans ha ac cd y).symm

lemma slicer_trans (x : ℕ) (hu : d.Nice u) (hv : d.Nice v)
    (le : u ≤ v) (le' : v ≤ w) (y : B.Plot T (d.pad x w)) :
    d.slicer (B.cut T) x u v (d.slicer (B.cut T) x v w y) =
      d.slicer (B.cut T) x u w y := by
  symm
  obtain ⟨p,hp⟩ := (h.slicer_eq_iff e he x hv le' y _).mp rfl
  obtain ⟨q,hq⟩ := (h.slicer_eq_iff e he x hu le (d.slicer (B.cut T) x v w y) _).mp rfl
  have s := h.slice_split e x hu le
  have s' := h.slice_split e x hv le'
  have s'' := h.slice_split e x hu (le.trans le')
  rw [h.slicer_eq_iff e he x hu (le.trans le')]
  refine ⟨B.rise T _ _ p + B.rise T _ _ q, ?_⟩
  rw [map_add, he.rise_trans s'.symm.high (d.chamber_anti x w le) s''.symm.le, hp,
    rise_square he s.symm.high (d.chamber_mono x u le') s''.symm.le s.symm.le s'.le,
    hq, map_sub, he.rise_trans s.high s.le s'.le]
  abel

lemma snipper_rise (x : ℕ) {i j} (le : i ≤ j) (y : B.Plot T (d.page x i)) :
    d.snipper (B.cut T) x i j (B.rise T _ _ y) = y :=
  h.slicer_rise e he x (d.nice_run i) (d.run_mono le) y

lemma snipper_refl (x i : ℕ) (y : B.Plot T (d.page x i)) :
    d.snipper (B.cut T) x i i y = y :=
  h.slicer_refl e he x (d.nice_run i) y

lemma snipper_trans (x : ℕ) {i j k} (le : i ≤ j) (le' : j ≤ k)
    (y : B.Plot T (d.page x k)) :
    d.snipper (B.cut T) x i j (d.snipper (B.cut T) x j k y) =
      d.snipper (B.cut T) x i k y :=
  h.slicer_trans e he x (d.nice_run i) (d.nice_run j) (d.run_mono le) (d.run_mono le') y

end Valid

namespace Shared

variable {d' : Desk K} {x : ℕ}
variable (s : d.Shared x d') (h : d.Valid) (e : D.b = d.b) (he : B.Endorsed T)
include s h e he

lemma slicer (hu : d.Nice u) (le : u ≤ v) (y : B.Plot T (d.pad x v)) :
    d'.slicer (B.cut T) x u v (B.rise T _ _ y) =
      B.rise T _ _ (d.slicer (B.cut T) x u v y) := by
  have e' := e.trans s.basis
  have h' := s.valid h
  rw [h'.slicer_eq_iff e' he x (s.nice hu) le]
  obtain ⟨p,hp⟩ := (h.slicer_eq_iff e he x hu le y _).mp rfl
  have a := h.slice_split e x hu le
  have a' := h'.slice_split e' x (s.nice hu) le
  refine ⟨B.rise T _ _ p, ?_⟩
  rw [Valid.rise_square he a.symm.high (s.chamber u v) a'.symm.le a.symm.le (s.pad v),
    hp, map_sub, Valid.rise_square he a.high a.le (s.pad v) (s.pad u) a'.le]

lemma snipper {i j} (le : i ≤ j) (y : B.Plot T (d.page x j)) :
    d'.snipper (B.cut T) x i j (B.rise T _ _ y) =
      B.rise T _ _ (d.snipper (B.cut T) x i j y) := by
  unfold Desk.snipper
  unfold Desk.page at y ⊢
  rw [← s.run, ← s.run]
  exact s.slicer h e he (d.nice_run i) (d.run_mono le) y

end Shared

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk
