module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bed
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Route
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pole.Basic

/-!
# Concrete frame parameters

Base-level palette (real widths). Choose baseline and packet system to specify a Bed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

variable {K : Type} [Group K] [TopologicalSpace K]

namespace Seam

instance : Turn (Seam K) where
  turn := flip.toLinearMap.toAddMonoidHom
  turn_turn := flip_flip
  turn_mono := flip_mono

lemma turn_eq_flip (p : Seam K) : turn p = p.flip := rfl

lemma seam_flip (i j : ℕ) (p : Seam K) {P : Type} [AddCommGroup P] :
    seam (P := P) i j p.flip = seam j i p :=
  seam_turn i j p

end Seam

variable (K) in
/-- Roads by compactly supported seams. -/
def shortRoad : Roads (Seam K) := fun _ _ p => HasCompactSupport p

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable (K) in
/-- Concrete twists, base level (over real widths). -/
abbrev Paint := Twist (Pole K) (Seam K)

/-- All seams compact. -/
def Twist.SeamsSmall (d : Paint K) : Prop :=
  ∀ r, HasCompactSupport (d.2 r)

namespace Packets

variable (P : Packets K)

/-- Use zero margin and the two-ended allowances of the packet system. -/
def bed (b : ℕ → ℝ) : Bed (Pole K) (Seam K) ℝ where
  pole := Pole.width.toAddMonoidHom
  mass := Seam.mass.toAddMonoidHom
  b := b
  rug := 0
  ask p v := P.Allows p v.1 v.2

variable (b : ℕ → ℝ)

@[simp] lemma bed_pole (p : Pole K) : (P.bed b).pole p = Pole.width p := rfl
@[simp] lemma bed_mass (s : Seam K) : (P.bed b).mass s = s.mass := rfl
@[simp] lemma bed_b : (P.bed b).b = b := rfl
@[simp] lemma bed_rug : (P.bed b).rug = 0 := rfl

@[simp] lemma bed_due (σ : Bills ℝ) (i : ℕ) : (P.bed b).due σ i = Bills.total σ i := by
  simp [Bed.due]

@[simp]
lemma bed_ask (s : Seam K) (v : ℝ × ℝ) :
    (P.bed b).ask s v ↔ P.Allows s v.1 v.2 := Iff.rfl

/-- All seams null. -/
def Null (d : Paint K) : Prop := ∀ r, d.2 r ∈ P.null

@[simp] lemma null_rect (u : ℕ →₀ Pole K) : P.Null (rect u) := by intro; simp

@[simp] lemma null_mark (i : ℕ) (p : Pole K) : P.Null (mark i p) := P.null_rect _

@[simp] lemma null_zero : P.Null 0 := by intro; simp

@[simp]
lemma null_stitch (r : Pair) (s : Seam K) : P.Null (stitch r s) ↔ s ∈ P.null := by
  refine ⟨fun h => by simpa using h r, fun h u => ?_⟩
  simp only [stitch_snd, Finsupp.single_apply]
  split
  · exact h
  · simp

variable {P} {d e : Paint K}

lemma Null.add (hd : P.Null d) (he : P.Null e) : P.Null (d + e) :=
  fun r => P.null.add_mem (hd r) (he r)

lemma Null.neg (hd : P.Null d) : P.Null (-d) :=
  fun r => P.null.neg_mem (hd r)

lemma Null.sub (hd : P.Null d) (he : P.Null e) : P.Null (d - e) :=
  fun r => P.null.sub_mem (hd r) (he r)

lemma null_seam {s : Seam K} (hs : s ∈ P.null) (i j : ℕ) : P.Null (seam i j s) := by
  rcases lt_trichotomy i j with h|rfl|h
  · rwa [seam_of_lt h, null_stitch]
  · simp
  · rw [seam_of_gt h, null_stitch]
    exact P.flip hs

end Packets

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
