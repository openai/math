module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Det

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.HMat

variable {ι κ : Type}

/-- Setup hypothesis on region and cost. -/
structure IsCost (I C : HMat ι) : Prop where
  ref_nonneg : 0 ≤ I
  nonneg : 0 ≤ C
  rowLE : C.mat.RowLE I.mat

/-- Strictly positive width. We use a domination condition, which makes sense even
before cutting down to widths supported in the region. -/
def Strict (I W : HMat ι) : Prop := ∃ ε : ℝ, 0 < ε ∧ ε • I ≤ W

/-- Strictly positive tangent width. -/
def TStrict (I C W : HMat ι) : Prop := ∃ s : ℝ, I.Strict (W + s • C)

/-- Width inequality on the tangent space. -/
def TLe (C W Z : HMat ι) : Prop :=
  ∀ ⦃x : QCol ι⦄, C.mat * x = 0 → W.quad x ≤ Z.quad x

/-- Width equality on the tangent space. -/
def TEq (C W Z : HMat ι) : Prop :=
  ∀ ⦃x : QCol ι⦄, C.mat * x = 0 → W.quad x = Z.quad x

/-- Frame of test columns for the region.
Used with finite `κ`; this finiteness is kept separate from the predicate. -/
structure IsFrame (I : HMat ι) (X : QMat ι κ) : Prop where
  card : Nat.card κ = I.mat.rank
  posDef : (I.pull X).PosDef

/-- Frame of tangent test columns.
Used with finite `κ`; this finiteness is kept separate from the predicate. -/
structure IsTFrame (I C : HMat ι) (Y : QMat ι κ) : Prop where
  card : Nat.card κ = I.mat.rank - C.mat.rank
  posDef : (I.pull Y).PosDef
  tangent : C.mat * Y = 0

open Filter

/-- Arbitrary reference frame, columns supported. -/
def refFrame (I : HMat ι) : QMat ι (Fin I.mat.rank) :=
  @Classical.epsilon _ ⟨0⟩ (fun X => I.IsFrame X ∧ X.ColLE I.mat)

/-- Truncated determinant in region, relative to reference. -/
@[irreducible] def relDelta (I W : HMat ι) : ℝ :=
  (W.pull I.refFrame).detP / (I.pull I.refFrame).detP

/-- Capacity. -/
@[irreducible] def capacity (I C W : HMat ι) : ℝ :=
  limUnder atTop (fun t : ℝ => I.relDelta (W + t • C) / t ^ C.mat.rank)

/-- Projector to tangent space within support. -/
def tproj (I C : HMat ι) : QMat ι ι :=
  I.mat.rowProj - C.mat.rowProj

/-- Compression to tangent space within support, set to zero on complement. -/
def tcompress (I C W : HMat ι) : HMat ι := W.pull (I.tproj C)

/-- Tangent inverse. Used at `TStrict`; then equals
`Y * (W.pull Y).mat⁻¹ * Y.adj` for tangent frames `Y` with columns supported. -/
@[irreducible] def tinv (I C W : HMat ι) : HMat ι :=
  (I.tcompress C W).mat.pinv.herm

/-! ## Elementary lemmas -/

variable {I C W Z U : HMat ι}

theorem strict_self (I : HMat ι) : I.Strict I := ⟨1, one_pos, (one_smul _ _).le⟩

theorem Strict.mono (h : I.Strict W) (hle : W ≤ Z) : I.Strict Z :=
  let ⟨ε, hε, h⟩ := h
  ⟨ε, hε, h.trans hle⟩

theorem Strict.nonneg (h : I.Strict W) (hI : 0 ≤ I) : 0 ≤ W :=
  let ⟨_, hε, h⟩ := h
  le_trans (smul_nonneg hε.le hI) h

theorem Strict.trans (h : I.Strict W) (h' : W.Strict Z) : I.Strict Z :=
  let ⟨ε, hε, h⟩ := h
  let ⟨δ, hδ, k⟩ := h'
  ⟨δ * ε, mul_pos hδ hε, (mul_smul δ ε I).trans_le
    ((smul_le_smul_of_nonneg_left h hδ.le).trans k)⟩

theorem strict_smul_self (I : HMat ι) {r : ℝ} (hr : 0 < r) : I.Strict (r • I) :=
  ⟨r, hr, le_rfl⟩

theorem Strict.smul (h : I.Strict W) {r : ℝ} (hr : 0 < r) : I.Strict (r • W) :=
  h.trans (strict_smul_self _ hr)

theorem Strict.tstrict (h : I.Strict W) (C : HMat ι) : I.TStrict C W :=
  ⟨0, by simpa only [zero_smul, add_zero]⟩

theorem tstrict_self (I C : HMat ι) : I.TStrict C I := (strict_self I).tstrict C

theorem tstrict_zero : I.TStrict 0 W ↔ I.Strict W := by simp [TStrict]

theorem TStrict.mono (h : I.TStrict C W) (hle : W ≤ Z) : I.TStrict C Z := by
  obtain ⟨s, h⟩ := h
  exact ⟨s, h.mono (add_le_add hle le_rfl)⟩

theorem TStrict.eventually_strict (h : I.TStrict C W) (hC : 0 ≤ C) :
    ∀ᶠ s : ℝ in atTop, I.Strict (W + s • C) := by
  obtain ⟨s, h⟩ := h
  filter_upwards [eventually_ge_atTop s] with _ hs
  refine h.mono (add_le_add le_rfl ?_)
  rw [← sub_nonneg, ← sub_smul]
  exact smul_nonneg (sub_nonneg.mpr hs) hC

theorem TStrict.smul (h : I.TStrict C W) {r : ℝ} (hr : 0 < r) : I.TStrict C (r • W) := by
  obtain ⟨s, h⟩ := h
  refine ⟨r * s, ?_⟩
  rw [mul_smul, ← smul_add]
  exact h.smul hr

theorem TLe.of_le (hle : W ≤ Z) : C.TLe W Z := fun _ _ => quad_le hle _

theorem TLe.refl (C W : HMat ι) : C.TLe W W := .of_le le_rfl

theorem TLe.trans (h : C.TLe W Z) (h' : C.TLe Z U) : C.TLe W U :=
  fun _ hx => (h hx).trans (h' hx)

theorem TLe.antisymm (h : C.TLe W Z) (h' : C.TLe Z W) : C.TEq W Z :=
  fun _ hx => (h hx).antisymm (h' hx)

theorem TEq.tle (h : C.TEq W Z) : C.TLe W Z := fun _ hx => (h hx).le

theorem TEq.refl (C W : HMat ι) : C.TEq W W := fun _ _ => rfl

theorem TEq.symm (h : C.TEq W Z) : C.TEq Z W := fun _ hx => (h hx).symm

theorem TEq.trans (h : C.TEq W Z) (h' : C.TEq Z U) : C.TEq W U :=
  fun _ hx => (h hx).trans (h' hx)

theorem TLe.add {V : HMat ι} (h : C.TLe W Z) (h' : C.TLe U V) : C.TLe (W + U) (Z + V) :=
  fun _ hx => by
    rw [add_quad, add_quad]
    exact add_le_add (h hx) (h' hx)

theorem TEq.add {V : HMat ι} (h : C.TEq W Z) (h' : C.TEq U V) : C.TEq (W + U) (Z + V) :=
  fun _ hx => by rw [add_quad, add_quad, h hx, h' hx]

theorem TEq.sub {V : HMat ι} (h : C.TEq W Z) (h' : C.TEq U V) : C.TEq (W - U) (Z - V) :=
  fun _ hx => by rw [sub_quad, sub_quad, h hx, h' hx]

theorem TLe.smul (h : C.TLe W Z) {r : ℝ} (hr : 0 ≤ r) : C.TLe (r • W) (r • Z) :=
  fun _ hx => by
    rw [smul_quad, smul_quad]
    exact mul_le_mul_of_nonneg_left (h hx) hr

theorem TEq.smul (h : C.TEq W Z) (r : ℝ) : C.TEq (r • W) (r • Z) :=
  fun _ hx => by rw [smul_quad, smul_quad, h hx]

theorem teq_zero_of_rowLE (h : W.mat.RowLE C.mat) : C.TEq W 0 := by
  obtain ⟨B, h⟩ := h
  intro x hx
  rw [zero_quad, quad, h, QMat.mul_assoc, QMat.mul_assoc, hx]
  simp

theorem teq_self_zero (C : HMat ι) : C.TEq C 0 := by
  intro x hx
  rw [zero_quad, quad, QMat.mul_assoc, hx]
  simp

theorem teq_add_smul (C W : HMat ι) (s : ℝ) : C.TEq (W + s • C) W := by
  simpa only [smul_zero, add_zero] using (TEq.refl C W).add (C.teq_self_zero.smul s)

theorem TStrict.tle (h : I.TStrict C W) (hI : 0 ≤ I) : C.TLe 0 W :=
  let ⟨s, h⟩ := h
  (TLe.of_le (h.nonneg hI)).trans (teq_add_smul C W s).tle

theorem TLe.mono {D : HMat ι} (h : C.TLe W Z) (hD : C.mat.RowLE D.mat) : D.TLe W Z := by
  obtain ⟨B, hD⟩ := hD
  intro x hx
  apply h
  rw [hD, QMat.mul_assoc, hx]
  simp

theorem TEq.mono {D : HMat ι} (h : C.TEq W Z) (hD : C.mat.RowLE D.mat) : D.TEq W Z :=
  (h.tle.mono hD).antisymm (h.symm.tle.mono hD)

end OAI.NumberTheory.BSD.RADCOM.HMat
