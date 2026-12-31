module

public import OAI.NumberTheory.Langlands.LieCompact

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Stock

/-!
# Pixel: alias and orientation

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

set_option linter.unusedSectionVars false

open Real TimeGroup Set Filter _root_.Topology
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

def Alias (v : Place ℚ) (a b : TimeGroup K) : Prop :=
  ∃ x : PlacePt K, x.rational = v ∧ a • x = b • x

variable {v : Place ℚ} {a b : TimeGroup K}

lemma alias_iff :
    Alias v a b ↔ ∃ x : PlacePt K, x.rational = v ∧ a⁻¹ * b ∈ x.D := by
  simp only [Alias,PlacePt.mem_D,mul_smul,inv_smul_eq_iff]
  simp only [eq_comm]

lemma Alias.inv (h : Alias v a b) : Alias v a⁻¹ b⁻¹ := by
  obtain ⟨x,r,e⟩ := h
  exact ⟨a • x, by simpa, by rw [inv_smul_smul, e, inv_smul_smul]⟩

lemma contact_alias {F G : Profile K} (h : Light.Contact v F G) :
    ∃ a b, Alias v a b ∧ 0 < F a ∧ 0 < G b := by
  obtain ⟨x,r,c,d,f,g,e⟩ := h
  exact ⟨_,_,alias_iff.mpr ⟨x,r,e⟩,f,g⟩

variable (side : Bool)

def face (F : Profile K) := if side then F else F.dual
def turn (x : TimeGroup K) := if side then x else x⁻¹

lemma Alias.turn (h : Alias v a b) : Alias v (turn side a) (turn side b) := by
  cases side; exact h.inv; exact h

variable {F G : Profile K}

lemma face_pos {x} : 0 < face side F x ↔ 0 < F (turn side x) := by
  unfold face turn
  split
  · rfl
  · rw [Profile.dual_apply, div_pos_iff_of_pos_right (scale_pos _)]

lemma face_mono (h : F ≤ G) : face side F ≤ face side G := by
  cases side; exact (Profile.dual_le_dual_iff _ _).mpr h; exact h

lemma area_le {A : ℝ} (h : 1 ≤ A) : A ≤ 2*A*A := by nlinarith

lemma face_bound {l : LieQuotient K} {A L : ℝ} (h : Bound l A A L F) :
    Bound l A (2*A*A) L (face side F) := by
  cases side; exact h.dual; exact h.mono le_rfl (area_le h.one_le) le_rfl

lemma turn_span (a z : TimeGroup K) :
    |(turn side a).1.toAdd - (turn side (a*z)).1.toAdd| = |z.1.toAdd| := by
  unfold turn
  split
  · simp
  · simp only [Prod.fst_inv,Prod.fst_mul,toAdd_inv,toAdd_mul]
    congr 1; ring

lemma turn_step (l : LieQuotient K) (a z : TimeGroup K) (X) (h : l.proj z.2 = LieAlg.exp X) :
    ∃ Y, StepBy l (turn side a) (turn side (a*z)) Y ∧ ‖Y‖ = ‖X‖ := by
  unfold turn
  split
  · exact ⟨X,Or.inl (by simpa),rfl⟩
  · exact ⟨-X,Or.inr (by simp [h]),norm_neg _⟩

lemma face_pulse {R : Rates K} {Y : Pin} {r}
    (h : R.catalog.PulseGuard (face side F, 0) (face side G, 0)
      (0, Pi.single true (Pole.pin K Y)) r) :
    R.catalog.PulseGuard (F, 0) (G, 0) (0, Pi.single side (Pole.pin K Y)) r := by
  cases side
  · simpa [face] using Rates.pulse_flip h
  · exact h

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
