module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Detector
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.OrdinaryAPI
public import OAI.NumberTheory.Langlands.BlochKato.Section.Symmetry

/-!
# Ordinary charges as root sensor for places

Use the model lattice (saves dealing with principal twists), motion by
negative twists. The basic geometric fact: cutting a probe iff the
depth surpasses a threshold. More precisely, cutting by e over baseline
M turns the X-probe of depth d into that of depth (d-e)⁺.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse.Meter

open Section Fam
open scoped ENNReal

variable {D : DivSys} {F : Fam D}

/-- Probe change. -/
abbrev peek (M : F.Model) (x : F.Generic) (d : D) :=
  M.spec (twist d M) x

lemma le_peek (M : F.Model) (x d) : M ≤ peek M x d :=
  Model.le_spec ..

lemma peek_mono (M : F.Model) (x) : Monotone (peek M x) :=
  fun _ _ h => Model.spec_mono le_rfl (twist_mono h _) le_rfl

section
variable [F.Sound] [OrdinaryAPI] (M : F.Model) (x : F.Generic)

lemma twist_peek (d) {e} (he : 0 ≤ e) :
    M ⊔ twist (-e) (peek M x d) = peek M x (d-e) := by
  unfold peek
  rw [F.ord.spec_twist, Model.spec_left (le_twist_iff.mp (twist_ge he M)),
    ← twist_add, sub_eq_neg_add]

lemma peek_pos (d) : peek M x d = peek M x d⁺ := by
  apply le_antisymm (peek_mono M x (le_posPart d))
  have h := twist_peek M x d⁺ (negPart_nonneg d)
  rw [posPart_sub_negPart] at h
  have k : twist (-d⁺) (peek M x d⁺) ≤ M :=
    le_twist_iff.mp (Model.spec_le (twist_ge (posPart_nonneg d) _))
  simpa [h, ← twist_sup, ← neg_inf, posPart_inf_negPart_eq_zero] using
    sup_le_sup k (le_refl (twist (-d⁻) (peek M x d⁺)))

lemma peek_gap (g : Gap F.Model) (d) {e} (he : 0 ≤ e) :
    g (twist (-e) (peek M x d)) M = g (peek M x (d-e)⁺) M := by
  rw [← peek_pos, ← twist_peek M x d he, sup_comm, g.sup]

lemma peek_top {d} (hd : 0 ≤ d) : peek M ⊤ d = twist d M :=
  F.ord.spec_top (twist_ge hd M)

end

variable (F)

def movement : Motion D F.Model where
  cut d := twist (-d)
  cut_zero := by simp
  cut_add d e x := by rw [neg_add, twist_add]

lemma cut (d) : (movement F).cut d = twist (-d) := (rfl)

variable [F.Sound] [BasicAPI]

def root (i : Bool) : Sensor (movement F) where
  gap := {
    run := fun x y => F.beta i x.val y.val
    zero := fun h => Gap.zero _ ((Model.le_def ..).mp h)
    add := fun h k => Gap.add _ ((Model.le_def ..).mp h) ((Model.le_def ..).mp k)
    sup := fun _ _ => by
      rw [Model.val_sup, Gap.congr_left _ (F.beta_bd ..) (Gap.zero _ (F.le_bd _)), Gap.sup]
    inf := fun _ _ => Gap.inf _ _ _
  }
  cut _ _ _ := F.basic.beta_twist ..

lemma root_gap (i M N) :
    (root F i).gap M N = F.beta i M.val N.val := (rfl)

lemma root_ne (i M N) : (root F i).gap M N ≠ ⊤ :=
  (F.basic.beta_finite i M.small N.large).ne

lemma root_sym (i) (σ : F.Aut) : (root F i).Sym σ.model :=
  ⟨fun d x => by simp [cut], fun x y => by simp [root_gap]⟩

variable [AxisAPI]

lemma root_charges (i) {M N : F.Model} (h : M ≤ N) :
    (root F i).gap N M = ENNReal.ofReal (N.charges i - M.charges i) := by
  rw [F.ax.charges_sub h, ← root_gap, ENNReal.ofReal_toReal (root_ne F i N M)]

lemma root_peek [OrdinaryAPI] (i) (M) {x} (hx : F.Actual x) {d} (hd : 0 ≤ d) :
    (root F i).gap (peek M x d) M = ENNReal.ofReal (D.deg d i * rk x) := by
  rw [root_charges _ _ (le_peek ..), F.ord.spec_charges hx _ hd]
  simp

end OAI.NumberTheory.Langlands.BlochKato.Transverse.Meter
