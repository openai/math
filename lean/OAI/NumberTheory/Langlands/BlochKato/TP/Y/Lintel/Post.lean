module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Front
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Chimney
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Rebate

/-!
# Interpolation for a seam post
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lintel

open Pad ED Shape

variable {R : Type} [CommRing R] {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable {B : Budget R (Cost P)}

def rear (X : Lintel P) (S : Shape B ℝ) : Shape B ℝ :=
  (unary B (poi X.x X.p)).triangle S

variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
variable {A : Chart P} {w : Widths} {E : Point} [Module E.R R] [B.FiniteLength E]

variable {X : Lintel P} {S : Shape B ℝ} {d : Cost P}

lemma table {G : Type} [AddCommGroup G] [Module E.R G] {W c read}
    (h : Screen A w B E (G := G) W c read) (hp : X.Proper A w d)
    (hs : S.Sound E)
    (hv : Vertical A w X.x X.y X.p X.a X.height
      (fun e => (W e).toAddSubgroup)
      (fun e r => (read S e r).toAddSubgroup)) :
    Table W d (fun _ : Unit => chimney d X.aux)
      (read ((X.lot A d).front B)) (fun _ (_ : Unit) => read (X.rear S)) := by
  simp only [screen_front h hp.proper, rear,
    h.tri (unary_sound h.ex.radial (poi_nonneg.mpr hp.pa.fst)) hs, h.unary _ hp.pa.fst]
  exact (hp.square (h.valid hs) hv).table_single hp.proper h.toDock

variable [B.toSpectrum.Resonates E] [RadAPI] [IsReduced R]
variable (h : Excellent A w B E)

include h

lemma rear_sound (hp : X.Proper A w d) (hs : S.Sound E) : (X.rear S).Sound E :=
  (unary_sound h.radial (poi_nonneg.mpr hp.pa.fst)).triangle h.radial hs

lemma valid (hp : X.Proper A w d) (hs : S.Sound E)
    (hv : ∀ I : Band, I.Pos →
      Vertical A w X.x X.y X.p X.a X.height (B.ray I) (S.cone I))
    {s : ℝ} (hn : 0 ≤ s) :
    (solo ((X.lot A d).front B) (X.rear S) d
      (d + s • X.aux) (chimney d X.aux)).Valid A w E where
  ex := h
  left := front_sound h hp.proper
  test _ _ := rear_sound h hp hs
  bound _ := le_add_of_nonneg_right (smul_nonneg hn hp.aux_nonneg)
  reaches _ := ⟨s, le_rfl⟩
  dir _ := chimney_directed d hp.aux_nonneg
  positive hi := table (screen_aura h hi) hp hs (by
    simp only [auraRead, h.radial.aura_add, hs.aura_add]; exact hv _ hi)

variable {M : ℕ} [NeZero M]

lemma play (hp : X.Proper A w d) (hs : S.Sound E)
    (hv : Vertical A w X.x X.y X.p X.a X.height (B.pulse (J M)) (S.pulse (J M)))
    {x : Pulse B (J M)}
    (hx : ∃ t : ℝ, x ∈ B.pulse (J M) (d + t • X.aux)) {r : ℝ} (hr : r < 1) :
    ∃ y ∈ ((X.lot A d).front B).slot E (J M) d 1, ∃ s : ℝ, 0 ≤ s ∧
      y - x ∈ (X.rear S).pulse (J M) (d + s • X.aux) r := by
  obtain ⟨t, ht⟩ := hx
  have hd := screen_slot h (J M)
  have tb := table hd hp hs (by
    simp only [slotRead, Budget.slot_add h.radial.closed, hs.slot_add]
    exact hv)
  obtain ⟨y, hy, fit⟩ := tb.play (fun _ => x)
    (fun _ => widen.reach (B.slot E (J M)) (show d + t • X.aux ∈ chimney d X.aux from ⟨t, le_rfl⟩)
      ((Budget.mem_slot h.radial.closed).mpr ht)) hr
  have sound := rear_sound h hp hs
  obtain ⟨e, ⟨s, he⟩, hz⟩ := widen.exists_of_mem ⟨_, chimney_self d X.aux⟩
    (chimney_directed d hp.aux_nonneg) ((hd.valid sound).mono _) (fit () ())
  refine ⟨y, hy, max s 0, le_max_right _ _, ?_⟩
  rw [← neg_sub]
  exact neg_mem (sound.pulse_mono (he.trans (add_le_add le_rfl
    (smul_le_smul_of_nonneg_right (le_max_left ..) hp.aux_nonneg))) le_rfl
      (sound.mem_slot.mp hz))

end OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lintel
