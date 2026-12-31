module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.RadCore
public import OAI.NumberTheory.Langlands.BlochKato.TP.Shoal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Folio
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.ReadBeam

/-! # Calibrated Div and exact pulse triangles -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk
variable {D : Desk}
variable {S : Type} [AddCommGroup S] [Lattice S] [Module ℝ S]
  [IsOrderedAddMonoid S] [PosSMulMono ℝ S]

/-- A sound shape on our desk. -/
abbrev PlaysWell (X : Shape D.B S) : Prop := X.Sound D.E

variable (D)

theorem unary_ok {c} (h : 0 ≤ c) : PlaysWell (Shape.unary D.B c) :=
  Shape.unary_sound D.exc.radial h

theorem low_ok (x) : PlaysWell (D.low x) :=
  D.unary_ok (D.top_nonneg _)

theorem div_ok (p) : PlaysWell (D.div p) :=
  (D.div_regular p).sound_of_power D.exc.radial (D.div_scene p).compact
    (fun hi _ _ _ hn _ hx h => D.div_reflect p hi _ hn hx h)

theorem jet_ok (x b) : PlaysWell (D.jet x b) :=
  D.div_ok _

variable {D}

namespace PlaysWell

variable {X Y : Shape D.B S}

theorem reg (h : PlaysWell X) : X.Regular := h.toRegular

theorem scene (h : PlaysWell X) : Scene X :=
  ⟨h.reg,h.compact⟩

variable [RadAPI]

theorem cap (h : PlaysWell X) (k : PlaysWell Y) : PlaysWell (X.meet Y) :=
  h.meet D.exc.radial k

variable {X Y : Shape D.B ℝ}

theorem tri (h : PlaysWell X) (k : PlaysWell Y) : PlaysWell (X.triangle Y) :=
  h.triangle D.exc.radial k

theorem diagonal (h : PlaysWell X) (k : PlaysWell Y) : Diagonal X Y where
  reg := (h.tri k).reg
  split := by
    intro I _ a c s t _ _
    unfold panel
    rw [h.triangle_const k (I.lip_affine a c)]
    exact (h.coast_const .id _ _).split (k.coast_const .id _ _) le_rfl

theorem pulse_split (h : PlaysWell X) (k : PlaysWell Y) (G : Coef)
    (c : D.U) {s t w : ℝ} (he : s+t ≤ w) :
    (X.triangle Y).pulse G c w ≤ X.pulse G c s ⊔ Y.pulse G c t := by
  rw [h.triangle_pulse D.exc.radial k D.exc.luminous.shimmers]
  exact (h.coast_pulse G .id _).split (k.coast_pulse G .id _) he

end PlaysWell

theorem pairs [RadAPI] (D : Desk) : D.HasPairs :=
  fun _ _ _ => (D.jet_ok ..).diagonal (D.jet_ok ..)

/-- Folios passing the shape test. -/
def test (X : Shape D.B S) (c : D.U) (s : S) {G : Coef} : AddSubgroup (D.Folio G) :=
  (X.pulse G c s).comap D.hall.subtype

variable {X : Shape D.B S} {G : Coef} {c d : D.U} {v : D.Folio G}

theorem PlaysWell.sheet (h : PlaysWell X) {s} (hv : v ∈ test X c s) :
    v ∈ D.sheet c :=
  h.reg.pulse_le_budget _ _ _ hv

/-- Below dry. -/
def Damp (c : D.U) := ∃ d, c ≤ d ∧ Dry d

theorem Dry.damp (h : Dry c) : Damp c := ⟨c,le_rfl,h⟩

theorem PlaysWell.hall (h : PlaysWell X) (hc : Damp c) {s} {z}
    (hz : z ∈ X.pulse G c s) : z ∈ D.hall := by
  obtain ⟨d,hcd,hd⟩ := hc
  exact ⟨d,hd,D.turn hcd (h.reg.pulse_le_budget _ _ _ hz)⟩

theorem PlaysWell.split [RadAPI] {X Y : Shape D.B ℝ}
    (h : PlaysWell X) (k : PlaysWell Y) (hc : Damp c)
    {w} (hv : v ∈ test (X.triangle Y) c w) (s t : ℝ) (he : s+t ≤ w) :
    ∃ u ∈ test X c s, v-u ∈ test Y c t := by
  obtain ⟨z,hz,z',hz',e⟩ := AddSubgroup.mem_sup.mp (h.pulse_split k G c he hv)
  refine ⟨⟨z,h.hall hc hz⟩,hz,?_⟩
  change v.val-z ∈ Y.pulse G c t
  change z + z' = v.val at e
  simpa only [← e,add_sub_cancel_left] using hz'

theorem unary_test {s} (hd : 0 ≤ d) (hs : 0 ≤ s) :
    v ∈ test (Shape.unary D.B d) c s ↔ v ∈ D.sheet (c - s • d) := by
  change v.val ∈ (Shape.unary D.B d).pulse G c s ↔ _
  rw [Shape.unary_pulse G D.closed hd,posPart_eq_self.mpr hs]
  exact Iff.rfl

theorem low_initial {x w s} (hc : D.roofline x c = w)
    (hs : s ≤ w) (hv : v ∈ test (D.low x) c (w-s)) :
    v ∈ D.initial x s := by
  refine ⟨_, (unary_test (D.top_nonneg x) (sub_nonneg.mpr hs)).mp hv, ?_⟩
  simp [roofline] at *
  linarith

theorem div_final {p s} (hc : Damp c) (hv : v ∈ test (D.div p) c s) :
    v ∈ D.finalGap p s := by
  obtain ⟨_,hcd,hd⟩ := hc
  exact into_gap hv ((D.lo_mono _ hcd).trans_eq (hd _))

theorem PlaysWell.beam (h : PlaysWell X) {s}
    (b : D.Beam c X d s) (hv : v ∈ D.sheet c) :
    v ∈ Desk.test X d s :=
  b.pulse h.reg hv

namespace PlaysWell

variable {T : Type} [AddCommGroup T] [Lattice T] [Module ℝ T]
  [IsOrderedAddMonoid T] [PosSMulMono ℝ T]

theorem alter (h : PlaysWell X) {f : T → S} (hf : Shape.Rate f) :
    PlaysWell (X.change f) := h.change hf

theorem at_level (h : PlaysWell X) {s z} (hv : v ∈ test X c s) (hz : z ≤ s⁺) :
    v ∈ test X c z := by
  change v.val ∈ X.pulse G c s at hv
  rw [← h.reg.pulse_pos] at hv
  exact h.reg.pulse_mono le_rfl hz hv

theorem as_test (h : PlaysWell X) {f : T → S} (hf : Shape.Rate f)
    {t} (hv : v ∈ test (X.change f) c t) :
    v ∈ test X c (f t⁺) := by
  change v.val ∈ (X.change f).pulse G c t at hv
  rwa [h.reg.change_pulse G hf] at hv

theorem cap_test (h : PlaysWell X) {Y} (k : PlaysWell Y)
    {s} (hv : v ∈ test (X.meet Y) c s) : v ∈ test X c s ∧ v ∈ test Y c s := by
  change v.val ∈ (X.meet Y).pulse G c s at hv
  rw [h.reg.meet_pulse k.reg] at hv
  exact hv

variable {Y Z : Shape D.B (S × ℝ)} [RadAPI]

theorem pair (h : PlaysWell Y) (k : PlaysWell Z) : PlaysWell (Y.joint Z) :=
  h.joint D.exc.radial k

theorem split2 (h : PlaysWell Y) (k : PlaysWell Z) (hc : Damp c)
    {s w} (hv : v ∈ test (Y.joint Z) c (s,w)) (i j : ℝ) (he : i+j ≤ w) :
    v ∈ test Z c (s,0) ∧ ∃ u ∈ test Y c (s,i), v-u ∈ test Z c (s,j) := by
  change v.val ∈ (Y.joint Z).pulse G c (s,w) at hv
  rw [h.joint_pulse D.exc.radial k D.exc.luminous.shimmers] at hv
  obtain ⟨z,hz,_,hw,e⟩ := AddSubgroup.mem_sup.mp
    ((h.coast_pulse G (.last s) c).split (k.coast_pulse G (.last s) c) he hv)
  refine ⟨(mem_tri.mp hv).2.1,⟨z,h.hall hc hz⟩,hz,?_⟩
  change v.val-z ∈ Z.pulse G c (s,j)
  rw [← e,add_sub_cancel_left]
  exact hw

end PlaysWell

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
