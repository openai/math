module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Scroll.Lantern
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sound
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.QuotConc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr

/-!
# Unary widths geometry

For scrolls, all geometry for unary sections will be done on the master;
budget bounded, so all lower bounds on widths are fixed. The slice Frame
then suffices for concentration and, via corners, large-width projections
to any fixed bead leg. We will also use vanishing after a large decrease
at archimedean pins.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory P2 P3 SharedCat

variable {C : Context} {P Q : Width}


def uniform : Width →+o Pole where
  toFun := totalPole
  map_zero' := Pole.uniform_zero
  map_add' := Pole.uniform_add
  monotone' := fun _ _ => Pole.uniform_le.mpr

def span : Width →+o ℝ := mass.comp uniform

theorem span_mono : Monotone span := span.monotone'

theorem span_width (P) : span P = (totalPole P).width := rfl

@[simp]
theorem span_single (v : Place ℚ) (x : ℝ) :
    span (Finsupp.single v x) = x := by
  rw [span_width, totalPole, Pole.uniform_single, Pole.width_smul, Pole.width_atBase, mul_one]

namespace Scroll

def poleMap (S : Scroll C) : Width →+o S.W.P where
  toFun := S.pole
  map_add' P Q := Ctrl.ext (funext fun _ => map_add uniform P Q)
  map_zero' := Ctrl.ext (funext fun _ => map_zero uniform)
  monotone' := S.pole_mono

def twistMap (S : Scroll C) : Width →+o S.W.T :=
  S.W.dial.axis.comp S.poleMap

theorem twist_sub (S : Scroll C) (P Q : Width) :
    S.twist (P-Q) = S.twist P - S.twist Q := map_sub S.twistMap _ _

/-- Add a fixed leg. -/
abbrev withLeg (S : Scroll C) (l : Unit → S.W.L) (P : Width) : S.W.T :=
  ⟨Twist.unary () (S.pole P), l⟩

section

variable (S : Scroll C) (w : Wrd Unit) (l : Unit → S.W.L)

abbrev charge := S.W.margins (S.valid w) l ()

theorem charge_bound (hb : S.b.Bounded) : ∃ r, ∀ i, S.charge w l i ≤ r := by
  obtain ⟨r, hr⟩ := hb.expLin_bound (S.charge w l).controlled
  exact ⟨r, fun i => (le_abs_self _).trans (hr i)⟩

theorem conc_high (h : ∀ i, S.charge w l i ≤ span P) :
    Concentrated (S.room w) (S.withLeg l P) := by
  have hf := (S.W.frameG (.clear _) (S.valid w) l).toInertia
  exact hf.inZero (D := Twist.unary () (S.pole P))
    ((Twist.Null.unary _ _).wideWith_iff.mpr (by
      rintro ⟨⟩
      rw [Twist.width_unary, ite_eq_left rfl]
      exact h))

theorem van_low (h : ∀ i, span P ≤ - S.charge w l i) :
    Limits.IsZero ((Γ (S.room w)).obj (S.withLeg l P)) := by
  have hf := (S.W.frameG (.clear _) (S.valid w) l).toInertia
  have : ((RΓ (S.room w)).obj (S.withLeg l P)).IsGE 1 :=
    hf.ge_one_of_width (D := Twist.unary () (S.pole P)) (i := ()) (by
      rw [Twist.width_unary, ite_eq_left rfl]
      exact h)
  exact (CochainComplex.isZero_of_isGE _ 1 0).of_iso (Γzero ..).symm

end


variable (S : Scroll C)

abbrev band (s : Spec) (τ) := S.W.beadCut S.light () s τ
abbrev bandTray (s : Spec) (w : Wrd Unit) (τ : ℕ) : S.W.Tray :=
  ⟨fun _ => w, [S.band s τ]⟩

abbrev debt (s : Spec) (τ) := -(S.band s τ).val.leg

lemma twist_debt (s : Spec) (τ) (P) :
    S.twist P - (S.band s τ).val = S.withLeg (S.debt s τ) P :=
  LegTwist.ext (sub_zero _) (zero_sub _)

lemma twist_nil (P) : S.twist P = S.withLeg 0 P := rfl

theorem band_blank (s w τ) {g} (hg : S.W.Loose g) :
    (S.bandTray s w τ).BlankG g :=
  hg.blankG (S.valid _) (S.W.beadCut_forest ..)

theorem band_solid (s w τ) (h : S.W.Loose (.clear _)) :
    (S.bandTray s w τ).Solid :=
  h.solid (S.valid _) (S.W.beadCut_forest ..)

variable (s : Spec) (w : Wrd Unit)

abbrev BandWidth (P : Width) (τ) :=
  Corners [S.band s τ] (S.twist P) (Concentrated (S.room w))

def Depth (P : Width) : Prop :=
  ∀ τ, τ = 1 ∨ τ = 2 → S.BandWidth s w P τ

theorem hasDepth (hb : S.b.Bounded) :
    ∃ r : ℝ, ∀ P, r ≤ span P → S.Depth s w P := by
  obtain ⟨r0, h0⟩ := S.charge_bound w 0 hb
  obtain ⟨r1, h1⟩ := S.charge_bound w (S.debt s 1) hb
  obtain ⟨r2, h2⟩ := S.charge_bound w (S.debt s 2) hb
  refine ⟨max r0 (max r1 r2), fun P hp τ ht => ?_⟩
  simp only [max_le_iff] at hp
  rw [BandWidth, Corners.cons, Corners.nil, Corners.nil, twist_debt, twist_nil]
  refine ⟨S.conc_high w 0 (fun i => (h0 i).trans hp.1), S.conc_high w _ (fun i => ?_)⟩
  rcases ht with rfl | rfl
  · exact (h1 i).trans hp.2.1
  · exact (h2 i).trans hp.2.2

lemma Depth.conc {S : Scroll C} {s w} (h : S.Depth s w P) :
    Concentrated (S.room w) (S.twist P) :=
  (h 1 (.inl rfl)).self

lemma band_split (h : S.Depth s w P) {τ} (ht : τ = 1 ∨ τ = 2)
    (loose : S.W.Loose (.clear _)) :
    IsSplitEpi ((Γmap (S.bandTray s w τ).π).app (S.twist P)) :=
  let b := S.band_blank s w τ loose
  b.ambient.splitEpi b.regular (h τ ht)

end Scroll

open Scroll

def eaves (C : Context) (s : Spec) (w : Wrd Unit) : Width :=
  nominal C ⊔ Finsupp.single infinity ((master C).hasDepth s w (hub_bounded C)).choose

lemma eaves_nominal (C s w) : nominal C ≤ eaves C s w := le_sup_left

lemma eaves_depth {s w} (hp : eaves C s w ≤ P) :
    (master C).Depth s w P := by
  apply ((master C).hasDepth s w (hub_bounded C)).choose_spec
  have := span_mono (le_sup_right.trans hp)
  rwa [span_single] at this

lemma eaves_sound {s w} (hp : eaves C s w ≤ P) :
    ((master C).sheet w P).Sound :=
  ⟨((master C).sheetSolid w).blank, (eaves_depth hp).conc⟩

lemma eaves_split {s w} (hp : eaves C s w ≤ P) {τ} (ht : τ = 1 ∨ τ = 2) :
    IsSplitEpi ((Γmap (tray C s w τ).π).app ((master C).twist P)) :=
  (master C).band_split s w (eaves_depth hp) ht (hub_loose C _)

namespace Scroll

open Filter

variable (S : Scroll C)

abbrev days (j : ℕ) : S.Run := ⟨fun _ => j, Bound.ExpLin.const _ _⟩

theorem days_z (j) :
    (S.days j).z.val = S.twist (Finsupp.single infinity j) := by
  have he : (S.days j).H.val = S.pole (Finsupp.single infinity j) :=
    Ctrl.ext (funext fun _ => (Pole.uniform_single ..).symm)
  exact congrArg (fun p => (LegTwist.unary () p : S.W.T)) he

/-- At fixed width, enough arch-head duration sees the sheet. -/
theorem days_injective (hb : S.b.Bounded) (w) (P) :
    ∀ᶠ j in atTop, Mono ((Γmap ((S.days j).paneTray w).π).app (S.twist P)) := by
  obtain ⟨r, hr⟩ := S.charge_bound w 0 hb
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (span P + r))]
    with j hj
  refine ((S.days j).paneSolid w).blank.regular.head.mono_sections ?_
  rw [days_z, ← twist_sub]
  refine S.van_low w 0 ?_
  intro i
  rw [map_sub, span_single]
  change _ ≤ (j : ℝ) at hj
  linarith [hr i]

end Scroll

lemma slotGo_iso {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {I : Type*} [Finite I] {D : Type*} [Category* D] [Abelian D]
    (X : Sh I T D) (p : Cut T) (hp : IsIso (QSlot.increase X p))
    {a b : T} (hab : a ≤ b) (he : p.val = b - a) :
    IsIso ((Γ X).go hab) := by
  have h (c) (le : c ≤ b) (eq : c = b - p.val) : IsIso ((Γ X).go le) := by
    subst c
    change IsIso ((sections I D).map ((QSlot.increase X p).app b))
    infer_instance
  exact h _ _ (by rw [he, sub_sub_cancel])

namespace Scroll

variable (S : Scroll C)

def interval (le : P ≤ Q) : Cut S.W.P :=
  ⟨S.pole (Q-P), map_nonneg S.poleMap (sub_nonneg.mpr le)⟩

lemma priced (P : Width) (L : Leg) :
    Leg.Priced (S.pole P) (ClosedLeg.const S.light L) := by
  have h := Leg.priced_bounded (hub_bounded C)
    ((master C).pole P) (ClosedLeg.const (hub_light C) L)
  exact h.reindex S.x (((hub_bounded C).comp _).linLe S.light)

abbrev datum := LegTwist.base (I := Unit) (S := S.W.S) (L := S.W.L) S.W.ref

lemma datum_le (hp : nominal C ≤ P) : S.datum ≤ S.twist P := by
  rw [datum, ← S.twist_nominal]
  exact S.twist_mono hp

variable (s : Spec) (w : Wrd Unit) (τ : ℕ)

abbrev bandΓ := Γ ((S.bandTray s w τ).slotG (.rat _))

lemma band_go_iso (le : P ≤ Q) :
    IsIso ((S.bandΓ s w τ).go (S.twist_mono le)) := by
  have hun :=
    S.W.unpinned_rat (S.W.beadFibre S.light s τ) (S.interval le)
      (fun _ => Pole.isPin_uniform _) (S.priced _ _)
  exact slotGo_iso ((S.bandTray s w τ).slotG (.rat _))
    (LegTwist.pinCut () (S.interval le))
    (hun.pin S.W.loose_rat (S.valid w) ()) _ (S.twist_sub ..)

lemma band_datum_iso (hp : nominal C ≤ P) :
    IsIso ((S.bandΓ s w τ).go (S.datum_le hp)) := by
  have h (d) (le : d ≤ S.twist P) (he : d = S.twist (nominal C)) :
      IsIso ((S.bandΓ s w τ).go le) := by subst d; exact S.band_go_iso s w τ hp
  exact h _ _ S.twist_nominal.symm

end Scroll
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
