module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Maskswork.Story
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Widths
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Slatted

/-!
# Unary witnesses at critical widths

For the sampling application, the integer-label operator (on a slot)
will have finite-stage budget witnesses **on sections**. Here we
build the witnesses and check the mask reading; budget estimates
will be handled separately. This uses unary patching (for binary
mask labels we'll use factorization).
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Maskswork

open DC Filter Studio Scale
open scoped ENNReal
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
  {P : Packets K} {β : ℕ → ℝ} {T : Point.Transfer E uf.ultra s κ}
  (U : Raw P β T) (I : ℕ → Type)
variable {I}

/-- Section modules at each stage. -/
abbrev rooms (d' : RowSeq I (Paint K)) (n : ℕ) :=
  ∀ i, (U.base n).W (d' n i)

abbrev RoomMaps (d' : RowSeq I (Paint K)) :=
  ∀ n i, Module.End (E n).R ((U.base n).W (d' n i))

/-- Unary patching criterion. -/
def Patch (a : Knot I K) (z : ∀ n i, (a.rl n i).J → ℤ)
    {d' : RowSeq I (Paint K)} (f : RoomMaps U d') : Prop :=
  ∀ᶠ n in uf.f, ∀ i x j,
    (f n i x).val - z n i j • x.val ∈ (U.base n).W (d' n i - a.pieces n i j)

private lemma missing {n : ℕ} {a : Knot I K} (u : U.OK)
    {t : Paint K} (h : (P.bar β).High t) (i : I n)
    (wa : (P.bed β).w t a.axis = Pole.width (a.rl n i).total) :
    (P.bar β).High (t - a.cut' n i) ∧
      (U.base n).W (t - a.cut' n i) = ⊥ := by
  have zero : (P.bed β).w (t - a.cut' n i) a.axis = 0 := by
    rw [Bed.w_sub, wa, Knot.cut', Bed.shift_mark, Finsupp.single_eq_same]
    exact sub_self _
  suffices high : (P.bar β).High (t - a.cut' n i) from
    ⟨high, (P.dye_paint β (U.X n)).blank_W (u.source n) a.axis high zero⟩
  constructor
  · intro r
    simpa [Knot.cut'] using h.1 r
  intro k
  change 0 ≤ (P.bed β).w _ _
  by_cases e : a.axis = k
  · rw [← e, zero]
  rw [Bed.w_sub, Knot.cut', Bed.shift_mark, Finsupp.single_eq_of_ne (Ne.symm e), sub_zero]
  exact h.2 k

theorem critical_stage {a b : Knot I K} (u : U.OK) (ab : a.axis ≠ b.axis)
    {n : ℕ} (i : I n) {t : Paint K} (h : (P.bar β).High t)
    (wa : (P.bed β).w t a.axis = Pole.width (a.rl n i).total)
    (wb : (P.bed β).w t b.axis = Pole.width (b.rl n i).total)
    (z : (a.rl n i).J → ℤ) :
    ∃ f : Module.End (E n).R ((U.base n).W t), ∀ x j,
      (f x).val - z j • x.val ∈ (U.base n).W (t - a.pieces n i j) := by
  obtain ⟨ha, ba⟩ := missing U u h i wa
  have both := (missing U u ha i (a := b) (by
    rw [Bed.w_sub, wb, Knot.cut', Bed.shift_mark, Finsupp.single_eq_of_ne (Ne.symm ab), sub_zero]
  )).1
  have sl := (P.dye_paint β (U.X n)).slatted_W (u.source n)
  exact Clasp.unary (sl a.axis) (sl b.axis) both ba (missing U u h i wb).2 z

variable {U} {d : HD I K} {d' : RowSeq I (Paint K)}

lemma width_rows (a : Knot I K) (dr : Draw d d')
    (wa : (P.hbed I β).w d a.axis = HP.width a.pole) :
    ∀ᶠ n in uf.f, ∀ i,
      (P.bed β).w (d' n i) a.axis = Pole.width (a.rl n i).total :=
  ((dr.w P β _).eq a.draw_pole.width).mp wa

theorem exists_patch {a b : Knot I K} (u : U.OK) (ab : a.axis ≠ b.axis)
    (dr : Draw d d') (high : (P.hbar I β).High d)
    (wa : (P.hbed I β).w d a.axis = HP.width a.pole)
    (wb : (P.hbed I β).w d b.axis = HP.width b.pole)
    (z : ∀ n i, (a.rl n i).J → ℤ) :
    ∃ f : RoomMaps U d', Patch U a z f := by
  let good n i (f : Module.End (E n).R ((U.base n).W (d' n i))) := ∀ x j,
    (f x).val - z n i j • x.val ∈ (U.base n).W (d' n i - a.pieces n i j)
  have mk n i : ∃ f, (∃ g, good n i g) → good n i f := by
    by_cases e : ∃ g, good n i g
    · exact ⟨_, fun _ => e.choose_spec⟩
    · exact ⟨0, fun h => (e h).elim⟩
  choose f hf using mk
  refine ⟨f, ?_⟩
  filter_upwards [(dr.high P β).mp high, width_rows a dr wa, width_rows b dr wb]
    with n h ha hb i
  exact hf n i (critical_stage U u ab i (h i) (ha i) (hb i) _)

variable {a : Knot I K} (b : Knot I K)
  {z : ∀ n i, (a.rl n i).J → ℤ} {f : RoomMaps U d'}

theorem Patch.writes (hf : Patch U a z f) (dr : Draw d d')
    (g : Ready I U) (ab : a.axis ≠ b.axis)
    (e : (U.F I).W d ≃ₗ[T.target.R] T.Obj (rooms U d'))
    (he : ∀ x, ∀ᶠ ω in T.env, ∀ i, (T.rep (e x) ω i).val = row U I x.val ω i)
    (x y : (U.F I).W d)
    (xy : T.lin (fun n => LinearMap.piMap (f n)) (e x) = e y) :
    (g.map ab (leftColor a b z)).Writes d d x.val y.val := by
  have act := T.rep_lin (fun n => LinearMap.piMap (f n)) (e x)
  rw [xy] at act
  apply g.writes
  refine reading_of U dr x.prop.1 y.prop.1 ?_
  filter_upwards [T.eventually hf, he x, he y, act] with ω h ex ey eq i
  exact Sees.of_left _ (fun j => by
    rw [← ey i, eq, ← ex i]
    exact (h i _ j).1)

/-- Empty-slot analogue of patch reading for an integer constant per stage. -/
theorem scalar_writes (g : (U.F I).A ⟶d (U.F I).A)
    (hg : (U.F I).Carries (U.F I) g 0)
    (e : (U.F I).W d ≃ₗ[T.target.R] T.Obj (rooms U d'))
    (he : ∀ x, ∀ᶠ ω in T.env, ∀ i, (T.rep (e x) ω i).val = row U I x.val ω i)
    (z : ℕ → ℤ)
    (square : ∀ x, ∀ᶠ ω in T.env, ∀ i,
      row U I (g.f x) ω i = z (T.idx ω) • row U I x ω i)
    (x y : (U.F I).W d)
    (xy : T.lin (fun n => (z n : Module.End (E n).R (rooms U d' n))) (e x) = e y) :
    (hg.op ∅).Writes d d x.val y.val := by
  refine ⟨(add_zero d).le, x.prop.1, y.prop.1, ?_⟩
  rw [Fabric.Carries.op_map, hg.map_rf]
  apply congrArg
  apply Subtype.ext
  apply U.migrate_injective I
  apply T.ext
  have act := T.rep_lin (fun n => (z n : Module.End (E n).R (rooms U d' n))) (e x)
  rw [xy] at act
  filter_upwards [act, he x, he y, square x.val] with ω h ex ey sq
  funext i
  change row U I (g.f x.val) ω i = row U I y.val ω i
  rw [sq, ← ex, ← ey, h]
  rfl

end OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Maskswork
