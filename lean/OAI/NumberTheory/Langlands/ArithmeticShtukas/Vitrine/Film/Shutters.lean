module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine.Film.Transom
public import OAI.NumberTheory.Langlands.Cloud.CloudLamp
import OAI.NumberTheory.Langlands.GraphSquare

/-!
# Width restriction in the slot dictionary

For the actual viewers, **full** compatibility of wage lamp
and width economics also on **any** wide slot presentation of
an arrow. Such a physical slot arrow restricts by the down square
to an arrow at smaller width on the same slot (always, no need
for a through lift with such slots). In particular one can check the
test `range ≤ lamp.deep` literally by restriction-to-zero (of
the occupant). Thus compatible even when changing slot presentations.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine.Film

open CategoryTheory.Langlands

open scoped Ac
open LatticeModifications

section
variable {C : Ac} [Abel C] [Tau C] {X Y : FB C} {c d : ℝ}

theorem shrinks (h : c ≤ d) (f : Mor (win d X) (win d Y)) :
    ∃! g, down X h ≫ₐ g = f ≫ₐ down Y h := by
  have hz : tau c _ ≫ₐ f ≫ₐ down Y h = 0 := by
    rw [← Mor.seq_assoc, tau_nat, Mor.seq_assoc,
      (exact_tau_down Y h).seq_eq_zero, Mor.seq_zero]
  have e := (exact_tau_down X h).seq_desc (epic_down X h) _ hz
  exact ⟨_, e, fun _ hg => (epic_down X h).cancel.mp (Eq.trans hg e.symm)⟩

/-- Restrict along `down` to the narrower window. -/
def shrink (h : c ≤ d) (f : Mor (win d X) (win d Y)) :
    Mor (win c X) (win c Y) :=
  (shrinks h f).exists.choose

theorem shrink_square (h : c ≤ d) (f : Mor (win d X) (win d Y)) :
    down X h ≫ₐ shrink h f = f ≫ₐ down Y h :=
  (shrinks h f).exists.choose_spec


/-- Every compatible family of physical arrows on widths, even just
on a cofinal family of widths, is an actual through arrow. -/
theorem cofinal_through {I : Type*} {w : I → ℝ} (cof : ∀ t, ∃ i, t ≤ w i)
    (f : ∀ i, Mor (win (w i) X) (win (w i) Y))
    (sq : ∀ i j (h : w i ≤ w j), down X h ≫ₐ f i = f j ≫ₐ down Y h) :
    ∃! g : Mor X Y, ∀ i, (win (w i)).map g = f i := by
  have aux (d) : ∃ g : Mor (win d X) (win d Y), ∀ i (h : d ≤ w i),
      down X h ≫ₐ g = f i ≫ₐ down Y h := by
    obtain ⟨i, hi⟩ := cof d
    obtain ⟨g, hg⟩ := (shrinks hi (f i)).exists
    refine ⟨g, fun j hj => ?_⟩
    rcases le_total (w i) (w j) with h|h
    · rw [← down_trans X hi h, Mor.seq_assoc, hg, ← Mor.seq_assoc, sq,
        Mor.seq_assoc, down_trans]
    · apply (epic_down X h).cancel.mp
      rw [← Mor.seq_assoc, down_trans, hg, ← Mor.seq_assoc _ (f j), sq,
        Mor.seq_assoc, down_trans]

  choose g hg using aux
  have nat {a b} (h : a ≤ b) : down X h ≫ₐ g a = g b ≫ₐ down Y h := by
    obtain ⟨i,hi⟩ := cof b
    apply (epic_down X hi).cancel.mp
    rw [← Mor.seq_assoc, down_trans, hg, ← Mor.seq_assoc _ (g b), hg,
      Mor.seq_assoc, down_trans]
  refine ⟨FB.mkMor g nat, ?_, ?_⟩
  · intro i
    rw [FB.win_mkMor]
    simpa using hg (w i) i le_rfl
  · intro k hk
    refine FB.ext fun d => ?_
    obtain ⟨i, hi⟩ := cof d
    apply (epic_down X hi).cancel.mp
    rw [down_nat, hk, FB.win_mkMor, hg]

end

variable [Wires.ExtensionKit.{0,0}] {A : Cloud} [A.Central] [QLinear A.C]
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
    {F : TFun A.armor.B.N (FB C)} (m : Film A F)
    {X Y : A.armor.B.N}

abbrev frame (i : m.book.Chart) (d : Width) : AF A.armor.B.N C :=
  (tLeft (m.pack.bat i)).seq (Low.eval F d).toAF

variable (hm : m.Scalars) {c d : Width} (h : c ≤ d) (i)
  (f : Mor (m.frame i d X) (m.frame i d Y))

include hm

theorem spin_shrink :
    (m.amp d).spin i f ≫ₐ A.reduce h Y =
      A.reduce h X ≫ₐ (A.broaden h).map ((m.amp c).spin i (shrink (show c.val ≤ d.val from h) f)) := by
  have le : c.val ≤ d.val := h
  let t : AT (A.center.W.eval d) (A.center.W.eval c) :=
    ⟨A.center.W.down le, A.center.W.down_nat le⟩
  suffices e :
      A.center.W.down le X ≫ₐ (A.widen c).map ((m.amp c).spin i (shrink le f)) =
      (A.widen d).map ((m.amp d).spin i f) ≫ₐ A.center.W.down le Y by
    rw [A.widen_map, A.widen_map] at e
    exact e.symm
  apply (t.graphSb_inc ..).mp
  erw [Mor.push_le_iff, ← (A.widen d).graph, ← (A.widen c).graph,
    (m.amp c).graph_spin, (m.amp d).graph_spin]
  erw [m.transom_wide hm le, (A.widen d).sb_le_sb, (m.amp d).close_le_close]
  let s : AT (m.frame i d) (m.frame i c) :=
    ⟨fun _ => down _ le, fun a => (down_nat (F.map (_ ◁ₐ a)) le).symm⟩
  exact Mor.push_le_iff.mp ((s.graphSb_inc f _).mpr (shrink_square le f))

/-- Any wide occupant of an active arrow specializes literally. -/
theorem occupies_shrink (a : A.armor.B.Arr X Y)
    (e : (A.armor.eye d).map a = (m.amp d).spin i f) :
    (A.armor.eye c).map a =
      (m.amp c).spin i (shrink (show c.val ≤ d.val from h) f) := by
  apply A.broaden_faithful h
  apply (A.reduce_epic h _).cancel.mp
  rw [← A.reduce_natural, e, m.spin_shrink hm]

/-- Wage criterion for any wide occupant, with cutoff c. -/
theorem deep_iff :
    ((m.amp d).spin i f).range ≤ (A.lamp c d).deep _ ↔
      shrink (show c.val ≤ d.val from h) f = 0 := by
  have z : (m.amp c).spin i (X := X) (Y := Y) 0 = 0 := by
    have eq := (m.amp c).spin_add i (X := X) (Y := Y) 0 0
    rw [add_zero] at eq
    exact add_left_cancel (eq.symm.trans (add_zero _).symm)
  rw [← ((m.amp c).spin_faithful i).eq_iff,
    ← Function.Injective.eq_iff (f := (A.broaden h).map) (fun _ _ => fun e => A.broaden_faithful h e),
    ← (A.reduce_epic h _).cancel, z, AF.map_zero, Mor.seq_zero]
  erw [← A.ker_reduce_lamp h, Mor.range_le_ker_iff, m.spin_shrink hm]

/-- Active arrow test in a wage lamp, precisely by its occupant on physical slots. -/
theorem through_zero (a : A.armor.B.Arr X Y)
    (e : (A.armor.eye d).map a = (m.amp d).spin i f) :
    ((A.lamp c d).eye.map a).range ≤ (A.lamp c d).deep _ ↔
      shrink (show c.val ≤ d.val from h) f = 0 := by
  erw [e]
  exact m.deep_iff hm h i f

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine.Film
