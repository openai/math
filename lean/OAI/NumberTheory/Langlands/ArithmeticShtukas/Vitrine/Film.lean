module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine.Glass
public import OAI.NumberTheory.Langlands.Cloud.CloudArmor
public import OAI.NumberTheory.Langlands.Low.Dock
public import OAI.NumberTheory.Langlands.Wires.Up
import OAI.NumberTheory.Langlands.GraphSquare

/-!
# One slot presentation across widths

Aperture heart arrows on the wires are precisely physical slot
arrows. Here we record more: the arrows in the bench's through
system (the whole category of integral families) are precisely the
through physical slot arrows, also on banks.

We require a `Film`, compatibility of the given Glasses across all
widths, with mixed-width portholes accessible by widening. Then
`run`, `slot_iff` use the graph square along `up`; this requires
only a countable cofinal sequence of slot sets, one per positive
integer. Thus even before collapsing to an individual viewer,
when equations hold in this bench they have literal physical
semantics (`all_views`, `faithful`). At the width itself, recall we
already have the full slot dictionary for all arrows (`Spin`).
Applied with the FM (physical model) fully faithful; thus all
`FrameArrow` are actual arrows of the passive center on these wires,
`onSlot`. `onSlot_prefix`: literally tensoring in the passive
wire category, with unit on padded slots. Composition/addition and
whiskering of these can thus also be read literally in that
category by `onSlot_eye`, the tick rules and `all_views`.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine

open CategoryTheory.Langlands

open scoped Ac
open LatticeModifications

abbrev Width := {d : ℝ // 0 < d}

variable [Wires.ExtensionKit.{0, 0}]
  (A : Cloud) [A.Central] [QLinear A.C]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
    [Subsingleton (Eval C)]
  (F : TFun A.armor.B.N (FB C))

/-- A constant slot pack across all widths; compatible with a step. -/
structure Film where
  book : ChartBook A.S
  pack : PackOn book A.armor.B.N
  amp (d : Width) : (Low.port F d.property).sys.Amplifier pack (A.armor.port d).sys
  full (d) : (amp d).Full
  dances (d) : (amp d).Dances (.id _) (A.armor.ctrl d).storage
  panel {c d : Width} {X : A.armor.B.N} (le : c.val ≤ d.val) (i)
      (p : Sb (win d (F (pack.bat i ⊗ₒ X)))) :
    (A.widen c).sb ((amp c).close i ((up _ le).pull p)) =
      (A.center.W.up le X).pull ((A.widen d).sb ((amp d).close i p))

namespace Film

variable {A F} (m : Film A F) {X Y : A.armor.B.N}

abbrev glass (d : Width) : Glass (a := A.armor) d (Low.port F d.property) :=
  ⟨m.book, m.pack, m.amp d, m.full d, m.dances d⟩

abbrev FrameArrow (i) (X Y) := Mor (F (m.pack.bat i ⊗ₒ X)) (F (m.pack.bat i ⊗ₒ Y))

/-- Present a through arrow on slots. -/
def Films (i) (f : m.FrameArrow i X Y) (a : A.armor.B.Arr X Y) : Prop :=
  ∀ d : Width, (A.armor.eye d).map a = (m.amp d).spin i ((win d).map f)

section
variable {M D : Ac} [Abel D] {S T : AF M D}

omit [Wires.ExtensionKit] in
private theorem graph_pull_iff (t : AT S T) {P Q : M} (h : (t.app Q).Monic)
    (f : Mor (S P) (S Q)) (g : Mor (T P) (T Q)) :
    S.graphSb f = (t.app (bip P Q)).pull (T.graphSb g) ↔
      t.app P ≫ₐ g = f ≫ₐ t.app Q := by
  constructor
  · intro e
    exact (t.graphSb_inc f g).mp (Mor.push_le_iff.mpr e.le)
  · intro e
    ext
    rw [Mor.mem_pull, AF.mem_graphSb, AF.mem_graphSb, t.map_on_app, t.map_on_app,
      ← Mor.seq_apply _ g, e, Mor.seq_apply]
    exact h.eq_iff.symm

end

variable {P Q : FB C}

omit [Wires.ExtensionKit] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
    [Subsingleton (Eval C)] in
private theorem through_fb {c d} (le : c ≤ d)
    (f : Mor (win c P) (win c Q)) (g : Mor (win d P) (win d Q))
    (h : up P le ≫ₐ g = f ≫ₐ up Q le) :
    g ≫ₐ down Q le = down P le ≫ₐ f := by
  apply (monic_up Q le).cancel.mp
  rw [Mor.seq_assoc, down_up, Mor.seq_assoc, ← h, ← Mor.seq_assoc, down_up]
  exact (tau_nat ..).symm

omit [Wires.ExtensionKit] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
    [Subsingleton (Eval C)] in
private theorem of_fb (f : ∀ d : Width, Mor (win d P) (win d Q))
    (h : ∀ {c d : Width} (le : c.val ≤ d.val), up P le ≫ₐ f d = f c ≫ₐ up Q le) :
    ∃ g : Mor P Q, ∀ d : Width, (win d).map g = f d := by
  let g := fun d : ℝ => if hd : 0 < d then f ⟨_, hd⟩ else (0 : Mor (win d P) (win d Q))
  have hh : ∀ {c d : ℝ} (le : c ≤ d), g d ≫ₐ down Q le = down P le ≫ₐ g c := by
    intro c d le
    rcases lt_or_ge 0 c with hc|hc
    · simpa only [g, dite_eq_left hc, dite_eq_left (hc.trans_le le)] using!
        through_fb le _ _ (h (c := ⟨c, hc⟩) (d := ⟨d, hc.trans_le le⟩) le)
    · exact Mor.ext fun _ => (el_win_of_nonpos _ hc _).trans (el_win_of_nonpos _ hc _).symm
  exact ⟨⟨g, fun le => (hh le).symm⟩, fun d => dite_eq_left d.property⟩

omit [Wires.ExtensionKit] in
private theorem of_cm (B : Cloud) [B.Central] {X Y : B.N}
    (f : ∀ d : Width, Mor (B.W.eval d X) (B.W.eval d Y))
    (h : ∀ {c d : Width} (le : c.val ≤ d.val),
      B.W.up le X ≫ₐ f d = f c ≫ₐ B.W.up le Y) :
    ∃ a : B.W.Mat X Y, ∀ d : Width, B.W.coeff a d = f d := by
  let g (d : ℝ) : Mor (B.W.eval d X) (B.W.eval d Y) :=
    if hd : 0 < d then f ⟨_, hd⟩ else 0
  have hh : B.W.Compatible g := by
    intro d c le
    rcases lt_or_ge 0 c with hc|hc
    · simpa only [g, dite_eq_left hc, dite_eq_left (hc.trans_le le)] using!
        (B.W.up_iff le ..).mp (h (c := ⟨c, hc⟩) (d := ⟨d, hc.trans_le le⟩) le)
    · have z : IsZeroA (B.W.eval c Y) := len_faithful _ _ (by rw [B.W.len_eval, max_eq_right hc, zero_mul])
      rw [← Mor.seq_aid (g d ≫ₐ _), ← Mor.seq_aid (_ ≫ₐ g c)]
      unfold IsZeroA at z
      rw [z, Mor.seq_zero, Mor.seq_zero]
  exact ⟨B.W.mkMat g hh, fun d => dite_eq_left d.property⟩

private abbrev col (m : Film A F) (i) (d : Width) :=
  (tLeft (m.pack.bat i)).seq (Low.eval F d).toAF

private def beam (m : Film A F) (i) (d : Width)
    (f : Mor (m.col i d X) (m.col i d Y)) : Mor (A.center.W.eval d X) (A.center.W.eval d Y) :=
  (A.widen d).map ((m.amp d).spin i f)

private theorem graph_beam (i) (d) (f : Mor (m.col i d X) (m.col i d Y)) :
    (A.center.W.eval d).graphSb (m.beam i d f) =
      (A.widen d).sb ((m.amp d).close i ((m.col i d).graphSb f)) :=
  ((A.widen d).graph _).symm.trans (congrArg (A.widen d).sb ((m.amp d).graph_spin i f))

omit [A.Central] in
private theorem clear (d : Width) (a : A.armor.B.Arr X Y) :
    (A.widen d).map ((A.armor.eye d).map a) = A.center.W.coeff a d :=
  A.widen_map d _

omit [Wires.ExtensionKit] [QLinear A.C] in
private theorem graph_wide {X Y : A.center.N} {c d} (le : c ≤ d)
    (f : Mor (A.center.W.eval c X) (A.center.W.eval c Y))
    (g : Mor (A.center.W.eval d X) (A.center.W.eval d Y)) :
    (A.center.W.eval c).graphSb f = (A.center.W.up le (bip X Y)).pull ((A.center.W.eval d).graphSb g) ↔
    A.center.W.up le X ≫ₐ g = f ≫ₐ A.center.W.up le Y :=
  graph_pull_iff (t := ⟨A.center.W.up le, fun z => (A.center.W.up_map z le).symm⟩)
    (A.center.W.up_monic _ _) _ _

private theorem beam_iff (i) {c d : Width} (le : c.val ≤ d.val)
    (f : Mor (m.col i c X) (m.col i c Y)) (g : Mor (m.col i d X) (m.col i d Y)) :
    A.center.W.up le X ≫ₐ m.beam i d g = m.beam i c f ≫ₐ A.center.W.up le Y ↔
    up (F (m.pack.bat i ⊗ₒ X)) le ≫ₐ g = f ≫ₐ up (F (m.pack.bat i ⊗ₒ Y)) le := by
  erw [← graph_wide, m.graph_beam, m.graph_beam]
  erw [← m.panel (c := c),
    (A.widen c).sb_injective.eq_iff, ((m.amp c).close_injective i).eq_iff]
  let t : AT (m.col i c) (m.col i d) :=
    ⟨fun Z => up (F (m.pack.bat i ⊗ₒ Z)) le,
     fun z => (up_nat (F.map (_ ◁ₐ z)) le).symm⟩
  exact graph_pull_iff t (monic_up _ _) _ _

theorem exists_run (i) (f : m.FrameArrow i X Y) : ∃ a, m.Films i f a := by
  obtain ⟨a, h⟩ := of_cm A.center
    (fun d => m.beam i d ((win d).map f)) (fun le => (m.beam_iff i le ..).mpr (up_nat _ _))
  exact ⟨a, fun d => (A.widen d).map_faithful ((clear d a).trans (h d))⟩

def run (i) (f : m.FrameArrow i X Y) : A.armor.B.Arr X Y := (m.exists_run i f).choose

theorem films (i) (f : m.FrameArrow i X Y) : m.Films i f (m.run i f) :=
  (m.exists_run i f).choose_spec

omit [A.Central] in
theorem all_views {a b : A.armor.B.Arr X Y}
    (h : ∀ d : Width, (A.armor.eye d).map a = (A.armor.eye d).map b) : a = b := by
  apply A.center.W.coeff_ext
  intro x
  apply (A.center.W.down_epic (le_max_left x 1) X).cancel.mp
  erw [← A.center.W.coeff_down, ← A.center.W.coeff_down]
  exact congrArg (· ≫ₐ _) (h ⟨_, one_pos.trans_le (le_max_right _ _)⟩)

theorem faithful (i) : Function.Injective (m.run (X := X) (Y := Y) i) := by
  intro f g h
  have e (d : Width) : (win d).map f = (win d).map g := by
    apply (m.amp d).spin_faithful i
    rw [← m.films i f d, ← m.films i g d, h]
  apply FB.ext
  intro d
  rcases lt_or_ge 0 d with hd|hd
  · exact e ⟨_, hd⟩
  · exact Mor.ext fun _ => (el_win_of_nonpos _ hd _).trans (el_win_of_nonpos _ hd _).symm

private def On (i : m.book.Chart) (d : Width) (a : A.armor.B.Arr X Y) : Prop :=
  ∃ p, (m.amp d).close i p = (A.armor.eye d).eval.graphSb ((A.armor.eye d).map a)

private theorem of_on (i) (a : A.armor.B.Arr X Y) (h : ∀ d, m.On i d a) :
    ∃ f, m.run i f = a := by
  choose g hg using fun d => Porthole.Emb.of_graph ((m.amp d).socket i) _ (h d).choose_spec
  have hw (d) : m.beam i d (g d) = A.center.W.coeff a d :=
    (congrArg (A.widen d).map (hg d)).trans (clear _ _)

  obtain ⟨f, hf⟩ := of_fb g (by
    intro c d le
    apply (m.beam_iff (X := X) (Y := Y) i (c := c) (d := d) le (g _) (g _)).mp
    rw [hw, hw]
    exact A.center.W.up_coeff a le)
  exact ⟨f, all_views fun d => (m.films i f d).trans
    ((congrArg ((m.amp d).spin i) (hf d)).trans (hg d))⟩

theorem of_presentations (i) (a : A.armor.B.Arr X Y)
    (h : ∀ d, ∃ p, (m.amp d).close i p =
      (A.armor.eye d).eval.graphSb ((A.armor.eye d).map a)) :
    ∃ f, m.run i f = a :=
  m.of_on i a h

private theorem on_lower {c d : Width} {i} {a : A.armor.B.Arr X Y}
    (le : c.val ≤ d.val) (h : m.On i d a) : m.On i c a := by
  obtain ⟨p, hp⟩ := h
  refine ⟨(up _ le).pull p, (A.widen c).sb_injective ?_⟩
  rw [m.panel, hp, Porthole.Emb.graph, Porthole.Emb.graph, clear, clear]
  exact ((graph_wide le ..).mpr (A.center.W.up_coeff a le)).symm

private theorem represented {b} (hb : A.S.Bank b) (a : A.armor.B.Arr X Y)
    (h : A.armor.B.s.Supports b a) : ∃ i, m.book.loc i ≤ b ∧ ∃ f, m.run i f = a := by
  let c (n : ℕ) : Width := ⟨(n:ℝ)+1, add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos⟩
  have h₁ (n) : ∃ j, m.book.loc j ≤ b ∧ m.On j (c n) a := by
    obtain ⟨j, hj, f, hf⟩ := ((m.glass (c n)).stocks _ hb).mp ((A.armor.eye _).supports_map h)
    exact ⟨j, hj, _, ((m.amp (c n)).graph_spin _ f).symm.trans (congrArg _ hf)⟩

  choose j hj hon using h₁
  obtain ⟨r, hr, le⟩ := DirectedStore.directed (fun n => m.book.loc (j n))
    (fun _ => m.book.tiny _)
  obtain ⟨i, hi⟩ := m.book.exists_loc (r := r ⊓ b) (hr.mono inf_le_left)
  refine ⟨i, hi.le.trans inf_le_right, m.of_on i a (fun d => ?_)⟩
  obtain ⟨n, hn⟩ := exists_nat_gt d.val
  obtain ⟨p, hp⟩ := hon n
  obtain ⟨_, s⟩ := m.book.exists_prefix ((le_inf (le n) (hj n)).trans hi.ge)
  exact m.on_lower (d := c n) (hn.le.trans (le_add_of_nonneg_right one_pos.le))
    ⟨_, ((m.amp (c n)).close_install s _).trans hp⟩

theorem slot_iff {b} (hb : A.S.Bank b) (a : A.armor.B.Arr X Y) :
    A.armor.B.s.Supports b a ↔ ∃ i, m.book.loc i ≤ b ∧ ∃ f, m.run i f = a := by
  refine ⟨m.represented hb _, ?_⟩
  rintro ⟨i, hi, f, rfl⟩ _ _ h
  apply all_views
  intro d
  rw [Bench.Eye.map_move, Bench.Eye.map_move]
  have hs : (A.armor.eye d).store.Supports b ((A.armor.eye d).map (m.run i f)) :=
    ((m.glass d).stocks _ hb).mpr ⟨i, hi, _, (m.films i f d).symm⟩
  exact hs h

/-- Presentation by a through slot arrow *in the passive center*.
(FM will be fully faithful on through arrows for our actual venues.)
-/
abbrev onSlot (i) (f : Mor (m.pack.bat i ⊗ₒ X) (m.pack.bat i ⊗ₒ Y)) :=
  m.run i (F.map f)

theorem onSlot_eye (i) (f : Mor (m.pack.bat i ⊗ₒ X) (m.pack.bat i ⊗ₒ Y)) (d : Width) :
    (A.armor.eye d).map (m.onSlot i f) = (m.amp d).tick i f :=
  m.films i (F.map f) d

theorem onSlot_prefix {i j k} (h : m.book.Split i j k)
    (f : Mor (m.pack.bat j ⊗ₒ X) (m.pack.bat j ⊗ₒ Y)) :
    m.onSlot k (m.pack.installCmd h f) = m.onSlot j f := by
  apply all_views
  intro d
  rw [m.onSlot_eye, m.onSlot_eye]
  exact (m.amp d).tick_install _ _ _

end Film

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine
