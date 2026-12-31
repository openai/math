module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Rig
public import OAI.NumberTheory.Langlands.SpreeWhisk
public import OAI.NumberTheory.Langlands.Cloud.Emb.EmbExtension
import OAI.NumberTheory.Langlands.Cloud.Companion.SpreeCogen
import OAI.NumberTheory.Langlands.Wires.Lattice
import OAI.NumberTheory.Langlands.GraphSquare

/-!
# Display rig arrow lemmas

Intertwining with cut/insertions; whiskering comparison. Static arrows.
Cogeneration by displayed endos.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display

open scoped Ac

open Cloud Wires

variable [Serre.Available.{0}] [Brew] [Blend]
variable {I L : Type} {B : Cloud} {D : DiskChart} {V : UFrame L}
variable {S : Slots B D V} {a : Band D} {U : UFrame I}

local notation "Sea" => V.brew fun _ => B
local notation "Low" => U.brew fun _ => B
local notation "Pool" => U.brew fun _ => Sea
local notation "Tint" => U.tint B V

variable {K : I → (V.brew fun _ => B).N}

namespace Shot

/-- Comparison with whiskering by `Z`. -/
def comparison (s : Shot S a U K) (Z : (Low).N) :
    AI (s.F.seq (tRight ((Tint).F Z))) ((tRight Z).seq s.F) where
  app X := tAssoc s.wire ((Tint).F X) ((Tint).F Z)
  natural f := tAssoc_nat (aid s.wire) ((Tint).F.map f) (aid ((Tint).F Z))

/-- Natural transformation on a window given by an arrow between slot wires. -/
def link (s t : Shot S a U K) (d : ℝ) (u : (Pool).W.Mat s.wire t.wire) :
    AT (s.F.seq ((Pool).W.eval d)) (t.F.seq ((Pool).W.eval d)) where
  app X := (Pool).W.coeff ((Pool).R.active.wr u ((Tint).F X)) d
  natural f := by
    rw [Running.coeff_wr, Running.coeff_wr]
    exact (((Pool).R.activeAt d).wr_natural _ ((Tint).F.map f)).symm

end Shot

namespace Rig

variable (R : Rig S a U) {d : ℝ}

variable {R} in
lemma Respect.square {s t : Shot S a U K} {u} (h : R.Respect d s t u)
    {X Y : R.actor.N} {f : Mor (R.actor.W.eval d X) (R.actor.W.eval d Y)}
    {g k} (hs : (R.slot s).Rel d f g) (ht : (R.slot t).Rel d f k) :
    (s.link t d u).app X ≫ₐ k = g ≫ₐ (s.link t d u).app Y := by
  rw [← AT.graphSb_inc, ← hs, ← ht]
  exact h _

/-- Covers at all endpoints. -/
def Robust (d : ℝ) {X Y : R.actor.N} (f : Mor (R.actor.W.eval d X) (R.actor.W.eval d Y)) : Prop :=
  ∀ z : a.Ends I, (R.ep z).Covers d f

variable {R}

lemma Robust.displayed {X Y : R.actor.N} {f : Mor (R.actor.W.eval d X) (R.actor.W.eval d Y)}
    (hf : R.Robust d f) : R.Displayed d f :=
  fun z => (hf z).print

namespace Holds

variable [ExtensionKit.{0,0}] [B.Central] {P : Pod B D} (h : R.Holds P)
include h

/-- Cogeneration by robust endomorphisms. -/
lemma cogenerator (d : ℝ) (X : R.actor.N) (p : Sb (R.actor.W.eval d X)) :
    ∃ f : Mor (R.actor.W.eval d X) (R.actor.W.eval d X),
      f.ker = p ∧ R.Robust d f := by
  obtain ⟨g, hg, hr⟩ := h.generator _ _ ((R.actor.W.down (Companion.k d) X).pull p)
  obtain ⟨f, hf⟩ := Companion.exists_law hg
  exact ⟨f, hf.ker, fun z => hf.covers (h.ep_scalar z) hg (hr z)⟩

lemma ep_static_arr (z : a.Ends I) {X Y} (f : Mor ((Low).W.eval d X) ((Low).W.eval d Y)) :
    (R.ep z).Rel d (R.static.arr f) f := by
  obtain ⟨g, rfl⟩ := (Low).W.lift f
  rw [Emb.arr_coeff]
  exact h.ep_static z _ _

lemma slot_static_arr (s : Shot S a U K)
    {X Y} (f : Mor ((Low).W.eval d X) ((Low).W.eval d Y)) :
    (R.slot s).Rel d (R.static.arr f)
      (((Pool).R.activeAt d).wl s.wire ((Tint).arr f)) := by
  obtain ⟨g, rfl⟩ := (Low).W.lift f
  rw [Emb.arr_coeff, Emb.arr_coeff, ← Running.coeff_wl]
  exact h.slot_static s _ _

lemma static_robust {X Y} (f : Mor ((Low).W.eval d X) ((Low).W.eval d Y)) :
    R.Robust d (R.static.arr f) := by
  intro z
  rw [(h.ep_static_arr z f).covers_iff_rk, Emb.rk_arr, h.ep_scale, one_mul]

lemma ep_static_sub (z : a.Ends I) {X} (p : Sb ((Low).W.eval d X)) :
    (R.ep z).sp (R.static.sub p) = p := by
  obtain ⟨f, rfl⟩ := (Low).W.column p
  rw [Emb.sub_range]
  exact ((h.ep_static_arr z _).covers_iff_range.mp (h.static_robust _ z)).symm

variable {X Y : R.actor.N} {f : Mor (R.actor.W.eval d X) (R.actor.W.eval d Y)}

lemma ep_wr {z : a.Ends I} {g} (hf : (R.ep z).Rel d f g) (Z : R.actor.N) :
    (R.ep z).Rel d ((R.actor.R.activeAt d).wr f Z)
      (((Low).R.activeAt d).wr g Z) := by
  refine hf.wr_of_sq (s := R.ep z) (X := X) (Y := Y) (Z := Z) (T := Z)
    (e := AI.refl (tRight Z)) (h.ep_whisk z Z) ?_
  change ((Low).W.eval d).map (aid _) ≫ₐ _ = _ ≫ₐ ((Low).W.eval d).map (aid _)
  rw [AF.map_aid, AF.map_aid, Mor.aid_seq, Mor.seq_aid]

lemma slot_whisk' (s : Shot S a U K) (Z : R.actor.N) :
    (R.slot s).Whisk Z ((Tint).F Z) (s.comparison Z).app :=
  h.slot_whisk s Z

lemma displayed_wr (hf : R.Displayed d f) (Z : R.actor.N) :
    R.Displayed d ((R.actor.R.activeAt d).wr f Z) :=
  fun z => (hf z).wr (e := AI.refl (tRight Z)) (h.ep_whisk z Z)

lemma robust_wr (hf : R.Robust d f) (Z : R.actor.N) :
    R.Robust d ((R.actor.R.activeAt d).wr f Z) :=
  fun z => (hf z).wr (e := AI.refl (tRight Z)) (h.ep_whisk z Z)

lemma robust_move (hf : R.Robust d f) (m : R.actor.S.Move) :
    R.Robust d ((R.actor.R.storedAt d).move m f) :=
  fun z => (hf z).move (h.ep_move z m)

variable {b : R.actor.S.Region} {p : Sb (R.actor.W.eval d X)}

private lemma squeeze (hb : R.actor.S.Bank b) (hp : R.actor.R.SupportsSb b p)
    (hf : R.Robust d f) :
    ∃ g : R.actor.W.Mat X Y, R.actor.R.stored.Supports b g ∧
      R.Robust d (R.actor.W.coeff g d) ∧
      ∃ m : R.actor.S.Move, R.actor.R.moveSb m p = p ∧
        R.actor.W.coeff g d = (R.actor.R.storedAt d).move m f := by
  rw [Running.supportsSb_iff] at hp
  obtain ⟨t, ht, le, hp⟩ := hp.shrink
  obtain ⟨m, hm, hm', _⟩ := hb.fresh ht
  rw [sup_eq_right.mpr le] at hm'
  obtain ⟨a, rfl⟩ := R.actor.W.lift f
  refine ⟨R.actor.R.stored.move m a, ?_, ?_⟩
  · exact ((R.actor.R.stored.storage X Y).supports_move m a).mono hm'
  · rw [Running.coeff_move]
    exact ⟨h.robust_move hf m, m, hp.fix hm, rfl⟩

lemma generator_bank (hb : R.actor.S.Bank b) (hp : R.actor.R.SupportsSb b p) :
    ∃ g : R.actor.W.Mat X X, R.actor.R.stored.Supports b g ∧
      (R.actor.W.coeff g d).range = p ∧ R.Robust d (R.actor.W.coeff g d) := by
  obtain ⟨f, hf, hf'⟩ := h.generator d X p
  obtain ⟨g, supp, rob, m, hm, hg⟩ := h.squeeze hb hp hf'
  refine ⟨g, supp, ?_, rob⟩
  rw [hg, ← Running.moveSb_range, hf, hm]

lemma cogenerator_bank (hb : R.actor.S.Bank b) (hp : R.actor.R.SupportsSb b p) :
    ∃ g : R.actor.W.Mat X X, R.actor.R.stored.Supports b g ∧
      (R.actor.W.coeff g d).ker = p ∧ R.Robust d (R.actor.W.coeff g d) := by
  obtain ⟨f, hf, hf'⟩ := h.cogenerator d X p
  obtain ⟨g, supp, rob, m, hm, hg⟩ := h.squeeze hb hp hf'
  refine ⟨g, supp, ?_, rob⟩
  rw [hg, ← Running.moveSb_ker, hf, hm]

end Holds
end Rig
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display
