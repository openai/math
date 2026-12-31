module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Guest
import OAI.NumberTheory.Langlands.Wires.Extension
import OAI.NumberTheory.Langlands.Wires.RunPort
import OAI.NumberTheory.Langlands.AF.AFProdSb

/-!
A choir gives a specialization Spree. Fixed costs permit pushing along neutrals
and down; equality for preimages follows by lengths. The perfect covers
give generators. Riffs (families of ink) specialize coefficientwise.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make

open scoped Ac
open Cloud Wires

open Filter bip
open scoped Topology
variable [Serre.Available.{0}] [Brew]

variable {B : Cloud} {D : DiskChart}

variable [B.Central] {P : Pod B D} {a : Band D}
variable {I : Type} {U : UFrame I}
local notation "bb" => fun _ : I => B
local notation "E" => U.brew bb

variable {X Y Z : (U.brew fun _ => B).N} {d ε δ : ℝ}
variable {H : Cloud} [H.Central]
local notation "hh" => fun _ : I => H
local notation "K" => U.brew hh
local notation "K0" => Choir.dewning P a U
local notation "aa" => fun _ : I => a.g.brew (fun _ => B)
local notation "A" => U.brew aa

variable [ExtensionKit.{0,0}]

namespace Hall
variable (M : Hall P a U)
local notation "λ₀" => M.room.mm
local notation "L" => M.room.extn

local notation "F" => Choir.F K0
local notation "J" => M.W.eval d

open Wires.MatMap.Extension

variable [U.CI]

open Wires.MatMap

variable (k : Choir P a U H)
local notation "R" => k.F.seq (Wires.eval (Cloud.W K) d)

def touch (p : Sb (M.W.eval d X)) : Sb ((K).W.eval d (k.F X)) :=
  k.value (M.has_level p).choose

omit [ExtensionKit] in
lemma touch_eq {p : Sb (M.W.eval d X)} {f : Panel P U X d}
    (l : f.Level a) (h : f.fog a = (L).sub p) :
    M.touch k p = k.value f :=
  k.value_eq (M.has_level p).choose_spec.1 l ((M.has_level p).choose_spec.2.trans h.symm)

lemma rk_touch (p : Sb (M.W.eval d X)) :
    rk (M.touch k p) = k.scale * rk p := by
  obtain ⟨f,l,h⟩ := M.has_level p
  rw [touch_eq _ _ l h, k.value_length l, h, sub_rk]

omit [ExtensionKit] in
lemma touch_inc (u : Mor X Y) {p q} (h : ((J).map u).push p ≤ q) :
    ((R).map u).push (M.touch k p) ≤ M.touch k q := by
  obtain ⟨f,l,s⟩ := M.has_level p
  obtain ⟨g,l',s'⟩ := M.has_level q
  rw [touch_eq _ _ l s, touch_eq _ _ l' s', ← k.value_post]
  apply k.value_mono (l.fixed.post _) l'.tight
  rw [s', Panel.fog, Choir.value_post]
  rw [AF.seq_map, ← Panel.fog, s, ← (L).arr_eval, ← (L).sub_push]
  exact (L).sub_mono h

omit [ExtensionKit] [Serre.Available] [Brew] in
private lemma rk_down {C : Cloud} {c d : ℝ} {Y : C.N} (h : c ≤ d)
    (p : Sb (C.W.eval c Y)) :
    rk ((C.W.down h Y).pull p) = rk p + (max d 0 - max c 0) * C.W.rank Y := by
  have t := (C.W.down h Y).gap_gc ⊤ p
  rw [Mor.push_top, (C.W.down_epic h Y).range, gap, gap,
    top_inf_eq, top_inf_eq, Sb.rk_top, Sb.rk_top, len_eval, len_eval] at t
  linarith

lemma touch_down {c} (h : c ≤ d) (p : Sb (M.W.eval c X)) :
    M.touch k ((M.W.down h X).pull p) =
      ((K).W.down h (k.F X)).pull (M.touch k p) := by
  apply eq_of_le_of_rk_ge
  · obtain ⟨f,l,s⟩ := M.has_level ((M.W.down h X).pull p)
    obtain ⟨g,l',s'⟩ := M.has_level p
    rw [touch_eq _ _ l s, touch_eq _ _ l' s', ← Mor.push_le_iff, ← k.value_short]
    apply k.value_mono (l.fixed.short _) l'.tight
    rw [s', Panel.fog, Choir.value_short, Mor.push_le_iff]
    rw [← Panel.fog, s, sub_pull, arr_down]
  · rw [rk_touch, rk_down, rk_touch, k.rank]
    erw [rk_down (C := M.stage)]
    change _ ≤ _ * (rk p + _ * (E).W.rank X)
    exact le_of_eq (by ring)

def spell : M.stage.Spree K k.F where
  scale := k.scale
  pos := k.pos
  sp := M.touch k
  len_sp := M.rk_touch k
  inc := M.touch_inc k
  sp_pull_down := M.touch_down k
  sp_bot _ _ := (eq_of_le_of_rk_ge bot_le (by
    rw [rk_touch, Sb.rk_bot, Sb.rk_bot, mul_zero])).symm
  sp_top d x := eq_of_le_of_rk_ge le_top (by
    rw [rk_touch, Sb.rk_top, Sb.rk_top, len_eval, len_eval, k.rank]
    change _ ≤ _ * (_ * (E).W.rank x)
    exact le_of_eq (by ring))

lemma specializes {p : Sb (M.W.eval d X)} {f : Panel P U X d}
    (l : f.Level a) (h : f.fog a = (L).sub p) :
    (M.spell k).sp p = k.value f :=
  M.touch_eq k l h

lemma generator (p : Sb (M.W.eval d X)) :
    ∃ m : Mor (M.W.eval d X) (M.W.eval d X), m.range = p ∧
      ∀ {H : Cloud} [H.Central] (k : Choir P a U H), (M.spell k).Covers d m := by
  obtain ⟨g,hg⟩ := M.has p
  obtain ⟨f,b,hf⟩ := Panel.exists_perfect M.law M.prep g
  obtain ⟨q,hq⟩ := M.lift f
  have post {Z} (n : Mor (bip X X) Z) :
      (L).sub (((J).map n).push q) = (f.post n).fog a := by
    rw [sub_push, arr_eval, hq, Panel.fog, Panel.fog, Choir.value_post]; rfl
  have sized : len (E).C ((E).W.eval d X) = len M.C ((J) X) := by
    rw [len_eval, len_eval]; rfl
  have dom := b.dom
  have size := b.size
  rw [sized, ← post, sub_rk] at dom
  rw [sized, ← hq, sub_rk] at size
  obtain ⟨m,rfl⟩ := Panel.of_size (J) q dom size
  have use : (f.post snd).fog a = (L).sub p := hf.trans hg
  have w : m.range = p := by
    have e := M.sub_inj ((post snd).trans use)
    rwa [← AF.graphOver_top, AF.snd_push_graphOver, Mor.push_top] at e
  refine ⟨m,w,?_⟩
  intro H _ k
  obtain ⟨v,hv⟩ := b.graph k
  refine ⟨v, (M.specializes k b.level hq.symm).trans hv.symm, ?_⟩
  rw [w, M.specializes k b.sndL use, Choir.value_post, ← hv, ← AF.graphOver_top,
    AF.snd_push_graphOver, Mor.push_top]

omit [U.CI] [ExtensionKit] in
lemma graph_level (m : Riff P U X Y) (d : ℝ) :
    (Panel.graph m d).Level a := by
  apply Panel.level_iff.mpr
  refine ⟨fun _ => 0, tendsto_const_nhds, .of_forall fun i => ?_⟩
  change Flat a (Form.graph d (m i)) 0
  constructor
  · intro z y
    simp only [Form.bill, Form.gross_graph, Form.val_graph, AF.len_graphSb, add_zero, le_refl]
  · intro z y
    simp only [Form.gross_graph, add_zero, le_refl]

lemma riff_rel (m : Riff P U X Y) {n} (h : (λ₀).app n = (K0).mat m) (d : ℝ) :
    (M.spell k).Rel d (M.W.coeff n d) ((K).W.coeff (k.mat m) d) := by
  refine (M.specializes k (graph_level m d) ?_).trans (k.value_graph m d)
  rw [Panel.fog, Choir.value_graph]
  erw [(L).sub_graph, (L).arr_coeff, h]

end Hall
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make
