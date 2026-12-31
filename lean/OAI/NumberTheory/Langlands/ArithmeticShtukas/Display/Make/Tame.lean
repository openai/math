module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Paint
import OAI.NumberTheory.Langlands.GraphSquare

/-!
# Matrices presented up to a scalar

Such a family of through arrows has a painted graph at each width.
Use the polynomial kernel equation for the graph, multiplied by the
clearing scalar, at larger width; shortening has constant fiber.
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
local notation "see" => U.pass bb

variable {X Y Z : (U.brew fun _ => B).N} {d ε δ : ℝ}

/-- Series with bounded denominator. -/
def Bound (P : Pod B D) (m : a.Ends I → (E).W.Mat X Y) : Prop :=
  ∃ (s : ℝ) (_ : 0 ≤ s) (f : ∀ i, Ink P (see i X) (see i Y)),
    ∀ z : a.Ends I, U.bmat bb X Y (fun i => (f i).atPt (z i)) =
      m z ≫ₐ (E).W.scalar s Y

def waves (z : a.Ends I) : Wave D I := .point (fun i => z i)

omit [Serre.Available.{0}] [Brew] in
lemma waves_fit (z : a.Ends I) {c} (hc : 0 < c) (hlt : c < a.c) : (waves z).Fits c :=
  ⟨hc, ⟨a.c,hlt,fun i => (z i).property.1.le⟩, ⟨a.C,fun i => (z i).property.2⟩⟩

lemma bound_of_tame {m : Wave D I → (E).W.Mat X Y} {c : ℝ}
    (hc : 0 < c) (hlt : c < a.c) (t : Slots.Tame P c m) :
    Bound P (fun z : a.Ends I => m (waves z)) := by
  obtain ⟨s,hs,f,p,e⟩ := t
  exact ⟨s,hs,fun i => ⟨_,p i⟩,fun z => e _ (waves_fit z hc hlt)⟩

namespace Bound

variable {m : a.Ends I → (U.brew fun _ => B).W.Mat X Y}

lemma wr (h : Bound P m) (Z : (E).N) :
    Bound P (fun z => (E).R.active.wr (m z) Z) := by
  obtain ⟨s,hs,f,e⟩ := h
  refine ⟨s,hs,fun i => ⟨_,(f i).poly.wr (see i Z)⟩, fun z => ?_⟩
  rw [← (E).scalar_wr, ← Active.wr_seq, ← e]
  exact U.bmat_wr bb X Y Z _

private lemma equation (h : Bound P m) (f : Mor Z X) (g : Mor Z Y) :
    Bound P (fun z => ((E).W.wire.map f ≫ₐ m z) - (E).W.wire.map g) := by
  obtain ⟨s,hs,b,e⟩ := h
  refine ⟨s,hs,fun i =>
    ((Ink.neu ((see i).map f)).seq (b i)).add
      ((Ink.neu ((see i).map (-g))).seq (.sc s _)), fun z => ?_⟩
  rw [Mor.sub_seq, Mor.seq_assoc, ← e, sub_eq_add_neg, ← Mor.neg_seq,
    ← AF.map_neg, ← U.bmat_wire bb, ← U.bmat_wire bb, ← U.bmat_scalar,
    ← U.bmat_seq, ← U.bmat_seq, ← U.bmat_add]
  rfl

private lemma ink (f : ∀ i, Ink P (see i X) (see i Y)) (d : ℝ) :
    Paint P (fun z : a.Ends I =>
      ((E).W.coeff (U.bmat bb X Y (fun i => (f i).atPt (z i))) d).ker) 0 := by
  obtain ⟨p,k,b⟩ := Paint.const (P := P) (a := a) (⊥ : Sb ((E).W.eval d Y))
  let q : Panel P U X d := ⟨fun i => (p.cell i).pull (f i)⟩
  refine ⟨q,fun z => ?_, fun z y => ?_⟩
  · dsimp only at k ⊢
    rw [← Mor.pull_bot, ← k z]
    erw [Panel.wave, Panel.wave, Panel.spots, Panel.spots, ← U.bedge_coeff, ← U.bsub_pull]
    exact congrArg (U.bsub bb d X) (funext fun i => (p.cell i).val_pull (f i) _)
  · simp only [q, Form.bill_pull, add_sub_add_left_eq_sub]
    exact b z y

lemma ker (h : Bound P m) (d : ℝ) :
    Paint P (fun z => ((E).W.coeff (m z) d).ker) 0 := by
  obtain ⟨s,hs,f,k⟩ := h
  let r := d+s
  have hd : d ≤ r := le_add_of_nonneg_right hs
  obtain ⟨p,w,b⟩ := ink (a := a) f r
  dsimp only at w
  have eq (z : a.Ends I) :
      p.wave z = ((E).W.down hd X).pull ((E).W.coeff (m z) d).ker := by
    rw [w, k z, coeff_seq, coeff_scalar, ← show r-d = s by dsimp [r]; ring,
      ← (E).W.down_up hd, ← Mor.seq_assoc, coeff_down, ((E).W.up_monic hd Y).ker_seq,
      Mor.ker_seq]
  have cost (z : a.Ends I) : p.wave z ⊓ ((E).W.down hd X).ker = ((E).W.down hd X).ker := by
    rw [eq, inf_eq_right]
    exact Mor.ker_le_pull ..
  refine ⟨p.short hd, fun z => ?_, ?_⟩
  · change (p.short hd).spots _ = _
    rw [Panel.spots_short, ← Panel.wave, eq, ((E).W.down_epic hd X).push_pull]
  · simpa only [add_zero] using (p.posts_short hd).bill (δ := 0) b
      (by intro _ _; rw [U.bedge_down, cost, cost, add_zero])

lemma line (h : Bound P m) (d : ℝ) :
    Line P (fun z => (E).W.coeff (m z) d) := by
  refine Paint.eq_of ((h.equation fst snd).ker d) (fun z => ?_)
  rw [AF.graphSb_as_ker]
  rfl

end Bound
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make
