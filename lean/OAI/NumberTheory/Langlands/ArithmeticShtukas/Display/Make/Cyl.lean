module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Stencil
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Paint
import OAI.NumberTheory.Langlands.SpreeWhisk
import OAI.NumberTheory.Langlands.GraphSquare

/-!
Painting spectator cylinders.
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

variable [ExtensionKit.{0,0}]
variable {X Y Z : (U.brew fun _ => B).N} {d ε δ : ℝ}

omit [Serre.Available.{0}] [Brew] [ExtensionKit.{0,0}] in
lemma NearLe.mul {f g : I → ℝ} (h : NearLe U f ε)
    (hg : Tendsto g U.f (𝓝 δ)) (ng : ∀ i, 0 ≤ g i) :
    NearLe U (fun i => f i * g i) (ε * δ) := by
  intro z hz
  obtain ⟨e, he, lt⟩ : ∃ e : ℝ, ε < e ∧ e * δ < z := by
    have t : Tendsto (fun e : ℝ => e * δ) (𝓝[>] ε) (𝓝 (ε * δ)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const δ
    exact ((eventually_mem_nhdsWithin.and (t.eventually (gt_mem_nhds hz)))).exists
  filter_upwards [h he, (hg.const_mul e).eventually (gt_mem_nhds lt)] with i hf hi
  exact (mul_le_mul_of_nonneg_right hf (ng i)).trans (le_of_lt hi)

namespace Panel

def cyl (f : Panel P U X d) (Z : (E).N) : Panel P U (X ⊗ₒ Z) d :=
  ⟨fun i => (f.cell i).cyl (see i Z)⟩

lemma spots_cyl (f : Panel P U X d) (Z : (E).N) (z : I → D.Pt) :
    (f.cyl Z).spots z = (E).R.cyl Z (f.spots z) := by
  unfold spots
  rw [← U.bsub_cyl]
  exact congrArg _ (funext fun i => (f.cell i).val_cyl (see i Z) (z i))

lemma Bill.cyl {f : Panel P U X d} (h : f.Bill a ε) (Z : (E).N) :
    (f.cyl Z).Bill a (ε * (E).W.rank Z) := by
  intro z y
  have k := (h z y).mul (U.tendsto_brew_rank bb Z) (fun _ => B.W.rank_nonneg _)
  simp only [Panel.cyl, Form.bill_cyl, ← sub_mul]
  exact k

end Panel

lemma Paint.cyl {p : a.Ends I → Sb ((E).W.eval d X)}
    (h : Paint P p ε) (Z : (E).N) :
    Paint P (fun z => (E).R.cyl Z (p z)) (ε * (E).W.rank Z) := by
  obtain ⟨f, hw, hb⟩ := h
  refine ⟨f.cyl Z, fun z => ?_, hb.cyl Z⟩
  dsimp only
  rw [← hw]
  exact f.spots_cyl Z _

lemma Line.wr {m : a.Ends I → Mor ((E).W.eval d X) ((E).W.eval d Y)}
    (h : Line P m) (Z : (E).N) :
    Line P (fun z => ((E).R.activeAt d).wr (m z) Z) := by
  have hp := (Paint.cyl h Z).pull ((tRight Z).bipIso X Y).inv
  rw [zero_mul] at hp
  refine hp.eq_of fun z => ?_
  have k : (E).R.cyl Z (((E).W.eval d).graphSb (m z)) =
      ((tRight Z).seq ((E).W.eval d)).graphSb (((E).R.activeAt d).wr (m z) Z) := by
    rw [← Running.whiskEx_arr]
    exact ((E).R.whiskEx Z).sub_graph_seq (.id _) (m z)
  rw [k]
  dsimp only
  rw [AF.graphSb_as_ker, AF.graphSb_as_ker, ← Mor.ker_seq, Mor.seq_sub,
    AF.seq_map, AF.seq_map, ← Mor.seq_assoc, ← AF.map_seq,
    AF.bipIso_inv_fst, ← AF.map_seq, AF.bipIso_inv_snd]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make
