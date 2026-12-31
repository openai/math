module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Level
import OAI.NumberTheory.Langlands.AF.AFGraph

/-!
Approximately prepared columns yield genuine generating graphs.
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
variable {H : Cloud} [H.Central]
local notation "hh" => fun _ : I => H
local notation "K" => U.brew hh

section Cell
variable {R S : B.N} {f : Form P (bip R S) d} {e : ℝ}

omit [Serre.Available.{0}] [Brew] in
private lemma left_spot (z : D.Pt) :
    (f.post (.neu fst)).spot z = ((B.W.eval d).map fst).push (f.spot z) := by
  rw [Form.spot, Form.val_post, Reading.co_neu]
  rfl

omit [Serre.Available.{0}] [Brew] in
lemma Column.left_flat (h : Column a f e) :
    Flat a (f.post (.neu fst)) (2*e) := by
  have hx : Excess a (f.post (.neu fst)) e := h.flat.gross
  rw [two_mul]
  refine ⟨hx.slack ?_, Osc.weaken hx (by linarith [Osc.nn hx])⟩
  intro z y
  have hy := (h.almost y).dom
  dsimp only
  rw [left_spot (f := f) y]
  exact le_trans (rk_mono le_top) (by rw [gap, top_inf_eq] at hy; linarith)

lemma Column.size (h : Column a f e) :
    rk (f.val (dew P a)) ≤ len B.C (B.W.eval d R) + e :=
  le_of_tendsto (dew_len a f) (a.ae.mono fun z hz => (h.almost ⟨z,hz⟩).total)

lemma Column.dom (h : Column a f e) :
    len B.C (B.W.eval d R) - e ≤ rk ((f.post (.neu fst)).val (dew P a)) := by
  apply ge_of_tendsto (dew_len a _)
  filter_upwards [a.ae] with z hz
  have k := (h.almost ⟨z,hz⟩).dom
  rw [left_spot]
  rw [gap_top] at k
  exact sub_le_comm.mp k
end Cell

namespace Choir
variable (k : Choir P a U H)

lemma value_dist (f g : Panel P U X d) :
    Tendsto (fun i => dist ((f.cell i).val (k.read i)) ((g.cell i).val (k.read i)))
      U.f (𝓝 (dist (k.value f) (k.value g))) :=
  (k.value_gap f g).add (k.value_gap g f)
end Choir

namespace Panel

local notation "K0" => Choir.dewning P a U

structure Perfect (a : Band D) (f : Panel P U (bip X Y) d) : Prop where
  level : f.Level a
  fstL : (f.post fst).Level a
  sndL : (f.post snd).Level a
  size : rk (f.fog a) ≤ len (E).C ((E).W.eval d X)
  dom : len (E).C ((E).W.eval d X) ≤ rk ((f.post fst).fog a)

omit [B.Central] in
private lemma len_tends (X : (E).N) (d : ℝ) :
    Tendsto (fun i => len B.C (B.W.eval d (see i X))) U.f
      (𝓝 (len (E).C ((E).W.eval d X))) := by
  simp only [len_eval]
  exact (U.tendsto_brew_rank bb X).const_mul _

omit [Serre.Available.{0}] [Brew] in
lemma small_pos (V : UFrame I) [V.CI] :
    ∃ e : I → ℝ, (∀ i, 0 < e i) ∧ Tendsto e V.f (𝓝 0) := by
  obtain ⟨e,_,p,t⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  obtain ⟨u,h⟩ := UFrame.CI.exists_tendsto V
  exact ⟨_, fun _ => p _, t.comp h⟩

lemma exists_perfect [U.CI] (l : P.Law) (p : Preparation P a)
    (g : Panel P U X d) :
    ∃ f : Panel P U (bip X X) d, f.Perfect a ∧ (f.post snd).fog a = g.fog a := by
  obtain ⟨e,hp,te⟩ := small_pos U
  choose b hb using fun i => p (g.cell i) _ (hp i)
  let f : Panel P U (bip X X) d := ⟨b⟩
  have te' (s : ℝ) : Tendsto (fun i => s * e i) U.f (𝓝 0) := by
    simpa using te.const_mul s
  refine ⟨f, ⟨level_iff.mpr ⟨_,te,.of_forall fun i => (hb i).col.flat⟩,
    level_iff.mpr ⟨_,te' 2,.of_forall fun i => (hb i).col.left_flat⟩,
    level_iff.mpr ⟨_,te' 3,.of_forall fun i =>
      (hb i).col.proj_excess.hit_flat (hb i).hits l⟩, ?_, ?_⟩, ?_⟩
  · rw [← add_zero (len (E).C _)]
    exact le_of_tendsto_of_tendsto' ((K0).value_len f) ((len_tends _ _).add te)
      fun i => (hb i).col.size
  · rw [← sub_zero (len (E).C _)]
    exact le_of_tendsto_of_tendsto' ((len_tends _ _).sub te) ((K0).value_len (f.post fst))
      fun i => (hb i).col.dom
  · apply dist_le_zero.mp
    exact le_of_tendsto_of_tendsto' ((K0).value_dist (f.post snd) g) (te' 3) fun i =>
      le_of_tendsto (dew_dist a (b i).proj (g.cell i)) (hb i).hits.dist

omit [Serre.Available.{0}] [Brew] in
lemma of_size {N C : Ac} [Abel C] [Measured C] (F : AF N C) {R S}
    (p : Sb (F (bip R S))) (dom : len C (F R) ≤ rk ((F.map fst).push p))
    (size : rk p ≤ len C (F R)) :
    ∃ f, F.graphSb f = p := by
  have hd : ⊤ ≤ (F.map fst).push p := by
    rw [← gap_eq_zero]
    apply le_antisymm _ (gap_nonneg ..)
    rw [gap_top]
    exact sub_nonpos.mpr dom
  have hi : p ⊓ (F.map fst).ker ≤ ⊥ := by
    rw [← gap_eq_zero]
    apply le_antisymm _ (gap_nonneg ..)
    rw [gap, inf_bot_eq]
    have h := rk_push_add (F.map fst) p
    have q : 0 ≤ rk (⊥ : Sb (F (bip R S))) := (len C).nonneg _
    linarith
  apply F.of_total
  intro x
  obtain ⟨v,hv,rfl⟩ := hd (Sb.mem_top x)
  refine ⟨F.map snd v, by simpa, fun y hy => ?_⟩
  have h : F.pair (F.map fst v) y - v ∈ (⊥ : Sb _) :=
    hi ⟨p.sub_mem hy hv, by simp⟩
  rw [Sb.mem_bot, sub_eq_zero] at h
  simpa using congrArg (F.map snd).act h

lemma Perfect.graph {f : Panel P U (bip X Y) d} (h : f.Perfect a)
    (k : Choir P a U H) :
    ∃ m : Mor ((K).W.eval d (k.F X)) ((K).W.eval d (k.F Y)),
      (k.F.seq ((K).W.eval d)).graphSb m = k.value f := by
  have eq : len (K).C ((k.F.seq ((K).W.eval d)) X) =
      k.scale * len (E).C ((E).W.eval d X) := by
    rw [AF.seq_obj, len_eval, k.rank, len_eval, mul_left_comm]
  refine of_size (k.F.seq ((K).W.eval d)) (k.value f) ?_ ?_
  · rw [eq, ← k.value_post, k.value_length h.fstL]
    exact mul_le_mul_of_nonneg_left h.dom k.pos.le
  · rw [eq, k.value_length h.level]
    exact mul_le_mul_of_nonneg_left h.size k.pos.le

lemma flatten [U.CI] (l : P.Law) (p : Preparation P a)
    (g : Panel P U X d) :
    ∃ f : Panel P U X d, f.Level a ∧ f.fog a = g.fog a :=
  let ⟨_,h,e⟩ := exists_perfect l p g
  ⟨_,h.sndL,e⟩

end Panel
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make
