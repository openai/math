module

import OAI.NumberTheory.Langlands.GraphSquare
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Voicing
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Panel

/-!
Ultralimits of readings.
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

structure Choir (P : Pod B D) (a : Band D) (U : UFrame I) (H : Cloud) [H.Central] where
  row : I → AF B.N H.N
  read (i : I) : Reading P H (row i)
  wt : I → ℝ
  scale : ℝ
  pos : 0 < scale
  tends : Tendsto wt U.f (𝓝 scale)
  voice (i) : Voice a (read i) (wt i)

namespace Choir
variable (k : Choir P a U H)

lemma width (X : (E).N) :
    Tendsto (fun i => H.W.rank (k.row i (see i X))) U.f
      (𝓝 (k.scale * (E).W.rank X)) := by
  simp_rw [fun i => (k.voice i).rank]
  exact k.tends.mul (U.tendsto_brew_rank bb X)

@[instance_reducible]
def F : AF (E).N (K).N :=
  let h (X : (E).N) : ∃ r, ∀ᶠ i in U.f, H.W.rank (k.row i (see i X)) ≤ r := by
    obtain ⟨r,h⟩ := exists_gt (k.scale * (E).W.rank X)
    exact ⟨r,(k.width X).eventually (ge_mem_nhds h)⟩
  { (U.spoolSub hh).lift (.pi fun i => (see i).seq (k.row i)) h with
    obj X := U.feed hh _ (h X) }

lemma rank (X : (E).N) : (K).W.rank (k.F X) = k.scale * (E).W.rank X :=
  tendsto_nhds_unique (U.tendsto_brew_rank hh (k.F X)) (k.width X)

@[instance_reducible]
def ends (l : P.Law) (z : a.Ends I) : Choir P a U B where
  row _ := .id _
  read i := pt P (z i)
  wt _ := 1
  scale := 1
  pos := zero_lt_one
  tends := tendsto_const_nhds
  voice i := voice_pt l (z i)

variable (P a U) in
@[instance_reducible]
def dewning : Choir P a U (a.g.brew fun _ => B) where
  row _ := a.g.bconst B
  read _ := dew P a
  wt _ := 1
  scale := 1
  pos := zero_lt_one
  tends := tendsto_const_nhds
  voice _ := voice_dew

lemma ends_F (l : P.Law) (z : a.Ends I) : (ends (U := U) l z).F = .id _ := rfl
lemma dewning_F [Blend] : (dewning P a U).F = (U.tint B a.g).F.toAF := rfl

local notation "L" => k.F.seq (Wires.eval (Cloud.W (K)) d)

/-- Reading panel value in the cloud. -/
def value (f : Panel P U X d) : Sb ((L) X) :=
  U.bsub hh d (k.F X) fun i => (f.cell i).val (k.read i)

lemma value_meet (f g : Panel P U X d) :
    k.value (f.meet g) = k.value f ⊓ k.value g := by
  unfold value
  rw [← U.bsub_inf]
  exact congrArg _ (funext fun i => (f.cell i).val_meet ..)

lemma value_post (f : Panel P U X d) (n : Mor X Y) :
    k.value (f.post n) = ((L).map n).push (k.value f) := by
  rw [value, AF.seq_map, ← U.bedge_map, value, ← U.bsub_push]
  exact congrArg _ (funext fun i =>
    ((f.cell i).val_post _ (k.read i)).trans (by rw [Reading.co_neu]; rfl))

lemma value_pull (f : Panel P U X d) (n : Mor Y X) :
    k.value (f.pull n) = ((L).map n).pull (k.value f) := by
  rw [value, AF.seq_map, ← U.bedge_map, value, ← U.bsub_pull]
  exact congrArg _ (funext fun i =>
    ((f.cell i).val_pull _ (k.read i)).trans (by rw [Reading.co_neu]; rfl))

lemma value_short (f : Panel P U X d) {e} (h : e ≤ d) :
    k.value (f.short h) = ((K).W.down h (k.F X)).push (k.value f) := by
  rw [value, ← U.bedge_down, value, ← U.bsub_push]
  exact congrArg _ (funext fun i => (f.cell i).val_short _ (k.read i))

lemma value_len (f : Panel P U X d) :
    Tendsto (fun i => rk ((f.cell i).val (k.read i))) U.f (𝓝 (rk (k.value f))) :=
  U.bsub_len ..

lemma value_gap (f g : Panel P U X d) :
    Tendsto (fun i => gap ((f.cell i).val (k.read i)) ((g.cell i).val (k.read i)))
      U.f (𝓝 (gap (k.value f) (k.value g))) := by
  rw [gap, ← value_meet]
  have h := k.value_len (f.meet g)
  simp only [Panel.meet, Form.val_meet] at h
  exact (k.value_len f).sub h

end Choir

variable (P U) in
abbrev Riff (X Y : (E).N) := ∀ i, Ink P (see i X) (see i Y)

namespace Panel

def lift (f : Panel P U X d) {e} (h : d ≤ e) : Panel P U X e :=
  ⟨fun i => (f.cell i).lift h⟩

variable (P U) in
def full (X : (E).N) (d : ℝ) : Panel P U X d :=
  ⟨fun _ => Form.full ..⟩

def graph (m : Riff P U X Y) (d : ℝ) : Panel P U (bip X Y) d :=
  ⟨fun i => Form.graph d (m i)⟩

end Panel

namespace Choir
variable (k : Choir P a U H)

lemma value_lift (f : Panel P U X d) {e} (h : d ≤ e) :
    k.value (f.lift h) = ((K).W.down h (k.F X)).pull (k.value f) := by
  rw [value, ← U.bedge_down, value, ← U.bsub_pull]
  exact congrArg _ (funext fun i => (f.cell i).val_lift _ (k.read i))

lemma value_full (X : (E).N) (d : ℝ) : k.value (Panel.full P U X d) = ⊤ := by
  rw [value, ← U.bsub_top]
  exact congrArg _ (funext fun i => Form.val_full _ _ (k.read i))

def mat (m : Riff P U X Y) : (K).W.Mat (k.F X) (k.F Y) :=
  U.bmat hh _ _ fun i => (k.read i).mat (m i)

lemma value_graph (m : Riff P U X Y) (d : ℝ) :
    k.value (Panel.graph m d) =
      (k.F.seq ((K).W.eval d)).graphSb ((K).W.coeff (k.mat m) d) := by
  rw [AF.graphSb_as_ker, AF.seq_map, AF.seq_map, mat, ← U.bedge_map,
    ← U.bedge_map, ← U.bedge_coeff, ← U.bedge_seq, ← U.bedge_sub, ← U.bsub_ker]
  exact congrArg _ (funext fun i =>
    (Form.val_graph d (m i) (k.read i)).trans (AF.graphSb_as_ker ..))

end Choir

def Panel.fog (a : Band D) (f : Panel P U X d) :=
  (Choir.dewning P a U).value f

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make
