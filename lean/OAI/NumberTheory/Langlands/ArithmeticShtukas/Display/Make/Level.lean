module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Choir

/-!
Specialization estimates through gross and bill.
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

namespace Panel

def Fixed (a : Band D) (f : Panel P U X d) : Prop :=
  ∃ e : I → ℝ, Tendsto e U.f (𝓝 0) ∧ ∀ᶠ i in U.f, Excess a (f.cell i) (e i)

def Tight (a : Band D) (f : Panel P U X d) : Prop :=
  ∃ e : I → ℝ, Tendsto e U.f (𝓝 0) ∧ ∀ᶠ i in U.f, Slack a (f.cell i) (e i)

structure Level (a : Band D) (f : Panel P U X d) : Prop where
  fixed : Fixed a f
  tight : Tight a f

variable {f : Panel P U X d}

lemma level_iff : Level a f ↔
    ∃ e : I → ℝ, Tendsto e U.f (𝓝 0) ∧ ∀ᶠ i in U.f, Flat a (f.cell i) (e i) := by
  constructor
  · rintro ⟨⟨ε,hε,k⟩,⟨δ,hδ,h⟩⟩
    refine ⟨fun i => max (ε i) (δ i), by simpa using hε.max hδ, ?_⟩
    filter_upwards [k,h] with i k h
    exact ⟨h.weaken (le_max_right ..), k.weaken (le_max_left ..)⟩
  · rintro ⟨e,l,h⟩
    exact ⟨⟨e,l,h.mono fun _ t => t.gross⟩,⟨e,l,h.mono fun _ t => t.bill⟩⟩

lemma Fixed.post (h : Fixed a f) (n : Mor X Y) : Fixed a (f.post n) := h

lemma Fixed.short (h : Fixed a f) {e} (k : e ≤ d) : Fixed a (f.short k) := h
end Panel

namespace Choir

variable (k : Choir P a U H) {f g : Panel P U X d}

def tax (f : Panel P U X d) (i) :=
  k.wt i * (f.cell i).gross (dew P a) - (f.cell i).gross (k.read i)
def due (f : Panel P U X d) (i) :=
  k.wt i * (f.cell i).bill (dew P a) - (f.cell i).bill (k.read i)

private lemma small {p ε : I → ℝ} (nn : ∀ i, 0 ≤ p i) (l : Tendsto ε U.f (𝓝 0))
    (h : ∀ᶠ i in U.f, p i ≤ k.wt i * ε i) : Tendsto p U.f (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((mul_zero k.scale) ▸ k.tends.mul l) (.of_forall nn) h

lemma tax_limit (h : f.Fixed a) : Tendsto (k.tax f) U.f (𝓝 0) :=
  let ⟨_,l,h⟩ := h
  k.small (fun i => (k.voice i).gross _) l (h.mono fun i => (k.voice i).excess)

lemma due_limit (h : f.Tight a) : Tendsto (k.due f) U.f (𝓝 0) :=
  let ⟨_,l,h⟩ := h
  k.small (fun i => (k.voice i).bill _) l (h.mono fun i => (k.voice i).slack)

lemma value_length (h : f.Level a) :
    rk (k.value f) = k.scale * rk (f.fog a) := by
  apply tendsto_nhds_unique (k.value_len f)
  rw [← add_zero (k.scale * _), ← sub_zero (k.scale * _)]
  refine (((k.tends.mul ((dewning P a U).value_len f)).sub
    (k.due_limit h.tight)).add (k.tax_limit h.fixed)).congr' (.of_forall fun i => ?_)
  simp only [dewning, due, tax, Sb.rk_eq, Form.bill]
  ring

end Choir

omit [Serre.Available.{0}] [Brew] in
lemma Form.gap_val {F} {V : B.N} (f g : Form P V d) (r : Reading P H F) :
    gap (f.val r) (g.val r) =
      (f.meet g).gross r - (f.gross r + g.bill r) := by
  rw [gap, ← val_meet, Sb.rk_eq, Sb.rk_eq, length, length, bill_meet]
  ring

namespace Choir
variable (k : Choir P a U H) {f g : Panel P U X d}

def offset (a : Band D) (f g : Panel P U X d) (i) :=
  -((f.cell i).gross (dew P a) + (g.cell i).bill (dew P a))

lemma priced (hf : f.Fixed a) (hg : g.Tight a) :
    Tendsto (fun i => k.wt i * offset a f g i + ((f.meet g).cell i).gross (k.read i))
      U.f (𝓝 (gap (k.value f) (k.value g))) := by
  set x := gap (k.value f) (k.value g)
  rw [show x = x - 0 - 0 by simp]
  refine (((k.value_gap f g).sub (k.tax_limit hf)).sub (k.due_limit hg)).congr'
    (.of_forall fun i => ?_)
  simp only [Panel.meet, offset, Form.gap_val, tax, due]
  ring

lemma value_bound (hf : f.Fixed a) (hg : g.Tight a) :
    gap (k.value f) (k.value g) ≤ k.scale * gap (f.fog a) (g.fog a) := by
  apply le_of_tendsto_of_tendsto' (k.priced hf hg)
    (k.tends.mul ((dewning P a U).priced hf hg))
  intro i
  dsimp only [dewning]
  rw [one_mul, mul_add]
  exact add_le_add le_rfl (sub_nonneg.mp ((k.voice i).gross _))

lemma value_mono (hf : f.Fixed a) (hg : g.Tight a) (h : f.fog a ≤ g.fog a) :
    k.value f ≤ k.value g :=
  (gap_eq_zero).mp <| le_antisymm
    ((k.value_bound hf hg).trans (by rw [gap_eq_zero.mpr h, mul_zero])) (gap_nonneg ..)

lemma value_eq (hf : f.Level a) (hg : g.Level a) (h : f.fog a = g.fog a) :
    k.value f = k.value g :=
  le_antisymm (k.value_mono hf.fixed hg.tight h.le) (k.value_mono hg.fixed hf.tight h.ge)

end Choir
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make
