module

public import OAI.AlgebraicGeometry.Langlands.Betti.Agreement
public import OAI.AlgebraicGeometry.Langlands.Betti.Value

/-!
Support of a form and compact support.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

open Set Filter Topology

namespace Form
variable {X Y : Type} [TopologicalSpace X] [PlotSpace X]
  [TopologicalSpace Y] [PlotSpace Y]
  {x : X} {a : Form X} {s : Set X}

/-- Closed support (closure of locus of fiberwise non-vanishing). -/
def supp (a : Form X) : Set X :=
  closure {x | ¬ Agree a 0 x}

/-- Compact support. -/
def Compactly (a : Form X) : Prop :=
  IsCompact a.supp

lemma closed_supp (a : Form X) : IsClosed a.supp :=
  isClosed_closure

lemma off_supp (h : x ∉ a.supp) : Agree a 0 x := by
  by_contra hn
  exact h (subset_closure hn)

lemma supp_subset (hs : IsClosed s) (h : ∀ x ∉ s, Agree a 0 x) :
    a.supp ⊆ s :=
  closure_minimal (fun x hx => by by_contra hn; exact hx (h x hn)) hs

lemma ev_zero_off {n} {p : V n → X} {z}
    (hp : Plot p z) (h : p z ∉ a.supp) : a.ev p z = 0 :=
  off_supp h rfl hp

lemma Compactly.of_subset (hs : IsCompact s) (h : a.supp ⊆ s) :
    Compactly a :=
  hs.of_isClosed_subset a.closed_supp h

lemma compactly_all [CompactSpace X] (a : Form X) : Compactly a :=
  a.closed_supp.isCompact

lemma supp_zero : (0 : Form X).supp = ∅ :=
  subset_empty_iff.mp (supp_subset isClosed_empty (fun _ _ => agree_refl ..))

lemma compactly_zero : Compactly (0 : Form X) := by
  rw [Compactly, supp_zero]
  exact isCompact_empty

variable (a b : Form X)

lemma supp_add : (a+b).supp ⊆ a.supp ∪ b.supp := by
  apply supp_subset (a.closed_supp.union b.closed_supp)
  intro x h
  rw [mem_union, not_or] at h
  simpa only [add_zero] using (off_supp h.1).add (off_supp h.2)

lemma supp_smul (r : ℂ) : (r • a).supp ⊆ a.supp :=
  supp_subset a.closed_supp fun _ h => by simpa using (off_supp h).smul r

lemma supp_mul_left : (a*b).supp ⊆ a.supp :=
  supp_subset a.closed_supp fun _ h => by simpa using (off_supp h).mul (agree_refl b _)

lemma supp_mul_right : (a*b).supp ⊆ b.supp :=
  supp_subset b.closed_supp fun _ h => by simpa using (agree_refl a _).mul (off_supp h)

lemma supp_paint (f : ℕ → ℕ → ℂ) : (paint f a).supp ⊆ a.supp :=
  supp_subset a.closed_supp fun _ h => by simpa using (off_supp h).paint f

lemma supp_cc : (cc a).supp ⊆ a.supp :=
  supp_subset a.closed_supp fun _ h => by simpa using (off_supp h).cc

lemma supp_d : (d a).supp ⊆ a.supp := by
  apply supp_subset a.closed_supp
  intro x h
  have e : ∀ᶠ y in 𝓝 x, Agree a 0 y := by
    filter_upwards [a.closed_supp.isOpen_compl.mem_nhds h] with _ hy using off_supp hy
  simpa using agree_d e

lemma supp_pull {f : Y → X} (hf : Holo f) :
    (pull hf a).supp ⊆ f ⁻¹' a.supp :=
  supp_subset (a.closed_supp.preimage hf.continuous) fun _ h => by
    simpa using (off_supp (a := a) h).pull hf

lemma Agree.valAt {a b : Form X} (h : Agree a b x) :
    Form.valAt x a = Form.valAt x b :=
  congrArg Blade.ε (h rfl (plot_const x 0))

lemma supp_c {f : X → ℂ} (hf : PSmooth f) :
    (c hf).supp = tsupport f := by
  unfold supp tsupport
  congr 1
  ext x
  apply not_congr
  constructor
  · intro h
    simpa [valAt_c] using h.valAt
  · rintro h _ _ _ rfl _
    rw [ev_c, h, zero_smul, ev_zero]

lemma supp_coord {n} (a : Form (V n)) :
    a.supp = tsupport (a.ev id) := by
  unfold supp tsupport
  congr 1
  ext x
  exact not_congr agree_coord

namespace Compactly
variable {a b : Form X}

lemma add (ha : Compactly a) (hb : Compactly b) : Compactly (a+b) :=
  of_subset (IsCompact.union ha hb) (supp_add ..)

lemma smul (r : ℂ) (ha : Compactly a) : Compactly (r • a) :=
  of_subset ha (supp_smul ..)

lemma mul_right (ha : Compactly a) (b : Form X) : Compactly (a*b) :=
  of_subset ha (supp_mul_left ..)

lemma mul_left (hb : Compactly b) (a : Form X) : Compactly (a*b) :=
  of_subset hb (supp_mul_right ..)

lemma paint (ha : Compactly a) (f : ℕ → ℕ → ℂ) : Compactly (paint f a) :=
  of_subset ha (supp_paint ..)

lemma cc (ha : Compactly a) : Compactly (cc a) :=
  of_subset ha (supp_cc ..)

lemma d (ha : Compactly a) : Compactly (d a) :=
  of_subset ha (supp_d ..)

lemma ev_id {n} {a : Form (V n)} (ha : Compactly a) :
    HasCompactSupport (a.ev id) := by
  rwa [Compactly, supp_coord] at ha

end Compactly

lemma compactly_c {f : X → ℂ} (hf : PSmooth f) (hc : HasCompactSupport f) :
    Compactly (c hf) := by
  rw [Compactly, supp_c]
  exact hc

variable (X) in
/-- Space of compactly supported forms. -/
def compact : Submodule ℂ (Form X) where
  carrier := {a | Compactly a}
  zero_mem' := compactly_zero
  add_mem' := Compactly.add
  smul_mem' r _ := Compactly.smul r

lemma mem_compact : a ∈ compact X ↔ Compactly a := Iff.rfl

end Form
end OAI.AlgebraicGeometry.Langlands.Betti
