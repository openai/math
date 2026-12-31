module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Loom.Beam.Weft
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Loom.Bobbin
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Placed arrays to beams

A whole stage (in the theatrical sense) of rows, columns and
edges. `Layout`: they occupy different positions (each edge only
needs its two vertices). Given good vertex data (`Sound`) and good
links, they make a crossing pair of beams to which `Weft` applies.

`shimmers`: validating the Shannon calculation after anchoring a row.
Pin readings split by event and complement. The bead in the
distinguished column is read near its rank, on the event alone!
Edges in this column still unchanged are read near their rank in total
by the column deficit bound (even if their row is not sufficiently late).
Everything disjoint from the column is also read near its rank in total.
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Loom

open NumberTheory.Langlands

open scoped Ac
open Badge Grid MeasureTheory

set_option autoImplicit false

variable {W : Ac.{0}} [Tensor W] {H L B : WireSys W} {X : W}
  {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω]
  {v : Measure Ω} {E : Set Ω} {J : Joint H L Ω}
  {i : B.Emb H} {j : B.Emb L}

structure Stage (H L B : WireSys W) (X : W) where
  row : Seat → Bobbin L H X
  col : Seat → Bobbin H L X
  z : Seat → Seat → B.pred X

namespace Stage
variable {ι κ : Type} {R : ι → W} (s : Stage H L B X)

def swap : Stage L H B X := ⟨s.col, s.row, fun b a => s.z a b⟩

def beam (j : B.Emb L) : Beam (L.pred X) where
  edge a b := j (s.z a b)
  bead b := (s.col b).bead
  pin a := (s.row a).dye.w
  k a := (s.row a).dye.k

theorem thread_eq [L.Complete] (j : B.Emb L) (f g : κ → Seat) (p : Expr κ) :
    (s.beam j).thread f g p = j (p.eval (fun n => s.z (f n) (g n))) :=
  (emb_eval ..).symm

structure Layout (u : Sleeve R X) (r c : Seat → ι) : Prop where
  inj_r : Function.Injective r
  inj_c : Function.Injective c
  apart (a b) : r a ≠ c b
  row_pin (a) : Placed u {r a} (s.row a).dye.w
  row_bead (a) : Placed u {r a} (s.row a).bead
  col_pin (b) : Placed u {c b} (s.col b).dye.w
  col_bead (b) : Placed u {c b} (s.col b).bead
  edge (a b) : Placed u {r a, c b} (s.z a b)

namespace Layout

variable {s} {u : Sleeve R X} {r c : Seat → ι}

theorem swap (l : s.Layout u r c) : s.swap.Layout u c r := by
  refine ⟨l.inj_c, l.inj_r, fun _ _ => (l.apart _ _).symm,
    l.col_pin, l.col_bead, l.row_pin, l.row_bead, fun b a => ?_⟩
  rw [Set.pair_comm]
  exact l.edge ..

theorem mark (l : s.Layout u r c) (j : B.Emb L) {t : Set ι} {a b}
    (ha : ∀ a', a = some a' → r a' ∈ t) (hb : c b ∈ t) :
    Placed u t ((s.beam j).mark a b) := by
  cases a with
  | none => exact (l.col_bead b).mono (by simpa using hb)
  | some a => exact ((l.edge a b).emb j).mono (by simp [Set.insert_subset_iff, ha a rfl, hb])

theorem elsewhere (l : s.Layout u r c) (j : B.Emb L) (a) {b d} (h : b ≠ d) :
    Placed u {c b}ᶜ ((s.beam j).mark a d) :=
  l.mark j (fun _ _ => l.apart _ _) (l.inj_c.ne h.symm)

theorem thread [L.Complete] (l : s.Layout u r c) (j : B.Emb L)
    (f g : κ → Seat) (p : Expr κ) :
    Placed u (Set.range (r ∘ f) ∪ Set.range (c ∘ g)) ((s.beam j).thread f g p) := by
  refine .eval p fun k => ((l.edge _ _).emb j).mono ?_
  rintro _ (rfl|rfl)
  · exact Or.inl ⟨k, rfl⟩
  · exact Or.inr ⟨k, rfl⟩

theorem dissociated [L.Complete] [L.Independent] (l : s.Layout u r c) (j : B.Emb L)
    (hx : B.mass X = 1) : (s.beam j).Dissociated := by
  intro _ _ f g f' g' hf hg p q
  refine (l.thread ..).disjoint (l.thread ..) (emb_one j hx) (Set.disjoint_left.mpr ?_)
  rintro _ (⟨a, rfl⟩|⟨a, rfl⟩) (⟨b, h⟩|⟨b, h⟩)
  · exact hf a b (l.inj_r h.symm)
  · exact l.apart _ _ h.symm
  · exact l.apart _ _ h
  · exact hg a b (l.inj_c h.symm)

private theorem good [L.Complete] [L.Independent] (l : s.Layout u r c) (hx : B.mass X = 1)
    (hr : ∀ a, (s.row a).Sound J.swap j v E (rate a.1 / 8))
    (hc : ∀ b, (s.col b).Sound J i v E (rate b.1 / 8))
    (hl : ∀ a b, slack (s.row a).dye.w (s.row a).dye.k (j (s.z a b)) (s.col b).bead
                   ≤ rate a.1 + rate b.1) :
    (s.beam j).Good (v.real E) := by
  have hm := emb_one j hx
  refine ⟨hm, fun a => (s.row a).dye.nonneg, ?_, ?_, ?_, ?_, hl, ?_⟩
  · intro a
    exact le_trans (by linarith only [rate_pos a.1]) (hr a).mass
  · intro a κ f g p
    rw [thread_eq, j.rk_app]
    exact (hr a).fine _
  · intro a κ f g p ha
    exact (l.row_pin a).disjoint (.eval p fun k =>
      l.mark j (fun _ he => l.inj_r.ne (fun h => ha k (he.trans (congrArg _ h))))
        (l.apart _ _).symm) hm disjoint_compl_right
  · exact fun b => (hc b).rank.trans (by linarith only [rate_pos b.1])
  · intro a b d h
    exact (l.col_bead b).disjoint (l.elsewhere j a h) hm disjoint_compl_right

theorem cross [L.Complete] [L.Independent] [H.Complete] [H.Independent]
    (l : s.Layout u r c) (hx : B.mass X = 1)
    (hr : ∀ a, (s.row a).Sound J.swap j v E (rate a.1 / 8))
    (hc : ∀ b, (s.col b).Sound J i v E (rate b.1 / 8))
    (hl : ∀ a b, Links i j (s.row a) (s.col b) (s.z a b) (rate a.1) (rate b.1)) :
    Beam.Cross (s.beam j) (s.swap.beam i) (v.real E) := by
  refine ⟨l.good hx hr hc (fun a b => (hl a b).row),
    l.swap.good (J := J.swap) hx hc hr (fun b a => (hl a b).col), ?_⟩
  intro κ f g p
  rw [thread_eq, thread_eq, j.rk_app, i.rk_app]
  rfl

variable [L.Complete] [H.Complete] [OpensMeasurableSpace Ω] [IsProbabilityMeasure v]

private theorem prism (ht : J.Test i v) (hE : MeasurableSet E)
    {b : Bobbin H L X} {δ : ℝ} (h : b.Sound J i v E δ) :
    ∃ p : Prism (L.pred X),
      rk b.bead - p.b true b.bead ≤ 2 * δ ∧
      p.b true ⊤ - p.b true b.bead ≤ δ ∧
      ∀ y, p.b false y + p.b true y = ∫ ω, b.dye.wash J y ω ∂v := by
  let s (bit : Bool) := if bit then E else Eᶜ
  let f bit y := ∫ ω in s bit, b.dye.wash J y ω ∂v
  have hh y : f false y + f true y = ∫ ω, b.dye.wash J y ω ∂v := by
    rw [add_comm]
    exact integral_add_compl hE (b.dye.integrable ..)
  have p : ∃ p : Prism (L.pred X), p.b = f := by
    refine ⟨⟨f, ?_, ?_, ?_, ?_⟩, rfl⟩
    · exact fun _ _ => integral_nonneg (b.dye.wash_nonneg J _)
    · intro bit x y hxy
      exact integral_mono (b.dye.integrable ..) (b.dye.integrable ..)
        (b.dye.wash_mono J hxy)
    · intro bit x y
      have hi z := b.dye.integrable (v := v.restrict (s bit)) J z
      dsimp only [f]
      rw [← integral_add (hi _) (hi _), ← integral_add (hi _) (hi _)]
      exact integral_mono ((hi _).add (hi _)) ((hi _).add (hi _))
        (fun ω => b.dye.wash_supermod J ω x y)
    · intro y
      rw [hh]
      exact b.dye.tested ht h.fine _
  obtain ⟨p, hp⟩ := p
  have hr : v.real E - δ ≤ f true b.bead := h.reads
  refine ⟨p, ?_⟩
  rw [hp]
  refine ⟨by linarith only [hr, (abs_le.mp h.rank).2], ?_, hh⟩
  have : f true ⊤ ≤ v.real E := by
    simp only [f, s, ↓reduceIte, Dye.wash_top, setIntegral_const, smul_eq_mul]
    exact mul_le_of_le_one_right measureReal_nonneg h.small
  linarith only [this, hr]

theorem shimmers (l : s.Layout u r c) (hx : B.mass X = 1)
    (hc : ∀ b, (s.col b).Sound J i v E (rate b.1 / 8))
    (hl : ∀ a b, Links i j (s.row a) (s.col b) (s.z a b) (rate a.1) (rate b.1))
    (ha : J.Agree i j) (ht : J.Test i v) (hE : MeasurableSet E) :
    (s.beam j).Shimmers := by
  intro b
  obtain ⟨p, hp, hr, hh⟩ := prism ht hE (hc b)
  have hn := rate_pos b.1
  have hpb := hp.trans (show 2 * (rate b.1 / 8) ≤ rate b.1 by linarith only [hn])
  have hm := (hc b).mass
  refine ⟨p, ?_, ?_, hpb, hr.trans (by linarith only [hn])⟩
  · simp only [L.rk_top, emb_one j hx, hh, Dye.wash_top, integral_const,
      probReal_univ, one_smul]
    linarith only [hm, hn]
  · intro a d
    by_cases h : b = d
    · subst d
      cases a with
      | none =>
        change rk (s.col b).bead - (p.b false (s.col b).bead + p.b true (s.col b).bead) ≤ _
        linarith only [hpb, p.nonneg false (s.col b).bead]
      | some a =>
        change rk (j (s.z a b)) - (p.b false (j _) + p.b true (j _)) ≤ _
        simp only [j.rk_app, hh, Dye.wash_agree _ ha, integral_const, probReal_univ, one_smul]
        exact (hl a b).deficit
    · intro x
      have hxd : Placed u {c b}ᶜ x := l.elsewhere j a h
      have hw := (s.col b).dye.wash_disjoint J (l.col_pin b) hxd
        (emb_one i hx) disjoint_compl_right
      simp only [hh x, hw, integral_const, probReal_univ, one_smul]
      rw [← one_sub_mul]
      exact (mul_le_of_le_one_right (sub_nonneg.mpr (hc b).small)
        ((L.rk_le_mass x).trans (emb_one j hx).le)).trans (by linarith only [hm, hn])

end Layout
end Stage
end OAI.ArithmeticGeometry.Langlands.Viaduct.Loom
