module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Daylot.DayPair
public import OAI.NumberTheory.Langlands.LatticeModifications.FaceTime
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Crate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Panel

/-!
## Two expense tests with margin for displacement

Axis labelling and the task fee windows for a pair of faces, including shifted
tests. All price lower bounds given coordinatewise on those faces (which also
implies versions using just the hub benchmarks).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Vernier

open LatticeModifications PIT Supply Stereo Mountain Clearance Shuttle

variable (x y : Panel) (s : ℕ → ℕ) (d : ℕ) (c : TariffCard) {Z : Type} (τ : Mountain.Task Z)
  (G : Sweep.Grid)

structure Admit : Prop where
  readyX : x.Ready s d
  readyY : y.Ready s d
  ne : x.slot ≠ y.slot
  g : 0 < c.g
  high : c.g < c.C
  pos : 0 < τ.a
  tiny : c.bar * τ.a ≤ (G.h : ℚ) / 4
  low : τ.label ≤ -(G.h : ℚ)

private theorem big : 1 ≤ (G.h : ℚ) := by
  have := G.large
  exact_mod_cast show 1 ≤ G.h by omega

abbrev bias (u : ℚ) : Unit ⊕ x.F → ℚ :=
  Sum.elim (fun _ => u) (fun _ => 0)

abbrev xstop := bias x τ.label
abbrev ystop := bias y (τ.label + c.bar * τ.a)

def B : Crate x.F where
  lower _ := -τ.label + G.h/4
  upper _ := -τ.label + 3*G.h/4
  lt _ _ := by linarith [big G]

def radius (_G : Sweep.Grid) : ℚ := (c.bar * τ.a - c.g * τ.a) / 2

variable {x y s d c τ G}

theorem admit (rx : x.Ready s d) (ry : y.Ready s d) (ne : x.slot ≠ y.slot)
    (g : 0 < c.g) (high : c.g < c.C) (pos : 0 < τ.a)
    (tiny : c.bar * τ.a ≤ (G.h : ℚ) / 4)
    {n} (label : τ.label = G.label n) : Admit x y s d c τ G := by
  refine ⟨rx,ry,ne,g,high,pos,tiny,?_⟩
  rw [label,Sweep.Grid.label]
  have nonneg : 0 ≤ (n : ℚ)*G.h := by positivity
  linarith

variable (x y s d c τ G)

theorem bias_mono : Monotone (bias x) := by
  intro t u h j
  cases j
  · exact h
  · exact le_rfl

abbrev fee (t : Unit ⊕ x.F → ℚ) : Qty :=
  ((x.solo d).pair x.F s).width t

private theorem fee_eq (t : Unit ⊕ x.F → ℚ) :
    fee x s d t = x.beam.width (t (.inl ())) + x.F.extend (t ∘ Sum.inr) := by
  unfold fee Daylot.width
  rw [Subsingleton.elim (Fintype.ofFinite _) inferInstance]
  rw [Fintype.sum_sum_type,Fintype.sum_unique]
  congr 1
  change ∑ i, (t ∘ Sum.inr) i • x.F.rays i = _
  simp only [← Face.extend_axis, ← map_smul, ← map_sum,Euler.sum_smul_axis]

theorem width_bias (u : ℚ) :
    fee x s d (bias x u) = x.beam.width u := by
  rw [fee_eq, show (bias x u ∘ Sum.inr) = 0 from rfl,map_zero,add_zero]
  rfl

theorem supports_width (t : Unit ⊕ x.F → ℚ) :
    x.F.supports (fee x s d t) := by
  rw [fee_eq]
  exact (x.beam.supports _).add (x.F.supports_extend _)

theorem width_le {u t} (high : bias x u ≤ t) (i : x.F) :
    u ≤ fee x s d t i := by
  rw [fee_eq, Pi.add_apply,x.F.extend_val,x.beam.width_val,show x.beam.ray i = 1 from rfl,mul_one]
  exact le_add_of_le_of_nonneg (high (.inl ())) (high (.inr i))

variable {x y s d c τ G}

abbrev Warm (F : Face) (k : ℚ) (w : Qty) :=
  F.White w ∧ ∀ i : F, k < w i

private theorem warm {F : Face} {k : ℚ} {w : Qty} (p : 0 ≤ k) (support : F.supports w)
    (high : ∀ i : F, k < w i) : Warm F k w := by
  refine ⟨⟨support,fun i => ?_,fun r hr => ?_⟩,high⟩
  · show 0 ≤ w i
    by_cases h : i ∈ F
    · exact p.trans (high ⟨i,h⟩).le
    · rw [support i h]
  · obtain ⟨⟨u,v⟩,m,rfl⟩ := Finset.mem_image.mp hr
    exact ⟨v,p.trans_lt (high ⟨_,m⟩)⟩

namespace Admit

variable (h : Admit x y s d c τ G)
include h

theorem thermo : (x.thermo y d c).Ready s :=
  Panel.thermo_ready h.readyX h.readyY h.ne h.g h.high

theorem pos_fee : 0 < c.g * τ.a := mul_pos h.g h.pos

theorem radius_pos : 0 < radius c τ G :=
  div_pos (sub_pos.mpr (mul_lt_mul_of_pos_right (h.high.trans h.thermo.C_lt_bar) h.pos)) (by norm_num)

theorem label_le : τ.label ≤ -1 := h.low.trans (neg_le_neg (big G))

theorem xstop_le {u : ℚ} (p : -(G.h : ℚ) / 2 ≤ u) :
    xstop x τ ≤ bias x u :=
  bias_mono x (h.low.trans (by linarith [big G]))

theorem ystop_le {u : ℚ} (p : -(G.h : ℚ) / 2 ≤ u) :
    ystop y c τ ≤ bias y u :=
  bias_mono y (by linarith [big G,h.low,h.tiny])

theorem warmX {e δ t} (he : (B x τ G).Core e) (support : x.F.supports δ)
    (margin : ∀ i : x.F, -radius c τ G ≤ δ i) (high : xstop x τ ≤ t) :
    Warm x.F (c.g * τ.a) (e + δ + fee x s d t) := by
  refine warm h.pos_fee.le ((he.1.add support).add (supports_width _ s d t)) fun i => ?_
  have p : -τ.label + G.h/4 < e i := (he.2 i i.2).1
  have r := margin i
  have z := h.radius_pos
  unfold radius at r z
  simp only [Pi.add_apply]
  linarith [width_le x s d high i,h.tiny]

theorem warmY {δ t} (support : y.F.supports δ)
    (margin : ∀ i : y.F, -radius c τ G ≤ δ i) (high : ystop y c τ ≤ t) :
    Warm y.F (c.g * τ.a) ((x.thermo y d c).moon τ + δ + fee y s d t) := by
  refine warm h.pos_fee.le (((y.beam.supports _).add support).add (supports_width _ s d t)) fun i => ?_
  change _ < y.beam.width (-τ.label) i + _ + _
  rw [y.beam.width_val,show y.beam.ray i = 1 from rfl,mul_one]
  have r := margin i
  have z := h.radius_pos
  unfold radius at r z
  linarith [width_le y s d high i]

theorem warmX₀ {e t} (he : (B x τ G).Core e) (high : xstop x τ ≤ t) :
    Warm x.F (c.g * τ.a) (e + fee x s d t) := by
  rw [← add_zero e]
  exact h.warmX he (fun _ _ => rfl) (fun _ => neg_nonpos.mpr h.radius_pos.le) high

theorem warmY₀ {t} (high : ystop y c τ ≤ t) :
    Warm y.F (c.g * τ.a) ((x.thermo y d c).moon τ + fee y s d t) := by
  rw [← add_zero ((x.thermo y d c).moon τ)]
  exact h.warmY (fun _ _ => rfl) (fun _ => neg_nonpos.mpr h.radius_pos.le) high

set_option linter.unusedSectionVars false in
theorem center (label : τ.label = G.label 0) :
    (B x τ G).Core (x.F.extend (fun _ => 3 * (G.h : ℚ)/2)) := by
  refine ⟨x.F.supports_extend _,fun j hj => ?_⟩
  let i : x.F := ⟨j,hj⟩
  rw [show j = (i : Col) from rfl,x.F.extend_val]
  simp only [B,label,Sweep.Grid.label,Nat.cast_zero]
  constructor <;> linarith [h.low,big G]
