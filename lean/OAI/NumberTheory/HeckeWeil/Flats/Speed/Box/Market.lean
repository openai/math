module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.BoxSpec
public import OAI.NumberTheory.HeckeWeil.Flats.StampSpec

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Box
open Stamp
open scoped Classical

variable {k M : ℕ}

scoped instance (F : Euc.Frame k) : Fintype F.Site := Fintype.ofFinite _

def margin (M : ℕ) : ℝ := 1 / (4 * radixD M)

lemma margin_pos : 0 < margin M := by
  have : 0 < radixD M := by oom
  unfold margin
  positivity

/-- Fixed after k, M (= Scale.M; catalyst radius is F.M).
h is a padded catalyst multiplier so that after taking all the
catalysts from both phases, total capacity per axis is convenient.
P is a crude size bound. -/
structure Base (k M : ℕ) where
  F : Euc.Frame k
  valid : F.Valid (margin M)
  h : ℕ
  d : ℕ
  h_le : F.h ≤ h
  binary : h + F.m * F.h = 2 ^ d
  P : ℕ
  P_min : P ≥ 1024
  P_radix : radixD M ≤ P
  P_k : k ≤ P
  P_h : h ≤ P
  P_m : F.m ≤ P
  P_M : F.M ≤ P
  P_site : Nat.card F.Site ≤ P

attribute [oom_hint] Base.P_min Base.h_le Base.P_h Base.P_m Base.P_M Base.P_site

attribute [scoped oom_hint] Euc.Frame.le

lemma has_base [Euc.FrameAPI] (hk : 1 ≤ k) (fail : ¬ Euc.Flat (k + 1)) :
    Nonempty (Base k M) := by
  obtain ⟨F, v⟩ := Euc.FrameAPI.orientation k hk fail _ (margin_pos (M := M))
  let d := F.h + F.m * F.h
  have md : d < 2 ^ d := Nat.lt_two_pow_self
  let h := 2 ^ d - F.m * F.h
  let P := 1024 + radixD M + k + h + F.m + F.M + Nat.card F.Site
  refine ⟨⟨F, v, h, d, ?_, ?_, P, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> omega

@[scoped oom_hint] lemma m_pos (F : Euc.Frame k) : F.m ≥ 1 := F.m_pos
@[scoped oom_hint] lemma h_pos (F : Euc.Frame k) : F.h ≥ 1 := F.h_pos

@[oom_inline] abbrev Dir (k : ℕ) := Bool × Fin k

namespace Base

variable (g : Base k M)

-- Index also on the other side.
@[oom_hint] lemma h_min : g.h ≥ g.F.h := g.h_le

@[oom_inline] abbrev Row := Fin (g.F.m + 1)
@[oom_inline] abbrev Rung := Fin g.F.m
@[oom_inline] abbrev Vertex := g.Row × g.F.Site

@[oom_inline] abbrev Move := g.Row × g.F.Site × g.F.Site
@[oom_inline] abbrev Track := g.Rung × g.F.Site
/-- Nonbridge edges: within a row (Move), or link/closing. -/
@[oom_inline] abbrev Path := g.Move ⊕ Bool × g.Track
@[oom_inline] abbrev Edge := g.Path ⊕ Dir k

abbrev move (a : g.Move) : g.Edge := .inl (.inl a)
abbrev link (closing : Bool) (a : g.Track) : g.Edge := .inl (.inr (closing, a))
abbrev bridge (a : Dir k) : g.Edge := .inr a

def first : g.Rung := ⟨0, g.F.m_pos⟩

def level (j : g.Rung) (t : Bool) : g.Row :=
  bif t then j.succ else j.castSucc

/-- Rungs link successive rows. Closing links go from initial to final
row (for regularity, multiple copies). -/
def shift (closing : Bool) (j : g.Rung) (t : Bool) : g.Row :=
  bif closing then (bif t then Fin.last _ else 0) else g.level j t

/-- Center to diode. -/
def diag (j : g.Rung) (a : Dir k) (t : Bool) : g.Vertex :=
  (g.level j t, bif t then g.F.diode a else g.F.center)

def ends (a : g.Edge) (t : Bool) : g.Vertex :=
  Sum.elim
    (Sum.elim
      (fun m => (m.1, bif t then m.2.2 else m.2.1))
      (fun p => (g.shift p.1 p.2.1 t, p.2.2)))
    (fun b => g.diag g.first b t)
    a

/-- The frame cap. Loops: also enforce splice cost so Chain applies
without appealing here to zero wire-cost to self. -/
def fare (x y : g.F.Site) : ℚ :=
  if x = y then min (g.F.cap x y) g.F.splice else g.F.cap x y

lemma fare_pos (x y : g.F.Site) : 0 < g.fare x y := by
  unfold fare; split <;> simp [g.F.cap_pos, g.F.splice_pos]

lemma fare_le (x y : g.F.Site) : g.fare x y ≤ g.F.cap x y := by
  unfold fare; split <;> simp

lemma fare_mark (x y : g.F.Site) : dist (g.F.mark x) (g.F.mark y) ≤ g.fare x y := by
  unfold fare
  split
  · rw [Rat.cast_min]
    refine le_min (g.F.cap_mark ..) ?_
    subst y
    rw [dist_self]
    exact_mod_cast g.F.splice_pos.le
  · exact g.F.cap_mark ..

def cost : g.Edge → ℚ :=
  Sum.elim
    (Sum.elim (fun m => g.fare m.2.1 m.2.2) (fun _ => 1))
    (fun _ => 0)

lemma cost_pos (a : g.Path) : 0 < g.cost (.inl a) := by
  cases a
  · exact g.fare_pos ..
  · exact zero_lt_one

lemma cost_nn (a : g.Edge) : 0 ≤ g.cost a := by
  cases a
  · exact (g.cost_pos _).le
  · exact le_refl _

lemma size : 2 ≤ Fintype.card g.Vertex := by
  have : Nonempty g.F.Site := ⟨g.F.center⟩
  simp only [Vertex, Row, Fintype.card_prod, Fintype.card_fin]
  exact Nat.le_trans (by have := g.F.m_pos; omega)
    (Nat.le_mul_of_pos_right _ Fintype.card_pos)

lemma connected (P : g.Vertex → Prop)
    (h : ∀ a, 0 < g.cost a → (P (g.ends a false) ↔ P (g.ends a true))) :
    ∀ x y, P x → P y := by
  have flat (x : g.F.Site) (j : g.Row) : P (0, x) ↔ P (j, x) := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih => exact ih.trans (h (g.link false (j, x)) (g.cost_pos _))
  rintro ⟨i, x⟩ ⟨j, y⟩
  rw [← flat, ← flat y j]
  exact (h (g.move (0, x, y)) (g.cost_pos _)).mp

@[oom_hint] def cap := g.P ^ ⌜1000⌝

def eps : ℚ := (g.cap : ℚ)⁻¹

lemma eps_pos : 0 < g.eps := by
  have : 0 < g.cap := by oom
  unfold eps
  positivity

@[oom_inline] abbrev market : Market where
  S := g.Vertex
  A := g.Edge
  edge := g.ends
  cost := g.cost
  nn := g.cost_nn
  size := g.size
  connected := g.connected
  ε := g.eps
  pos := g.eps_pos

@[oom_hint] def tints := g.P ^ ⌜200⌝

@[oom_inline] abbrev Color := Dir k → Fin (g.tints + 1)

end Base

/-- Payload + catalysts (frame index × axis, represented using Dir). -/
@[oom_inline] abbrev Demand₁ (k : ℕ) := Unit ⊕ Dir k
/-- Demand for diagonals + catalysts. -/
@[oom_inline] abbrev Base.Demand₂ (g : Base k M) :=
  (Dir k × g.Rung) ⊕ (g.Rung × Dir k)

variable {c : Scale}

/-- Assignments, with the correct scale dependencies. -/
structure Data (c : Scale) extends Base c.k c.M where
  N : ℕ
  B₁ : ℕ
  B₂ : ℕ
  P_small : P ^ ⌜100⌝ ≤ c.r0
  colors : Nat.card toBase.Color ≤ c.r0
  N_small : N ≤ c.r0
  B₁_small : B₁ ≤ c.r
  B₂_small : B₂ ≤ c.S
  off₁ : Offers toBase.market (Demand₁ c.k) N (L1 c) (H1 c) B₁
  off₂ : Offers toBase.market toBase.Demand₂ N (L2 c) (H2 c) B₂

attribute [oom_hint] Data.colors Data.N_small Data.B₁_small Data.B₂_small

open Filter in
theorem data_large [Euc.FrameAPI] [Stamp.API]
    (hk : 1 ≤ k) (fail : ¬ Euc.Flat (k + 1)) :
    Scale.Large k fun c => Nonempty (Data c) := by
  unfold Scale.Large
  apply Eventually.of_forall
  intro M
  obtain ⟨g⟩ := has_base (M := M) hk fail
  obtain ⟨N, _, st⟩ := Stamp.API.stamps g.market
  filter_upwards [eventually_ge_atTop (g.P ^ ⌜100⌝), eventually_ge_atTop N,
    eventually_ge_atTop (Nat.card g.Color)] with R0 hP hN hC
  obtain ⟨B₁, _, off₁⟩ := st (Demand₁ k) ((2 ^ R0) ^ ⌜1000000000⌝)
    ((2 ^ R0) ^ ⌜3000000000⌝) (by oom) (by oom)
  filter_upwards [eventually_ge_atTop B₁] with R h₁
  obtain ⟨B₂, _, off₂⟩ := st g.Demand₂ ((2 ^ R) ^ ⌜1000000000⌝)
    ((2 ^ R) ^ ⌜3000000000⌝) (by oom) (by oom)
  filter_upwards [eventually_ge_atTop B₂] with dS h₂ c
  rintro rfl rfl rfl rfl rfl
  refine ⟨⟨g, N, B₁, B₂, by oom, by oom, by oom, by oom, by oom, ?_, ?_⟩⟩
  · simpa only [L1, H1, c.r0_eq] using off₁
  · simpa only [L2, H2, c.r_eq] using off₂

namespace Data
variable (g : Data c)

@[oom_hint] lemma P_upper : g.P ≤ c.r0 := by oom [g.P_small]

/-- Factor chosen to get capacity per axis exactly the number of catalysts;
see `capacity`. -/
def layout : Layout c where
  M := g.F.M
  factor := 2 * (g.h + g.F.m * g.F.h) * (4 * radixD c.M)
  M_pos := g.F.M_pos
  M_le := by oom
  factor_pos := by oom
  factor_le := by oom [g.P_small, g.P_radix]
  bits := 3 + g.d + (⌜10000⌝ * c.M - 1)
  binary := by
    rw [g.binary, pow_add, pow_add]
    unfold radixD
    ring

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Data
