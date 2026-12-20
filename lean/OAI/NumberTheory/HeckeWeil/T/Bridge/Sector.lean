module
public import OAI.NumberTheory.HeckeWeil.T.Bridge.Compress

/-!
# Picking a sector and bounding its quote
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open scoped Classical

open Mosaic Gen Gen.Ctx
open Shuttle (front sep_front)

namespace Bottleneck

variable {I R K : Type} [Field K]
variable {n : ℕ} {s : Finset Plane}

variable {g : Gen K R} {b : g.X → I}

/-- Row words. -/
abbrev Rows (n : ℕ) (R : Type) := Fin n → R

variable (g) (m : Pattern b n)

/-- The sector tensor. -/
def cargo : Rows n R × Col m → K :=
  fun p => ∏ i, g.T (p.1 i) (p.2.val i)

/-- Common score in the sector. -/
def ink := m.mark g.s

/-- The raw sector view including hub. -/
def plain (r J : ℝ) := bookcase r (Rows n R) J (raw m g.view)

/-- Compressed sector view including hub. -/
def small (r J : ℝ) := bookcase r (Rows n R) J (compact m g.view)

omit [Field K] in
lemma sep_plain (r J : ℝ) : (plain g m r J).Separates :=
  sep_bookcase r _ J (sep_raw m g.sep)

/-- Sector index. -/
def flag (b : g.X → I) (x : Fin n → R × g.X) : Pattern b n :=
  marginal (View.copy (0 : Plane) b) (fun i => (x i).2)

/-- Selected sector subset. -/
def block := {x : Fin n → R × g.X | flag g b x = m}

/-- Sector component of the power tensor. -/
def chunk := (block g m).indicator (tpow g.tensor n)

lemma chunks (b : g.X → I) :
    ∑ m : Pattern b n, chunk g m = tpow g.tensor n :=
  sum_bucket (flag g b) _

omit [Field K] in
lemma box (r J : ℝ) (tile : g.TilesBy b) :
    Box ((g.place r (hub J)).pow n) (block g m) := by
  intro x h
  obtain ⟨y, hy, e⟩ := h (cloud r 0)
  exact same_label m ⟨fun i => (y i).2, hy⟩ (funext fun i => tile.tag ((e i).2 0 rfl))

lemma mono (tile : g.TilesBy b) :
    Mono (tsumScore (g.s ∘ Prod.snd) n) (chunk g m) (ink g m) := by
  rw [chunk, mono_indicator]
  have hs : (View.copy (0 : Plane) b).Score g.s :=
    .site 0 (fun _ _ e => tile.const (e rfl))
  intro x hx _
  exact Marginal.on hs (show (fun i => (x i).2) ∈ m.cell from hx)

variable [Finite R] {C : Tariff K}

lemma pack (P : Price Site C) (r J : ℝ) :
    P.book.vval ((g.place r (hub J)).pow n) (chunk g m) =
      P.book.vval (plain g m r J) (cargo g m) := by
  symm
  let f (p : Rows n R × Col m) i := (p.1 i, p.2.val i)
  refine P.rules.vval_embed f ?_ ?_ ?_ ?_
  · intro x y h
    exact Prod.ext (funext fun i => (Prod.mk.inj (congrFun h i)).1)
      (Subtype.ext (funext fun i => (Prod.mk.inj (congrFun h i)).2))
  · intro x _ y _ z
    exact ⟨fun h i => ⟨fun e => congrFun (h.1 e) i, fun _ e => h.2 _ e i⟩,
      fun h => ⟨fun e => funext fun i => (h i).1 e, fun _ e i => (h i).2 _ e⟩⟩
  · intro x
    have : f x ∈ block g m := x.2.property
    rw [chunk, Set.indicator_of_mem this]; rfl
  · intro y h
    have e : y ∈ block g m := by by_contra z; simp [chunk, z] at h
    exact ⟨(fun i => (y i).1, ⟨fun i => (y i).2, e⟩), rfl⟩

lemma base_upper (tile : g.TilesBy b) (hn : 0 < n)
    (hg : g.tensor ≠ 0) (ne : cargo g m ≠ 0) (L : Law Site C) (r J : ℝ) :
    L.cash (plain g m r J) (cargo g m) + ink g m ≤ n * L.hubReal r g J := by
  rw [Law.cash, Law.hubReal, ← L.const (ink g m), ← Law.avg_add, ← Law.avg_const_mul]
  refine L.mono ((Law.b_cash (sep_plain ..) _).add (.const _))
    ((Bounded.const _).mul (Price.hub_bnd ..)) (fun P _ => ?_)
  rw [← nsmul_eq_mul, ← WithBot.coe_le_coe, WithBot.coe_add, P.coe_cash (sep_plain ..) ne,
    WithBot.coe_nsmul, P.hub_coe r hg, ← pack]
  exact P.sector hn (box g m r J tile) (mono g m tile)

variable {t : ℝ}

/-- Compression penalty per letter. -/
def loss (r t : ℝ) (s : Finset Plane) (I : Type) := tariffUnit r t s * capacity I

lemma upper [Finite I] (tile : g.TilesBy b) (hs : g.In s) (hn : 0 < n) (hc : C.c ≤ t)
    (hg : g.tensor ≠ 0) (ne : cargo g m ≠ 0) (L : Law Site C) (r J : ℝ) :
    L.cash (small g m r J) (cargo g m) + ink g m ≤ n * L.hubReal r g J + n * loss r t s I := by
  have p : |L.cash (small g m r J) (cargo g m) - L.cash (plain g m r J) (cargo g m)| ≤
      n * loss r t s I :=
    gap m L hc g.sep hs tile.tag r J ne
  linear_combination base_upper g m tile hn hg ne L r J + (abs_le.mp p).2

lemma pick (tile : g.TilesBy b) (hg : g.tensor ≠ 0) (P : Price Site C) (r J : ℝ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ n, ∃ _ : 0 < n, ∃ m : Pattern b n, cargo g m ≠ 0 ∧
      n * (P.hubReal r g J - ε) ≤ P.cash (plain g m r J) (cargo g m) + ink g m := by
  let V := g.place r (hub J)
  obtain ⟨u, hu, hv⟩ := finite_cover V.fin
  have fold := P.fold hu
  obtain ⟨n, hn, light⟩ := ((eventually_gt_atTop 0).and
    (marginal_light (View.copy (0 : Plane) b) fold.nonneg (half_pos he))).exists
  refine ⟨n, hn, ?_⟩
  by_contra! z
  have w : (↑(n * P.hubReal r g J) : WithBot ℝ) ≤
      ↑(n * (P.hubReal r g J - ε)) + ↑(n * (ε / 2)) := by
    rw [← nsmul_eq_mul, WithBot.coe_nsmul, P.hub_coe r hg, Price.hubPrice]
    refine (P.sc_nsmul_le _ _ _ hn).trans ?_
    rw [← chunks g b]
    refine (P.sc_cover fold ((V.supp_pow n).trans hv) _ _ (fun m => mono g m tile)).trans
      (light.bound fold.nonneg (fun m => ?_))
    rw [pack]
    by_cases h : cargo g m = 0
    · simp [h, P.rules.vval_zero]
    rw [← P.coe_cash (sep_plain ..) h, ← WithBot.coe_add, WithBot.coe_le_coe]
    exact (z m h).le
  rw [← WithBot.coe_add, WithBot.coe_le_coe] at w
  linarith [mul_pos (Nat.cast_pos (α := ℝ) |>.mpr hn) he]

end Bottleneck

end OAI.NumberTheory.HeckeWeil.T
