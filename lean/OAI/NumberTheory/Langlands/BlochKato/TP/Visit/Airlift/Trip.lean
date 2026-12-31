module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift.Altitude

/-!
# Trip sheet

Grouping the geometry and numerical parameters, and checks
at large rounding depth.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift

open Gait

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

open Studio Filter Real

/-- A cut indicated just by the other branch. -/
structure Stair (v w : ℕ →₀ Pole K) where
  shadow : ℕ →₀ Pole K

def Stair.Sound {v w : ℕ →₀ Pole K} (f : Stair v w) (b : ℕ → ℝ) :=
  ∃ i a p, BoxSplit b i a p v w f.shadow

variable (K) in
structure Trip where
  d : Desk K
  x : ℕ
  y : ℕ
  h : ℕ
  a : ℝ
  μ : ℝ
  C : ℕ
  r : ℝ
  R : ℝ
  H : ℝ

namespace Trip

variable (t : Trip K)

structure Valid (b : ℕ → ℝ) : Prop where
  match_b : t.d.b = b
  valid : t.d.Valid
  ne : t.x ≠ t.y
  pos : 1 ≤ t.h
  width_x : 1 ≤ t.d.width t.x
  width_y : 1 ≤ t.d.width t.y
  one : t.μ = 1 → t.d.width t.y = 1
  growth : 1 ≤ t.a
  m0 : 0 < t.μ
  m1 : t.μ ≤ 1
  r0 : 0 < t.r
  le : t.r ≤ t.R
  nonneg : 0 ≤ t.H

def top (i l : ℕ) := t.d.sun i l

def τ := seat t.d t.x t.y t.h

def fin := spur t.τ t.y t.μ

def pref (i l h : ℕ) : Stair (t.top i l) (t.top i h) :=
  ⟨spur (t.top i l) i h⟩

def port : Stair (t.top t.x t.h) t.τ :=
  ⟨spur (t.top t.x t.h) t.y 1⟩

def slit : Stair t.τ t.fin :=
  ⟨t.τ - Finsupp.single t.y (trim t.d (1-t.μ))⟩

def s := √(t.h : ℝ)

def estimate (k : ℕ) := offer k t.C t.s t.H t.r

def levy (b : ℕ → ℝ) := t.C * boxVol b t.τ * exp (-t.H)

def due (b : ℕ → ℝ) (j k : ℕ) :=
  fare j k t.C (boxVol b t.τ) t.μ t.s t.H t.r t.R

namespace Valid

variable {t} {b : ℕ → ℝ} (g : t.Valid b)
include g

lemma unit : 1 ≤ t.s := by
  unfold s; simpa using g.pos

lemma pref (i : ℕ) {l h} (le : h ≤ l) : (t.pref i l h).Sound b :=
  ⟨_,_,_,sun_split g.match_b g.valid (by positivity) (by exact_mod_cast le)⟩

lemma port : t.port.Sound b :=
  ⟨_,_,_,seat_split g.match_b g.valid g.ne (by positivity) g.width_y⟩

lemma slit : t.slit.Sound b :=
  ⟨_,_,_,tail_split g.match_b g.valid g.ne (by positivity) g.width_y g.m0.le g.m1⟩

lemma cap (hb : ∀ i, 0 < b i) : boxVol b t.fin = (1-t.μ) * boxVol b t.τ :=
  tail_capacity hb g.match_b g.valid g.ne (by positivity) g.width_y g.m0.le g.m1

lemma full (one : t.μ = 1) : t.τ = t.top t.x t.h :=
  seat_eq (g.one one)

end Valid

structure Space (b : ℕ → ℝ) (k l : ℕ) : Prop where
  two : 2 ≤ l
  le : t.h ≤ l
  x : ∀ j, j ≤ l → Broad k l (boxVol b (t.top t.x j))
  y : ∀ j, j ≤ l → Broad k l (boxVol b (t.top t.y j))
  port : Broad k l (boxVol b t.τ)
  slit : Broad k l (boxVol b t.fin)

structure Height (k n : ℕ) : Prop where
  le : t.h ≤ depth n
  launch : t.s * exp (n/4) ≤ pitch n * t.r
  fit : Fit (pitch n) t.r t.s ((pad k (depth n))^4)
  depth_lt : (k:ℝ)^3 * 2 * (2^(20*n):ℕ) *
    cloak (pitch n) k t.C t.r t.R t.s t.H < Scale.dg n

variable {t} {b : ℕ → ℝ}

lemma Valid.space (g : t.Valid b) (hb : ∀ i, 0 < b i) (k : ℕ) :
    ∀ᶠ l in atTop, t.Space b k l := by
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop t.h,
    broad_sun hb k t.d g.match_b t.x, broad_sun hb k t.d g.match_b t.y,
    eventually_broad k (boxVol b t.τ), eventually_broad k (boxVol b t.fin)]
    with l a c x y p q
  exact ⟨a,c,x,y,p,q⟩

lemma Valid.height (g : t.Valid b) {k} (hk : 1 ≤ k) : ∀ᶠ n in atTop, t.Height k n := by
  filter_upwards [depth_top.eventually (eventually_ge_atTop t.h), pitched t.s g.r0,
    fit_along hk g.r0 g.unit, deep k t.C t.r t.R t.s t.H] with n
  exact Height.mk

end Trip

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift
