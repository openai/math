module

public import OAI.NumberTheory.BSD.C02.Time
public import OAI.NumberTheory.BSD.C02.Wall
public import OAI.NumberTheory.RankCircuits.Mean
public import OAI.NumberTheory.HeckeWeil.T.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02
open Filter Topology

open scoped RankCircuits

/-- Positive scale. -/
abbrev Gear := ↥(Set.Ioi (0 : ℝ))

structure Bench where
  F : NF
  S : Finset F.Pl
  nonempty : S.Nonempty
  size : Scale
  grid : Grid
  C : ℝ

namespace Bench

variable (B : Bench)

abbrev V := ↥B.S

instance : Nonempty B.V :=
  ⟨⟨B.nonempty.choose, B.nonempty.choose_spec⟩⟩

def wt (v : B.V) : ℝ := B.F.wt v.1

theorem wt_pos (v : B.V) : 0 < B.wt v := B.F.wt_pos _

def W : ℝ := ∑ v : B.V, B.wt v

theorem W_pos : 0 < B.W := Finset.sum_pos (fun _ _ => B.wt_pos _) Finset.univ_nonempty

/-- Local field. Use `open scoped RankCircuits` for the `Fact` instance. -/
abbrev K (v : B.V) := RankCircuits.Cp v.1.1

abbrev emb (v : B.V) : B.F →+* B.K v := v.1.2

def fuel (n : ℕ+) : ℝ := feed B.grid B.size n

def rate (i : Time) : ℝ := (i.t : ℝ) * B.fuel i.n

theorem fuel_pos (n : ℕ+) : 0 < B.fuel n := feed_pos ..

theorem rate_pos (i : Time) : 0 < B.rate i := mul_pos (by positivity) (B.fuel_pos _)

theorem tendsto_rate : Tendsto B.rate timeF atTop :=
  (tendsto_real.comp Time.tendsto_t).atTop_mul_atTop₀
    ((tendsto_feed _ _).comp Time.tendsto_n)

def tariff (v : B.V) (l : Gear) (t : Time) : HeckeWeil.T.Tariff (B.K v) where
  abv := NormedField.toAbsoluteValue _
  arch := False
  ultra _ := PadicComplex.isNonarchimedean _
  lam := (l : ℝ) / B.rate t
  pos := div_pos l.2 (B.rate_pos _)

end Bench

/-- A run with price data and samples at each place. Raw data only. -/
structure Run (B : Bench) where
  sample : B.V → Type 1
  idx : B.V → Type 1
  time : (v : B.V) → idx v → Time
  mean : (v : B.V) → RankCircuits.Mean (sample v)
  filter : (v : B.V) → sample v → Ultrafilter (idx v)
  map_eq : ∀ (v : B.V) (s : sample v), (filter v s).map (time v) = timeUF
  price : (v : B.V) → (l : Gear) → (i : idx v) →
    HeckeWeil.T.Price Arena2 (B.tariff v l (time v i))

variable {B : Bench}

/-- Abstracts the filters on which we require realization properties. -/
structure Trial (R : Run B) (v : B.V) (l : Gear) (I : Type 1) where
  uf : Ultrafilter I
  atIdx : I → R.idx v
  map_eq : uf.map (fun i => R.time v (atIdx i)) = timeUF

variable {R : Run B} {v : B.V} {l : Gear} {I : Type 1}

abbrev Trial.time (T : Trial R v l I) (i : I) : Time := R.time v (T.atIdx i)

theorem Trial.tendsto_time (T : Trial R v l I) :
    Tendsto T.time T.uf timeF :=
  le_of_eq (congrArg (fun u : Ultrafilter Time => (u : Filter Time)) T.map_eq)

/-- Use a sample directly. -/
abbrev Run.trial (R : Run B) (v : B.V) (l : Gear) (s : R.sample v) :
    Trial R v l (R.idx v) where
  uf := R.filter v s
  atIdx := id
  map_eq := R.map_eq v s

abbrev Run.All (R : Run B) : Type 1 := Σ v, R.sample v

end OAI.NumberTheory.BSD.C02
