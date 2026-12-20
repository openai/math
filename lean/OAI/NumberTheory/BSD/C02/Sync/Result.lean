module
public import OAI.NumberTheory.BSD.C02.Sync.Deck
public import OAI.NumberTheory.HeckeWeil.G.Setup
public import OAI.NumberTheory.HeckeWeil.G.Testable
public import OAI.NumberTheory.HeckeWeil.G.Embed
public import OAI.NumberTheory.BSD.C02.Win.Defs
public import Mathlib.Algebra.Order.BigOperators.Expect

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Sync
open HeckeWeil.AR HeckeWeil.G Filter
open scoped Topology BigOperators

variable {P : Type} {ν : P → ℝ} {M : Mesh ν} {v : P} {s : ℕ → ℝ}
  {F : Frame} [Copies F]

/-- Index data for one place's ultralimit. `s` is the choice of sequence
of normalization factors (`M.scale` in the output). -/
structure View (M : Mesh ν) (v : P) (s : ℕ → ℝ) where
  ι : Type 1
  uf : Ultrafilter ι
  n : ι → ℕ
  large : Tendsto n uf atTop
  J : ι → Slots
  sample (i : ι) : J i → M.sample (n i) v
  pos (i : ι) : 0 < s (n i)
  small : Tendsto (fun i => s (n i)) uf (𝓝 0)

namespace View
variable (V : View M v s)
abbrev unit (i : V.ι) := s (V.n i)
abbrev obs (i : V.ι) (j : V.J i) : M.Ω := ⟨V.n i, v, V.sample i j⟩

abbrev Row (D : Persona M F) (A : F) := ∀ i j, D.W (V.obs i j) A

/-- A family of directions read on this view (rescale time). -/
abbrev along {D : Persona M F} {A} (x : D.Family A) (t : ℝ) : V.Row D A :=
  fun i j => x (V.obs i j) (V.unit i * t)
end View

/-- Representation relation: rows vs. their limits. -/
structure Plate (D : Persona M F) (V : View M v s) (Y : Web F) [Lat Y] [Blocks Y] where
  Lim : ∀ {A}, V.Row D A → Y A → Prop
  repr {A} (x : Y A) : ∃ f, Lim f x
  lift {A} (f : V.Row D A) (h : ∃ K : ℝ, ∀ᶠ i in V.uf,
    (𝔼 j, (size (f i j) / V.unit i)^2) ≤ K) : ∃ x, Lim f x
  dist_sq {A} {f g} {x y : Y A} (hx : Lim f x) (hy : Lim g y) :
    Tendsto (fun i => 𝔼 j, (dist (f i j) (g i j) / V.unit i)^2) V.uf (𝓝 (dist x y ^ 2))
  closed {A} {f g} {x : Y A} (hx : Lim f x)
    (h : Tendsto (fun i => 𝔼 j, (dist (f i j) (g i j) / V.unit i)^2) V.uf (𝓝 0)) :
    Lim g x
  zero (A) : Lim (fun _ _ => 0) (0 : Y A)
  act {A B} {f} {x : Y A} (e : A ⟶ᵍ B) (hx : Lim f x) :
    Lim (fun i j => e ▷ᵍ f i j) (e ▷ᵍ x)
  ten {A B} {f g} {x : Y A} {y : Y B} (hx : Lim f x) (hy : Lim g y) :
    Lim (fun i j => f i j ⊗ᵍ g i j) (x ⊗ᵍ y)
  stack {A} (I : Slots) {f : I → V.Row D A} {x} (h : ∀ k, Lim (f k) (x k)) :
    Lim (fun i j => stack I (fun k => f k i j)) (stack I x)
  mix {A} (I : Slots) (e : I.GLQ) {f} {x : Y (F.copy I ▣ A)} (hx : Lim f x) :
    Lim (fun i j => mix I e (f i j)) (mix I e x)
  inf {A} {f g} {x y : Y A} (hx : Lim f x) (hy : Lim g y) :
    Lim (fun i j => f i j ⊓ g i j) (x ⊓ y)
  sup {A} {f g} {x y : Y A} (hx : Lim f x) (hy : Lim g y) :
    Lim (fun i j => f i j ⊔ g i j) (x ⊔ y)
  shift {A} {f} {x : Y A} (hx : Lim f x) (a : ℝ) :
    Lim (fun i j => shift (f i j) (V.unit i * a)) (shift x a)
  tendsto_len {A} {f} {x : Y A} (hx : Lim f x) :
    Tendsto (fun i => 𝔼 j, len (f i j) / V.unit i) V.uf (𝓝 (len x))

/-- Result of synchronizing `D`. The price bound uses the numerical
`Quote`, without a weight normalizer: it bounds a sum of fees with
the original `ν`. -/
structure Result (D : Persona M F) where
  X : Web F
  [lat : Lat X]
  [blocks : Blocks X]
  [cone : Conic X]
  [tight : AllTight X]
  [trivialCenter : TrivialCenter X]

  Y : P → Web F
  [locLat : ∀ v, Lat (Y v)]
  [locBlocks : ∀ v, Blocks (Y v)]

  beam : Beam X Y
  dir (v : P) : Emb X (Y v).sky
  dir_law (v : P) : (dir v).Law
  dir_apply {A} (v : P) (x : X A) (t : ℝ) :
    dir v x t = beam.R v (dil t x)

  view (v : P) : View M v M.scale
  plate (v : P) : Plate D (view v) (Y v)

  /-- Generic point corresponding to a family. Only specified for
  families with a quote. -/
  name : ∀ {A}, D.Family A → X A
  quotes : ∀ {A}, X A → ℝ → Prop
  feasible : Feasible (beam.bare M.pos).tests quotes
  honor {A} {x : D.Family A} {a} (hx : D.Quote x a) :
    quotes (name x) a
  realizes {A} (v : P) {x : D.Family A} {a} (hx : D.Quote x a) (t : ℝ) :
    (plate v).Lim ((view v).along x t) (dir v (name x) t)

attribute [instance] Result.lat Result.blocks Result.cone Result.tight
  Result.trivialCenter Result.locLat Result.locBlocks

variable {D : Persona M F} {A B : F}

namespace Plate
variable {V : View M v s} {Y : Web F} [Lat Y] [Blocks Y] (p : Plate D V Y)
variable {f g : V.Row D A} {x y : Y A} {c : ℝ}
open Finset

lemma size_sq (hx : p.Lim f x) :
    Tendsto (fun i => 𝔼 j, (size (f i j) / V.unit i)^2) V.uf (𝓝 (size x ^ 2)) :=
  p.dist_sq hx (p.zero _)

lemma dist_le (hx : p.Lim f x) (hy : p.Lim g y)
    (h : ∀ᶠ i in V.uf, ∀ j, dist (f i j) (g i j) / V.unit i ≤ c) :
    dist x y ≤ c := by
  have hc : 0 ≤ c := by
    obtain ⟨i, hi⟩ := h.exists
    exact (div_nonneg dist_nonneg (V.pos i).le).trans (hi (Classical.arbitrary _))
  apply le_of_sq_le_sq _ hc
  apply le_of_tendsto (p.dist_sq hx hy)
  filter_upwards [h] with i hi
  exact expect_le univ_nonempty fun j _ =>
    pow_le_pow_left₀ (div_nonneg dist_nonneg (V.pos i).le) (hi j) 2

lemma le_dist (hx : p.Lim f x) (hy : p.Lim g y)
    (h : ∀ᶠ i in V.uf, ∀ j, c ≤ dist (f i j) (g i j) / V.unit i) :
    c ≤ dist x y := by
  rcases le_total c 0 with hc|hc
  · exact hc.trans dist_nonneg
  apply le_of_sq_le_sq _ dist_nonneg
  apply ge_of_tendsto (p.dist_sq hx hy)
  filter_upwards [h] with i hi
  exact le_expect univ_nonempty fun j _ => pow_le_pow_left₀ hc (hi j) 2

lemma dist_eq (hx : p.Lim f x) (hy : p.Lim g y)
    (h : ∀ᶠ i in V.uf, ∀ j, dist (f i j) (g i j) / V.unit i = c) :
    dist x y = c :=
  (p.dist_le hx hy (h.mono fun _ hi j => (hi j).le)).antisymm
    (p.le_dist hx hy (h.mono fun _ hi j => (hi j).ge))

lemma size_eq (hx : p.Lim f x) (h : ∀ᶠ i in V.uf, ∀ j, size (f i j) / V.unit i = c) :
    size x = c :=
  p.dist_eq hx (p.zero _) h

lemma unique (hx : p.Lim f x) (hy : p.Lim f y) : x = y :=
  dist_eq_zero.mp (p.dist_eq hx hy (by simp))

lemma congr (hx : p.Lim f x) (h : ∀ᶠ i in V.uf, ∀ j, f i j = g i j) : p.Lim g x := by
  apply p.closed hx
  apply tendsto_const_nhds.congr'
  filter_upwards [h] with i hi
  simp [hi]

lemma eq_of_eq (hx : p.Lim f x) (hy : p.Lim g y)
    (h : ∀ᶠ i in V.uf, ∀ j, f i j = g i j) : x = y :=
  p.unique (p.congr hx h) hy

lemma le_of_le (hx : p.Lim f x) (hy : p.Lim g y)
    (h : ∀ᶠ i in V.uf, ∀ j, f i j ≤ g i j) : x ≤ y :=
  inf_eq_left.mp (p.eq_of_eq (p.inf hx hy) hx (h.mono fun _ hi j => inf_eq_left.mpr (hi j)))

lemma anchor (A) (t : ℝ) :
    p.Lim (fun i _ => HeckeWeil.AR.anchor (V.unit i * t)) (HeckeWeil.AR.anchor t : Y A) :=
  p.shift (p.zero _) t

lemma len_eq (hx : p.Lim f x) (h : ∀ᶠ i in V.uf, ∀ j, len (f i j) / V.unit i = c) :
    len x = c := by
  apply tendsto_nhds_unique_of_eventuallyEq (p.tendsto_len hx) tendsto_const_nhds
  filter_upwards [h] with i hi
  simp [hi]

lemma lift_uniform (f : V.Row D A) (h : ∀ᶠ i in V.uf, ∀ j, size (f i j) / V.unit i ≤ c) :
    ∃ x, p.Lim f x :=
  p.lift f ⟨c^2, h.mono fun i hi => expect_le univ_nonempty fun j _ =>
    pow_le_pow_left₀ (div_nonneg (size_nonneg _) (V.pos i).le) (hi j) _⟩

/-- The limit, or zero if the row is too large. -/
def limit (f : V.Row D A) : Y A :=
  open Classical in if h : ∃ x, p.Lim f x then h.choose else 0

lemma lim_limit (h : ∃ x, p.Lim f x) : p.Lim f (p.limit f) := by
  rw [limit, dite_eq_left h]; exact h.choose_spec

lemma limit_eq (hx : p.Lim f x) : p.limit f = x :=
  p.unique (p.lim_limit ⟨_, hx⟩) hx

end Plate

namespace Result
variable (R : Result D)

@[implicit_reducible] def bare : Bare ν := R.beam.bare M.pos

lemma dir_one (v) (x : R.X A) : R.dir v x 1 = R.beam.R v x := by
  rw [R.dir_apply, dil_one]

lemma dir_stack (v) (I : Slots) (x : I → R.X A) :
    R.dir v (stack I x) = stack I (fun i => R.dir v (x i)) := by
  ext t
  rw [R.dir_apply, ← stack_dil, R.beam.R_stack, Sky.stack_apply]
  simp only [R.dir_apply]

lemma dir_mix (v) (I : Slots) (g : I.GLQ) (x : R.X (F.copy I ▣ A)) :
    R.dir v (mix I g x) = mix I g (R.dir v x) := by
  ext t
  rw [R.dir_apply, ← mix_dil, R.beam.R_mix, Sky.mix_apply, R.dir_apply]

end Result

class SyncAPI : Prop where
  synchronize {P : Type} [Fintype P] [Nonempty P] {ν : P → ℝ} {M : Mesh ν}
    {F : Frame} [Copies F] (D : Persona M F) [∀ ω, Windows (D.W ω)]
    (h : D.Valid) :
    ∃ R : Result D, Windows R.X ∧ ∀ v, Windows (R.Y v)

end OAI.NumberTheory.BSD.C02.Sync
