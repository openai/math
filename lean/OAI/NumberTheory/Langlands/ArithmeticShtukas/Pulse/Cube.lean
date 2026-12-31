module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import OAI.NumberTheory.Langlands.Digit.ShellAPI
public import OAI.NumberTheory.Langlands.Fr.FramedAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Arena

/-!
# Installation request
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse


open MeasureTheory

open EN Lab ArithmeticIntersections.Meters LatticeModifications Period Real

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {E : GField}
  {A : Lab finiteKit} {s : Scene ι E κ} {z : Watch s.Λ A}

/-- Translation parameters, including dummy coordinates. -/
abbrev Dice (κ : Type) := κ → unitInterval

open Classical in
def roll (J : Finset κ) (r : Dice κ) : κ → ℝ :=
  ∑ a ∈ J, Pi.single a ((r a : unitInterval) : ℝ)

namespace Scene

abbrev Key (ι : Type) [Fintype ι] [DecidableEq ι] (E : GField) :=
  Lines ι E × AddSubgroup (ι → ℚ)

def key (s : Scene ι E κ) : Key ι E := (s.L, s.Λ.rat)

def cube (s : Scene ι E κ) (J : Finset κ) (r : Dice κ) : Scene ι E κ :=
  s.translate (roll J r)

/-- Throughout the cube, any fixed interval is disjoint from all
others on its color. -/
def Free (s : Scene ι E κ) (J : Finset κ) : Prop :=
  ∀ r a b, a ∉ J → a ≠ b → s.S.color a = s.S.color b →
    Disjoint ((s.cube J r).S.band a) ((s.cube J r).S.band b)

end Scene
namespace Arena

variable (D : Arena E)

abbrev price (x : State D.gen A) := (D.W.height x).toENNReal

def row (s : Scene ι E κ) (J : Finset κ) (z : Watch s.Λ A) (r : Dice κ) :=
  D.sit (s.cube J r) z

structure Crew (s : Scene ι E κ) (J : Finset κ) (C : ℝ) : Prop where
  seats (r) : D.Seats (s.cube J r)
  mean {A : Lab finiteKit} {z : Watch s.Λ A} (fed : s.Fed z)
      {b d} (hb : s.Before b) (size : s.Size z d) :
    ∫⁻ r, D.price (D.row s J z r) ≤ ENNReal.ofReal (C * d * exp b)

/-- The stage of the induction with translated coordinates J, for a
fixed key (lines and rational lattice). -/
def Stage (J : Finset κ) (e : Scene.Key ι E) : Prop :=
  ∃ C ≥ 1, ∀ s : Scene ι E κ, s.key = e → s.Free J → D.Crew s J C

def Installed : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (e : Scene.Key ι E),
    D.Stage (κ := κ) Finset.univ e

end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Background APIs, incl path geometry
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse


class Panel : Prop extends Studio, Digit.ShellAPI where
  paths (p : ℕ) [Fact p.Prime] : Fr.API p

attribute [scoped instance] Panel.paths

open EN Lab ArithmeticIntersections.Meters LatticeModifications Period Real

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {E : GField}
  {A : Lab finiteKit} {s : Scene ι E κ} {z : Watch s.Λ A}

/-- Uniform modulus for perturbing sheet endpoints by δ. -/
def edge (κ : Type) [Fintype κ] (w δ : ℝ) :=
  2 * √(w * (Fintype.card κ * (2 * δ)))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Acoustic tokens and Echo estimate

`Almost` is a duration-budget version of "usually".
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse


variable {α : Type}

/-- Budget of the durations of any finite set of exceptions,
counting each site once. Only positive durations considered. -/
def Almost (B : ℝ) (P : α → ℝ → Prop) : Prop :=
  ∀ (s : Finset α) (t : α → ℝ), (∀ j ∈ s, 0 < t j ∧ ¬ P j (t j)) →
    ∑ j ∈ s, t j ≤ B

open EN Lab ArithmeticIntersections.Meters LatticeModifications Period Real

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {E : GField}
  {A : Lab finiteKit} {s : Scene ι E κ} {z : Watch s.Λ A}

/-- A token witnesses activation after adjoining any pad, with debit
at most δ (per unit duration). Purely local. -/
def Scene.Token (s : Scene ι E κ)
    {p : Nat.Primes} {G : Geo finiteKit}
    (P : PlaceTower) (v : AbovePrime E p)
    (M : PhysicalModel p G) (z : Watch s.Λ A) (t δ : ℝ) : Prop :=
  ∃ (B : Lab finiteKit) (w : Watch s.Λ B), ∃ y,
    s.Spoken P v M (z.join w) t y ∧ -entropy (.snd ..) y ≤ δ * t

namespace Arena

abbrev Token (D : Arena E) (s : Scene ι E κ) (j : Post E) :=
  Scene.Token (A := A) s D.P j.2 (D.meter j)

/-- Usually a token, restricted to good posts below a ceiling H. -/
def Echoes (D : Arena E) (s : Scene ι E κ) (z : Watch s.Λ A) (δ H B : ℝ) :=
  Almost B fun j t => s.Good j.2 → Digit.logP j.1.val ≤ H → D.Token s j z t δ

/-- Duration estimate in terms of cube rehearsal cost. Note
the fixed pivot `r`: sufficient for tape on each stationary slice. -/
def Acoustic (D : Arena E) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Lab finiteKit} {s : Scene ι E κ} {z : Watch s.Λ A}, s.Fed z →
    ∀ {δ : ℝ}, 0 < δ → ∀ r : Dice κ,
      ∃ K ≥ 1, ∀ H ≥ (0 : ℝ), ∀ {x J C b},
        1 ≤ C → (s.translate x).Before b → D.Crew (s.translate x) J C →
        D.Echoes ((s.translate x).cube J r) z δ H (K * C * (H+1) * exp b)

end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse


open EN Lab ArithmeticIntersections.Meters LatticeModifications Period Real

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {E : GField}
  {A : Lab finiteKit} {s : Scene ι E κ} {z : Watch s.Λ A}

open Compression

namespace Arena

/-- Some bounded mask has a token here. -/
def Mask (D : Arena E) (s : Scene ι E κ) (j : Post E) (t R δ : ℝ) : Prop :=
  ∃ (A : Lab finiteKit) (z : Watch s.Λ A), z.Bound R ∧ D.Token s j z t δ

/-- Local refinement after archimedean change of coordinates. -/
def Rise (D : Arena E) (l h : Scene ι E κ) (j : Post E) (t : ℝ)
    (L : V ι ≃ₗ[ℝ] V ι) : Prop :=
  l.Good j.2 ∧ h.Good j.2 ∧ ∃ a b,
    l.through D.P j.2 a t ∧ h.through D.P j.2 b t ∧
    Refines (h.env b).dest ((l.env a).dest.push L (.refl _)) t
      (h.digit D.P j.2 (D.meter j) b t) (l.digit D.P j.2 (D.meter j) a t)

/-- Uniform kit of bounds for a scene. -/
structure Kit (D : Arena E) (s : Scene ι E κ) (m C : ℝ) : Prop where
  one : 1 ≤ m
  net : s.Λ.Net m
  feeder : ∃ (A : Lab finiteKit) (z : Watch s.Λ A), s.WideAt z 1 ∧ z.Bound m
  size {A : Lab finiteKit} (z : Watch s.Λ A) (t : ℝ) (ht : 0 ≤ t) :
    z.Bound (exp t) → s.Size z (m+t)
  portal : ∃ j : Post E, s.Good j.2 ∧ ∃ b, s.Screen j.2 b ∧ (s.Λ.atP b).Net m
  price : 1 ≤ C
  crew : D.Crew s Finset.univ C

end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Duration budgets
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open Filter

variable {α : Type} {P Q : α → ℝ → Prop} {B C : ℝ}

namespace Almost

lemma of_all (h : ∀ j t, 0 < t → P j t) : Almost 0 P := by
  intro s t ex
  exact le_of_eq (Finset.sum_eq_zero fun j hj =>
    False.elim ((ex j hj).2 (h _ _ (ex j hj).1)))

lemma mono (h : Almost B P) (le : B ≤ C) : Almost C P :=
  fun s t ex => (h s t ex).trans le

lemma mp (h : Almost B P) (f : ∀ j t, 0 < t → P j t → Q j t) : Almost B Q :=
  fun s t ex => h s t fun j hj => ⟨(ex j hj).1, mt (f j _ (ex j hj).1) (ex j hj).2⟩

lemma nonneg (h : Almost B P) : 0 ≤ B := by
  simpa using h ∅ (fun _ => 0) (by simp)

lemma and (h : Almost B P) (g : Almost C Q) :
    Almost (B+C) fun j t => P j t ∧ Q j t := by
  classical
  intro s t ex
  rw [← Finset.sum_filter_add_sum_filter_not s (fun j => P j (t j)),add_comm]
  refine add_le_add (h _ _ ?_) (g _ _ ?_)
  · intro j hj
    obtain ⟨hj,np⟩ := Finset.mem_filter.mp hj
    exact ⟨(ex j hj).1,np⟩
  · intro j hj
    obtain ⟨hj,p⟩ := Finset.mem_filter.mp hj
    exact ⟨(ex j hj).1,fun q => (ex j hj).2 ⟨p,q⟩⟩

lemma at_site (h : Almost B P) (j : α) {t} (ht : B < t) : P j t := by
  by_contra n
  have h := h {j} (fun _ => t) (by simpa using And.intro (h.nonneg.trans_lt ht) n)
  exact ht.not_ge (by simpa using h)

lemma eventually (h : Almost B P) (j : α) : ∀ᶠ t in atTop, P j t :=
  (eventually_gt_atTop B).mono fun _ => h.at_site j

lemma all_finset {ι : Type} {Q : ι → α → ℝ → Prop} {b : ι → ℝ}
    (W : Finset ι) (h : ∀ i ∈ W, Almost (b i) (Q i)) :
    Almost (∑ i ∈ W, b i) fun j t => ∀ i ∈ W, Q i j t := by
  classical
  induction W using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; apply of_all; simp
  | @insert i W hi ih =>
    rw [Finset.sum_insert hi]
    simpa only [Finset.forall_mem_insert] using
      (h i (Finset.mem_insert_self ..)).and (ih fun _ hw => h _ (Finset.mem_insert_of_mem hw))

lemma via (h : Almost B P) {ι : Type}
    (W : Finset ι) (f : ι → α) (inj : Set.InjOn f W) (t : ι → ℝ)
    (bad : ∀ i ∈ W, 0 < t i ∧ ¬ P (f i) (t i)) :
    ∑ i ∈ W, t i ≤ B := by
  classical
  obtain ⟨u,e⟩ : ∃ u : α → ℝ, ∀ i ∈ W, u (f i) = t i :=
    ⟨_,fun i hi => inj.injective.extend_apply (fun i : W => t i) (fun _ => 0) ⟨i,hi⟩⟩
  have := h (W.image f) u fun j hj => by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    rw [e i hi]
    exact bad i hi
  rwa [Finset.sum_image inj, Finset.sum_congr rfl e] at this

lemma sum_via (h : Almost B P) {ι : Type}
    (W : Finset ι) (f : ι → α) (inj : Set.InjOn f W) (t : ι → ℝ)
    (ht : ∀ i ∈ W, 0 < t i)
    (g : ι → ℝ) (hc : 0 ≤ C)
    (cost : ∀ i ∈ W, g i ≤ t i * C)
    (free : ∀ i ∈ W, P (f i) (t i) → g i ≤ 0) :
    ∑ i ∈ W, g i ≤ B * C := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not W (fun i => P (f i) (t i))]
  refine (add_le_add (d := B*C) ?_ ?_).trans_eq (zero_add _)
  · exact Finset.sum_nonpos fun i hi => free i (Finset.mem_filter.mp hi).1
      (Finset.mem_filter.mp hi).2
  · apply (Finset.sum_le_sum fun _ hi => cost _ (Finset.mem_filter.mp hi).1).trans
    rw [← Finset.sum_mul]
    gcongr
    exact h.via _ f (inj.mono (Finset.filter_subset ..)) t fun i hi =>
      ⟨ht i (Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2⟩
end Almost

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
