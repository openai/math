module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Heat


/-!
# Specialize a heat test
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
open Filter LatticeModifications Custodian Epic Mirror
open scoped Ac


open Pillar (Cash)
open scoped Topology

variable {I : Type} {U : UFrame I} {g : I → Gear}
  {X Y Z : Wire g} {S : Type*}
  {L : Shelves g}
  {p : Register U g S X} {q : Register U g S Y} {r : Register U g S Z}
  {a b c : S → ℝ} {f : Pair X Y Z} {δ w : ℝ}

/-- A three-plate test at a single year. -/
structure Test where
  g : Gear
  L : Shelf g.c
  X : g.N
  Y : g.N
  Z : g.N
  f : Mor (X ⊗ₒ Y) Z
  A : g.c.Cut X
  B : g.c.Cut Y
  C : g.c.Cut Z

namespace Test

structure Query (t : Test) where
  F : t.g.N
  T : t.g.c.Cut (t.Y ⊗ₒ F)
  x : Spigot t.Y

variable {t : Test}

instance : Nonempty t.Query := ⟨⟨tUnit _, ⊤, ⟨tUnit _, 0⟩⟩⟩

namespace Query
variable (q : t.Query)

def Ok := Tenant t.L q.F q.T q.x

def debt := gap (t.g.c.wr t.B q.F) q.T

def earn := t.g.c.fee q.x t.A t.f t.C

end Query

abbrev Lower (U : UFrame I) (x : ℝ) (y : I → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, y i ≤ x + ε

/-- Specializing the test at one year through an extra ultrafilter. -/
def Beams (t : Test) (U : UFrame I) (r : I → Test) : Prop :=
  ∀ q : t.Query, q.Ok →
    ∃ a : ∀ i, (r i).Query, (∀ᶠ i in U.f, (a i).Ok) ∧
      Lower U q.debt (fun i => (a i).debt) ∧
      Lower U q.earn (fun i => (a i).earn)

end Test

def Fires (μ ν : Cash U) (t : I → Test) (δ w : ℝ) : Prop :=
  ∀ q : ∀ i, (t i).Query, (∀ᶠ i in U.f, (q i).Ok) →
    ν.max δ (fun i => (q i).debt) → μ.min w (fun i => (q i).earn)

def tests (L : Shelves g) (f : Pair X Y Z)
    (A : Plate g X) (B : Plate g Y) (C : Plate g Z) (i : I) : Test where
  g := g i
  L := L i
  X := X i
  Y := Y i
  Z := Z i
  f := f i
  A := A i
  B := B i
  C := C i

variable {μ ν : Cash U}

lemma heat_iff_fires {A : Plate g X} {B : Plate g Y} {C : Plate g Z} :
    Heat L μ ν f A B C δ w ↔ Fires μ ν (tests L f A B C) δ w := by
  constructor
  · exact fun h q => h (fun i => (q i).F) (fun i => (q i).T) (fun i => (q i).x)
  · exact fun h F T x => h (fun i => ⟨F i,T i,x i⟩)

variable {J : I → Type} {V : ∀ i, UFrame (J i)}
  {μ' ν' : Cash (U.bind V)}

/-- Exact money preservation through an extra filter. -/
def Currency (μ : Cash U) (μ' : Cash (U.bind V)) : Prop :=
  ∀ᶠ j in (U.bind V).f, μ'.unit j = μ.unit j.1

lemma lower_normalize {x a : ℝ} {y b : I → ℝ}
    (h : Test.Lower U x y) (ha : 0 < a) (hb : ∀ᶠ i in U.f, b i = a) :
    Test.Lower U (x/a) (fun i => y i / b i) := by
  intro ε he
  filter_upwards [h (ε*a) (by positivity),hb] with i hi bi
  rw [bi, div_le_iff₀ ha, add_mul, div_mul_cancel₀ _ ha.ne']
  exact hi

lemma Currency.max_forward {f : I → ℝ} {g : (Σ i, J i) → ℝ}
    (cash : Currency μ μ') (h : μ.max δ f)
    (sp : ∀ᶠ i in U.f, Test.Lower (V i) (f i) (fun j => g ⟨i,j⟩)) :
    μ'.max δ g := by
  intro ε he
  apply U.eventually_bind.mpr
  filter_upwards [h (ε/2) (by positivity), U.eventually_bind.mp cash, sp, μ.pos]
    with i hi ci si pos
  filter_upwards [lower_normalize si pos ci (ε/2) (by positivity)] with j hj
  linarith

lemma Currency.min_back {f : I → ℝ} {g : (Σ i, J i) → ℝ}
    (cash : Currency μ μ') (h : μ'.min w g)
    (sp : ∀ᶠ i in U.f, Test.Lower (V i) (f i) (fun j => g ⟨i,j⟩)) :
    μ.min w f := by
  intro ε he
  filter_upwards [U.eventually_bind.mp (h (ε/2) (by positivity)),
    U.eventually_bind.mp cash, sp, μ.pos] with i hi ci si pos
  obtain ⟨j,hj,pj⟩ := (hi.and (lower_normalize si pos ci (ε/2) (by positivity))).exists
  linarith

theorem Fires.ascend {t : I → Test} {t' : (Σ i, J i) → Test}
    (cash : Currency μ μ') (purse : Currency ν ν')
    (sp : ∀ᶠ i in U.f, (t i).Beams (V i) (fun j => t' ⟨i,j⟩))
    (h : Fires μ' ν' t' δ w) :
    Fires μ ν t δ w := by
  intro q ok short
  obtain ⟨a,ha⟩ := pick (P := fun i => ∀ j, (t' ⟨i,j⟩).Query)
    (fun _ _ => Classical.ofNonempty)
    ((sp.and ok).mono fun i hi => hi.1 (q i) hi.2)
  let q' : ∀ i, (t' i).Query := fun i => a i.1 i.2
  have ok' : ∀ᶠ i in (U.bind V).f, (q' i).Ok :=
    U.eventually_bind.mpr (ha.mono fun i hi => hi.1)
  have earn := h q' ok' (purse.max_forward short (ha.mono fun i hi => hi.2.1))
  exact cash.min_back earn (ha.mono fun i hi => hi.2.2)

/-- A scalar pulled back to micro years. -/
def Scalar (U : UFrame I) (V : ∀ i, UFrame (J i)) (f : (Σ i, J i) → ℝ) : Prop :=
  ∀ᶠ i in U.f, ∃ r : ℝ, ∀ᶠ j in (V i).f, f ⟨i,j⟩ = r

/-- Negligible absolutely within each micro step. -/
def Mist (U : UFrame I) (V : ∀ i, UFrame (J i)) (f : (Σ i, J i) → ℝ) : Prop :=
  ∀ᶠ i in U.f, Tendsto (fun j => f ⟨i,j⟩) (V i).f (𝓝 0)

lemma Mist.divide {f d : (Σ i, J i) → ℝ}
    (h : Mist U V f) (p : Scalar U V d) :
    Tendsto (fun j => f j / d j) (U.bind V).f (𝓝 0) := by
  intro s hs
  apply U.eventually_bind.mpr
  filter_upwards [h,p] with i hi pi
  obtain ⟨r,hr⟩ := pi
  have lim : Tendsto (fun j => f ⟨i,j⟩ / d ⟨i,j⟩) (V i).f (𝓝 0) := by
    have base := hi.div_const r
    rw [zero_div] at base
    exact base.congr' (hr.mono fun j hj => by simp [hj])
  exact lim hs

variable {g : (Σ i, J i) → Gear} {X : Wire g}
  {p : Crate (U.bind V) g S X} {A B : Plate g X}

lemma pays_of_mist (h : p.Pays a A)
    (rate : Scalar U V (fun j => (p.stall j).width * (p.stall j).mass))
    (mist : Mist U V (fun j => gap (B j) (A j))) :
    p.Pays a B := by
  intro n ε he
  have half : 0 < ε/2 := by positivity
  filter_upwards [h n _ half, (mist.divide rate).eventually (gt_mem_nhds half)]
    with j hj dj
  have loss : gap (B j) (A j) ≤ ε/2 * ((p.stall j).width * (p.stall j).mass) :=
    ((div_lt_iff₀ (mul_pos (p.stall j).width_pos (p.stall j).mass_pos)).mp dj).le
  intro x hx
  refine (gap_triangle _ (A j) _).trans ?_
  linarith [hj x hx]

lemma full_of_mist (h : p.Full a A)
    (rate : Scalar U V (fun j => (p.stall j).width * (p.stall j).mass))
    (cash : Scalar U V p.cash)
    (mist : Mist U V (fun j => gap (B j) (A j)))
    (mist' : Mist U V (fun j => gap (A j) (B j))) :
    p.Full a B :=
  ⟨pays_of_mist h.pays rate mist,
   fun _ hT => (h.spans _ hT).trans (mist'.divide cash)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
