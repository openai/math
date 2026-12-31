module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold.Capture

/-!
# Launch conditions: an arithmetic target observed along lags
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold

open CategoryTheory.Langlands

open LatticeModifications Slot FieldSetup Scope.Quake Filter
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}

local notation "T" => Terrain l (fun _ => a)

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]

/-- A year, any word. Center at lag `0`. Use with homogeneous terrains
(all slots carrying the same quake). -/
structure Launch (d : Diary p C) (t : ℤ → T)
    {X : FB C} (x : ℤ → Sb (gen C X)) (dc : ℝ) : Prop where
  sched k : (t k).sched = (t 0).sched
  tag k s : (t k).venue.tag s = (t k).venue.tag 0
  engine : Nonempty (Engine a (fun k => (t k).venue.tag 0) dc)
  target : Matin d x

variable {I : Type}

/-- A campaign, together with supply at this scope. -/
def Launches (D : Vox R p C) (U : UFrame I) (t : I → ℤ → T)
    {X : I → FB C} (x : ∀ i, ℤ → Sb (gen C (X i))) (dc : ℝ) : Prop :=
  ∃ r d, Slot.Supply.{0} r l a ∧ r.admits D d ∧
    ∀ᶠ i in U.f, Launch d (t i) (x i) dc


variable {D : Vox R p C} {U : UFrame I} {t : I → ℤ → Terrain l (fun _ => a)} {dc : ℝ}

lemma Launches.epoch {X : I → FB C} {x : ∀ i, ℤ → Sb (gen C (X i))}
    (h : Launches D U t x dc) (E : U.Epoch) :
    ∀ᶠ i in U.f, Launches D (E.inn i) t x dc := by
  obtain ⟨r,d,su,ad,got⟩ := h
  filter_upwards [E.eventually_iff.mp got] with i hi
  exact ⟨r,d,su,ad,hi⟩

variable {A B : Badges} {ζ ξ : I → Badge → ℕ} {f : Supply.Face} {base : Terrain l (fun _ => a)}

lemma Launches.binary (ord : a.Ordinary)
    {x : ∀ i, ℤ → Sb (gen C
      (D.parcel S (A.withZoom (ζ i)) ⊗ₒ D.parcel S (B.withZoom (ξ i))))}
    (h : Launches D U t x dc)
    (near : Terrain.Climate U f (fun i => t i 0) base)
    (on : Terrain.On U f A ζ) (on' : Terrain.On U f B ξ)
    (n : ℕ) (ε : ℝ) (hp : 0 < ε) :
    ∀ᶠ i in U.f,
      (∀ k, (t i k).sched = (t i 0).sched) ∧
      (∀ k s, (t i k).venue.tag s = (t i k).venue.tag 0) ∧
      Binary D l a (fun k => (t i k).venue.tag 0)
        (lot (t i 0) A (ζ i)) (lot (t i 0) B (ξ i))
        (x i) dc (ε * ((A.withZoom (ζ i)).mass * (B.withZoom (ξ i)).mass)) n := by
  obtain ⟨r,d,su,ad,got⟩ := h
  filter_upwards [got,su.binary U (stable near on) (stable near on') n ε hp] with i hl hb
  refine ⟨hl.sched,hl.tag,?_⟩
  rw [← dose (t i 0), ← dose (t i 0)]
  obtain ⟨eng⟩ := hl.engine
  exact hb ord D d ad (x i) hl.target _ dc eng

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold
