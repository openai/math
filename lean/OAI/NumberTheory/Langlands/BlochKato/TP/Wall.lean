module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Mark
public import OAI.NumberTheory.Langlands.ED.Code.Defs

/-!
# Integral wall cut

Definition only uses a triple of unary actions on the coefficient ring.
Changing the budget, band or active-axis assignments of those actions
simply changes the input subset to `Wall.cut`.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP
open ED ED.Torsion

abbrev Bill := DeckMod →₀ ℕ

def Bill.total (b : Bill) : ℕ := b.sum fun _ n => n

structure Wall (R : Type) [CommRing R] [Algebra K0 R] where
  x : Mark R
  y : Mark R
  z : Mark R

namespace Wall

def sumWidth (d : ℚ) : Width (Fin 3) := d • Width.sq 1

def along (s : P → K0) : (Fin 3 → P) → K0 :=
  fun p => s (p 0 + p 1 + p 2)

open ED.Code

variable [Division] [TorsionData] [Phases]

def theta (b : Bill) : P → K0 :=
  b.prod fun i n => thetaBar (-(red_surjective i).choose) ^ n

variable {R : Type} [CommRing R] [Algebra K0 R] (w : Wall R)

def actor (d : Fin 3 → ℚ) : ((Fin 3 → P) → K0) →ₗ[K0] R :=
  w.x.triple w.y w.z (d 0) (d 1) (d 2) ∘ₗ
    LinearMap.pi (fun p => LinearMap.pi (fun q =>
      LinearMap.pi (fun r => LinearMap.proj ![p,q,r])))

omit [Division] [TorsionData] [Phases] in
theorem actor_apply (d : Fin 3 → ℚ) (f g h : P → K0) :
    w.actor d (fun p => f (p 0) * (g (p 1) * h (p 2))) =
      w.x.eval (d 0) f * (w.y.eval (d 1) g * w.z.eval (d 2) h) :=
  Mark.triple_apply ..

omit [Phases] in
theorem actor_one (x : w.x.Regular) (y : w.y.Regular) (z : w.z.Regular) :
    w.actor 0 1 = 1 := by
  change w.actor 0 (fun _ => 1) = 1
  simpa [x.one, y.one, z.one] using w.actor_apply 0 1 1 1

/-- Criteria expressing proportionality on two entries of a sum-point column. -/
def Rel (d : ℚ) (s t : P → K0) (u v : R) : Prop :=
  ∀ a, ∀ c ∈ gamma (Width.diag a - sumWidth d),
    w.actor a (along t * c) * u = w.actor a (along s * c) * v


def cut (B : Set R) (b : Bill) : Set R :=
  {u | u ∈ B ∧ ∀ t ∈ unary b.total, ∃ v ∈ B, w.Rel b.total (theta b) t u v}

theorem cut_subset (B : Set R) (b : Bill) : w.cut B b ⊆ B := fun _ h => h.1

theorem cut_mono {B C : Set R} (h : B ⊆ C) (b : Bill) :
    w.cut B b ⊆ w.cut C b := by
  rintro u ⟨hu,f⟩
  exact ⟨h hu, fun t ht => by
    obtain ⟨v,hv,g⟩ := f t ht
    exact ⟨v,h hv,g⟩⟩

/-- Multiplication by ordinary packets through zero. -/
theorem cut_times {B C : Set R} (p : R) (h : ∀ u ∈ B, u * p ∈ C)
    {b : Bill} {u} (hu : u ∈ w.cut B b) : u * p ∈ w.cut C b := by
  refine ⟨h _ hu.1, fun t ht => ?_⟩
  obtain ⟨v,hv,r⟩ := hu.2 t ht
  exact ⟨v*p,h _ hv,fun a c hc => by rw [← mul_assoc, r a c hc, mul_assoc]⟩


def Clean (B : Set R) : Prop :=
  ∀ {b : Bill} {t : P → K0}, t ∈ unary b.total → ∀ {u v v' : R},
    v ∈ B → v' ∈ B → w.Rel b.total (theta b) t u v → w.Rel b.total (theta b) t u v' →
      v = v'

variable {w}

theorem Clean.subset {B C : Set R} (h : w.Clean C) (e : B ⊆ C) : w.Clean B :=
  fun ht _ _ _ hv hv' => h ht (e hv) (e hv')

theorem Clean.cut_iInter {ι : Type*} [Nonempty ι] (B : ι → Set R) {C : Set R}
    (h : w.Clean C) (e : ∀ i, B i ⊆ C) (b : Bill) :
    w.cut (⋂ i, B i) b = ⋂ i, w.cut (B i) b := by
  refine Set.Subset.antisymm
    (Set.subset_iInter fun i => w.cut_mono (Set.iInter_subset _ i) b) ?_
  intro u hu
  rw [Set.mem_iInter] at hu
  refine ⟨Set.mem_iInter.mpr fun i => (hu i).1, fun t ht => ?_⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨v,hv,r⟩ := (hu i).2 t ht
  refine ⟨v, Set.mem_iInter.mpr fun j => ?_, r⟩
  obtain ⟨v',hv',r'⟩ := (hu j).2 t ht
  rwa [h ht (e _ hv) (e _ hv') r r']


theorem mapsTo_cut (p : R → R)
    (hp : ∀ d (s t : P → K0), s ∈ unary d → t ∈ unary d →
      ∀ u v, w.Rel d s t u v → w.Rel d s t (p u) (p v))
    (theta_mem : ∀ b : Bill, theta b ∈ unary b.total)
    {B C : Set R} (h : Set.MapsTo p B C) (b : Bill) :
    Set.MapsTo p (w.cut B b) (w.cut C b) := by
  rintro u ⟨hu,e⟩
  refine ⟨h hu, fun t ht => ?_⟩
  obtain ⟨v,hv,r⟩ := e t ht
  exact ⟨_,h hv,hp _ _ _ (theta_mem b) ht _ _ r⟩


end Wall

namespace Edges
open ED.Code

def shift4 [Phases] (a : P) (f : P → K0) : P → K0 :=
  fun p => f (p + a) / (phase a p ^ 4)
