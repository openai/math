module
public import OAI.NumberTheory.EllipticRank.Apex.Weave.Stencil

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Set
open scoped Pointwise RealInnerProductSpace

variable {S : Scene} {C : Frame S} {U V W : Set C.M}

variable {F : Fleet} {G I : Type} [Fintype I]

variable {J : Stencil C F G} {L : Desk C I G}

/-- Addresses over a point. -/
def over {B : Type} (f : I → B) (b : B) := Finset.univ.filter (f · = b)

@[simp] lemma mem_over {B : Type} {f : I → B} {b i} : i ∈ over f b ↔ f i = b := by simp [over]

/-- Edges as ordered pairs. -/
def pairs (e : I → I → Prop) := Finset.univ.filter (fun p : I × I => e p.1 p.2)
@[simp] lemma mem_pairs {e : I → I → Prop} {p} : p ∈ pairs e ↔ e p.1 p.2 := by simp [pairs]

variable {A : Type*} [CommRing A]

/-- Quadratic readout given by a directed graph. -/
def chord (e : I → I → Prop) (x : I → A) :=
  ∑ p ∈ pairs e, x p.1 * x p.2

lemma chord_pull {B : Type} [Fintype B]
    (f : I → B) {e : I → I → Prop} {e' : B → B → Prop}
    (pull : ∀ i j, e i j ↔ e' (f i) (f j))
    {x : I → A} {y : B → A}
    (share : ∀ b, y b = ∑ i ∈ over f b, x i) :
    chord e' y = chord e x := by
  let g (p : I × I) := (f p.1,f p.2)
  have map : ∀ p ∈ pairs e, g p ∈ pairs e' := by simp [g,pull]
  unfold chord
  rw [←Finset.sum_fiberwise_of_maps_to map]
  refine Finset.sum_congr rfl fun ⟨a,b⟩ h => ?_
  have fiber : {p ∈ pairs e | g p = (a,b)} = over f a ×ˢ over f b := by
    ext
    simp [g,pull]
    rintro rfl rfl
    exact mem_pairs.mp h
  rw [fiber,Finset.sum_product,share,share,Finset.sum_mul_sum]

lemma chord_part {e t : I → I → Prop} (incl : ∀ i j, t i j → e i j)
    (x : I → A) :
    chord t x + chord (fun i j => e i j ∧ ¬ t i j) x = chord e x := by
  have d : Disjoint (pairs t) (pairs (fun i j => e i j ∧ ¬t i j)) := by
    simp [Finset.disjoint_left]
    exact fun _ _ h _ => h
  rw [chord,chord,chord,←Finset.sum_union d]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_union,mem_pairs]
  specialize incl p.1 p.2
  tauto

lemma over_sigma {B : I → Type} [∀ i, Fintype (B i)] (i : I) (x : Sigma B → A) :
    ∑ s ∈ over Sigma.fst i, x s = ∑ b, x ⟨i,b⟩ := by
  symm
  refine Finset.sum_bij (fun b _ => ⟨i,b⟩) (fun _ _ => by simp) (by simp) ?_ (fun _ _ => rfl)
  rintro ⟨i,b⟩ h
  obtain rfl := mem_over.mp h
  exact ⟨b,Finset.mem_univ _,rfl⟩

end OAI.NumberTheory.EllipticRank.Apex
