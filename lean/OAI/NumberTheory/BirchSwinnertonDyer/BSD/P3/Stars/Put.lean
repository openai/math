module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Cubes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Thick

/-!
# Geometry of inserted leaves
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

variable {s : Finset ι} {A : Aster ι G} {w w' : ι → G → Window}

namespace Aster

section
omit [Group G]

lemma leaf_put (dj : Disjoint A.face s) (w : ι → G → Window) {i} (hi : i ∈ s) :
    (A.put w s).Leaf i :=
  ⟨(mem_put ..).mpr (.inr hi), fun e =>
    Finset.disjoint_left.mp dj A.root_mem ((show i = A.root from e) ▸ hi)⟩

lemma put_all {P : ι → (G → Window) → Prop} (h : ∀ i, P i (A.wind i))
    (k : ∀ i ∈ s, P i (w i)) :
    ∀ i, P i ((A.put w s).wind i) := by
  classical
  intro i
  rw [put_wind]
  split
  · exact k _ ‹_›
  · exact h _

lemma put_leaves {P : ι → (G → Window) → Prop}
    (h : ∀ i, A.Leaf i → P i (A.wind i)) (k : ∀ i ∈ s, P i (w i)) :
    ∀ i, (A.put w s).Leaf i → P i ((A.put w s).wind i) := by
  classical
  rintro i ⟨hi,n⟩
  rw [put_wind]
  split
  · exact k _ ‹_›
  · exact h _ ⟨((mem_put ..).mp hi).resolve_right ‹_›,n⟩

lemma put_trim (A : Aster ι G) (h : ∀ i ∈ s, w' i ≤ w i) :
    Trim (A.put w s) (A.put w' s) := by
  classical
  refine ⟨rfl,rfl,fun i _ => ?_⟩
  rw [put_wind,put_wind]
  split
  · exact h _ ‹_›
  · exact le_rfl

end

lemma le_put (dj : Disjoint A.face s) (w : ι → G → Window) : A ≤ A.put w s :=
  A.put_mono w _ (Finset.empty_subset _) dj

open Real

lemma mask_put (dj : Disjoint A.face s) {x : Box ι G} :
    x ∈ (A.put w s).mask ↔ x ∈ A.mask ∧
      ∀ i ∈ s, 0 < x.a i ∧ x.a i + exp (x.t A.root - x.t i) * x.a A.root <
        w i (x.g i * (x.g A.root)⁻¹) (x.t i - x.t A.root) := by
  classical
  constructor
  · intro hx
    refine ⟨(le_put dj w).2 hx,fun i hi => ?_⟩
    have l := leaf_put dj w hi
    have m := hx.2 i l
    rw [put_wind,_root_.ite_eq_left hi] at m
    exact ⟨hx.1 i l.1,m⟩
  · rintro ⟨hx,h⟩
    refine ⟨fun i hi => ((mem_put ..).mp hi).elim (hx.1 i) (fun h' => (h i h').1),?_⟩
    exact put_leaves (P:=fun i u =>
      x.a i + exp (x.t A.root - x.t i) * x.a A.root <
        u (x.g i * (x.g A.root)⁻¹) (x.t i - x.t A.root)) hx.2 (fun i hi => (h i hi).2)

end Aster

omit [Group G]

variable {ℓ : ℝ}

lemma Base.Valid.put (h : b.Valid A) (hs : (↑s : Set ι) ⊆ b.axes)
    (k : ∀ i ∈ s, b.palette.good (w i)) : b.Valid (A.put w s) :=
  ⟨fun _ hi => ((A.mem_put ..).mp hi).elim (fun hi' => h.1 hi') (fun hi' => hs hi'),
   Aster.put_all (P:=fun _ => b.palette.good) h.2 k⟩

lemma Base.Short.put (h : b.Short ℓ A) (hs : (↑s : Set ι) ⊆ b.axes)
    (k : ∀ i ∈ s, b.palette.good (w i)) (j : ∀ i ∈ s, ShortWind ℓ (w i)) :
    b.Short ℓ (A.put w s) :=
  ⟨h.1.put hs k, Aster.put_leaves (P:=fun _ => ShortWind ℓ) h.2 j⟩

lemma Stage.put (hp : Stage b ℓ p) (h : p A) (hs : (↑s : Set ι) ⊆ b.axes)
    (k : ∀ i ∈ s, b.palette.good (w i)) (j : ∀ i ∈ s, ShortWind ℓ (w i)) :
    p (A.put w s) := by
  rcases hp.cases with rfl|⟨_,l,rfl⟩
  · exact h.put hs k
  · exact h.put hs k fun i hi => (j i hi).mono l

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
