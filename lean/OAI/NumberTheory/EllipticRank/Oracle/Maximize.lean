module
public import OAI.NumberTheory.EllipticRank.Oracle.Base
public import OAI.NumberTheory.RankCircuits.NSA.RSum

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Growth

/-!
## Maximizing rewards

Exact optimization in the residue field, including simultaneous maximization
with internal selectors.
-/

variable {G : Scale} {I J : Obj} {f : I → G.R}

/-- Currying an internal relation. -/
theorem curry_pred {p : J → I → Prop}
    (hp : IsPredicate (fun z : J ×ᵢ I => p (ifst z) (isnd z))) :
    ∃ q : J ⟶ᵢ IPred I, p = fun j i => i ∈ q j := by
  obtain ⟨r,hr⟩ := hp
  refine ⟨★(fun j i => r (j,i)),funext fun j => funext fun i => propext ?_⟩
  have h := hr (ipair j i)
  simp only [ifst_ipair,isnd_ipair] at h
  rw [h]
  standardize; rfl

namespace Oracle
variable {S : Site}

/-- Union of menus over a predicate. -/
@[internal] def pool (m : I ⟶ᵢ Menu) (q : IPred I) : Menu :=
  ★(fun r => ∃ i, q i ∧ m i r)

theorem mem_pool {m : I ⟶ᵢ Menu} {q : IPred I} {r : Read} :
    r ∈ pool m q ↔ ∃ i ∈ q, r ∈ m i := by standardize; rfl

variable {m : I ⟶ᵢ Menu} {q : IPred I}

theorem viable_pool (o : ∀ i, Offers S (m i) (f i))
    (ne : ∃ i, i ∈ q) : Viable S G (pool m q) where
  safe r h :=
    let ⟨i,_,hi⟩ := mem_pool.mp h
    (o i).safe r hi
  upper r h :=
    let ⟨i,_,hi⟩ := mem_pool.mp h
    (o i).viable.upper r hi
  has :=
    let ⟨i,hi⟩ := ne
    let ⟨r,hr,b⟩ := (o i).viable.has
    ⟨r,mem_pool.mpr ⟨i,hi,hr⟩,b⟩

theorem offers_pool (o : ∀ i, Offers S (m i) (f i))
    {x : G.R} (le : ∀ i ∈ q, f i ≤ x) (eq : ∃ i ∈ q, f i = x) :
    Offers S (pool m q) x where
  safe r h :=
    let ⟨i,_,hi⟩ := mem_pool.mp h
    (o i).safe r hi
  le r h :=
    let ⟨i,g,hi⟩ := mem_pool.mp h
    ((o i).le r hi).trans (.of_le (le i g))
  attain := by
    obtain ⟨i,g,rfl⟩ := eq
    obtain ⟨r,h,e⟩ := (o i).attain
    exact ⟨r, mem_pool.mpr ⟨i,g,h⟩, e⟩

end Oracle

open Oracle

/-- Simultaneously maximize on internal fibers of a relation. -/
theorem Reward.maximize [Testable J] (hf : Reward f) (p : J → I → Prop)
    (ne : ∀ j, ∃ i, p j i)
    (hp : IsPredicate (fun z : J ×ᵢ I => p (ifst z) (isnd z)) := by is_internal) :
    ∃ g : J ⟶ᵢ I, ∀ j, p j (g j) ∧ ∀ i, p j i → f i ≤ f (g j) := by
  obtain ⟨q,rfl⟩ := curry_pred hp
  obtain ⟨S,m,o⟩ := hf
  obtain ⟨n,en⟩ : IsInternal (fun j => pool m (q j)) := by is_internal
  obtain ⟨s,hs⟩ := select n (fun j => by
    rw [← en]
    exact viable_pool o (ne j))
  rw [← en] at hs
  have h (j) := mem_pool.mp (hs j).mem
  obtain ⟨g,hg⟩ : ∃ g : J ⟶ᵢ I, ∀ j,
      g j ∈ q j ∧ s (pool m (q j)) ∈ m (g j) := by
    standardize with h
    exact Classical.skolem.mp h
  refine ⟨g,fun j => ⟨(hg j).1,fun i hi => Scale.R.le_iff.mpr ?_⟩⟩
  obtain ⟨r,hr,e⟩ := (o i).attain
  exact (e.symm.le.trans ((hs j).beats r (mem_pool.mpr ⟨i,hi,hr⟩))).trans
    ((o _).le _ (hg j).2)

theorem Reward.exists_maxOn (hf : Reward f) (p : I → Prop)
    (ne : ∃ i, p i)
    (hp : IsPredicate p := by is_internal) :
    ∃ i, p i ∧ ∀ k, p k → f k ≤ f i := by
  obtain ⟨q,hq⟩ := hp
  have : p = fun i => i ∈ q := funext fun i => propext (hq i)
  subst p
  obtain ⟨g,hg⟩ := hf.maximize (fun (_ : fixed Unit) i => i ∈ q) (fun _ => ne)
  exact ⟨_,hg (std ())⟩

theorem Reward.exists_max [Nonempty I] (hf : Reward f) : ∃ i, ∀ k, f k ≤ f i := by
  obtain ⟨i,_,h⟩ := hf.exists_maxOn (fun _ => True) (by simp)
  exact ⟨i,fun k => h k trivial⟩

/-- Arbitrarily many internal tasks for a Global family. -/
theorem Global.maximize (hf : Global f) (p : J → I → Prop)
    (ne : ∀ j, ∃ i, p j i)
    (hp : IsPredicate (fun z : J ×ᵢ I => p (ifst z) (isnd z)) := by is_internal) :
    ∃ g : J ⟶ᵢ I, ∀ j, p j (g j) ∧ ∀ i, p j i → f i ≤ f (g j) := by
  obtain ⟨q,rfl⟩ := curry_pred hp
  obtain ⟨r,hr⟩ := hf
  have b (i : I) : r i ≤ horizonH := by trop only [hr i,G.below]
  have pos : 0 < 1 / horizonH := by trop
  obtain ⟨g,hg⟩ : ∃ g : J ⟶ᵢ I, ∀ j,
      g j ∈ q j ∧ ∀ i ∈ q j, r i ≤ r (g j) + 1/horizonH := by
    standardize with ne b pos
    exact Classical.skolem.mp fun j =>
      approx_exists _ r pos (ne j) ⟨_,fun i _ => b i⟩
  refine ⟨g,fun j => ⟨(hg j).1,fun i hi => Scale.R.le_iff.mpr ?_⟩⟩
  trop only [hr i, hr (g j), (hg j).2 i hi, G.below]

variable {g : J → G.R}

/-- Fiberwise maxima preserve Reward. -/
theorem Reward.of_max (hf : Reward f) (p : J → I → Prop)
    (le : ∀ j i, p j i → f i ≤ g j)
    (eq : ∀ j, ∃ i, p j i ∧ f i = g j)
    (hp : IsPredicate (fun z : J ×ᵢ I => p (ifst z) (isnd z)) := by is_internal) :
    Reward g := by
  obtain ⟨q,rfl⟩ := curry_pred hp
  obtain ⟨S,m,o⟩ := hf
  exact of_menus S (fun j => pool m (q j)) (fun j => offers_pool o (le j) (eq j))

theorem Global.of_max (hf : Global f) (p : J → I → Prop)
    (le : ∀ j i, p j i → f i ≤ g j)
    (eq : ∀ j, ∃ i, p j i ∧ f i = g j)
    (hp : IsPredicate (fun z : J ×ᵢ I => p (ifst z) (isnd z)) := by is_internal) :
    Global g := by
  obtain ⟨s,h⟩ := hf.maximize p (fun j => (eq j).imp (fun _ => And.left)) hp
  refine (hf.pull s).congr fun j => le_antisymm (le j _ (h j).1) ?_
  obtain ⟨i,hi,e⟩ := eq j
  exact e ▸ (h j).2 i hi

end OAI.NumberTheory.RankCircuits.NSA
