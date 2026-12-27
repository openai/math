module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Spray

/-!
# Purchasing families of arrows

Convenience wrapper for existential cost statements about raw matrix arrows.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.Log

structure Bid (R : Type*) [Ring R] where
  X : Raw R
  Y : Raw R
  wants : (X ⟶ Y) → Prop

variable {R : Type*} [Ring R]
variable {I J : Type} {L : Plot R} {b : Budget I}

namespace Bid
variable {X Y : Raw R} (S : Subring R) (f : X ⟶ Y)

@[instance_reducible]
def exact : Bid R := ⟨X, Y, fun g => g = f⟩

@[instance_reducible]
def sec : Bid R := ⟨Y, X, fun g => g.over S ∧ g ≫ f = 𝟙 _⟩

@[instance_reducible]
def retraction : Bid R := ⟨Y, X, fun g => g.over S ∧ f ≫ g = 𝟙 _⟩

/-- Pointwise Kronecker merge predicate. -/
def Join (z x y : Bid R) : Prop :=
  ∀ ⦃f g⦄, x.wants f → y.wants g → ∃ h, z.wants h ∧ SplitsKron h f g

end Bid

namespace Plot
/-- Exists family of arrows satisfying the bid and jointly good. -/
def Buy (L : Plot R) (b : Budget I) (t : I → Bid R) : Prop :=
  ∃ f, (∀ i, (t i).wants (f i)) ∧ L.Good b (VP.matrices f)

theorem buy_exact {X Y : I → Raw R} {f : ∀ i, X i ⟶ Y i} :
    L.Buy b (fun i => .exact (f i)) ↔ L.Good b (VP.matrices f) := by
  constructor
  · rintro ⟨g, e, h⟩
    exact (show g = f from funext e) ▸ h
  · exact fun h => ⟨f, fun _ => rfl, h⟩

namespace Buy

variable {t : I → Bid R}

theorem congr (h : L.Buy b t) {t'} (e : ∀ i, t i = t' i) :
    L.Buy b t' :=
  funext e ▸ h

theorem mono (h : L.Buy b t) {b'} (l : b.Le b') :
    L.Buy b' t :=
  let ⟨f, h, g⟩ := h; ⟨f, h, g.mono l⟩

theorem pull (h : L.Buy b t) (r : J → I) :
    L.Buy (b.comp r) (fun j => t (r j)) :=
  let ⟨f, h, g⟩ := h; ⟨fun j => f (r j), fun _ => h _, g.comp r⟩

/-- Finite partition criterion. It suffices to buy on inhabited subplots
where a given finite-range parameter is constant. -/
theorem freeze {α : Type*} (k : I → α) (hf : (Set.range k).Finite)
    (h : ∀ {J : Type} (r : J → I) (x : α), J → (∀ j, k (r j) = x) →
      L.Buy (b.comp r) (fun j => t (r j))) :
    L.Buy b t := by
  have := hf.fintype
  let idx (i) : Set.range k := ⟨k i, i, rfl⟩
  let S (x : Set.range k) : Set I := {i | idx i = x}
  let r x : S x → I := Subtype.val

  have hs (x) : L.Buy (b.comp (r x)) (fun j => t (r x j)) := by
    obtain ⟨i, e⟩ := x.prop
    exact h (r x) x.val ⟨i, Subtype.ext e⟩ (fun j => congrArg Subtype.val j.prop)
  choose f hf gf using hs
  let g i := f (idx i) ⟨i, rfl⟩
  have eq (x) (i) (hi : idx i = x) : g i = f x ⟨i, hi⟩ := by subst x; rfl
  refine ⟨g, fun i => hf (idx i) ⟨i, rfl⟩, Good.cover S (fun i => ⟨_, rfl⟩) ?_⟩
  intro x
  change L.Good _ (VP.matrices (fun j => g (r x j)))
  rw [show (fun j => g (r x j)) = f x from funext (fun j => eq x j.val j.prop)]
  exact gf x

theorem split (P : I → Prop)
    (h : ∀ {J : Type} (r : J → I), J → (∀ j, P (r j)) →
      L.Buy (b.comp r) (fun j => t (r j)))
    (g : ∀ {J : Type} (r : J → I), J → (∀ j, ¬ P (r j)) →
      L.Buy (b.comp r) (fun j => t (r j))) :
    L.Buy b t := by
  refine freeze P (Set.toFinite _) ?_
  intro J r p j hj
  by_cases hp : p
  · exact h r j (fun i => (hj i).mpr hp)
  · exact g r j (fun i => mt (hj i).mp hp)

theorem kron {α : Type} (s : I → Set α) (hs : ∀ i, (s i).Finite)
    (hk : Bound.Poly b.v (fun i => (s i).ncard))
    (t : I → Set α → Bid R)
    (leaf : ∀ {J : Type} (r : J → I) (a : J → Set α),
      (∀ j, (s (r j) ∩ a j).Subsingleton) →
      L.Buy (b.comp r) (fun j => t (r j) (a j)))
    (join : ∀ i a u, (t i a).Join (t i (a ∩ u)) (t i (a ∩ uᶜ))) :
    L.Buy b (fun i => t i Set.univ) :=
  grow_kron s hs hk _ _ (fun i a => (t i a).wants) leaf (fun i a u _ _ hx => join i a u hx)

end Buy
end Plot

variable {X Y Z X' Y' Z' : Raw R}
variable {f : X ⟶ X'} {g : Y ⟶ Y'} {h : Z ⟶ Z'}
variable {S T S' T' U : Subring R}

theorem SplitsKron.over (e : SplitsKron h f g)
    (hf : f.over U) (hg : g.over U) : h.over U := by
  obtain ⟨r, s, e⟩ := e
  intro i j
  obtain ⟨i, rfl⟩ := r.surjective i
  obtain ⟨j, rfl⟩ := s.surjective j
  rw [e]
  exact U.mul_mem (hf ..) (hg ..)

theorem Bid.Join.exact (e : SplitsKron h f g) :
    (Bid.exact h).Join (.exact f) (.exact g) := by
  change ∀ a b, a = f → b = g → ∃ c, c = h ∧ SplitsKron c a b
  rintro _ _ rfl rfl; exact ⟨_, rfl, e⟩

/-- Joining sections: supports `S`, `T` for sections may overlap, as
long as each crosses the smaller support on the other side. -/
theorem Bid.Join.sec {K : Knot X Y Z} {K' : Knot X' Y' Z'}
    (l : K.Label) (l' : K'.Label) (e : h = K.map K' f g)
    (c : Cross S T' U) (c' : Cross S' T U)
    (hx : X'.over S') (hy : Y.over T') (hg : g.over T') :
    (Bid.sec U h).Join (.sec S f) (.sec T g) := by
  subst h
  change ∀ (a : X' ⟶ X) (b : Y' ⟶ Y),
    (a.over S ∧ a ≫ f = 𝟙 _) → (b.over T ∧ b ≫ g = 𝟙 _) → _
  rintro a b ⟨ha, fa⟩ ⟨hb, fb⟩
  have sp := l'.splits_shared l c' c hx hb ha hy
  refine ⟨K'.map K a b, ⟨sp.over (fun _ _ => c.left (ha ..)) (fun _ _ => c'.right (hb ..)), ?_⟩, sp⟩
  rw [l.tight.map_comp' K' K' c hy ha hg, fa, fb, l'.tight.map_id]

end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
