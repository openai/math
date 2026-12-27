module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Padding

/-!
# Routes

A family of expressions has bounded route if it satisfies requisite
syntactic controls uniformly, including controls on individual edges.
The step labels themselves are not costed here; the intended Pond
labels are a pruned family known to be affordable (see Sails).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pond

open Slice P3.Stars _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {I J ι : Type} [DecidableEq ι]
    {p : I → Aster ι Unit → Prop} {N : I → Type}
    {W : ∀ i, N i → Window}
    {a b c : ∀ i, Test (p i)}

/-- Uniform control on all edges used. -/
def Traffic (u v : I → ℝ) (g : ∀ i, Expr (Step (p i) (W i)) (a i) (b i)) : Prop :=
  ∀ (J : Type) (t : J → I) {x y : ∀ j, Test (p (t j))}
    (e : ∀ j, Step (p (t j)) (W (t j)) (x j) (y j)),
    (∀ j, (g (t j)).Uses (e j)) →
      Test.Control (u ∘ t) (v ∘ t) x ∧ Test.Control (u ∘ t) (v ∘ t) y ∧
        ∀ j, (e j).Simple

/-- Bounded route over delay interval [d,D]. -/
structure Route (u v d D : I → ℝ)
    (g : ∀ i, Expr (Step (p i) (W i)) (a i) (b i)) : Prop where
  source : Test.Control u v a
  target : Test.Control u v b
  edge : Traffic u v g
  low : Poly u d
  high : Poly u D
  le : ∀ i, d i ≤ D i
  bounds : ∃ (l : I → ℕ) (cost : I → ℝ),
    Poly u (fun i => l i) ∧ Lin v cost ∧
      ∀ i, (g i).Bounds Step.lo Step.upper (l i) (cost i) (d i) (D i)

variable {u v d D d' D' : I → ℝ}
    {g : ∀ i, Expr (Step (p i) (W i)) (a i) (b i)}

lemma Route.reindex (h : Route u v d D g) (t : J → I) :
    Route (u ∘ t) (v ∘ t) (d ∘ t) (D ∘ t) (fun j => g (t j)) where
  source := h.source.comp t
  target := h.target.comp t
  edge _ s := h.edge _ (t ∘ s)
  low := h.low.comp t
  high := h.high.comp t
  le _ := h.le _
  bounds := by
    obtain ⟨l,cost,hl,hc,hg⟩ := h.bounds
    exact ⟨l ∘ t,cost ∘ t,hl.comp t,hc.comp t,fun _ => hg _⟩

lemma Route.widen (h : Route u v d D g)
    (hl : Poly u d') (hh : Poly u D')
    (hd : ∀ i, d' i ≤ d i) (hD : ∀ i, D i ≤ D' i) :
    Route u v d' D' g :=
  { h with
    low := hl
    high := hh
    le i := (hd i).trans ((h.le i).trans (hD i))
    bounds := by
      obtain ⟨_,_,hn,hc,hg⟩ := h.bounds
      exact ⟨_,_,hn,hc,fun i => (hg i).weaken le_rfl le_rfl (hd i) (hD i)⟩ }

lemma Route.neg (h : Route u v d D g) : Route u v d D (fun i => (g i).neg) :=
  { h with
    edge := fun _ t _ _ e he => h.edge _ t e fun j => Expr.uses_neg.mp (he j)
    bounds := by
      obtain ⟨_,_,hn,hc,hg⟩ := h.bounds
      exact ⟨_,_,hn,hc,fun i => (hg i).neg⟩ }

omit [DecidableEq ι] in
private lemma splitControl (q : I → Prop)
    (h : Test.Control (u ∘ Subtype.val) (v ∘ Subtype.val) (fun i : {i // q i} => a i))
    (k : Test.Control (u ∘ Subtype.val) (v ∘ Subtype.val) (fun i : {i // ¬q i} => a i)) :
    Test.Control u v a where
  card := by
    obtain ⟨P,hP⟩ := h.card
    obtain ⟨Q,hQ⟩ := k.card
    refine ⟨P+Q, fun i => ?_⟩
    by_cases hi : q i
    · exact (hP ⟨i,hi⟩).trans (le_add_of_nonneg_right (Q.nonneg _))
    · exact (hQ ⟨i,hi⟩).trans (le_add_of_nonneg_left (P.nonneg _))
  edges :=
    .split (fun z => q z.1)
      (h.edges.comp fun z : {z : I × ι // q z.1} => (⟨z.1.1,z.2⟩,z.1.2))
      (k.edges.comp fun z : {z : I × ι // ¬q z.1} => (⟨z.1.1,z.2⟩,z.1.2))

lemma Route.comp (h : Route u v d D g)
    {g' : ∀ i, Expr (Step (p i) (W i)) (b i) (c i)}
    (h' : Route u v d' D' g') :
    Route u v (fun i => d i + d' i) (fun i => D i + D' i) (fun i => (g i).comp (g' i)) where
  source := h.source
  target := h'.target
  edge := by
    intro J t x y e he
    let q j := (g (t j)).Uses (e j)
    obtain ⟨a₁,b₁,s₁⟩ := h.edge _ (fun j : {j // q j} => t j) (fun j => e j) (·.2)
    obtain ⟨a₂,b₂,s₂⟩ := h'.edge _ (fun j : {j // ¬q j} => t j) (fun j => e j)
      (fun j => (Expr.uses_comp (he j)).resolve_left j.property)
    refine ⟨splitControl q a₁ a₂, splitControl q b₁ b₂, fun j => ?_⟩
    by_cases hj : q j
    · exact s₁ ⟨j,hj⟩
    · exact s₂ ⟨j,hj⟩
  low := h.low.add h'.low
  high := h.high.add h'.high
  le i := add_le_add (h.le i) (h'.le i)
  bounds := by
    obtain ⟨l,_,hl,hc,hg⟩ := h.bounds
    obtain ⟨l',_,hl',hc',hg'⟩ := h'.bounds
    exact ⟨fun i => l i + l' i, _, by simpa using hl.add hl', hc.add hc',
      fun i => (hg i).comp (hg' i)⟩

lemma Traffic.of_paths
    (simple : ∀ i, (g i).All (fun w => w.All Step.Simple))
    (good : ∀ i, Test (p i) → Prop)
    (paths : ∀ i, (g i).All (fun w => w.On (good i)))
    (ctrl : ∀ {J : Type} (t : J → I) {x : ∀ j, Test (p (t j))},
      (∀ j, good (t j) (x j)) → Test.Control (u ∘ t) (v ∘ t) x) :
    Traffic u v g := by
  intro J t x y e h
  choose w hw he using h
  have hxy (j) := (paths _ _ (hw j)).edge (he j)
  exact ⟨ctrl t (fun j => (hxy j).1),ctrl t (fun j => (hxy j).2),
    fun j => (simple _ _ (hw j)).edge (he j)⟩

lemma Route.single (hv : Poly u v)
    (e : ∀ i, Step (p i) (W i) (a i) (b i))
    (ha : Test.Control u v a) (hb : Test.Control u v b)
    (hs : ∀ i, (e i).Simple) :
    Route u v (fun i => (e i).lo) (fun i => (e i).upper) (fun i => Expr.single (e i)) where
  source := ha
  target := hb
  edge := by
    classical
    refine Traffic.of_paths ?_ (fun i x => x = a i ∨ x = b i) ?_ ?_
    · simpa
    · simp
    · intro J t x hx
      refine ((ha.comp t).ite (hb.comp t) (fun j => x j = a (t j))).congr fun j => ?_
      split
      · exact Eq.symm ‹_›
      · exact ((hx j).resolve_left ‹_›).symm
  low := (Step.lin_range e hb).1.poly.mono hv
  high := (Step.lin_upper e hb).poly.mono hv
  le i := (e i).lo_le_upper
  bounds :=
    ⟨fun _ => 1,_,.const ..,
      (Step.lin_range e hb).1.neg.max (.const v 0),fun i => .single (e i)⟩

lemma Route.fixed
    (ha : Test.Control u v a) (hb : Test.Control u v b)
    (hedge : Traffic u v g)
    {l : I → ℕ} (hl : Poly u fun i => l i)
    (card : ∀ i, (g i).card ≤ 2 ^ l i)
    (len : ∀ i, (g i).All fun w => w.length ≤ l i)
    (fixed : ∀ i, (g i).All fun w => w.All (fun {x y} _ => x.center = y.center)) :
    Route u v (fun _ => 0) (fun _ => 0) g where
  source := ha
  target := hb
  edge := hedge
  low := .const ..
  high := .const ..
  le _ := le_rfl
  bounds :=
    ⟨l,_,hl,.const v 0,fun i =>
      ⟨card i,fun z hz =>
        (Pond.fixed_bounds _ (fixed i z hz)).weaken (len i z hz) le_rfl le_rfl le_rfl⟩⟩

section Sum

variable {K : I → Type}

private lemma exists_nat_bound {l : (Σ i, K i) → ℕ}
    (h : Poly (fun z => u z.1) fun z => l z) :
    ∃ m : I → ℕ, Poly u (fun i => m i) ∧ ∀ i j, l ⟨i,j⟩ ≤ m i := by
  obtain ⟨P,hP⟩ := h
  refine ⟨fun i => ⌊P |u i|⌋₊, ⟨P,?_⟩, fun i j => Nat.le_floor ?_⟩
  · intro i; rw [Nat.abs_cast]; exact Nat.floor_le (P.nonneg _)
  · exact (le_abs_self _).trans (hP ⟨i,j⟩)

private lemma exists_real_bound {c : (Σ i, K i) → ℝ}
    (h : Lin (fun z => v z.1) c) :
    ∃ c', Lin v c' ∧ ∀ i j, c ⟨i,j⟩ ≤ c' i := by
  obtain ⟨C,_,hC⟩ := h
  exact ⟨_, ((Lin.const v 1).add (Lin.refl v).abs).const_mul C,
    fun i j => (le_abs_self _).trans (hC ⟨i,j⟩)⟩

lemma Route.sum [∀ i, Fintype (K i)]
    (ha : Test.Control u v a) (hb : Test.Control u v b)
    (hd : Poly u d) (hD : Poly u D) (hdD : ∀ i, d i ≤ D i)
    (hK : Poly u fun i => Fintype.card (K i))
    (g : ∀ i, K i → Expr (Step (p i) (W i)) (a i) (b i))
    (h : Route (fun z : Σ i, K i => u z.1) (fun z => v z.1)
      (fun z => d z.1) (fun z => D z.1) (fun z => g z.1 z.2)) :
    Route u v d D (fun i => ∑ k, g i k) where
  source := ha
  target := hb
  low := hd
  high := hD
  le := hdD
  edge := by
    intro J t x y e he
    have huse (j) : ∃ k, (g (t j) k).Uses (e j) := by
      obtain ⟨z,hz,hz'⟩ := he j
      obtain ⟨k,_,hz⟩ := Multiset.mem_sum.mp hz
      exact ⟨k,z,hz,hz'⟩
    choose k hk using huse
    exact h.edge _ (fun j => ⟨t j,k j⟩) e hk
  bounds := by
    obtain ⟨_,_,hl,hc,hg⟩ := h.bounds
    obtain ⟨m,hm,hm'⟩ := exists_nat_bound hl
    obtain ⟨c,hc,hc'⟩ := exists_real_bound hc
    exact ⟨fun i => Fintype.card (K i) + m i, c, by simpa using hK.add hm, hc,
      fun i => .sum _ (by rw [Finset.card_univ]; exact Nat.lt_two_pow_self.le)
        (fun k _ => (hg ⟨i,k⟩).weaken (hm' i k) (hc' i k) le_rfl le_rfl)⟩

end Sum
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pond
