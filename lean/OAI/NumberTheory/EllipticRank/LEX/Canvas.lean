module

public import OAI.NumberTheory.EllipticRank.LEX.Support

/-! Support and charts API. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

open Classical

variable {A B C : Type} {f : E.Ω → A} {g : E.Ω → B}
variable {c d : E.Chart} {p : E.Spot} {a : E.Key} {r : E.Root}
  {s t : Set E.Root} {u v : Set E.Spot} {ι : Type*}

namespace Uses

lemma mono (h : Uses u f) (l : u ⊆ v) : Uses v f :=
  fun _ _ hh ↦ h fun _ hm ↦ hh _ (l hm)

lemma const (x : A) : Uses u (fun _ => x) := fun _ _ _ => rfl

lemma spot (m : p ∈ u) : Uses u p.sym := fun _ _ h => h _ m

lemma root (m : Spot.root r ∈ u) : Uses u r.sym := spot m

lemma pad (m : Spot.key a ∈ u) : Uses u a.pad := spot m

lemma of (h : Uses u f) (k : ∀ x y, f x = f y → g x = g y) : Uses u g :=
  fun x y hh => k x y (h hh)

lemma map (h : Uses u f) (k : A → B) : Uses u (k ∘ f) :=
  h.of fun _ _ e => congrArg k e

lemma map₂ (h : Uses u f) (j : Uses u g) (k : A → B → C) :
    Uses u (fun ω => k (f ω) (g ω)) :=
  fun _ _ hh => congrArg₂ k (h hh) (j hh)

lemma pi {I : Type} {A : I → Type} {f : (i : I) → E.Ω → A i}
    (h : ∀ i, Uses u (f i)) : Uses u (fun ω i => f i ω) :=
  fun _ _ hh => funext fun i => h i hh

lemma inter (h : Uses u f) (j : Uses v f) : Uses (u ∩ v) f := by
  intro x y hh
  let z : E.Ω := fun p => if p ∈ u then x p else y p
  refine (h (y := z) ?_).trans (j ?_)
  · intro p m
    simp [Spot.sym,z,m]
  intro p m
  by_cases hp : p ∈ u
  · simpa [Spot.sym,z,hp] using hh p ⟨hp,m⟩
  · simp [Spot.sym,z,hp]

lemma levels (n) : Uses {p : E.Spot | p.level ≤ n} (Env.levels n) :=
  fun _ _ h => Prod.ext
    (funext fun r => h (.root r) (Nat.zero_le _))
    (funext fun _ => funext fun _ => funext fun _ => h (.key ⟨_,_,_⟩) (Fin.isLt _))

lemma arg (a : E.Key) : Uses {p : E.Spot | p.level ≤ a.n} a.arg :=
  (levels _).map _

lemma level (h : Uses u a.arg) (k : ∀ p ∈ u, p.level ≤ a.n → p ∈ v) :
    Uses v a.arg :=
  (h.inter (arg a)).mono fun p m => k p m.1 m.2

lemma res (h : Uses u a.arg) (m : Spot.key a ∈ u) : Uses u a.res :=
  h.map₂ (pad m) _

end Uses

namespace Chart

lemma emb_at (m : p ∈ c) (x) : p.sym (c.emb x) = x ⟨p,m⟩ :=
  dite_eq_left m

@[simp] lemma read_emb (c : E.Chart) (x) : c.read (c.emb x) = x :=
  funext fun p => emb_at p.2 _

lemma uses_read (c : E.Chart) : Uses c c.read :=
  fun _ _ h => funext fun p => h _ p.2

lemma sound_empty : Sound (∅ : E.Chart) := by simp [Sound]
lemma within_empty : Within ∅ s := by simp [Within]

lemma Sound.union (h : c.Sound) (j : d.Sound) : Sound (c ∪ d) := by
  intro a m
  rcases Finset.mem_union.mp m with l|r
  · exact ⟨(h _ l).1, (h _ l).2.mono (Finset.subset_union_left)⟩
  · exact ⟨(j _ r).1, (j _ r).2.mono (Finset.subset_union_right)⟩

lemma Within.union (h : c.Within s) (j : d.Within s) : Within (c ∪ d) s :=
  fun _ m => (Finset.mem_union.mp m).elim (h _) (j _)

lemma Within.mono (h : c.Within s) (l : s ⊆ t) : c.Within t :=
  fun _ m => l (h _ m)

lemma Within.down (h : d.Within s) (l : c ⊆ d) : c.Within s :=
  fun _ m => h _ (l m)

lemma Sound.inter (h : c.Sound) (j : d.Sound) : Sound (c ∩ d) := by
  intro a m
  obtain ⟨l,r⟩ := Finset.mem_inter.mp m
  exact ⟨(h _ l).1, by rw [Finset.coe_inter]; exact (h _ l).2.inter (j _ r).2⟩

lemma Sound.root_of_nonempty (h : c.Sound) (m : c.Nonempty) :
    ∃ r, Spot.root r ∈ c := by
  obtain ⟨p, mp, hp⟩ := Finset.exists_min_image c Spot.level m
  cases p with
  | root r => exact ⟨r,mp⟩
  | key a =>
    obtain ⟨leg,u⟩ := h a mp
    obtain ⟨x,y,n⟩ := leg.nonconst
    have : Uses ∅ a.arg := u.level fun p pq l => (Nat.not_lt.mpr l (by
      show a.n < p.level
      exact hp _ pq)).elim
    exact (n (this (by simp))).elim

lemma Sound.disjoint (h : c.Sound) (j : d.Sound)
    (hc : c.Within s) (hd : d.Within t) (disj : Disjoint s t) :
    Disjoint c d := by
  refine Finset.disjoint_left.mpr ?_
  intro p m n
  obtain ⟨r,mr⟩ := (h.inter j).root_of_nonempty ⟨p, Finset.mem_inter.mpr ⟨m,n⟩⟩
  exact Set.disjoint_left.mp disj (hc _ (Finset.mem_inter.mp mr).1)
    (hd _ (Finset.mem_inter.mp mr).2)

lemma Sound.sub (h : d.Sound) (sub : c ⊆ d)
    (close : ∀ a, Spot.key a ∈ c → ∀ p ∈ d, p.level ≤ a.n → p ∈ c) :
    c.Sound :=
  fun _ m => ⟨(h _ (sub m)).1, (h _ (sub m)).2.level (close _ m)⟩

lemma Sound.insert_key (h : c.Sound) (leg : a.Legal) (u : Uses c a.arg) :
    Sound (insert (.key a) c) := by
  intro b m
  rcases Finset.mem_insert.mp m with e|l
  · cases e
    exact ⟨leg,u.mono (Finset.subset_insert ..)⟩
  · exact ⟨(h _ l).1, (h _ l).2.mono (Finset.subset_insert ..)⟩

lemma Within.insert_key (h : c.Within s) : Within (insert (.key a) c) s := by
  intro r m
  exact h r (by simpa using m)

/-- Roots-only chart. -/
def roots (s : Finset E.Root) : E.Chart :=
  s.map ⟨Spot.root, fun _ _ e => Spot.root.inj e⟩

@[simp] lemma mem_roots {s : Finset E.Root} : Spot.root r ∈ roots s ↔ r ∈ s := by
  refine ⟨?_, fun h => Finset.mem_map.mpr ⟨r, h, rfl⟩⟩
  intro h
  obtain ⟨r', hr', e⟩ := Finset.mem_map.mp h
  exact Spot.root.inj e ▸ hr'

@[simp] lemma key_notMem_roots {s : Finset E.Root} : Spot.key a ∉ roots s := by
  simp [roots]

lemma sound_roots (s : Finset E.Root) : (roots s).Sound := fun _ m =>
  (key_notMem_roots m).elim

lemma within_roots (s : Finset E.Root) : (roots s).Within s :=
  fun _ m => mem_roots.mp m

end Chart

lemma Uses.emb (h : Uses c f) (x) : f (c.emb (c.read x)) = f x :=
  h fun _ m => c.emb_at m _

lemma Uses.range_emb (h : Uses c f) : Set.range (f ∘ c.emb) = Set.range f :=
  Set.Subset.antisymm (Set.range_comp_subset_range ..)
    (by rintro _ ⟨x,rfl⟩; exact ⟨_,h.emb x⟩)

/-- Sound charts on `s`. -/
def canvas (s : Set E.Root) : Filter E.Chart :=
  Filter.map Subtype.val (atTop (α := {c : E.Chart // c.Sound ∧ c.Within s}))

lemma eventually_canvas :
    ∀ᶠ c : E.Chart in canvas s, c.Sound ∧ c.Within s :=
  eventually_map.mpr (Eventually.of_forall Subtype.property)

lemma Chart.Sound.canvas (h : c.Sound) (w : c.Within s) :
    ∀ᶠ d in Env.canvas s, c ⊆ d :=
  eventually_map.mpr
    (eventually_ge_atTop (⟨c,h,w⟩ : {c : E.Chart // c.Sound ∧ c.Within s}))

instance : (canvas s).NeBot := by
  let C := {c : E.Chart // c.Sound ∧ c.Within s}
  have : Nonempty C := ⟨⟨∅,Chart.sound_empty,Chart.within_empty⟩⟩
  have : IsDirectedOrder C :=
    ⟨fun a b => ⟨⟨a.1 ∪ b.1, a.2.1.union b.2.1, a.2.2.union b.2.2⟩,
      Finset.subset_union_left, Finset.subset_union_right⟩⟩
  change (Filter.map _ (atTop (α := C))).NeBot
  infer_instance

@[simp] lemma canvas_univ : canvas Set.univ = E.charts := by
  have e : (fun c : E.Chart => c.Sound ∧ c.Within Set.univ) = Chart.Sound := by
    ext; simp [Chart.Within]
  unfold canvas charts
  rw [e]

instance : E.charts.NeBot := canvas_univ ▸ (inferInstance : (canvas Set.univ).NeBot)

lemma eventually_sound : ∀ᶠ c : E.Chart in E.charts, c.Sound :=
  eventually_map.mpr (Eventually.of_forall Subtype.property)

lemma Chart.Sound.charts (h : c.Sound) : ∀ᶠ d in E.charts, c ⊆ d :=
  eventually_map.mpr (eventually_ge_atTop (⟨c,h⟩ : {c : E.Chart // c.Sound}))

namespace On

lemma mono (h : On s f) (l : s ⊆ t) : On t f := by
  obtain ⟨c,a,b,h⟩ := h
  exact ⟨c,a,b.mono l,h⟩

lemma iff_canvas : On s f ↔ ∀ᶠ c : E.Chart in canvas s, Uses c f := by
  constructor
  · rintro ⟨c,a,b,h⟩
    exact (a.canvas b).mono fun _ m => h.mono m
  intro h
  obtain ⟨c,⟨a,b⟩,h⟩ := (eventually_canvas.and h).exists
  exact ⟨c,a,b,h⟩

lemma canvas (h : On s f) : ∀ᶠ c : E.Chart in Env.canvas s, Uses c f := iff_canvas.mp h

lemma charts (h : On s f) : ∀ᶠ c : E.Chart in E.charts, Uses c f := by
  rw [← canvas_univ]
  exact (h.mono (Set.subset_univ _)).canvas

lemma const (x : A) : On s (fun _ => x) :=
  iff_canvas.mpr (.of_forall fun _ => .const x)

lemma root (m : r ∈ s) : On s r.sym :=
  ⟨_,Chart.sound_roots {r}, (Chart.within_roots _).mono (by simpa),
    Uses.root (Chart.mem_roots.mpr (by simp))⟩

lemma of (h : On s f) (k : ∀ x y, f x = f y → g x = g y) : On s g :=
  iff_canvas.mpr (h.canvas.mono fun _ t => t.of k)

lemma map (h : On s f) (k : A → B) : On s (k ∘ f) :=
  h.of fun _ _ e => congrArg k e

lemma map₂ (h : On s f) (j : On s g) (k : A → B → C) :
    On s (fun ω => k (f ω) (g ω)) :=
  iff_canvas.mpr ((h.canvas.and j.canvas).mono fun _ x => x.1.map₂ x.2 k)

lemma pi {I : Type} [Finite I] {A : I → Type} {f : (i : I) → E.Ω → A i}
    (h : ∀ i, On s (f i)) : On s (fun ω i => f i ω) :=
  iff_canvas.mpr ((eventually_all.mpr fun i => (h i).canvas).mono fun _ => Uses.pi)

lemma finite_range (h : On s f) : (Set.range f).Finite := by
  obtain ⟨c,_,_,h⟩ := h
  rw [← h.range_emb]
  exact Set.finite_range _

end On

variable {P : Flow.Ports} {T U : Test P E.Ω} {r' : Read P E.Ω} {d : ℝ}

namespace Scoped

lemma mono (h : Scoped u T) (l : u ⊆ v) : Scoped v T :=
  fun _ m => (h _ m).mono l

@[simp] lemma zero : Scoped u (0 : Test P E.Ω) := by simp [Scoped]

@[simp] lemma singleton_iff : Scoped u {r'} ↔ Uses u r'.fn := by simp [Scoped]

@[simp] lemma exact_iff :
    Scoped u (.exact d f : Test P E.Ω) ↔ Uses u f := singleton_iff

@[simp] lemma probe_iff {p : P.Label} {f : E.Ω → P.Val p} :
    Scoped u (.probe d p f) ↔ Uses u f := singleton_iff

@[simp] lemma add_iff : Scoped u (T + U) ↔ Scoped u T ∧ Scoped u U := by
  simp [Scoped, or_imp, forall_and]

lemma add (h : Scoped u T) (k : Scoped u U) : Scoped u (T + U) := add_iff.mpr ⟨h,k⟩

@[simp] lemma sum_iff {i : Finset ι} {T : ι → Test P E.Ω} :
    Scoped u (∑ j ∈ i, T j) ↔ ∀ j ∈ i, Scoped u (T j) := by
  induction i using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => simp [h, ih]

end Scoped

namespace Based

lemma mono (h : Based s T) (l : s ⊆ t) : Based t T :=
  fun _ m => (h _ m).mono l

@[simp] lemma zero : Based s (0 : Test P E.Ω) := by simp [Based]

@[simp] lemma singleton_iff : Based s {r'} ↔ On s r'.fn := by simp [Based]

@[simp] lemma exact_iff :
    Based s (.exact d f : Test P E.Ω) ↔ On s f := singleton_iff

@[simp] lemma probe_iff {p : P.Label} {f : E.Ω → P.Val p} :
    Based s (.probe d p f) ↔ On s f := singleton_iff

@[simp] lemma add_iff : Based s (T + U) ↔ Based s T ∧ Based s U := by
  simp [Based, or_imp, forall_and]

lemma add (h : Based s T) (k : Based s U) : Based s (T + U) := add_iff.mpr ⟨h,k⟩

@[simp] lemma sum_iff {i : Finset ι} {T : ι → Test P E.Ω} :
    Based s (∑ j ∈ i, T j) ↔ ∀ j ∈ i, Based s (T j) := by
  induction i using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => simp [h, ih]

end Based

namespace Scoped

@[simp] lemma retime_iff {k} : Scoped u (T.retime k) ↔ Scoped u T := by
  simp [Scoped, Read.retime]

lemma pull (h : Uses u f) (T : Test P A) : Scoped u (T.pull f) := by
  intro r m
  obtain ⟨_,_,rfl⟩ := Test.mem_pull.mp m
  exact h.map _

end Scoped

namespace Based

@[simp] lemma retime_iff {k} : Based s (T.retime k) ↔ Based s T := by
  simp [Based, Read.retime]

lemma pull (h : On s f) (T : Test P A) : Based s (T.pull f) := by
  intro r m
  obtain ⟨_,_,rfl⟩ := Test.mem_pull.mp m
  exact h.map _

end Based

lemma Scoped.emb (h : Scoped c T) : (T.pull c.emb).pull c.read = T := by
  induction T using Test.induction with
  | zero => simp
  | step r T ih =>
    rw [Scoped.add_iff, Scoped.singleton_iff] at h
    rw [Test.add_pull, Test.add_pull, ih h.2, Test.singleton_pull, Test.singleton_pull]
    have : (r.pull c.emb).pull c.read = r := by
      change (⟨r.depth,r.band,_⟩ : Read P E.Ω) = _
      exact congrArg (fun f => (⟨r.depth,r.band,f⟩ : Read P E.Ω)) (funext h.1.emb)
    rw [this]

lemma Scoped.can (h : Scoped u T) (k : T.Can r') : Uses u r'.fn := by
  induction k with
  | determined f =>
    exact fun _ _ hh => f fun _ _ _ _ m => h _ m hh
  | givenProbe _ m => have a := h _ m; exact a
  | @subProbe d p f g _ _ i j =>
     change Uses _ f at i
     change Uses _ g at j
     exact i.map₂ j (· - ·)

lemma Scoped.down (h : Scoped u T) (l : U ≤ T) : Scoped u U :=
  fun _ m => h.can (l m)

lemma Based.iff_canvas : Based s T ↔ ∀ᶠ c : E.Chart in canvas s, Scoped c T := by
  induction T using Test.induction with
  | zero => simp
  | step r T ih => simp [eventually_and, ih, On.iff_canvas]

lemma Based.canvas (h : Based s T) : ∀ᶠ c : E.Chart in Env.canvas s, Scoped c T :=
  Based.iff_canvas.mp h

lemma Based.charts (h : Based s T) : ∀ᶠ c : E.Chart in E.charts, Scoped c T := by
  rw [← canvas_univ]
  exact (h.mono (Set.subset_univ _)).canvas

lemma Based.down (h : Based s T) (l : U ≤ T) : Based s U :=
  Based.iff_canvas.mpr (h.canvas.mono fun _ j => j.down l)

end Env
end OAI.NumberTheory.EllipticRank.LEX
