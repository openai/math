module

public import OAI.Geometry.PlaneColoring.GridAtlas

/-!
# Algebraic face weights

Take the net count of all darts in one pure system having given endpoint tiles.
It balances at a vertex by the oriented triangles; it balances between systems
by pairing each dart with the one at the opposite end of its band. Moreover
pure bands do not contribute, so the support uses only links.
-/

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Atlas
open Set

variable (A : Atlas)

def darts (F : A.Sys) (v w : A.Tile) : Set A.D :=
  {d | A.sys d.1 = F ∧ A.src d = v ∧ A.tgt d = w}

def net (F : A.Sys) (v w : A.Tile) : ℚ :=
  (A.darts F v w).ncard - ((A.darts F w v).ncard : ℚ)

theorem net_anti (F) (v w) : A.net F v w = -A.net F w v := by
  simp [net]

private theorem countFiber {α β : Type} {s : Set α} (hs : s.Finite) (f : α → β)
    (t : β → Set α) (h : ∀ a b, a ∈ t b ↔ a ∈ s ∧ f a = b) :
    Function.HasFiniteSupport (fun b => ((t b).ncard : ℚ)) ∧
    ∑ᶠ b, ((t b).ncard : ℚ) = s.ncard := by
  classical
  let u := hs.toFinset
  have hu a : a ∈ u ↔ a ∈ s := hs.mem_toFinset
  have ht b : (t b).ncard = (u.filter (f · = b)).card := by
    have e : t b = ↑(u.filter (f · = b)) := by ext a; simp [h,hu]
    rw [e, ncard_coe_finset]
  have supp : Function.support (fun b => ((t b).ncard : ℚ)) ⊆ ↑(u.image f) := by
    intro b hb
    have pos : (u.filter (f · = b)).card ≠ 0 := by
      simpa [Function.mem_support, ht] using hb
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero pos)
    exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mp ha⟩
  refine ⟨(u.image f).finite_toSet.subset supp, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ supp, s.ncard_eq_toFinset_card hs]
  simpa [ht,u] using
    Finset.sum_fiberwise_of_maps_to (s := u) (t := u.image f) (g := f)
      (fun _ => Finset.mem_image_of_mem _) (fun _ => (1 : ℚ))

private theorem balance {α β : Type} {s t : Set α} (hs : s.Finite) (ht : t.Finite)
    (p n : β → Set α) (f g : α → β) (eq : s.ncard = t.ncard)
    (hp : ∀ a b, a ∈ p b ↔ a ∈ s ∧ f a = b)
    (hn : ∀ a b, a ∈ n b ↔ a ∈ t ∧ g a = b) :
    ∑ᶠ b, (((p b).ncard : ℚ) - (n b).ncard) = 0 := by
  obtain ⟨hp₁,hp₂⟩ := countFiber hs f p hp
  obtain ⟨hn₁,hn₂⟩ := countFiber ht g n hn
  rw [finsum_sub_distrib hp₁ hn₁, hp₂, hn₂, eq, sub_self]

private theorem back_count {s t : Set A.D}
    (h : ∀ d, A.back d ∈ t ↔ d ∈ s) : s.ncard = t.ncard := by
  refine BijOn.ncard_eq (f := A.back) ⟨fun d => (h d).mpr,
    (Function.LeftInverse.injective A.back_back).injOn, fun d hd => ?_⟩
  exact ⟨_,(h _).mp (by simpa using hd),A.back_back d⟩

theorem net_edge (v w) : ∑ᶠ F, A.net F v w = 0 := by
  let s (v w) := {d | A.src d = v ∧ A.tgt d = w}
  have hf v w : (s v w).Finite := (A.finite_src v).subset (fun _ h => h.1)
  refine balance (hf v w) (hf w v) (fun F => A.darts F v w) (fun F => A.darts F w v)
    (fun d => A.sys d.1) (fun d => A.sys d.1) (A.back_count ?_) (fun _ _ => and_comm)
    (fun _ _ => and_comm)
  intro d
  simp only [s, mem_ofPred, A.src_back, A.tgt_back]
  exact and_comm

theorem net_vertex (F v) : ∑ᶠ w, A.net F v w = 0 := by
  let s := {d : A.D | A.sys d.1 = F ∧ A.src d = v}
  let t := {d : A.D | A.sys d.1 = F ∧ A.tgt d = v}
  have hf := (A.finite_sys F).prod (finite_univ (α := Fin 3))
  have hs : s.Finite := hf.subset (fun _ h => ⟨h.1,trivial⟩)
  have ht : t.Finite := hf.subset (fun _ h => ⟨h.1,trivial⟩)
  have card : t.ncard = s.ncard := by
    let f (d : A.D) : A.D := (d.1, d.2+1)
    let g (d : A.D) : A.D := (d.1, d.2+2)
    have fg d : f (g d) = d :=
      Prod.ext rfl ((by decide : ∀ i : Fin 3, i+2+1 = i) d.2)
    have gf : Function.LeftInverse g f :=
      fun d => Prod.ext rfl ((by decide : ∀ i : Fin 3, i+1+2 = i) d.2)
    refine BijOn.ncard_eq (f := f) ⟨fun _ h => h, gf.injective.injOn,
      fun d hd => ⟨_, ?_, fg d⟩⟩
    show f (g d) ∈ s
    rwa [fg]
  refine balance hs ht (A.darts F v) (fun w => A.darts F w v) A.tgt A.src card.symm
    (fun _ _ => and_assoc.symm) ?_
  exact fun _ _ => ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩, fun h => ⟨h.1.1,h.2,h.1.2⟩⟩

theorem net_support {F v w} (h : A.net F v w ≠ 0) :
    A.Link v w ∧ A.Occurs F v ∧ A.Occurs F w := by
  suffices hex : ∃ d, A.sys d.1 = F ∧ A.Through d ∧
      ((A.src d = v ∧ A.tgt d = w) ∨ (A.src d = w ∧ A.tgt d = v)) by
    obtain ⟨d,rfl,l,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := hex
    · exact ⟨A.through_link l,A.occurs_corner _ _,A.occurs_corner _ _⟩
    · exact ⟨A.link_symm (A.through_link l),A.occurs_corner _ _,A.occurs_corner _ _⟩
  by_contra no
  have card : (A.darts F v w).ncard = (A.darts F w v).ncard := by
    apply A.back_count
    intro d
    constructor
    · rintro ⟨F',hd⟩
      have pure : ¬A.Through (A.back d) := fun l => no ⟨_, F', l, .inr hd⟩
      have eq := A.sys_back _ pure
      rw [A.back_back] at eq
      exact ⟨eq.trans F', by simpa using hd.symm⟩
    · rintro ⟨F',hd⟩
      have pure : ¬A.Through d := fun l => no ⟨_, F', l, .inl hd⟩
      exact ⟨(A.sys_back _ pure).trans F', by simpa using hd.symm⟩
  exact h (by simp [net,card])

/-- In a singleton system the weight along each oriented edge is one. -/
theorem net_single (j) (single : ∀ k, A.sys k = A.sys j → k = j) (i) :
    A.net (A.sys j) (A.corner j i) (A.corner j (i+1)) = 1 := by
  have fwd : A.darts (A.sys j) (A.corner j i) (A.corner j (i+1)) = {(j,i)} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨rfl,rfl,rfl⟩)
    rintro ⟨k,h⟩ ⟨hk,src,_⟩
    obtain rfl : k = j := single _ hk
    have : h = i := A.corner_inj _ (congrArg _ src)
    exact this ▸ rfl
  have rev : A.darts (A.sys j) (A.corner j (i+1)) (A.corner j i) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro ⟨k,h⟩ ⟨hk,src,tgt⟩
    obtain rfl : k = j := single _ hk
    have : h = i+1 := A.corner_inj _ (congrArg _ src)
    subst h
    exact (by decide : ∀ i : Fin 3, i+1+1 ≠ i) i (A.corner_inj _ (congrArg _ tgt))
  simp [net,fwd,rev]

end OAI.Geometry.PlaneColoring.Atlas
