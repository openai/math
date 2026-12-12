module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Layout
public import OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions

/-!
# Layout dictionary checked

We use the leg, support, locality and restriction calculus of the
tensor library throughout.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor Function

variable {S T X Y K : Type} {L : Layout S X} {M : Layout S Y}
  {A B : S → Type} {e : X → ∀ s, A s} {f : Y → ∀ s, B s}

theorem Frame.make (hs : Surjective e)
    (hr : ∀ s x x', L.rel s x x' ↔ e x s = e x' s) : Frame L e :=
  ⟨⟨fun _ _ h => L.separate fun s => (hr s ..).mpr (congrFun h s),hs⟩,hr⟩

namespace Frame

theorem cartesian (A : S → Type) : Frame (cart A) id := by
  refine make surjective_id (fun s x y => ⟨fun h => h s rfl,?_⟩)
  rintro h _ rfl
  exact h

theorem available [Nonempty S] [Finite X] (L : Layout S X) :
    ∃ (A : S → Type) (e : X → ∀ s, A s), (∀ s, Finite (A s)) ∧ Frame L e := by
  cases isEmpty_or_nonempty X
  · refine ⟨fun _ => X, fun x _ => x, fun _ => inferInstance, make ?_ ?_⟩
    · exact fun g => isEmptyElim (g (Classical.arbitrary _))
    · exact fun _ x => isEmptyElim x
  · exact ⟨_, L.legEquiv, fun _ => inferInstance, L.legEquiv.bijective,
      fun s x y => (L.coord_eq_iff s x y).symm⟩

theorem product (he : Frame L e) (hf : Frame M f) :
    Frame (L.prod M) (fun i s => (e i.1 s, f i.2 s)) := by
  apply make
  · intro g
    obtain ⟨x,hx⟩ := he.1.2 fun s => (g s).1
    obtain ⟨y,hy⟩ := hf.1.2 fun s => (g s).2
    exact ⟨(x,y), funext fun s => Prod.ext (congrFun hx s) (congrFun hy s)⟩
  · simp [he.2,hf.2]

theorem pi {I : Type} {X : I → Type} {A : I → S → Type}
    {L : ∀ i, Layout S (X i)} {e : ∀ i, X i → ∀ s, A i s}
    (he : ∀ i, Frame (L i) (e i)) :
    Frame (Layout.pi L) (fun x s i => e i (x i) s) := by
  apply make
  · intro g
    choose x hx using fun i => (he i).1.2 fun s => g s i
    exact ⟨x, funext fun s => funext fun i => congrFun (hx i) s⟩
  · intro s x y
    simp only [Layout.rel_pi, (he _).2, funext_iff]

theorem group (he : Frame L e) (f : S → T) :
    Frame (L.map f) (fun x t (s : {s // f s = t}) => e x s.val) := by
  apply make
  · intro g
    obtain ⟨x,hx⟩ := he.1.2 fun s => g (f s) ⟨s,rfl⟩
    refine ⟨x, funext fun t => funext ?_⟩
    rintro ⟨s,rfl⟩
    exact congrFun hx s
  · simp [he.2, funext_iff]

theorem from_leg (he : Frame L e) (s : S) (v : A s → K) :
    L.At s (fun x => v (e x s)) :=
  fun _ _ h => congrArg _ ((he.2 s ..).mp h)

theorem onto [Nonempty X] (he : Frame L e) (s : S) :
    Surjective (fun x => e x s) := by
  classical
  intro i
  obtain ⟨x,h⟩ := he.1.2 (update (e (Classical.arbitrary X)) s i)
  exact ⟨x, by simp [h]⟩

theorem entry (he : Frame L e) (z : K) (s : S) (P : K → Prop) (hz : P z) (u : X → K) :
    L.At s u ∧ (∀ x, P (u x)) ↔
      ∃ v : A s → K, (∀ i, P (v i)) ∧ ∀ x, u x = v (e x s) := by
  constructor
  · rintro ⟨hu,hp⟩
    cases isEmpty_or_nonempty X
    · exact ⟨fun _ => z, fun _ => hz, fun x => isEmptyElim x⟩
    · choose lift hl using he.onto s
      exact ⟨u ∘ lift, fun _ => hp _, fun x =>
        hu _ _ ((he.2 s ..).mpr (hl _).symm)⟩
  · rintro ⟨v,hp,hv⟩
    rw [funext hv]
    exact ⟨he.from_leg s v, fun _ => hp _⟩

theorem supp [Nonempty X] (he : Frame L e) (s : S) :
    s ∈ L.supp ↔ Nontrivial (A s) := by
  constructor
  · rintro ⟨x,y,h⟩
    rw [he.2] at h
    exact ⟨_,_,h⟩
  · rintro ⟨a,b,h⟩
    obtain ⟨x,rfl⟩ := he.onto s a
    obtain ⟨y,rfl⟩ := he.onto s b
    exact ⟨x,y, fun h' => h ((he.2 s x y).mp h')⟩

theorem relabel [Nonempty X] (he : Frame L e) (hf : Frame M f) (g : X ≃ Y) :
    L.Local M g ↔ ∀ s, ∃ h : A s ≃ B s, ∀ x, h (e x s) = f (g x) s := by
  constructor
  · intro hg s
    have : Nonempty Y := ⟨g (Classical.arbitrary X)⟩
    obtain ⟨h,-,hh⟩ := (he.entry (f (Classical.arbitrary Y) s) s (fun _ => True) trivial
      (fun x => f (g x) s)).mp ⟨(hf.from_leg s id).pull hg, fun _ => trivial⟩
    refine ⟨Equiv.ofBijective h ⟨?_,?_⟩, fun x => (hh x).symm⟩
    · intro a b
      obtain ⟨x,rfl⟩ := he.onto s a
      obtain ⟨y,rfl⟩ := he.onto s b
      change h (e x s) = h (e y s) → e x s = e y s
      rw [← hh,← hh,← hf.2,← he.2,hg.rel_iff g.injective]
      exact id
    · intro a
      obtain ⟨y,rfl⟩ := hf.onto s a
      obtain ⟨x,rfl⟩ := g.surjective y
      exact ⟨_,(hh x).symm⟩
  · intro H s x y hxy
    obtain ⟨h,hh⟩ := H s
    rw [hf.2,← hh,← hh,(he.2 s ..).mp hxy]

end Frame

theorem Factors.pure [Fintype S] [CommMonoid K] (f : Factors K L) :
    L.Pure f.val := Layout.pure_prod (fun s _ => (f.at_leg s).pure)

theorem LegMaps.res [Fintype S] [Fintype X] [CommSemiring K]
    (f : LegMaps K L M) (t : X → K) : L.Res t M (send f t) :=
  Layout.res_kernel t f.pure

theorem pure_factors [Fintype S] [Nonempty S] [CommMonoid K] (L : Layout S X) (t : X → K) :
    L.Pure t ↔ ∃ f : Factors K L, t = f.val := by
  constructor
  · intro h
    obtain ⟨f,hf,h⟩ := h.factor_all
    exact ⟨⟨f,hf⟩,funext h⟩
  · rintro ⟨f,rfl⟩
    exact f.pure

theorem res_legMaps [Fintype S] [Nonempty S] [Fintype X] [CommSemiring K]
    (L : Layout S X) (M : Layout S Y) (t : X → K) (u : Y → K) :
    L.Res t M u ↔ ∃ f : LegMaps K L M, u = send f t := by
  constructor
  · intro h
    obtain ⟨k,hk,h⟩ := (L.res_iff M ..).mp h
    obtain ⟨f,rfl⟩ := (pure_factors _ k).mp hk
    exact ⟨f,funext h⟩
  · rintro ⟨f,rfl⟩
    exact f.res t

theorem layout_on (L : Layout S X) (D : Set S) (hd : D.Nonempty) (h : L.supp ⊆ D) :
    ∃ L' : Layout D X, L = L'.map Subtype.val := by
  classical
  let g : S → D := fun s => if hs : s ∈ D then ⟨s,hs⟩ else ⟨hd.choose, hd.choose_spec⟩
  refine ⟨L.map g,?_⟩
  rw [← Layout.map_comp, L.map_congr (g := id), L.map_id]
  intro s hs
  simp [g, h hs]

/-- Array dictionary, unconditional. -/
theorem arrayLaws : ArrayLaws where
  cartesian := Frame.cartesian
  available := Frame.available
  product := Frame.product
  pi := Frame.pi
  group := Frame.group
  relabel := Frame.relabel
  entry := Frame.entry
  from_leg := Frame.from_leg
  pure := pure_factors
  res := res_legMaps
  supp := Frame.supp
  finite L := L.finite_supp
  onSet := layout_on
  pure_map hf L t := by
    obtain ⟨g,hg⟩ := hf.hasLeftInverse
    refine ⟨fun h => ?_, fun h => h.map _⟩
    simpa only [← Layout.map_comp,hg.id,Layout.map_id] using h.map g
  res_map hf L M t u := by
    obtain ⟨g,hg⟩ := hf.hasLeftInverse
    refine ⟨fun h => ?_, fun h => h.map _⟩
    simpa only [← Layout.map_comp,hg.id,Layout.map_id] using h.map g

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
