module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Snip


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

namespace BinaryCut

variable (c : BinaryCut ι G)

lemma mem_replace {x} (hx : x ∈ c.parent.mask) (w : G → Window) :
    x ∈ (c.parent.setWind c.i w).mask ↔
      x.a c.i + Real.exp (x.t c.parent.root - x.t c.i) * x.a c.parent.root <
        w (x.g c.i * (x.g c.parent.root)⁻¹) (x.t c.i - x.t c.parent.root) := by
  constructor
  · intro h
    simpa using h.2 _ c.leaf
  · refine fun k => ⟨hx.1, ?_⟩
    intro j hj
    obtain rfl|n := eq_or_ne j c.i
    · simpa
    · rw [Aster.setWind_wind_of_ne _ n]
      exact hx.2 j hj

lemma meet_le {B} (l : c.left ≤ B) (r : c.right ≤ B) : c.meet ≤ B := by
  refine ⟨l.1, ?_⟩
  intro x hx
  have h := c.toLeft.2 (l.2 hx)
  apply (c.mem_replace h _).mpr
  rw [c.lo]
  exact lt_min ((c.mem_replace h _).mp (l.2 hx)) ((c.mem_replace h _).mp (r.2 hx))


lemma Uniform.split {c : BinaryCut ι G} (h : c.Uniform) (b : Base ι G) :
    ∃ d > (0:ℝ), ∀ B, c.parent ≤ B → b.Short d B → c.left ≤ B ∨ c.right ≤ B := by
  obtain ⟨d,pos,k⟩ := h
  refine ⟨d/2, half_pos pos, ?_⟩
  intro B l s
  have fine := Aster.fine (half_pos pos) s.2
  rw [show 2*(d/2) = d by ring] at fine
  by_contra! hn
  obtain ⟨x,hx,nx⟩ := Set.not_subset.mp
    (show ¬ (B.mask ⊆ c.left.mask) from fun a => hn.1 ⟨l.1,a⟩)
  obtain ⟨y,hy,ny⟩ := Set.not_subset.mp
    (show ¬ (B.mask ⊆ c.right.mask) from fun a => hn.2 ⟨l.1,a⟩)
  rw [left, c.mem_replace (l.2 hx)] at nx
  rw [right, c.mem_replace (l.2 hy)] at ny
  have xl := lt_of_le_of_lt (not_lt.mp nx) ((l.2 hx).2 _ c.leaf)
  have yl := lt_of_le_of_lt (not_lt.mp ny) ((l.2 hy).2 _ c.leaf)
  rw [c.hi, lt_max_iff] at xl yl
  exact (fine x hx y hy _ (l.1 c.leaf.1) _ (l.1 c.parent.root_mem)).not_ge
    (k _ _ _ _ (xl.resolve_left (lt_irrefl _)) (yl.resolve_right (lt_irrefl _)))

end BinaryCut


variable {X : Subtype p ⥤ C} {T : C}

lemma Subdivision.trim_ext (hx : Subdivision X) (hp : Habitat b p)
    {d : ℝ} (pos : 0 < d) {A} {f g : T ⟶ X.obj A}
    (k : ∀ B : Subtype p, ∀ t : Trim A.val B.val, b.Short d B.val →
      f ≫ X.map (homOfLE (t.le : A ≤ B)) = g ≫ X.map (homOfLE (t.le : A ≤ B))) :
    f = g := by
  suffices ∀ B : Subtype p, ∀ t : Trim A.val B.val,
      f ≫ X.map (homOfLE (t.le : A ≤ B)) = g ≫ X.map (homOfLE (t.le : A ≤ B)) from
    by simpa using this A (.refl _)
  refine hp.uniform pos _ (fun B s t => k B t s) ?_
  intro c h _ l r _ t
  refine (hx.pullback c h).hom_ext ?_ ?_ <;>
    simp only [arrow, Category.assoc, ← Functor.map_comp]
  · exact l (t.trans c.trimLeft)
  · exact r (t.trans c.trimRight)

namespace Saturate

variable {S R : Subtype p → Prop}
variable (hp : Habitat b p) (h : Thick b S R) (hx : Subdivision X)
variable (x : Section X R T)

/-- A value with the right projections. -/
def Good {A} (f : T ⟶ X.obj A) :=
  ∀ (B) (r : R B) (p : A ⟶ B), f ≫ X.map p = x.proj B r

lemma Good.post {A B} {f : T ⟶ X.obj A} (hf : Good x f) (p : A ⟶ B) :
    Good x (f ≫ X.map p) := by
  intro C r q
  rw [Category.assoc, ← X.map_comp]
  exact hf C r _

include hp h hx

lemma uniq {A} (s : S A) {f g : T ⟶ X.obj A}
    (hf : Good x f) (hg : Good x g) : f = g := by
  obtain ⟨d,pos,k⟩ := h.short A s
  exact hx.trim_ext hp pos (fun B t a =>
    (hf B (k B t a) _).trans (hg B (k B t a) _).symm)

lemma descend (c : BinaryCut ι G) (k : c.Within p) (u : c.Uniform)
    (f : T ⟶ X.obj ⟨_,k.parent⟩)
    (l : Good x (f ≫ arrow X c.toLeft k.parent k.left))
    (r : Good x (f ≫ arrow X c.toRight k.parent k.right)) :
    Good x f := by
  obtain ⟨d,pos,cut⟩ := u.split b
  intro B a g
  obtain ⟨e,q,h'⟩ := h.short B (h.sub _ a)
  refine hx.trim_ext hp (lt_min pos q) ?_
  intro C t s
  have a' := h' C t (b.short_le (min_le_right _ _) _ s)
  rw [x.w _ _ a', Category.assoc, ← X.map_comp]
  obtain i|i := cut _ ((leOfHom g).trans t.le) (b.short_le (min_le_left _ _) _ s)
  · have y := l C a' (homOfLE i)
    rw [arrow, Category.assoc, ← X.map_comp] at y
    exact y
  · have y := r C a' (homOfLE i)
    rw [arrow, Category.assoc, ← X.map_comp] at y
    exact y

lemma exist (A) (s : S A) : ∃ f : T ⟶ X.obj A, Good x f := by
  obtain ⟨d,pos,w⟩ := h.short A s
  refine hp.uniform pos
    (fun B => Trim A.val B.val → ∃ f : T ⟶ X.obj B, Good x f)
    (fun B k t => ⟨x.proj B (w B t k), fun _ _ g => x.w g ..⟩)
    ?_ A (.refl _)
  intro c k u L R _ t
  obtain ⟨l,hl⟩ := L (t.trans c.trimLeft)
  obtain ⟨r,hr⟩ := R (t.trans c.trimRight)
  obtain ⟨f,fl,fr⟩ := (hx.pullback c k).exists_lift l r
    (uniq hp h hx x (h.trim s (t.trans c.trimMeet))
      (Good.post x hl _) (Good.post x hr _))
  exact ⟨f,descend hp h hx x c k u f (fl.symm ▸ hl) (fr.symm ▸ hr)⟩

end Saturate

namespace Proof

open Saturate

lemma bijective (hp : Habitat b p) {S R} (h : Thick b S R)
    (hx : Subdivision X) (T) :
    Function.Bijective (fun f : Section X S T => f.shrink h.sub) := by
  constructor
  · intro f g e
    beta_reduce at e
    ext A s
    exact uniq hp h hx (f.shrink h.sub) s (fun _ _ l => f.w l ..)
      (by rw [e]; exact fun _ _ l => g.w l ..)
  · intro x
    choose f k using exist hp h hx x
    refine ⟨⟨f, fun _ a b => uniq hp h hx x b (Good.post x (k _ a) _) (k _ b)⟩, ?_⟩
    ext A r
    change f A (h.sub _ r) = _
    simpa using k A (h.sub _ r) A r (𝟙 _)

variable {ℓ : ℝ} (h : Span b p q ℓ)

omit [Group G] in
lemma span_induction (P : Subtype q → Prop)
    (start : ∀ A, P (widen h.incl A))
    (cut : ∀ (c : BinaryCut ι G) (k : c.Within q),
      P ⟨_,k.left⟩ → P ⟨_,k.right⟩ → P ⟨_,k.meet⟩ → P ⟨_,k.parent⟩) :
    ∀ A, P A :=
  h.large.uniform h.pos P
    (fun A s => start ⟨_,h.cover A.property s⟩)
    (fun c k _ => cut c k)

lemma span_arrows (R : Subtype q → Subtype q → Prop)
    (start : ∀ A B, A ≤ B → R (widen h.incl A) (widen h.incl B))
    (pre : ∀ A M B, A ≤ M → A.val.root = M.val.root → M ≤ B → R M B → R A B)
    (cut : ∀ A (c : BinaryCut ι G) (k : c.Within q),
      A ≤ ⟨_,k.parent⟩ → R A ⟨_,k.left⟩ → R A ⟨_,k.right⟩ → R A ⟨_,k.parent⟩) :
    ∀ A B, A ≤ B → R A B := by
  -- Subdivide source first; at each step subdivide the receiver
  -- sufficiently to factor through one child of that source.
  have step (A) {d : ℝ} (pos : 0 < d)
      (r : ∀ B, b.Short d B.val → A ≤ B → R A B) :
      ∀ B, A ≤ B → R A B :=
    h.large.uniform pos _ r (fun c k _ l g _ f =>
      cut A c k f (l (f.trans c.toLeft)) (g (f.trans c.toRight)))
  refine h.large.uniform h.pos _ (fun A s => step A h.pos (fun B t =>
    start ⟨_, h.cover A.property s⟩ ⟨_, h.cover B.property t⟩)) ?_
  intro c k u l r _
  obtain ⟨d,pos,g⟩ := u.split b
  refine step _ pos ?_
  intro B s f
  obtain j|j := g _ f s
  · exact pre _ ⟨_,k.left⟩ _ c.toLeft rfl j (l B j)
  · exact pre _ ⟨_,k.right⟩ _ c.toRight rfl j (r B j)

end Proof

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
