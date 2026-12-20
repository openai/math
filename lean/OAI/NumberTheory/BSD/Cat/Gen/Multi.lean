module
public import OAI.NumberTheory.BSD.Cat.Sq
public import OAI.NumberTheory.BSD.Cat.Gen.Unary
public import OAI.NumberTheory.BSD.Cat.Gen.BiDefs

/-!
# Extending multivariate isomorphisms

Two permanence lemmas: cut compatibility and naturality in a
generator variable persist as another variable moves from generators
to arbitrary objects. Applications to binary isos and to associators.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.GenProof
open Stage Stage.Obj

variable {S : AddSeed} {C D E : Stage}

def Dense (M : S.Model C) : Prop := M.Covers ∨ M.Generates

/-- Right exact; exact if not in total mode. -/
structure Safe (m : Prop) (F : AddFun C D) : Prop where
  rex : F.RExact
  more : ¬m → F.Exact

variable {m : Prop}

theorem Safe.comp {F : AddFun C D} {G : AddFun D E}
    (hG : Safe m G) (hF : Safe m F) :
    Safe m (G.comp F) where
  rex :=
    have := hG.rex; have := hF.rex
    inferInstance
  more h :=
    have := hG.more h; have := hF.more h
    inferInstance

theorem Safe.id : Safe m (.id C) :=
  ⟨inferInstance, fun _ => inferInstance⟩

structure Safe₂ (m : Prop) (p : Curry C D E) : Prop where
  left (A : C.Obj) : Safe m (p.left A)
  right (B : D.Obj) : Safe m (p.right B)

namespace Safe₂

variable {p : Curry C D E} {W : Stage}

theorem flip (h : Safe₂ m p) : Safe₂ m p.flip := ⟨h.right, h.left⟩

theorem post (h : Safe₂ m p) {G : AddFun E W} (g : Safe m G) : Safe₂ m (p.post G) :=
  ⟨fun A => g.comp (h.left A), fun B => g.comp (h.right B)⟩

theorem preLeft (h : Safe₂ m p) {F : AddFun W C} (f : Safe m F) : Safe₂ m (p.preLeft F) :=
  ⟨fun _ => h.left _, fun B => (h.right B).comp f⟩

theorem preRight (h : Safe₂ m p) {F : AddFun W D} (f : Safe m F) : Safe₂ m (p.preRight F) :=
  ⟨fun A => (h.left A).comp f, fun _ => h.right _⟩

theorem mkCurry {b : BiAddFun C D E} [b.RExact] (h : ¬m → b.Exact) :
    Safe₂ m b.curry where
  left A := show Safe m (b.left A) from
    ⟨inferInstance, fun t => by have := h t; infer_instance⟩
  right B := show Safe m (b.right B) from
    ⟨inferInstance, fun t => by have := h t; infer_instance⟩

end Safe₂

variable {M : S.Model C}

section
variable {F G : AddFun C D}

def IsNatural (F G : AddFun C D) (e : ∀ A, F.obj A ≅ₒ G.obj A) : Prop :=
  ∀ {A B : C.Obj} (f : A ⟶ₒ B), (e B).hom ∘ₒ F.map f = G.map f ∘ₒ (e A).hom

def IsNatural.hom {e : ∀ A, F.obj A ≅ₒ G.obj A}
    (h : IsNatural F G e) : F.NatTrans G :=
  ⟨fun A => (e A).hom, h⟩

theorem IsNatural.symm {e : ∀ A, F.obj A ≅ₒ G.obj A}
    (h : IsNatural F G e) :
    IsNatural G F (fun A => (e A).symm) :=
  (show F.NatIso G from ⟨e, h⟩).symm.naturality

theorem Dense.lift (d : Dense M) (f : Safe M.Covers F) (g : Safe M.Covers G)
    {e : ∀ X, F.obj (M.obj X) ≅ₒ G.obj (M.obj X)}
    (he : Good M F G e) :
    ∃ t, IsNatural F G t ∧ ∀ X, t (M.obj X) = e X := by
  have := f.rex; have := g.rex
  have hyp : M.Covers ∨ (M.Generates ∧ F.Exact ∧ G.Exact) :=
    or_iff_not_imp_left.mpr fun h => ⟨d.resolve_left h, f.more h, g.more h⟩
  obtain ⟨a, ha⟩ := he.lift hyp
  exact ⟨a.app, a.naturality, ha⟩

private theorem Dense.eq (d : Dense M) (f : Safe M.Covers F) (g : Safe M.Covers G)
    (a b : F.NatTrans G)
    (h : ∀ X, a.app (M.obj X) = b.app (M.obj X))
    (A : C.Obj) :
    a.app A = b.app A := by
  have := f.rex
  rw [natTrans_ext M _ a b h]
  exact or_iff_not_imp_left.mpr fun c => ⟨d.resolve_left c, (g.more c).toLExact⟩

private def zeroTrans (F G : AddFun C D) : F.NatTrans G :=
  ⟨fun _ => 0, fun _ => by simp⟩

private theorem cut_iff (g : Safe m G)
    {B : C.Obj} (u : F.obj B ⟶ₒ G.obj B) (U : B.Cut) :
    u.map (F.cut U) ≤ G.cut U ↔ G.map U.proj ∘ₒ u ∘ₒ F.map U.incl = 0 := by
  have := g.rex
  rw [AddFun.cut, AddFun.cut, (G.map_rexact U.short.rexact).exact.range,
    ← Hom.range_comp, Hom.range_le_ker]

end

namespace Dense

section

variable {p q : Curry C C D}

private theorem keep_cut (d : Dense M) (hp : Safe₂ M.Covers p) (hq : Safe₂ M.Covers q)
    {B : C.Obj} {e : ∀ A, (p.left A).obj B ≅ₒ (q.left A).obj B}
    (he : IsNatural (p.right B) (q.right B) e)
    (U : B.Cut)
    (h : ∀ X, (e (M.obj X)).hom.map ((p.left (M.obj X)).cut U) ≤
      (q.left (M.obj X)).cut U)
    (A : C.Obj) :
    (e A).hom.map ((p.left A).cut U) ≤ (q.left A).cut U :=
  (cut_iff (hq.left _) _ _).mpr <|
    d.eq (hp.right U.sub) (hq.right U.quot)
      ((q.map U.proj).comp (he.hom.comp (p.map U.incl))) (zeroTrans _ _)
      (fun X => (cut_iff (hq.left _) _ _).mp (h X)) A

private theorem keep_eq (d : Dense M) (hp : Safe₂ M.Covers p) (hq : Safe₂ M.Covers q)
    {B B' : C.Obj} {e : ∀ A, (p.left A).obj B ≅ₒ (q.left A).obj B}
    {e' : ∀ A, (p.left A).obj B' ≅ₒ (q.left A).obj B'}
    (he : IsNatural (p.right B) (q.right B) e)
    (he' : IsNatural (p.right B') (q.right B') e')
    (f : B ⟶ₒ B')
    (h : ∀ X, (e' (M.obj X)).hom ∘ₒ (p.left (M.obj X)).map f =
      (q.left (M.obj X)).map f ∘ₒ (e (M.obj X)).hom) (A : C.Obj) :
    (e' A).hom ∘ₒ (p.left A).map f = (q.left A).map f ∘ₒ (e A).hom :=
  d.eq (hp.right B) (hq.right B') (he'.hom.comp (p.map f)) ((q.map f).comp he.hom) h A

theorem keep_good (d : Dense M) (hp : Safe₂ M.Covers p) (hq : Safe₂ M.Covers q)
    (e : ∀ A Y, (p.left A).obj (M.obj Y) ≅ₒ (q.left A).obj (M.obj Y))
    (he : ∀ Y, IsNatural (p.right (M.obj Y)) (q.right (M.obj Y)) (e · Y))
    (h : ∀ X, Good M (p.left (M.obj X)) (q.left (M.obj X)) (e (M.obj X)))
    (A : C.Obj) :
    Good M (p.left A) (q.left A) (e A) where
  natural f := d.keep_eq hp hq (he _) (he _) (M.map f) (fun X => (h X).natural f) A
  respect Y U := d.keep_cut hp hq (he Y) U (fun X => (h X).respect Y U) A
  respect_symm Y U := d.keep_cut hq hp (IsNatural.symm (he Y)) U (fun X => (h X).respect_symm Y U) A

theorem keep_natural (d : Dense M) (hp : Safe₂ M.Covers p) (hq : Safe₂ M.Covers q)
    (e : ∀ A B, (p.left A).obj B ≅ₒ (q.left A).obj B)
    (he : ∀ B, IsNatural (p.right B) (q.right B) (e · B))
    (h : ∀ X, IsNatural (p.left (M.obj X)) (q.left (M.obj X)) (e (M.obj X)))
    (A : C.Obj) :
    IsNatural (p.left A) (q.left A) (e A) :=
  fun f => d.keep_eq hp hq (he _) (he _) f (fun X => h X f) A

theorem lift₂ (d : Dense M) (hp : Safe₂ M.Covers p) (hq : Safe₂ M.Covers q)
    (e : ∀ X Y, (p.left (M.obj X)).obj (M.obj Y) ≅ₒ (q.left (M.obj X)).obj (M.obj Y))
    (h₁ : ∀ Y, Good M (p.right (M.obj Y)) (q.right (M.obj Y)) (e · Y))
    (h₂ : ∀ X, Good M (p.left (M.obj X)) (q.left (M.obj X)) (e X)) :
    ∃ t : ∀ A B, (p.left A).obj B ≅ₒ (q.left A).obj B,
      (∀ B, IsNatural (p.right B) (q.right B) (t · B)) ∧
      (∀ A, IsNatural (p.left A) (q.left A) (t A)) ∧
      ∀ X Y, t (M.obj X) (M.obj Y) = e X Y := by
  choose s ns es using fun Y => d.lift (hp.right _) (hq.right _) (h₁ Y)
  have hv := d.keep_good hp hq (fun A Y => s Y A) ns (fun X => by
    rw [show (fun Y => s Y (M.obj X)) = e X from funext (fun Y => es Y X)]
    exact h₂ X)
  choose t nt et using fun A => d.lift (hp.left A) (hq.left A) (hv A)
  refine ⟨t, ?_, nt, fun X Y => (et _ Y).trans (es Y X)⟩
  exact d.keep_natural hp.flip hq.flip (fun B A => t A B) nt (fun Y => by
    rw [show (fun A => t A (M.obj Y)) = s Y from funext (fun A => et A Y)]
    exact ns Y)

end

end Dense

namespace Assoc

variable (p : BiAddFun C C C)

abbrev l₁ (b c : C.Obj) := (p.right c).comp (p.right b)
abbrev r₁ (b c : C.Obj) := p.right (p.obj b c)
abbrev l₂ (a c : C.Obj) := (p.right c).comp (p.left a)
abbrev r₂ (a c : C.Obj) := (p.left a).comp (p.right c)
abbrev l₃ (a b : C.Obj) := p.left (p.obj a b)
abbrev r₃ (a b : C.Obj) := (p.left a).comp (p.left b)

abbrev Cell (a b c : C.Obj) :=
  p.obj (p.obj a b) c ≅ₒ p.obj a (p.obj b c)

variable {p}

def Natural₃ (e : ∀ a b c, Cell p a b c) : Prop :=
  ∀ {a a' b b' c c' : C.Obj} (f : a ⟶ₒ a') (g : b ⟶ₒ b') (h : c ⟶ₒ c'),
    (e a' b' c').hom ∘ₒ p.map (p.map f g) h =
      p.map f (p.map g h) ∘ₒ (e a b c).hom

private theorem joint (e : ∀ a b c, Cell p a b c)
    (hx : ∀ b c, IsNatural (l₁ p b c) (r₁ p b c) (e · b c))
    (hy : ∀ a c, IsNatural (l₂ p a c) (r₂ p a c) (e a · c))
    (hz : ∀ a b, IsNatural (l₃ p a b) (r₃ p a b) (e a b)) :
    Natural₃ e := by
  intro a a' b b' c c' f g h
  have sx : Sq (e a b c).hom (e a' b c).hom
      (p.map (p.map f b.id) c.id) (p.map f (p.obj b c).id) := ⟨hx b c f⟩
  have sy : Sq (e a' b c).hom (e a' b' c).hom
      (p.map (p.map a'.id g) c.id) (p.map a'.id (p.map g c.id)) := ⟨hy a' c g⟩
  have sz : Sq (e a' b' c).hom (e a' b' c').hom
      (p.map (p.obj a' b').id h) (p.map a'.id (p.map b'.id h)) := ⟨hz a' b' h⟩
  simpa only [← p.map_comp, Hom.comp_id, Hom.id_comp] using ((sx.horiz sy).horiz sz).w

theorem lift (d : Dense M) (hp : Safe₂ M.Covers p.curry)
    (e : ∀ X Y Z, Cell p (M.obj X) (M.obj Y) (M.obj Z))
    (hx : ∀ Y Z, Good M (l₁ p (M.obj Y) (M.obj Z)) (r₁ p (M.obj Y) (M.obj Z)) (e · Y Z))
    (hy : ∀ X Z, Good M (l₂ p (M.obj X) (M.obj Z)) (r₂ p (M.obj X) (M.obj Z)) (e X · Z))
    (hz : ∀ X Y, Good M (l₃ p (M.obj X) (M.obj Y)) (r₃ p (M.obj X) (M.obj Y)) (e X Y)) :
    ∃ t : ∀ a b c, Cell p a b c,
      Natural₃ t ∧ ∀ X Y Z, t (M.obj X) (M.obj Y) (M.obj Z) = e X Y Z := by
  -- Extend in y,z.
  choose s sy sz se using fun X =>
    d.lift₂ (hp.preLeft (hp.left (M.obj X))) (hp.post (hp.left (M.obj X)))
      (e X) (hy X) (hz X)
  -- Safe pairs of slots
  have ly := fun c => hp.post (hp.right c)
  have ry := fun c => hp.preRight (hp.right c)
  have lz := fun b => hp.preLeft (hp.right b)
  have rz := fun b => hp.preRight (hp.left b)
  -- Good in x still.
  have sx₀ (Y Z) :
      Good M (l₁ p (M.obj Y) (M.obj Z)) (r₁ p (M.obj Y) (M.obj Z))
        (s · (M.obj Y) (M.obj Z)) := by
    rw [show (s · (M.obj Y) (M.obj Z)) = (e · Y Z) from funext (fun X => se X Y Z)]
    exact hx Y Z
  have sx₁ (b Z) :
      Good M (l₁ p b (M.obj Z)) (r₁ p b (M.obj Z)) (s · b (M.obj Z)) :=
    d.keep_good (ly (M.obj Z)).flip (ry (M.obj Z)).flip
      (fun b X => s X b (M.obj Z)) (fun X => sy X _) (fun Y => sx₀ Y Z) b
  have sx (b c) : Good M (l₁ p b c) (r₁ p b c) (s · b c) :=
    d.keep_good (lz b).flip (rz b).flip (fun c X => s X b c)
      (fun X => sz X b) (fun Z => sx₁ b Z) c
  -- Extend in x, retain naturality.
  choose t tx ts using fun b c => d.lift ((hp.right c).comp (hp.right b))
    (hp.right (p.obj b c)) (sx b c)
  refine ⟨fun a b c => t b c a, joint _ tx ?_ ?_,
    fun X Y Z => (ts _ _ X).trans (se X Y Z)⟩
  · intro a c
    refine d.keep_natural (ly c) (ry c) (fun a b => t b c a) (fun b => tx b c) ?_ a
    intro X
    rw [show (t · c (M.obj X)) = (s X · c) from funext (fun b => ts b c X)]
    exact sy X c
  · intro a b
    refine d.keep_natural (lz b) (rz b) (fun a c => t b c a) (tx b) ?_ a
    intro X
    rw [show (t b · (M.obj X)) = s X b from funext (fun c => ts b c X)]
    exact sz X b

end Assoc
end OAI.NumberTheory.ShaFiniteness.GenProof
