module

public import OAI.NumberTheory.Langlands.Fock.Basic

/-!
# A transfer principle for coherence

Color each input with its own name (a token, orthogonal to grading). Compare
objects in one graded tensor with families of objects in another, on sockets
labelled by finite sets of tokens. The comparison takes the form of data on
objects and a logical relation on arrows.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Fock.GrSym

open scoped Ac

variable {ι : Type} {C D : Finset ι → Ac} {μ : GrMul C} {ν : GrMul D}

/-- Just naturality. -/
structure Natural (T : GrSym μ) : Prop where
  assoc_nat : ∀ {a b c ab bc abc} (p : PCut a b ab) (q : PCut ab c abc)
    (r : PCut b c bc) (s : PCut a bc abc)
    {X X' Y Y' Z Z'} (f : Mor X X') (g : Mor Y Y') (h : Mor Z Z'),
    (μ q).map ((μ p).map f g) h ≫ₐ (T.assoc p q r s _ _ _).hom =
    (T.assoc p q r s _ _ _).hom ≫ₐ (μ s).map f ((μ r).map g h)
  braid_nat : ∀ {a b c} (p : PCut a b c) {X X' Y Y'} (f : Mor X X') (g : Mor Y Y'),
    (μ p).map f g ≫ₐ (T.braid p _ _).hom =
    (T.braid p _ _).hom ≫ₐ (μ p.flip).map g f

/-- Coherence test data. -/
structure Test (T : GrSym μ) (S : GrSym ν) (J : Type) where
  tag : ∀ {a}, Finset ℕ → C a → (J → D a) → Type
  mul : ∀ {a b c} (p : PCut a b c) {A B C'} (_ : Cut A B C') {x y X Y},
    tag A x X → tag B y Y →
    tag C' (μ p x y) (fun j => ν p (X j) (Y j))
  Ar : ∀ {a A} {x y : C a} {X Y}, tag A x X → tag A y Y →
    Mor x y → (∀ j, Mor (X j) (Y j)) → Prop

variable {T : GrSym μ} {S : GrSym ν} {J : Type}

structure Test.Valid (r : Test T S J) : Prop where
  ext : ∀ {a A} {x y : C a} {X Y} {i : r.tag A x X} {j : r.tag A y Y} {f g F G},
    r.Ar i j f F → r.Ar i j g G → (∀ k, F k = G k) → f = g
  id : ∀ {a A} {x : C a} {X} (i : r.tag A x X), r.Ar i i (aid x) (fun _ => aid _)
  seq : ∀ {a A} {x y z : C a} {X Y Z} {i : r.tag A x X} {j : r.tag A y Y}
    {k : r.tag A z Z} {f g F G},
    r.Ar i j f F → r.Ar j k g G → r.Ar i k (f ≫ₐ g) (fun l => F l ≫ₐ G l)
  mul : ∀ {a b c} (p : PCut a b c) {A B C'} (q : Cut A B C') {x x' y y' X X' Y Y'}
    {i : r.tag A x X} {i' : r.tag A x' X'} {j : r.tag B y Y} {j' : r.tag B y' Y'}
    {f g F G}, r.Ar i i' f F → r.Ar j j' g G →
    r.Ar (r.mul p q i j) (r.mul p q i' j') ((μ p).map f g)
      (fun l => (ν p).map (F l) (G l))
  braid : ∀ {a b c} (p : PCut a b c) {A B C'} (q : Cut A B C') {x y X Y}
    (i : r.tag A x X) (j : r.tag B y Y),
    r.Ar (r.mul p q i j) (r.mul p.flip q.flip j i)
      (T.braid p x y).hom (fun _ => (S.braid p _ _).hom)
  assoc : ∀ {a b c ab bc abc} (p : PCut a b ab) (q : PCut ab c abc)
    (s : PCut b c bc) (t : PCut a bc abc) {A B C' AB BC ABC}
    (p' : Cut A B AB) (q' : Cut AB C' ABC)
    (s' : Cut B C' BC) (t' : Cut A BC ABC)
    {x y z X Y Z} (i : r.tag A x X) (j : r.tag B y Y) (k : r.tag C' z Z),
    r.Ar (r.mul q q' (r.mul p p' i j) k) (r.mul t t' i (r.mul s s' j k))
      (T.assoc p q s t x y z).hom (fun _ => (S.assoc p q s t _ _ _).hom)

def Tagged (r : Test T S J) (n : ℕ) {a} (x : C a) : Prop :=
  ∃ X, Nonempty (r.tag {n} x X)

private theorem mkCut {A B C : Finset ℕ} (h : Disjoint A B) (e : C = A ∪ B) :
    Cut A B C := e ▸ Cut.union h

private theorem c0_1 : Cut ({0} : Finset ℕ) {1} {0,1} := by
  exact mkCut (by decide) (by decide)

private theorem c0_2 : Cut ({0} : Finset ℕ) {2} {0,2} := by
  exact mkCut (by decide) (by decide)

private theorem c1_2 : Cut ({1} : Finset ℕ) {2} {1,2} := by
  exact mkCut (by decide) (by decide)

private theorem c2_3 : Cut ({2} : Finset ℕ) {3} {2,3} := by
  exact mkCut (by decide) (by decide)

private theorem c01_2 : Cut ({0,1} : Finset ℕ) {2} {0,1,2} := by
  exact mkCut (by decide) (by decide)

private theorem c0_12 : Cut ({0} : Finset ℕ) {1,2} {0,1,2} := by
  exact mkCut (by decide) (by decide)

private theorem c1_02 : Cut ({1} : Finset ℕ) {0,2} {0,1,2} := by
  exact mkCut (by decide) (by decide)

private theorem c12_3 : Cut ({1,2} : Finset ℕ) {3} {1,2,3} := by
  exact mkCut (by decide) (by decide)

private theorem c1_23 : Cut ({1} : Finset ℕ) {2,3} {1,2,3} := by
  exact mkCut (by decide) (by decide)

private theorem c012_3 : Cut ({0,1,2} : Finset ℕ) {3} {0,1,2,3} := by
  exact mkCut (by decide) (by decide)

private theorem c01_23 : Cut ({0,1} : Finset ℕ) {2,3} {0,1,2,3} := by
  exact mkCut (by decide) (by decide)

private theorem c0_123 : Cut ({0} : Finset ℕ) {1,2,3} {0,1,2,3} := by
  exact mkCut (by decide) (by decide)

/-- To prove coherence on `T`, given naturality, it suffices to compare it
with coherent systems. We only ask for a test containing four specified objects
at a time. -/
theorem Natural.transfer (n : Natural T) (co : Coherent S)
    (test : ∀ {a b c d} (w : C a) (x : C b) (y : C c) (z : C d),
      ∃ (J : Type) (r : Test T S J), r.Valid ∧
        Tagged r 0 w ∧ Tagged r 1 x ∧ Tagged r 2 y ∧ Tagged r 3 z) :
    Coherent T where
  assoc_nat := n.assoc_nat
  braid_nat := n.braid_nat
  symmetry p X Y := by
    obtain ⟨_,_,h,⟨_,⟨i⟩⟩,⟨_,⟨j⟩⟩,_⟩ := test X Y Y Y
    exact h.ext
      (h.seq (h.braid p c0_1 i j) (h.braid p.flip c0_1.flip j i))
      (h.id _)
      (fun _ => co.symmetry p _ _)
  hexagon p q r s t u X Y Z := by
    obtain ⟨_,R,h,⟨_,⟨i⟩⟩,⟨_,⟨j⟩⟩,⟨_,⟨k⟩⟩,_⟩ := test X Y Z Z
    exact h.ext
      (h.seq (h.assoc p q r s c0_1 c01_2 c1_2 c0_12 i j k)
        (h.seq (h.braid s c0_12 i (R.mul r c1_2 j k))
          (h.assoc r s.flip t.flip u c1_2 c0_12.flip c0_2.flip c1_02 j k i)))
      (h.seq (h.mul q c01_2 (h.braid p c0_1 i j) (h.id k))
        (h.seq (h.assoc p.flip q t u c0_1.flip c01_2 c0_2 c1_02 j i k)
          (h.mul u c1_02 (h.id j) (h.braid t c0_2 i k))))
      (fun _ => co.hexagon p q r s t u _ _ _)
  pentagon p q r s t u v x y z W X Y Z := by
    obtain ⟨_,R,h,⟨_,⟨i⟩⟩,⟨_,⟨j⟩⟩,⟨_,⟨k⟩⟩,⟨_,⟨l⟩⟩⟩ := test W X Y Z
    exact h.ext
      (h.seq
        (h.mul x c012_3 (h.assoc p s q t c0_1 c01_2 c1_2 c0_12 i j k) (h.id l))
        (h.seq (h.assoc t x u z c0_12 c012_3 c12_3 c0_123 i (R.mul q c1_2 j k) l)
          (h.mul z c0_123 (h.id i) (h.assoc q u r v c1_2 c12_3 c2_3 c1_23 j k l))))
      (h.seq (h.assoc s x r y c01_2 c012_3 c2_3 c01_23 (R.mul p c0_1 i j) k l)
        (h.assoc p y v z c0_1 c01_23 c1_23 c0_123 i j (R.mul r c2_3 k l)))
      (fun _ => co.pentagon p q r s t u v x y z _ _ _ _)

end OAI.NumberTheory.Langlands.Fock.GrSym
