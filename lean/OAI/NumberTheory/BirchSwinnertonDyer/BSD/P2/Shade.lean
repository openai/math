module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Push
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CartSq
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlotBasic

/-!
# Shading: the projector associated to a cartesian square and a killing

On an ordered-group diagram F killed by `p+q`, the cartesian square
for the two increases supplies a projector for `p` (`Shade`). Dually,
its complement projects for `q`. This file develops elementary
"support calculus" with such projectors. In particular they are natural
with respect to fee maps, even across different pairs of cuts if there
are appropriate cartesian squares.

The conditions on the projector are positive (equational): they persist
under all additive functors (but detecting by them asks pullbacks again).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open CategoryTheory Limits SharedCat
open scoped Cut

variable {T U C D : Type*}
  [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
  [Category* C] [Category* D]

section
variable [Preadditive C] [Preadditive D]
variable {F G : T ⥤ C} {p q r p' q' : Cut T}
variable {B : C} {d x y : T}

/-- A particular slice of an object (generalized element) is killed by `p`. -/
def Dark (F : T ⥤ C) (p : Cut T) (f : B ⟶ F.obj x) : Prop :=
  f ≫ F.map (stepR x p) = 0

namespace Dark

variable {f g : B ⟶ F.obj x}

@[reassoc] lemma eq (h : Dark F p f) :
    f ≫ F.map (stepR x p) = 0 := h

@[reassoc] lemma eq_of_le (h : Dark F p f)
    (a : x ⟶ y) (le : x + p ≤ y) :
    f ≫ F.map a = 0 := by
  rw [show a = stepR x p ≫ homOfLE le from rfl, Functor.map_comp,
    h.eq_assoc, zero_comp]

lemma mono (h : Dark F p f) (le : p ≤ q) : Dark F q f :=
  h.eq_of_le _ (by gcongr)

lemma of_killed (h : QSlot.Killed F p) (f : B ⟶ F.obj x) : Dark F p f := by
  rw [Dark,h.eq_zero _ le_rfl,comp_zero]

lemma of_zero (h : Dark F 0 f) : f = 0 := by
  simpa using h.eq_of_le (𝟙 _) (by simp)

lemma pre (h : Dark F p f) {A} (a : A ⟶ B) : Dark F p (a ≫ f) := by
  rw [Dark,Category.assoc,h.eq,comp_zero]

lemma post (h : Dark F p f) (a : F ⟶ G) : Dark G p (f ≫ a.app x) := by
  rw [Dark,Category.assoc,← a.naturality,h.eq_assoc,zero_comp]

lemma sat (h : Dark F p f) (a : Sat F G d) (le : x + d ≤ y) :
    Dark G p (f ≫ a.app x y le) := by
  have l : x + p + d ≤ y + p := by rw [add_right_comm]; gcongr
  rw [Dark,Category.assoc,a.post, ← a.pre (stepR x p) l, h.eq_assoc, zero_comp]

lemma rise (h : Dark F p f) (a : x ⟶ y) : Dark F p (f ≫ F.map a) := by
  rw [Dark,Category.assoc, ← F.map_comp]
  exact h.eq_of_le _ (add_le_add_left a.le _)

lemma add (h : Dark F p f) (k : Dark F p g) : Dark F p (f+g) := by
  rw [Dark, Preadditive.add_comp,h.eq,k.eq,add_zero]

lemma sub (h : Dark F p f) (k : Dark F p g) : Dark F p (f-g) := by
  rw [Dark, Preadditive.sub_comp,h.eq,k.eq,sub_zero]

lemma vanishes (h : Dark F p f) (k : Dark F q f) (s : CartSq F p q) : f = 0 :=
  (s x).hom_ext (h.eq.trans (zero_comp ..).symm) (k.eq.trans (zero_comp ..).symm)

lemma clear (h : Dark F (p+q) f) (k : Dark F r f) (s : CartSq F q r) :
    Dark F p f := by
  apply vanishes _ (k.rise _) s
  rw [Dark,Category.assoc, ← F.map_comp]
  exact h.eq_of_le _ (add_assoc ..).ge

lemma map (h : Dark F p f) (K : C ⥤ D) [K.Additive] :
    Dark (F ⋙ K) p (x := x) (K.map f) := by
  change K.map f ≫ K.map _ = 0
  rw [← K.map_comp,h.eq,K.map_zero]

lemma precomp (t : TMap U T) {x : U} {q : Cut U} {f : B ⟶ F.obj (t x)}
    (h : Dark F (t.cut q) f) :
    Dark (t.functor ⋙ F) q (x := x) f :=
  h.eq_of_le (t.functor.map (stepR x q)) (t.add ..).ge

lemma both (h : Dark F (r+p) f) (k : Dark F (r+q) f) (s : CartSq F p q) :
    Dark F r f := by
  apply vanishes _ _ s <;> rw [Dark,Category.assoc, ← F.map_comp]
  · exact h.eq_of_le _ (add_assoc ..).ge
  · exact k.eq_of_le _ (add_assoc ..).ge


lemma of_precomp (t : TMap U T) {x : U} {q : Cut U} {f : B ⟶ F.obj (t x)}
    (h : Dark (t.functor ⋙ F) q (x := x) f) :
    Dark F (t.cut q) f := by
  let a : t x ⟶ t (x+q) := t.functor.map (stepR x q)
  let u : t (x+q) ⟶ t x + t.cut q := homOfLE (t.add x q).le
  have z : f ≫ F.map a = 0 := h
  change f ≫ F.map (a ≫ u) = 0
  rw [F.map_comp, ← Category.assoc, z, zero_comp]

end Dark

/-- Projector identities for the cuts p,q: p kills the image,
q kills the complementary image. -/
structure Shade (p q : Cut T) (e : F ⟶ F) : Prop where
  left (x : T) : Dark F p (e.app x)
  right (x : T) : Dark F q (𝟙 _ - e.app x)

variable {e : F ⟶ F}

namespace Shade

lemma flip (h : Shade p q e) : Shade q p (𝟙 _ - e) := by
  refine ⟨h.right, fun x => ?_⟩
  change Dark F p (𝟙 _ - (𝟙 _ - e.app x))
  rw [sub_sub_cancel]
  exact h.left x

lemma mono (h : Shade p q e) (a : p ≤ p') (b : q ≤ q') : Shade p' q' e :=
  ⟨fun x => (h.left x).mono a, fun x => (h.right x).mono b⟩

lemma of_zero (h : Shade 0 q e) : e = 0 :=
  NatTrans.ext (funext fun x => (h.left x).of_zero)

lemma of_zero_right (h : Shade p 0 e) : e = 𝟙 F :=
  (sub_eq_zero.mp h.flip.of_zero).symm

variable {f : B ⟶ F.obj x}

@[reassoc] lemma kills (h : Shade p q e) (k : Dark F r f) (s : CartSq F p r) :
    f ≫ e.app x = 0 :=
  ((h.left x).pre _).vanishes (k.post e) s

@[reassoc] lemma fixes (h : Shade p q e) (k : Dark F r f) (s : CartSq F r q) :
    f ≫ e.app x = f := by
  have z : f ≫ (𝟙 _ - e.app x) = 0 := h.flip.kills k s.symm
  rw [Preadditive.comp_sub,Category.comp_id,sub_eq_zero] at z
  exact z.symm

@[reassoc] lemma piece (h : Shade p q e) {l : B ⟶ F.obj x}
    (hl : Dark F p' l) (hd : Dark F q' (f - l))
    (s : CartSq F p' q) (t : CartSq F p q') :
    f ≫ e.app x = l := by
  have z := h.kills hd t
  rwa [Preadditive.sub_comp,h.fixes hl s,sub_eq_zero] at z

variable {e' : G ⟶ G}

@[reassoc] lemma natural (h : Shade p q e) (k : Shade p' q' e')
    (s : CartSq G p q') (t : CartSq G p' q) (a : F ⟶ G) :
    e ≫ a = a ≫ e' := by
  ext x
  symm
  apply k.piece ((h.left x).post a) _ s t
  simpa [Preadditive.sub_comp] using (h.right x).post a

lemma natural_sat (h : Shade p q e) (k : Shade p' q' e')
    (s : CartSq G p q') (t : CartSq G p' q) (a : Sat F G d) :
    a.prepend e = a.append e' := by
  ext x y le
  symm
  apply k.piece ((h.left x).sat a le) _ s t
  simpa [Preadditive.sub_comp] using (h.right x).sat a le

@[reassoc] lemma central (h : Shade p q e) (s : CartSq F p q) (a : F ⟶ F) :
    e ≫ a = a ≫ e :=
  h.natural h s s _

@[reassoc] lemma idem (h : Shade p q e) (s : CartSq F p q) :
    e ≫ e = e := by
  ext x
  exact h.fixes (h.left x) s

lemma eq (h : Shade p q e) {e' : F ⟶ F} (k : Shade p' q' e')
    (s : CartSq F p q') (t : CartSq F p' q) :
    e = e' := by
  simpa using h.natural k s t (𝟙 _)

lemma map (h : Shade p q e) (K : C ⥤ D) [K.Additive] :
    Shade p q (Functor.whiskerRight e K) := by
  refine ⟨fun x => (h.left x).map K, fun x => ?_⟩
  have z := (h.right x).map K
  rw [K.map_sub,K.map_id] at z
  exact z

lemma precomp (t : TMap U T) {p q : Cut U} (h : Shade (t.cut p) (t.cut q) e) :
    Shade p q (Functor.whiskerLeft t.functor e) :=
  ⟨fun _ => (h.left _).precomp _, fun _ => (h.right _).precomp _⟩

/-- Intersection formula. -/
lemma comp (h : Shade p q e) {e' : F ⟶ F} (k : Shade p' q' e')
    {b c : Cut T} (hp : p ≤ b + r) (s : CartSq F r p') (l : q ≤ c) (l' : q' ≤ c) :
    Shade b c (e ≫ e') := by
  refine ⟨fun x =>
    (((h.left x).mono hp).post e').clear ((k.left x).pre _) s, fun x => ?_⟩
  have z := ((h.right x).mono l).add (((k.right x).mono l').pre (e.app x))
  rw [Preadditive.comp_sub,Category.comp_id,sub_add_sub_cancel] at z
  exact z

@[reassoc] lemma orth (h : Shade p q e) {e' : F ⟶ F} (k : Shade p' q' e')
    (s : CartSq F p p') : e ≫ e' = 0 := by
  ext x
  exact k.kills (h.left x) s.symm

lemma add (h : Shade p (r+q) e) {e' : F ⟶ F} (k : Shade q (r+p) e')
    (s : CartSq F p q) : Shade (p+q) r (e+e') := by
  constructor
  · intro x
    exact ((h.left x).mono (by change p.val ≤ p.val + q.val; simp [q.2])).add
      ((k.left x).mono (by change q.val ≤ p.val + q.val; simp [p.2]))
  · intro x
    change Dark F r (𝟙 _ - (e.app x + e'.app x))
    refine Dark.both ?_ ?_ s
    · rw [add_comm (e.app x),← sub_sub]
      exact (k.right x).sub ((h.left x).mono (by change p.val ≤ r.val + p.val; simp [r.2]))
    · rw [← sub_sub]
      exact (h.right x).sub ((k.left x).mono (by change q.val ≤ r.val + q.val; simp [r.2]))


lemma natural_tmap (h : Shade p q e) {H : U ⥤ C} {e' : H ⟶ H} {p' q' : Cut U}
    (k : Shade p' q' e') (τ : TMap T U)
    (s : CartSq H (τ.cut p) q') (t : CartSq H p' (τ.cut q))
    (a : F ⟶ τ.functor ⋙ H) :
    e ≫ a = a ≫ Functor.whiskerLeft _ e' := by
  ext x
  symm
  refine k.piece (((h.left x).post a).of_precomp _) (Dark.of_precomp _ ?_) s t
  simpa [Preadditive.sub_comp] using! (h.right x).post a

end Shade

lemma CartSq.splitDark (s : CartSq F p q) {f : B ⟶ F.obj x} (h : Dark F (p+q) f) :
    ∃ l : B ⟶ F.obj x, Dark F p l ∧ Dark F q (f - l) := by
  obtain ⟨l,a,b⟩ := (s x).exists_lift 0 (f ≫ F.map (stepR x q))
    (by rw [zero_comp,Category.assoc, ← F.map_comp,h.eq_of_le _ (add_assoc ..).ge])
  exact ⟨l,a,by rw [Dark,Preadditive.sub_comp,b,sub_self]⟩

lemma CartSq.exists_shade (s : CartSq F p q) (h : QSlot.Killed F (p+q)) :
    ∃ e : F ⟶ F, Shade p q e := by
  choose e l r using fun x => s.splitDark (.of_killed h (𝟙 (F.obj x)))
  have n {x y} (a : x ⟶ y) : F.map a ≫ e y = e x ≫ F.map a := by
    rw [← sub_eq_zero]
    refine (((l y).pre _).sub ((l x).rise a)).vanishes ?_ s
    have z := ((r x).rise a).sub ((r y).pre (F.map a))
    rwa [Preadditive.sub_comp,Preadditive.comp_sub,Category.id_comp,
      Category.comp_id, sub_sub_sub_cancel_left] at z
  exact ⟨⟨e,fun _ _ a => n a⟩,l,r⟩

end

variable {I : Type*} [Finite I] [Abelian C] [Abelian D]
  {X : Sh I T C} {p q : Cut T} {e : X ⟶ X}

lemma Shade.sections (h : Shade p q e) : Shade p q (Γmap e) :=
  h.map (BSD.P2.sections I C)

omit [Finite I] in
lemma Shade.push (h : Shade p q e) (K : C ⥤ D) [K.Additive] :
    Shade p q ((Sh.push K).map e) :=
  h.map ((Functor.whiskeringRight (Chart I) C D).obj K)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
