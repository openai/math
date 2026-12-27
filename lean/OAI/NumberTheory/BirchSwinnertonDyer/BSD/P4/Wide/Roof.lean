module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Category
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Wide

/-- Fragment of a cohomological functor used here. -/
structure Twin (B C : Type*) [Category* B] [Abelian B] [Category* C] [Abelian C] where
  Γ : B ⥤ C
  H : B ⥤ C
  δ {P Q} (i : P ⟶ Q) (_ : Mono i) : Γ.obj (cokernel i) ⟶ H.obj P
  right {P Q} (i : P ⟶ Q) (h : Mono i) : ExactPair (δ i h) (H.map i)
  mid {P Q} (i : P ⟶ Q) (h : Mono i) : ExactPair (Γ.map (cokernel.π i)) (δ i h)
  left {P Q} (i : P ⟶ Q) (h : Mono i) : ExactPair (Γ.map i) (Γ.map (cokernel.π i))
  natural {P Q D E} {i : P ⟶ Q} {j : D ⟶ E} (h : Mono i) (k : Mono j)
    (a : P ⟶ D) (b : Q ⟶ E) (e : i ≫ b = a ≫ j) :
      Γ.map (cokernel.map _ _ _ _ e) ≫ δ j k = δ i h ≫ H.map a

variable {B C : Type*} [Category* B] [Abelian B] [Category* C] [Abelian C]
    {V : Type} {G : Twin B C} {X Z : Wide V C}

structure Roof (G : Twin B C) (X : Wide V C) where
  page : Pole V → B
  step {o a} : o ≤ a → (page o ⟶ page a)
  refl (o) : step (le_refl o) = 𝟙 _
  trans {o a b} (l : o ≤ a) (k : a ≤ b) : step l ≫ step k = step (l.trans k)
  mono {o a} (l : o ≤ a) : Mono (step l)
  far {o a p b : _} (l : o ≤ a) (k : p ≤ b) (u : o ≤ p) (v : a ≤ b)
    (sum : b = a + (p - o)) (apart : ∀ w, a w = o w ∨ p w = o w) :
    IsPushout (step l) (step u) (step v) (step k)
  lit {o} : X.High o → (G.Γ.obj (page o) ≅ X.E o)
  calm {o} (ho : X.High o) : IsZero (G.H.obj (page o))
  compat {o a} (ho : X.High o) (l : o ≤ a) :
    G.Γ.map (step l) ≫ (lit (ho.mono l)).hom = (lit ho).hom ≫ X.inc ho l

namespace Roof

variable (R : Roof G X)
variable {o a p b : Pole V}

abbrev mark (l : o ≤ a) := G.Γ.obj (cokernel (R.step l))
abbrev light (l : o ≤ a) := G.Γ.map (cokernel.π (R.step l))
abbrev bell (l : o ≤ a) := G.δ (R.step l) (R.mono l)
abbrev Q (o) := G.H.obj (R.page o)

lemma exact_left (l : o ≤ a) : ExactPair (G.Γ.map (R.step l)) (R.light l) := G.left _ (R.mono _)
lemma exact_mid (l : o ≤ a) : ExactPair (R.light l) (R.bell l) := G.mid _ _

lemma light_epi (l : o ≤ a) (ho : X.High o) : Epi (R.light l) :=
  (R.exact_mid l).epi_iff.mpr ((R.calm ho).eq_of_tgt _ _)

lemma bell_epi (l : o ≤ a) (ha : X.High a) : Epi (R.bell l) :=
  (G.right _ _).epi_iff.mpr ((R.calm ha).eq_of_tgt _ _)

/-- A map of systems which also acts on pages, perhaps over a
narrower (but still ample) payment relation. -/
structure Fly (R : Roof G X) (W : Roof G Z) where
  m : X ⟶ Z
  pay : Pole V → Pole V → Prop
  more {a b c : _} : pay a b → b ≤ c → pay a c
  afford {a b : _} : pay a b → m.Allows a b
  raise {w : _} {a b c : _} (h : pay a b) (u : Bump w a c) : ∃ d, Bump w b d ∧ pay c d
  go {a b : _} : pay a b → (R.page a ⟶ W.page b)
  square {o a p b : _} (l : o ≤ a) (k : p ≤ b) (u : pay o p) (v : pay a b) :
    R.step l ≫ go v = go u ≫ W.step k
  clear {a b : _} (ha : X.High a) (hb : Z.High b) (v : pay a b) :
    G.Γ.map (go v) ≫ (W.lit hb).hom = (R.lit ha).hom ≫ m.onE ha hb (afford v)

attribute [reassoc] trans compat Fly.clear

abbrev wind [Nonempty V] : Fly R R where
  m := 𝟙 X
  pay := (· ≤ ·)
  more := le_trans
  afford := Hom.Allows.id X
  raise := by
    intro w a b c h u
    refine ⟨b ⊔ c, ⟨le_sup_left, fun {v} ne => ?_⟩,le_sup_right⟩
    rw [Finsupp.sup_apply,← u.away ne,sup_eq_left.mpr (h v)]
  go l := R.step l
  square := by intros; rw [trans,trans]
  clear ha hb v := by rw [compat, Hom.onE_id X ha v]

variable {R} {W : Roof G Z}

namespace Fly

variable (F : Fly R W) (l : o ≤ a) (k : p ≤ b) (u : F.pay o p) (v : F.pay a b)

abbrev carry : R.mark l ⟶ W.mark k := G.Γ.map (cokernel.map _ _ _ _ (F.square l k u v))

@[reassoc] lemma carry_bell :
    F.carry l k u v ≫ W.bell k = R.bell l ≫ G.H.map (F.go u) :=
  G.natural _ _ _ _ _

@[reassoc] lemma light_carry :
    R.light l ≫ F.carry l k u v = G.Γ.map (F.go v) ≫ W.light k := by
  rw [light, carry, ← Functor.map_comp,cokernel.map,cokernel.π_desc, Functor.map_comp]

end Fly

section
variable (R) [Nonempty V]

abbrev next (l : o ≤ a) (k : p ≤ b) (u : o ≤ p) (v : a ≤ b) :=
  R.wind.carry l k u v

@[reassoc] lemma next_next {s d : Pole V}
    (l : o ≤ a) (k : p ≤ b) (h : s ≤ d)
    (u : o ≤ p) (v : a ≤ b) (x : p ≤ s) (y : b ≤ d) :
    R.next l k u v ≫ R.next k h x y = R.next l h (u.trans x) (v.trans y) := by
  unfold next Fly.carry cokernel.map
  rw [← Functor.map_comp]
  congr 1
  rw [← cancel_epi (cokernel.π (R.step l)), cokernel.π_desc_assoc, cokernel.π_desc,
    Category.assoc,cokernel.π_desc,trans_assoc]

@[reassoc] lemma Fly.carry_next {R : Roof G X} {o' a' p' b' : Pole V}
    (F : Fly R W) (l : o ≤ a) (k : p ≤ b) (u : F.pay o p) (v : F.pay a b)
    (l' : o' ≤ a') (k' : p' ≤ b') (u' : F.pay o' p') (v' : F.pay a' b')
    (x : o ≤ o') (y : a ≤ a') (z : p ≤ p') (w : b ≤ b') :
    F.carry l k u v ≫ W.next k k' z w = R.next l l' x y ≫ F.carry l' k' u' v' := by
  unfold next carry cokernel.map
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  rw [← cancel_epi (cokernel.π (R.step l)), cokernel.π_desc_assoc, cokernel.π_desc_assoc]
  simp only [Category.assoc,cokernel.π_desc]
  exact ((reassoc_of% F.square y w v v') _).symm

@[reassoc] lemma light_next (l : o ≤ a) (k : p ≤ b) (u : o ≤ p) (v : a ≤ b) :
    R.light l ≫ R.next l k u v = G.Γ.map (R.step v) ≫ R.light k :=
  R.wind.light_carry ..

end

/-! Reading a mark high enough that marked sections lift: just
use the Laurent expansion on a lift. -/

variable (R) {i j : ℝ}

private def high (l : o ≤ a) (ho : X.High o) (w : V)
    (hi : i ≤ -a w) (hj : j ≤ -o w) :
    R.mark l ⟶ (X.localData w).B i j :=
  have := R.light_epi l ho
  (R.exact_left l).desc ((R.lit (ho.mono l)).hom ≫ X.read w j (ho.mono l) hi) (by
    rw [compat_assoc R ho, Data.inc_read, Data.short_read _ _ _ _ hj, comp_zero])

@[reassoc] private lemma light_high (l : o ≤ a) (ho : X.High o) (w : V)
    (hi : i ≤ -a w) (hj : j ≤ -o w) :
    R.light l ≫ high R l ho w hi hj = (R.lit (ho.mono l)).hom ≫ X.read w j (ho.mono l) hi :=
  have := R.light_epi l ho
  (R.exact_left l).g_desc ..

variable [Nontrivial V]

private lemma next_high (l : o ≤ a) (k : p ≤ b) (u : o ≤ p) (v : a ≤ b)
    (ho : X.High o) (w : V) (hi : i ≤ -b w) (hj : j ≤ -p w) :
    R.next l k u v ≫ high R k (ho.mono u) w hi hj =
      high R l ho w (hi.trans (neg_le_neg (v w))) (hj.trans (neg_le_neg (u w))) := by
  have := R.light_epi l ho
  rw [← cancel_epi (R.light l),light_next_assoc, light_high, compat_assoc R (ho.mono l),
    Data.inc_read,light_high]

private lemma up (l : o ≤ a) (w : V) :
    ∃ p b, p ≤ b ∧ o ≤ p ∧ a ≤ b ∧ X.High p ∧ p w = o w ∧ b w = a w := by
  obtain ⟨p,hp,u,e⟩ := X.raise_away o w
  refine ⟨p,a ⊔ p,le_sup_right,u,le_sup_left,hp,e,?_⟩
  rw [Finsupp.sup_apply,e,sup_eq_left.mpr (l w)]

private lemma unique_read (l : o ≤ a) (w : V) (hi : i ≤ -a w) (hj : j ≤ -o w) :
    ∃ r : R.mark l ⟶ (X.localData w).B i j,
      ∀ {p b} (k : p ≤ b) (u : o ≤ p) (v : a ≤ b)
        (hp : X.High p) (hi' : i ≤ -b w) (hj' : j ≤ -p w),
        r = R.next l k u v ≫ high R k hp w hi' hj' := by
  obtain ⟨p,b,k,u,v,hp,e,d⟩ := up (X := X) l w
  refine ⟨R.next l k u v ≫ high R k hp w (by rwa [d]) (by rwa [e]),?_⟩
  intro q c m u' v' hq hi' hj'
  have t := sup_le_sup k m
  have x : i ≤ -(b ⊔ c) w := by
    rw [Finsupp.sup_apply,d, sup_eq_right.mpr (v' w)]
    exact hi'
  have y : j ≤ -(p ⊔ q) w := by
    rw [Finsupp.sup_apply,e, sup_eq_right.mpr (u' w)]
    exact hj'
  rw [← next_high R k t le_sup_left le_sup_left hp w x y,
      ← next_high R m t le_sup_right le_sup_right hq w x y,
      next_next_assoc,next_next_assoc]

/-- Laurent component on the marked quotient. Canonical: just increase
the poles high enough away from w and use lifted sections. -/
def peek (l : o ≤ a) (w : V) (hi : i ≤ -a w) (hj : j ≤ -o w) :
    R.mark l ⟶ (X.localData w).B i j :=
  (unique_read R l w hi hj).choose

private lemma peek_eq (l : o ≤ a) (k : p ≤ b) (u : o ≤ p) (v : a ≤ b)
    (hp : X.High p) (w : V) (hi : i ≤ -b w) (hj : j ≤ -p w) :
    R.peek l w (hi.trans (neg_le_neg (v w))) (hj.trans (neg_le_neg (u w))) =
      R.next l k u v ≫ high R k hp w hi hj :=
  (unique_read R l w (hi.trans (neg_le_neg (v w))) (hj.trans (neg_le_neg (u w)))).choose_spec ..

@[reassoc] lemma next_peek (l : o ≤ a) (k : p ≤ b) (u : o ≤ p) (v : a ≤ b)
    (w : V) (hi : i ≤ -b w) (hj : j ≤ -p w) :
    R.next l k u v ≫ R.peek k w hi hj =
      R.peek l w (hi.trans (neg_le_neg (v w))) (hj.trans (neg_le_neg (u w))) := by
  obtain ⟨s,d,h,x,y,hs,e,f⟩ := up (X := X) k w
  rw [← f] at hi
  rw [← e] at hj
  rw [peek_eq R k h x y hs w hi hj, next_next_assoc,
      peek_eq R l h (u.trans x) (v.trans y) hs w hi hj]

@[reassoc] lemma light_peek (l : o ≤ a) (ha : X.High a) (w : V)
    (hi : i ≤ -a w) (hj : j ≤ -o w) :
    R.light l ≫ R.peek l w hi hj = (R.lit ha).hom ≫ X.read w j ha hi := by
  obtain ⟨p,b,k,u,v,hp,e,f⟩ := up (X := X) l w
  rw [← f] at hi
  rw [← e] at hj
  rw [peek_eq R l k u v hp w hi hj,light_next_assoc,
    light_high,compat_assoc R ha,Data.inc_read]

namespace Fly

variable {R} (F : Fly R W)

omit [Nontrivial V] in
lemma higher (u : F.pay o p) (w : V) :
    ∃ o' p', Bump w o o' ∧ Bump w p p' ∧ F.pay o' p' ∧ X.High o' ∧ Z.High p' := by
  obtain ⟨o',ho,x⟩ := X.raise o w
  obtain ⟨r,z',u'⟩ := F.raise u x
  obtain ⟨p',hp,z⟩ := Z.raise r w
  exact ⟨_,_,x,z'.trans z,F.more u' z.le,ho,hp⟩

variable (l : o ≤ a) (k : p ≤ b) (u : F.pay o p) (v : F.pay a b) (s : V)
variable {i' j' : ℝ}

private lemma high_carry (ho : X.High o) (hp : Z.High p)
    (hi : i ≤ -a s) (hj : j ≤ -o s) (hi' : i' ≤ -b s) (hj' : j' ≤ -p s)
    (ai : (F.m.localMap s).Allows i i') (aj : (F.m.localMap s).Allows j j') :
    F.carry l k u v ≫ W.peek k s hi' hj' =
      R.peek l s hi hj ≫ (F.m.localMap s).app ai aj := by
  have := R.light_epi l ho
  rw [← cancel_epi (R.light l),light_carry_assoc,light_peek W k (hp.mono k),
    light_peek_assoc R l (ho.mono l),F.clear_assoc (ho.mono l),
    Hom.read_app' F.m _ _ (F.afford v) s hi hi']

@[reassoc] lemma carry_peek
    (hi : i ≤ -a s) (hj : j ≤ -o s) (hi' : i' ≤ -b s) (hj' : j' ≤ -p s)
    (ai : (F.m.localMap s).Allows i i') (aj : (F.m.localMap s).Allows j j') :
    F.carry l k u v ≫ W.peek k s hi' hj' =
      R.peek l s hi hj ≫ (F.m.localMap s).app ai aj := by
  obtain ⟨w,n⟩ := exists_ne s
  obtain ⟨o',p',x,z,u',ho,hp⟩ := F.higher u w
  have y : Bump w a (a ⊔ o') := ⟨le_sup_left, fun e => by
    rw [Finsupp.sup_apply,← x.away e,sup_eq_left.mpr (l _)]⟩
  obtain ⟨r,t,v'⟩ := F.raise v y
  have l' : o' ≤ a ⊔ o' := le_sup_right
  have k' : p' ≤ r ⊔ p' := le_sup_right
  rw [y.away n.symm] at hi
  rw [x.away n.symm] at hj
  rw [z.away n.symm] at hj'
  have d : i' ≤ -(r ⊔ p') s := by
    rw [Finsupp.sup_apply,← z.away n.symm,← t.away n.symm,sup_eq_left.mpr (k _)]
    exact hi'
  rw [← next_peek W k k' z.le (t.le.trans le_sup_left) s d hj',
    F.carry_next_assoc l k u v l' k' u' (F.more v' le_sup_left) x.le y.le,
    high_carry F _ _ _ _ s ho hp hi hj d hj' ai aj, next_peek_assoc]

end Fly
end Roof
end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
