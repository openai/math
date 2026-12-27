module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pin


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.CategoryTheory CategoryTheory Limits SharedCat Log P2 P3.Vol P4 BSD.Bound

namespace P6.Translate


set_option maxHeartbeats 30000
open Epoch Cable

variable {X : Stage}
variable {I J : Type} {b : Bgt I} {c : Bgt J} {r : J → I}
variable {A B C : Avatar X}
variable {d t d' t' d'' t'' : Rise b.u}
variable {z z' : (X.W b).T}

namespace Avatar

abbrev Op (A B : Avatar X) (p : Spend b) (z) := Sat (A.pm p) (B.pm p) z

abbrev Plan (A B : Avatar X) (p : Spend b) :=
  Mer (X.W b).punct (A.pm p) (B.pm p)

lemma Gate.directed (g : A.Gate b d t) (g' : A.Gate b d t') :
    ∃ t'', t'' ≤ t ∧ t'' ≤ t' ∧ A.Gate b d t'' := Roster.Gate.directed g g'

lemma Gate.rise (g : A.Gate b d t) (h : t ≤ t') : A.Gate b d t' :=
  Roster.Gate.rise g h

end Avatar

namespace Scenario

variable (S : Scenario X) (p : Spend b)

/-- Crown compatibility of a stationary Sat with a prefix map. -/
structure Spell (g : A.Gate b d t) (g' : B.Gate b d' t')
    (f : A.Op B p z) (a : S.hem A p d ⟶ S.hem B p d') : Prop where
  paid : S.pos A b d t Finset.univ + z ≤ S.pos B b d' t' Finset.univ
  square : S.pin p g ≫ a = (S.crownSeed p g).send (S.crownSeed p g')
    (f.Γ.app _ _ paid) ≫ S.pin p g'

lemma Spell.id (g : A.Gate b d t) (g' : A.Gate b d' t')
    (hd : d' ≤ d) (ht : t ≤ t') :
    S.Spell p g g' (Sat.id _) (S.π A p d d') := by
  refine ⟨(add_zero _).le.trans (S.pos_mono A b hd ht le_rfl),?_⟩
  rw [Sat.Γ_id,Sat.id_app]
  exact S.pin_π p g g' hd ht

lemma Spell.exists_of (f : A.Op B p z) (g : A.Gate b d t) (g' : B.Gate b d' t')
    (pay : ∀ m, S.pos A b d t m + z ≤ S.pos B b d' t' m) :
    ∃ a, S.Spell p g g' f a := by
  let M (m : Finset Bool) (hm : m.Nonempty) := (S.softSeal p g hm).send (S.softSeal p g' hm)
    (f.Γ.app _ _ (pay m))
  let hi := M Finset.univ Finset.univ_nonempty
  have sq (m : Finset Bool) (hm : m.Nonempty) :
      S.inc p g g hm Finset.univ_nonempty (S.pos_mono A b le_rfl le_rfl (Finset.subset_univ _)) ≫
        hi = M m hm ≫
        S.inc p g' g' hm Finset.univ_nonempty (S.pos_mono B b le_rfl le_rfl (Finset.subset_univ _)) := by
    rw [inc,inc]
    unfold hi M
    rw [← RepBy.send_comp, ← RepBy.send_comp, Sat.pre, Sat.post]
  refine ⟨_,pay _,(S.twine p g).desc_eq (hi ≫ S.pin p g') ?_ ?_⟩
  · rw [← Category.assoc, sq,Category.assoc,(S.twine p g').left,comp_zero]
  · rw [← Category.assoc, sq,Category.assoc,(S.twine p g').right,comp_zero]

variable {S p}
variable {g : A.Gate b d t} {g' : B.Gate b d' t'} {g'' : C.Gate b d'' t''}
variable {a a' : S.hem A p d ⟶ S.hem B p d'}
variable {f : A.Op B p z}

lemma Spell.unique {f' : A.Op B p z'} (h : S.Spell p g g' f a)
    (h' : S.Spell p g g' f' a')
    (e : Mer.ofSat (X.W b).punct f = .ofSat _ f') : a = a' := by
  have := S.pin_epi p g
  rw [← cancel_epi (S.pin p g), h.square, h'.square,
    Sat.Γ_app,Sat.Γ_app,(B.regular p).app e h.paid h'.paid]

lemma Spell.comp {f' : B.Op C p z'} {a'}
    (h : S.Spell p g g' f a) (h' : S.Spell p g' g'' f' a') :
    S.Spell p g g'' (f.comp f') (a ≫ a') := by
  refine ⟨?_,?_⟩
  · rw [← add_assoc]; exact (add_le_add_left h.paid _).trans h'.paid
  · rw [Sat.Γ_comp, Sat.comp_app _ _ h.paid h'.paid,
      ← Category.assoc, h.square, Category.assoc, h'.square,
      ← Category.assoc, ← RepBy.send_comp]

lemma Spell.pull {q : Spend c} (h : p.Change q r) {z'} {f' : A.Op B q z'}
    (w : S.Spell p g g' f a)
    (rel : (A.softTxn h).Rel (B.softTxn h) f f') :
    S.Spell q (g.pull h.budget) (g'.pull h.budget) f' ((h.pass.pull X.C X.t).map a) := by
  have l := S.pos_hop A h.budget d t Finset.univ
  have m := S.pos_hop B h.budget d' t' Finset.univ
  have paid := rel.fee w.paid
  rw [l,m] at paid
  refine ⟨paid,?_⟩
  have u := rel.repMap_square (S.softSeal p g Finset.univ_nonempty)
    (S.softSeal p g' Finset.univ_nonempty)
    (S.softSeal q (g.pull h.budget) Finset.univ_nonempty)
    (S.softSeal q (g'.pull h.budget) Finset.univ_nonempty)
    w.paid paid l.le m.le
  rw [S.soft_pull,S.soft_pull] at u
  have v := ((Category.comp_id _).symm.trans u).trans (Category.id_comp _)
  let F := h.pass.pull X.C X.t
  refine (F.map_comp (S.pin p g) a).symm.trans ?_
  rw [w.square, F.map_comp]
  exact congrArg (fun k => k ≫ F.map (S.pin p g')) v

private lemma slide {C : Type*} [Category* C] [Preadditive C] [Linear ℝ C] [CostCat C]
    [CostLinear ℝ C] {W : C} {I : Type*} {A : PMBase W I} (h : A.Translates)
    {x y z w : A.arch.Cat} (f : x ⟶ z) (g : y ⟶ w)
    (a : A.static.functor.obj z ⟶ A.static.functor.obj w)
    {b b' : A.static.functor.obj x ⟶ A.static.functor.obj y}
    (sq : (A.static.functor.map f) ≫ a = b ≫ (A.static.functor.map g))
    (e : b' = h.shift 1 b) :
    (A.static.functor.map f) ≫ h.shift 1 a = b' ≫ (A.static.functor.map g) := by
  simpa only [PMBase.Translates.shift_comp,PMBase.Translates.shift_static,← e]
    using congrArg (h.shift 1) sq

lemma Spell.shift (h : S.Spell p g g' f a) :
    S.Spell p g g' (p.rail.shiftSat X.zone f)
      ((X.playPrec p).translates.shift 1 a) := by
  refine ⟨h.paid,?_⟩
  exact slide (p.rail.translates X.C X.t)
    ((p.rail.pm X.C X.t).arch.fromExact.functor.map (S.crest g))
    ((p.rail.pm X.C X.t).arch.fromExact.functor.map (S.crest g'))
    a h.square
    (p.rail.shift_send X.zone f (S.sealAt g Finset.univ_nonempty)
      (S.sealAt g' Finset.univ_nonempty) h.paid)

private lemma cube {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {x x' y y' : C} {z z' w w' : D}
    {i : x ⟶ y} {i' : x' ⟶ y'} {k : z ⟶ w} {k' : z' ⟶ w'}
    (j : F.obj x ≅ z) (j' : F.obj x' ≅ z') (l : F.obj y ⟶ w) (l' : F.obj y' ⟶ w')
    {a : x ⟶ x'} {b : y ⟶ y'} {c : z ⟶ z'} {d : w ⟶ w'}
    (p : i ≫ b = a ≫ i')
    (h : j.hom ≫ k = F.map i ≫ l) (h' : j'.hom ≫ k' = F.map i' ≫ l')
    (g : F.map b ≫ l' = l ≫ d) (s : F.map a ≫ j'.hom = j.hom ≫ c) :
    k ≫ d = c ≫ k' := by
  rw [← cancel_epi j.hom,← Category.assoc,h,Category.assoc,← g,
    ← F.map_comp_assoc,p,F.map_comp_assoc,← h',← Category.assoc,s,Category.assoc]

abbrev tandem (S : Scenario X) (p : Spend b) (i : Bool) :=
  (X.pmJoin p).right ((X.specPrec p).embed.obj (S.guest b i))

universe v

private lemma ribbon
    {I J K : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
    [Finite K] [LinearOrder K]
    {T U V : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
    {P Q R : Type*} [Category.{v} P] [Category.{v} Q] [Category.{v} R]
    [Preadditive P] [Preadditive Q] [Preadditive R]
    {X X₁ : Sh I T (Obj P)} {Y : Sh J U (Obj Q)} {Z Z₁ : Sh K V (Obj R)}
    {μ : BiAdd P Q R} {τ : TMap₂ T U V}
    {S : Stack μ.day τ X Y Z} {S₁ : Stack μ.day τ X₁ Y Z₁}
    {t t₁ : T} {u : U} {v v₁ : V}
    {x x₁ : P} {y : Q} {z z₁ : R}
    (r : RepAt X t x) (s : RepAt Y u y) (w : RepAt Z v z)
    (r₁ : RepAt X₁ t₁ x₁) (w₁ : RepAt Z₁ v₁ z₁)
    {d d'} {f : Sat X X₁ d} {k : Sat Z Z₁ d'}
    (h : S.Rel S₁ f (Sat.id _) k) (e : τ t u = v) (e₁ : τ t₁ u = v₁)
    (a : t+d ≤ t₁) (c : v+d' ≤ v₁)
    {i : μ.obj x y ⟶ z} {i₁ : μ.obj x₁ y ⟶ z₁}
    (p : S.repMap r s w e.le = i) (p₁ : S₁.repMap r₁ s w₁ e₁.le = i₁) :
    (μ.right y).map (r.send r₁ (f.Γ.app _ _ a)) ≫ i₁ =
      i ≫ w.send w₁ (k.Γ.app _ _ c) := by
  have g := h.join_square r s w r₁ s w₁ e e₁ a (add_zero u).le c
  rw [p,p₁,Sat.Γ_id,Sat.id_app,show homOfLE (le_refl u) = 𝟙 _ from rfl,
    CategoryTheory.Functor.map_id,RepBy.send_id] at g
  exact g

/-- Pairing a roster spell with the spectator. -/
lemma Spell.pair {D E : Spot X} {i : Bool} {g : (D.atTag i).Gate b d t} {g' : (E.atTag i).Gate b d' t'}
    {w} {k : ((D.atTag i).roster b).Op ((E.atTag i).roster b) p w} {a}
    {f : (D.atTag i).Op (E.atTag i) p z}
    {a' : S.hem (D.atTag i) p d ⟶ S.hem (E.atTag i) p d'}
    (h : Roster.Spell p g g' k a)
    (rel : ((D.atTag i).softStack p).Rel ((E.atTag i).softStack p) k (Sat.id _) f)
    (sq : (S.tandem p i).map a ≫ (S.zip (E.atTag i) p d').hom =
      (S.zip (D.atTag i) p d).hom ≫ a') :
    S.Spell p g g' f a' := by
  have paid : S.pos (D.atTag i) b d t Finset.univ + z ≤ S.pos (E.atTag i) b d' t' Finset.univ :=
    rel.fee h.paid (add_zero (S.guestPos b)).le
  have j := ribbon
    (((D.atTag i).roster b).softBadge p.rail g Finset.univ_nonempty)
    (S.softSample p.rail i) (S.softSeal p g Finset.univ_nonempty)
    (((E.atTag i).roster b).softBadge p.rail g' Finset.univ_nonempty)
    (S.softSeal p g' Finset.univ_nonempty)
    rel (S.hinge ..) (S.hinge ..) h.paid paid
    (S.bridge_stack p g Finset.univ_nonempty) (S.bridge_stack p g' Finset.univ_nonempty)
  exact ⟨paid,cube (S.tandem p i) (S.bridge p g Finset.univ_nonempty)
    (S.bridge p g' Finset.univ_nonempty) _ _ h.square
    (S.bridge_pin p g) (S.bridge_pin p g') sq j⟩

/-! ## Plans -/

def Sign (S : Scenario X) (p : Spend b) (g : A.Gate b d t) (g' : B.Gate b d' t')
    (M : A.Plan B p) (a : S.hem A p d ⟶ S.hem B p d') : Prop :=
  ∃ z, ∃ f : A.Op B p z, Mer.ofSat _ f = M ∧ S.Spell p g g' f a

lemma Spell.sign (h : S.Spell p g g' f a) :
    S.Sign p g g' (Mer.ofSat _ f) a := ⟨_,f,rfl,h⟩

namespace Sign

variable {M : A.Plan B p}

lemma id (S : Scenario X) (p : Spend b) (g : A.Gate b d t) (g' : A.Gate b d' t')
    (hd : d' ≤ d) (ht : t ≤ t') :
    S.Sign p g g' (Mer.id _ _) (S.π A p d d') :=
  (Spell.id S p g g' hd ht).sign

lemma unique (h : S.Sign p g g' M a) (h' : S.Sign p g g' M a') : a = a' :=
  let ⟨_,_,e,h⟩ := h
  let ⟨_,_,e',h'⟩ := h'
  h.unique h' (e.trans e'.symm)

lemma comp {M' : B.Plan C p} {a'}
    (h : S.Sign p g g' M a) (h' : S.Sign p g' g'' M' a') :
    S.Sign p g g'' (M.comp M') (a ≫ a') := by
  obtain ⟨_,_,rfl,h⟩ := h
  obtain ⟨_,_,rfl,h'⟩ := h'
  rw [← Mer.ofSat_comp]
  exact (h.comp h').sign

lemma shift (h : S.Sign p g g' M a) :
    S.Sign p g g' (p.rail.shiftMer X.zone M) ((X.playPrec p).translates.shift 1 a) := by
  obtain ⟨_,_,rfl,h⟩ := h
  rw [Rail.shiftMer_ofSat]
  exact h.shift.sign

lemma pre (h : S.Sign p g g' M a) (g0 : A.Gate b d'' t'')
    (hd : d ≤ d'') (ht : t'' ≤ t) :
    S.Sign p g0 g' M (S.π A p d'' d ≫ a) := by
  have v := (id S p g0 g hd ht).comp h
  rwa [Mer.id_comp] at v

lemma post (h : S.Sign p g g' M a) (g0 : B.Gate b d'' t'')
    (hd : d'' ≤ d') (ht : t' ≤ t'') :
    S.Sign p g g0 M (a ≫ S.π B p d' d'') := by
  have v := h.comp (id S p g' g0 hd ht)
  rwa [Mer.comp_id] at v

lemma lift (h : S.Sign p g g' M a) (ht : t' ≤ t'') :
    S.Sign p g (g'.rise ht) M a := by
  have v := h.post (g'.rise ht) le_rfl ht
  rwa [π,Precision.π_self,Category.comp_id] at v

lemma lower (h : S.Sign p g g' M a) (g0 : A.Gate b d t'') (ht : t'' ≤ t) :
    S.Sign p g0 g' M a := by
  have v := h.pre g0 le_rfl ht
  rwa [π,Precision.π_self,Category.id_comp] at v

lemma uniq {u v} {k : A.Gate b d u} {l : B.Gate b d' v}
    (h : S.Sign p g g' M a) (h' : S.Sign p k l M a') : a = a' := by
  obtain ⟨w, hw, hw', m⟩ := g.directed k
  exact ((h.lower m hw).lift (le_sup_left (b := v))).unique
    ((h'.lower m hw').lift le_sup_right)

end Sign

end Scenario

namespace Avatar

abbrev head (A : Avatar X) (b : Bgt I) := (A.roster b).head

lemma high (hd : A.head b ≤ d) (u : Rise b.u) : ∃ t, u ≤ t ∧ A.Gate b d t :=
  ⟨_,le_sup_left,(A.roster b).gate hd le_sup_right⟩

end Avatar

namespace Scenario

/-- We can witness the signature at arbitrarily large source override.
This property composes (shrink intermediate gate on second map). -/
def Signed (S : Scenario X) (p : Spend b) (M : A.Plan B p) (d d' : Rise b.u)
    (a : S.hem A p d ⟶ S.hem B p d') : Prop :=
  ∀ u, ∃ t, u ≤ t ∧ ∃ (t' : Rise b.u) (g : A.Gate b d t) (g' : B.Gate b d' t'), S.Sign p g g' M a

variable {S : Scenario X} {p : Spend b} {M : A.Plan B p} {f : A.Op B p z}
variable {a a' : S.hem A p d ⟶ S.hem B p d'}

namespace Signed

lemma id (S : Scenario X) (p : Spend b) (hd : A.head b ≤ d') (h : d' ≤ d) :
    S.Signed p (A := A) (B := A) (.id _ _) d d' (S.π A p d d') := by
  intro u
  obtain ⟨t,u,g⟩ := Avatar.high (hd.trans h) u
  obtain ⟨t',l,g'⟩ := Avatar.high hd t
  exact ⟨_,u,_,g,g',.id S p g g' h l⟩

lemma heads (h : S.Signed p M d d' a) : A.head b ≤ d ∧ B.head b ≤ d' :=
  let ⟨_,_,_,g,g',_⟩ := h d
  ⟨g.deep,g'.deep⟩

lemma sign (h : S.Signed p M d d' a) (g : A.Gate b d t) :
    ∃ (t' : Rise b.u) (g' : B.Gate b d' t'), S.Sign p g g' M a :=
  let ⟨_,l,_,_,g',v⟩ := h t
  ⟨_,g',v.lower g l⟩

lemma uniq {g : A.Gate b d t} {g' : B.Gate b d' t'}
    (h : S.Signed p M d d' a) (h' : S.Sign p g g' M a') : a = a' :=
  let ⟨_,_,_,_,_,k⟩ := h d
  k.uniq h'

lemma unique (h : S.Signed p M d d' a) (h' : S.Signed p M d d' a') : a = a' :=
  let ⟨_,_,_,_,_,k⟩ := h' d
  h.uniq k

lemma comp {M' : B.Plan C p} {a'}
    (h : S.Signed p M d d' a) (h' : S.Signed p M' d' d'' a') :
    S.Signed p (M.comp M') d d'' (a ≫ a') :=
  fun u =>
    let ⟨_,l,_,g,g',k⟩ := h u
    let ⟨_,g'',k'⟩ := h'.sign g'
    ⟨_,l,_,g,g'',k.comp k'⟩

lemma pre (h : S.Signed p M d d' a) (l : d ≤ d'') :
    S.Signed p M d'' d' (S.π A p d'' d ≫ a) := by
  simpa only [Mer.id_comp] using (id S p h.heads.1 l).comp h

lemma post (h : S.Signed p M d d' a) (hd : B.head b ≤ d'') (l : d'' ≤ d') :
    S.Signed p M d d'' (a ≫ S.π B p d' d'') := by
  simpa only [Mer.comp_id] using h.comp (id S p hd l)

lemma shift (h : S.Signed p M d d' a) :
    S.Signed p (p.rail.shiftMer X.zone M) d d' ((X.playPrec p).translates.shift 1 a) :=
  fun u =>
    let ⟨_,l,_,g,g',k⟩ := h u
    ⟨_,l,_,g,g',k.shift⟩

end Signed

/-- At these depths, gate interiors in all masks afford the fee z. -/
def Affordable (S : Scenario X) (A B : Avatar X) (b : Bgt I) (d d' : Rise b.u)
    (z : (X.W b).T) : Prop :=
  ∀ u, ∃ t, u ≤ t ∧ A.Gate b d t ∧ ∃ t', B.Gate b d' t' ∧
    ∀ m, S.pos A b d t m + z ≤ S.pos B b d' t' m

lemma Affordable.cast (h : S.Affordable A B b d d' z) (f : A.Op B p z) :
    ∃ a, S.Signed p (Mer.ofSat _ f) d d' a := by
  obtain ⟨_,_,g,_,g',pay⟩ := h d
  obtain ⟨a,v⟩ := Spell.exists_of S p f g g' pay
  refine ⟨a,fun u => ?_⟩
  obtain ⟨_,l,k,_,k',pay'⟩ := h u
  obtain ⟨a',w⟩ := Spell.exists_of S p f k k' pay'
  exact ⟨_,l,_,k,k',w.sign.uniq v.sign ▸ w.sign⟩

lemma Signed.spell (h : S.Signed p (Mer.ofSat _ f) d d' a)
    (af : S.Affordable A B b d d' z) :
    ∃ (t t' : Rise b.u) (g : A.Gate b d t) (g' : B.Gate b d' t'), S.Spell p g g' f a := by
  obtain ⟨_,_,g,_,g',pay⟩ := af d
  obtain ⟨a',v⟩ := Spell.exists_of S p f g g' pay
  exact ⟨_,_,g,g', (h.uniq v.sign).symm ▸ v⟩

lemma Signed.pull {q : Spend c} (h : p.Change q r) {z'} {f' : A.Op B q z'}
    (w : S.Signed p (Mer.ofSat _ f) d d' a)
    (rel : (A.softTxn h).Rel (B.softTxn h) f f')
    (af : S.Affordable A B b d d' z)
    (af' : S.Affordable A B c (d.pull r h.budget.param) (d'.pull r h.budget.param) z') :
    S.Signed q (Mer.ofSat _ f') (d.pull r h.budget.param) (d'.pull r h.budget.param)
      ((h.pass.pull X.C X.t).map a) := by
  obtain ⟨_,_,_,_,k⟩ := w.spell af
  obtain ⟨a',w'⟩ := af'.cast f'
  exact w'.uniq (k.pull h rel).sign ▸ w'

end Scenario
end P6.Translate
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
