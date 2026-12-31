module

public import OAI.NumberTheory.Langlands.AG.Mesh.Groth

/-!
# Dévissage on a mesh

For a wide class of diagram modules, consider a subclass closed under
subobjects and quotients (relative to the wide class). If this generates
by extensions, then the inclusion induces an isomorphism of Grothendieck
groups.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Mesh

open Function

variable {k : Type} [CommRing k] {X : Mesh k} {L M N S T : MD X}

namespace MD

/-- Subdiagrams. -/
structure Sub (M : MD X) where
  obj {A} (x : X.pt A) : Submodule A (M.obj x)
  mem {A B} {φ : A ⟶ B} {x y} (a : X.arr φ x y) (m : M.obj x) :
    m ∈ obj x → M.map a m ∈ obj y

namespace Sub
variable (S : Sub M)

def module : MD X where
  obj x := ModuleCat.of _ (S.obj x)
  map a := (M.map a).restrict (fun _ h => S.mem _ _ h)
  comp _ _ _ := Subtype.ext (M.comp _ _ _)

def incl : S.module ⟶ M where
  app _ := Submodule.subtype _
  nat _ _ := rfl

def quotient : MD X where
  obj x := ModuleCat.of _ (M.obj x ⧸ S.obj x)
  map a := (S.obj _).mapQ _ (M.map a) (fun _ h => S.mem _ _ h)
  comp a b v := by
    obtain ⟨m,rfl⟩ := (S.obj _).mkQ_surjective v
    exact congrArg (S.obj _).mkQ (M.comp _ _ _)

def mkQ : M ⟶ S.quotient where
  app _ := Submodule.mkQ _
  nat _ _ := rfl

lemma ses : SES S.module M S.quotient :=
  ⟨S.incl,S.mkQ,fun _ x => ⟨Subtype.val_injective,
    fun m => (Submodule.Quotient.mk_eq_zero _).trans
      ⟨fun h => ⟨⟨_,h⟩,rfl⟩,by rintro ⟨v,rfl⟩; exact v.2⟩,
    (S.obj x).mkQ_surjective⟩⟩

end Sub

private def prod (M N : MD X) : MD X where
  obj x := ModuleCat.of _ (M.obj x × N.obj x)
  map a := {
    toFun := fun z => (M.map a z.1,N.map a z.2)
    map_add' := fun _ _ => Prod.ext (map_add ..) (map_add ..)
    map_smul' := fun _ _ => Prod.ext (map_smulₛₗ ..) (map_smulₛₗ ..) }
  comp _ _ _ := Prod.ext (M.comp ..) (N.comp ..)

private def inl : M ⟶ prod M N where
  app _ := LinearMap.inl ..
  nat a _ := Prod.ext rfl (map_zero (N.map a))

private def inr : N ⟶ prod M N where
  app _ := LinearMap.inr ..
  nat a _ := Prod.ext (map_zero (M.map a)) rfl

private def meet (i : L ⟶ M) (j : S ⟶ M) : Sub (prod L S) where
  obj _ := {
    carrier := {z | i.app _ z.1 = j.app _ z.2}
    zero_mem' := (map_zero _).trans (map_zero _).symm
    add_mem' := fun h h' => (map_add ..).trans
      ((congrArg₂ (·+·) h h').trans (map_add ..).symm)
    smul_mem' := fun c _ h => (map_smul ..).trans
      ((congrArg (c • ·) h).trans (map_smul ..).symm)
  }
  mem a _ h := (i.nat a _).symm.trans ((congrArg _ h).trans (j.nat a _))

private def join (p : M ⟶ N) (q : M ⟶ T) : Sub (prod N T) where
  obj x := LinearMap.range ((p.app x).prod (q.app x))
  mem a := by
    rintro _ ⟨v,rfl⟩
    exact ⟨_,Prod.ext (p.nat a v).symm (q.nat a v).symm⟩

private lemma SES_right {j : L ⟶ T} (f : T ⟶ N)
    (ex : ∀ ⦃A⦄ (x : X.pt A), Exact (j.app x) (f.app x))
    (su : ∀ ⦃A⦄ (x : X.pt A), Surjective (f.app x)) :
    SES (image j) T N :=
  ⟨⟨fun _ => Submodule.subtype _,fun _ _ => rfl⟩,f,
    fun _ x => ⟨Subtype.val_injective,fun _ => (ex x _).trans
      ⟨fun h => ⟨⟨_,h⟩,rfl⟩, by rintro ⟨v,rfl⟩; exact v.2⟩,su x⟩⟩

private lemma SES_left {j : L ⟶ T} (f : N ⟶ L)
    (inj : ∀ ⦃A⦄ (x : X.pt A), Injective (f.app x))
    (ex : ∀ ⦃A⦄ (x : X.pt A), Exact (f.app x) (j.app x)) :
    SES N L (image j) :=
  ⟨f,⟨fun _ => LinearMap.rangeRestrict _,fun a v => Subtype.ext (j.nat a v)⟩,
    fun _ x => ⟨inj x,fun _ => Subtype.ext_iff.trans (ex x _),
      LinearMap.surjective_rangeRestrict _⟩⟩

/-- Butterfly refinement for two short exact sequences. -/
lemma refineSES {ok : MD X → Prop} (w : Wide ok)
    (l : ok L) (n : ok N) (s : ok S) (t : ok T)
    (h : SES L M N) (h' : SES S M T) :
    ∃ A B C D, ok A ∧ ok B ∧ ok C ∧ ok D ∧
      SES A L B ∧ SES C N D ∧ SES A S C ∧ SES B T D := by
  obtain ⟨i,p,h⟩ := h
  obtain ⟨j,q,h'⟩ := h'
  let R := meet i j
  let U := join p q
  let B := image (i ≫ q)
  let C := image (j ≫ p)
  have b : ok B := w.image _ l t
  have c : ok C := w.image _ s n
  have h1 : SES R.module L B := by
    refine SES_left ⟨fun _ => LinearMap.fst .. |>.comp (Submodule.subtype _),
      fun _ _ => rfl⟩ ?_ ?_
    · intro _ x a b e
      exact Subtype.ext (Prod.ext e ((h' x).1
        (Eq.trans (Eq.symm a.2) ((congrArg _ e).trans b.2))))
    · intro _ x a
      refine ((h' x).2.1 (i.app x a)).trans ?_
      exact ⟨by rintro ⟨e,he⟩; exact ⟨⟨(a,e),he.symm⟩,rfl⟩,
        by rintro ⟨v,rfl⟩; exact ⟨_,Eq.symm v.2⟩⟩
  have h2 : SES R.module S C := by
    refine SES_left ⟨fun _ => LinearMap.snd .. |>.comp (Submodule.subtype _),
      fun _ _ => rfl⟩ ?_ ?_
    · intro _ x a b e
      exact Subtype.ext (Prod.ext ((h x).1
        (Eq.trans a.2 ((congrArg _ e).trans (Eq.symm b.2)))) e)
    · intro _ x a
      refine ((h x).2.1 (j.app x a)).trans ?_
      exact ⟨by rintro ⟨e,he⟩; exact ⟨⟨(e,a),he⟩,rfl⟩,
        by rintro ⟨v,rfl⟩; exact ⟨_,v.2⟩⟩
  have h3 : SES C N U.quotient := by
    refine SES_right (inl ≫ U.mkQ) ?_ ?_
    · intro _ x a
      refine (Submodule.Quotient.mk_eq_zero (U.obj x) (x := (a,0))).trans ?_
      constructor
      · rintro ⟨v,e⟩
        obtain ⟨z,rfl⟩ := ((h' x).2.1 v).mp (congrArg Prod.snd e)
        exact ⟨z,congrArg Prod.fst e⟩
      · rintro ⟨v,rfl⟩
        exact ⟨j.app _ v,Prod.ext rfl (((h' x).2.1 _).mpr ⟨_,rfl⟩)⟩
    · intro _ x v
      obtain ⟨⟨a,b⟩,rfl⟩ := (U.obj x).mkQ_surjective v
      obtain ⟨m,rfl⟩ := (h' x).2.2 b
      refine ⟨a - p.app x m,Eq.symm ((Submodule.Quotient.eq (U.obj x)
        (y := (a - p.app x m,0))).mpr ?_)⟩
      exact ⟨m, Prod.ext (sub_sub_cancel ..).symm (sub_zero ..).symm⟩
  have h4 : SES B T U.quotient := by
    refine SES_right (inr ≫ U.mkQ) ?_ ?_
    · intro _ x a
      refine (Submodule.Quotient.mk_eq_zero (U.obj x) (x := (0,a))).trans ?_
      constructor
      · rintro ⟨v,e⟩
        obtain ⟨z,rfl⟩ := ((h x).2.1 v).mp (congrArg Prod.fst e)
        exact ⟨z,congrArg Prod.snd e⟩
      · rintro ⟨v,rfl⟩
        exact ⟨i.app _ v,Prod.ext (((h x).2.1 _).mpr ⟨_,rfl⟩) rfl⟩
    · intro _ x v
      obtain ⟨⟨a,b⟩,rfl⟩ := (U.obj x).mkQ_surjective v
      obtain ⟨m,rfl⟩ := (h x).2.2 a
      refine ⟨b - q.app x m,Eq.symm ((Submodule.Quotient.eq (U.obj x)
        (y := (0,b - q.app x m))).mpr ?_)⟩
      exact ⟨m, Prod.ext (sub_zero ..).symm (sub_sub_cancel ..).symm⟩
  exact ⟨_,_,_,_,w.left h1 l b,b,c,w.right h3 c n,h1,h3,h2,h4⟩

end MD

inductive Filtered (small : MD X → Prop) : MD X → Prop where
  | of {M : MD X} : small M → Filtered small M
  | ses {L M N : MD X} : MD.SES L M N → Filtered small L → Filtered small N → Filtered small M

namespace Groth

variable (small ok : MD X → Prop)

private inductive Weight : MD X → Groth small → Prop where
  | of {M : MD X} : small M → Weight M (cl small M)
  | ses {L M N : MD X} {x z} :
      MD.SES L M N → Weight L x → Weight N z → Weight M (x + z)

/-- Closure conditions for dévissage. -/
structure Pair : Prop extends Replete small where
  wide : Wide ok
  inc : small ≤ ok
  sq {L M N : MD X} : ok L → ok N → MD.SES L M N → small M → small L ∧ small N

variable {small ok} (p : Pair small ok) {x : Groth small}

include p

private lemma Weight.ok' (h : Weight small M x) : ok M := by
  induction h with
  | of m => exact p.inc _ m
  | ses s _ _ l n => exact p.wide.ext s l n

private lemma Weight.eq_cl (h : Weight small M x) (m : small M) :
    x = cl small M := by
  induction h with
  | of => rfl
  | ses s hl hn il ir =>
    obtain ⟨l,n⟩ := p.sq (hl.ok' p) (hn.ok' p) s m
    rw [Groth.ses l m n s, il l, ir n]

private lemma Weight.refine (h : Weight small M x)
    (l : ok L) (n : ok N) (ses : MD.SES L M N) :
    ∃ a b, Weight small L a ∧ Weight small N b ∧ x = a+b := by
  induction h generalizing L N with
  | of m =>
    obtain ⟨l,n⟩ := p.sq l n ses m
    exact ⟨_,_,.of l,.of n,Groth.ses l m n ses⟩
  | ses s hl hn il ir =>
    obtain ⟨A,B,C,D,a,b,c,d,sa,sb,sc,sd⟩ :=
      MD.refineSES p.wide (hl.ok' p) (hn.ok' p) l n s ses
    obtain ⟨_,_,wa,wb,rfl⟩ := il a b sa
    obtain ⟨_,_,wc,wd,rfl⟩ := ir c d sb
    exact ⟨_,_,.ses sc wa wc,.ses sd wb wd,add_add_add_comm ..⟩

private lemma Weight.unique (h : Weight small M x) {y} (h' : Weight small M y) :
    x = y := by
  induction h generalizing y with
  | of m => exact (h'.eq_cl p m).symm
  | ses s hl hn il ir =>
    obtain ⟨_,_,wl,wn,rfl⟩ := h'.refine p (hl.ok' p) (hn.ok' p) s
    rw [il wl, ir wn]

private lemma Weight.incl (h : Weight small M x) :
    Groth.incl p.toReplete p.inc x = cl ok M := by
  induction h with
  | of m => exact incl_cl _ _ m
  | ses s hl hn il ir =>
    have l := hl.ok' p
    have n := hn.ok' p
    rw [map_add, il, ir, Groth.ses l (p.wide.ext s l n) n s]

omit p in
private lemma bij_ses {f : M ⟶ N} (b : MD.Bij f) :
    ∃ Z, MD.SES M N Z ∧ Z.Vanish := by
  let Z : MD.Sub N := {
    obj _ := ⊥
    mem _ _ h := by change _ = 0 at h; subst h; exact map_zero _ }
  have v : Z.module.Vanish := fun _ _ z => Subtype.ext z.2
  exact ⟨_, ⟨f,⟨fun _ => 0,fun _ _ => map_zero _⟩,
    fun _ x => ⟨(b x).1,fun n => ⟨fun _ => (b x).2 n,fun _ => rfl⟩,
      fun z => ⟨0,(v x z).symm⟩⟩⟩,v⟩

lemma devissage (gen : ok ≤ Filtered small) :
    Bijective (incl p.toReplete p.inc) := by
  classical
  have hw (M : MD X) : ∃ x, ok M → Weight small M x := by
    by_cases m : ok M
    · have h : ∃ x, Weight small M x := by
        have f := gen M m
        clear m
        induction f with
        | of m => exact ⟨_,.of m⟩
        | ses s _ _ hl hn => exact ⟨_,.ses s hl.choose_spec hn.choose_spec⟩
      exact ⟨_,fun _ => h.choose_spec⟩
    · exact ⟨0,fun a => (m a).elim⟩
  choose w hw using hw
  have vanish {M : MD X} (v : MD.Vanish M) : w M = 0 :=
    ((hw _ (p.wide.vanish v)).eq_cl p (p.vanish v)).trans (vanish v)
  have add : MD.Additive ok w := {
    vanish := vanish
    ses l m n s := (hw _ m).unique p (.ses s (hw _ l) (hw _ n))
    eq m b := by
      obtain ⟨_,s,v⟩ := bij_ses b
      have := (hw _ ((p.wide.bij b).mp m)).unique p
        (.ses s (hw _ m) (hw _ (p.wide.vanish v)))
      rw [vanish v, add_zero] at this
      exact this.symm }
  refine bijective_iff_has_inverse.mpr ⟨lift add,?_,?_⟩
  · intro x
    induction x using induction with
    | cl M m =>
      rw [incl_cl _ _ m, lift_cl _ (p.inc _ m)]
      exact (hw _ (p.inc _ m)).eq_cl p m
    | _ => simp [*]
  · intro y
    induction y using induction with
    | cl M m =>
      rw [lift_cl _ m]
      exact (hw _ m).incl p
    | _ => simp [*]

end Groth
end Mesh
end OAI.NumberTheory.Langlands.AG
