module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal.Pointwise
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Slice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.SystemMore

/-!
# Flagging a venue

`VenueTag E P` assigns a flag at each point of a Venue, compatible
with operations. Thus any child gives another Venue. Similar for
Flow.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Formal

open _root_.CategoryTheory CategoryTheory Limits Raw SharedCat

namespace FTag.Relates

variable {A B : Type*} [Category* A] [Category* B] [Abelian B]
  {E : A ⥤ B} {x y z : A}
  {t : FTag (E.obj x)} {u : FTag (E.obj y)} {v : FTag (E.obj z)}

theorem compMap {f : x ⟶ y} {g : y ⟶ z} {p q}
    (h : t.Relates u (E.map f) p) (i : u.Relates v (E.map g) q) :
    t.Relates v (E.map (f ≫ g)) (fun c => p c ≫ q c) :=
  (h.comp i).congr (E.map_comp _ _).symm (fun _ => rfl)

theorem idMap (t : FTag (E.obj x)) : t.Relates t (E.map (𝟙 _)) (fun _ => 𝟙 _) :=
  (id t).congr (E.map_id _).symm (fun _ => rfl)

theorem uniqueMap {f g : x ⟶ y} {p q}
    (h : t.Relates u (E.map f) p) (i : t.Relates u (E.map g) q)
    (e : f = g) (c) : p c = q c :=
  h.unique i (congrArg E.map e) c

end FTag.Relates

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  {live : Set ℝ} {n m k : Node}

structure VenueTag (E : A ⥤ B) (P : Venue live A n) where
  value (a : n.Site live) (M : FAb) : FTag (E.obj ((P.V a).obj M))
  coeff (a) {M N} (f : M ⟶ N) : (value a M).Maps (value a N) (E.map ((P.V a).map f))
  res {a b} (h : a ≤ b) (M) : (value a M).Maps (value b M) (E.map (P.res h M))
  act (a : n.Site live) {M N} {f : Paint → (M ⟶ N)} :
    n.Label a.val.face f → (value a M).Maps (value a N) (E.map (P.act a f))

namespace VenueTag

variable {E : A ⥤ B}
  {P : Venue live A n} {Q : Venue live A m} {R : Venue live A k}
  (t : VenueTag E P) {a b : n.Site live} {M N : FAb}

abbrev coeffTag (a : n.Site live) : Tags E (P.V a) :=
  FTag.gather (t.value a) (t.coeff a)

open Classical in
def mapIfPossible {x y : B} (s : FTag x) (u : FTag y) (f : x ⟶ y) (c : Child) :
    s.child c ⟶ u.child c :=
  if h : s.Maps u f then h.child c else 0

/-- To commute definitionally with narrowing, even for junk inputs,
we test whether the action preserves flags (rather than testing
the label condition). -/
abbrev actChild (c : Child) (a : n.Site live) (f : Paint → (M ⟶ N)) :
    (t.value a M).child c ⟶ (t.value a N).child c :=
  mapIfPossible (t.value a M) (t.value a N) (E.map (P.act a f)) c

theorem actChild_relates (a : n.Site live) {f : Paint → (M ⟶ N)} (hf : n.Label a.val.face f) :
    (t.value a M).Relates (t.value a N) (E.map (P.act a f)) (fun c => t.actChild c a f) :=
  (t.act a hf).relates.congr rfl (fun _ => by rw [actChild, mapIfPossible, _root_.dite_eq_left (t.act a hf)])

variable [E.Additive]

/-- Venue for a child. -/
abbrev child (c : Child) : Venue live B n where
  V a := (t.coeffTag a).child c
  add a := (t.coeffTag a).child_additive c
  res h M := (t.res h M).child c
  res_id a M := (t.res _ M).relates.uniqueMap (.idMap _) (P.res_id a M) c
  res_comp h k M := ((t.res h M).relates.compMap (t.res k M).relates).uniqueMap
    (t.res (h.trans k) M).relates (P.res_comp h k M) c
  act a := t.actChild c a
  act_const a _ _ f := (t.actChild_relates a (.const f)).uniqueMap (t.coeff a f).relates
    (P.act_const a f) c
  act_add a _ _ _ _ hf hg := (t.actChild_relates a (hf.zip hg (· + ·))).unique
    ((t.actChild_relates a hf).add (t.actChild_relates a hg))
    (by rw [P.act_add a hf hg, E.map_add]) c
  act_comp a _ _ _ _ _ hf hg := ((t.actChild_relates a hf).compMap
    (t.actChild_relates a hg)).uniqueMap (t.actChild_relates a (hf.zip hg (· ≫ ·)))
      (P.act_comp a hf hg) c
  act_res h _ _ _ hf := ((t.actChild_relates _ hf).compMap (t.res h _).relates).uniqueMap
    ((t.res h _).relates.compMap (t.actChild_relates _ (hf.mono le_rfl h.1))) (P.act_res h hf) c
  act_ext a _ _ _ _ hf hg e := (t.actChild_relates a hf).uniqueMap (t.actChild_relates a hg)
    (P.act_ext a hf hg e) c

theorem coeff_relates (a : n.Site live) (f : M ⟶ N) :
    (t.value a M).Relates (t.value a N) (E.map ((P.V a).map f))
      (fun c => ((t.child c).V a).map f) :=
  (t.coeff a f).relates

theorem res_relates (h : a ≤ b) (M) :
    (t.value a M).Relates (t.value b M) (E.map (P.res h M))
      (fun c => (t.child c).res h M) :=
  (t.res h M).relates

theorem act_relates (a : n.Site live) {f : Paint → (M ⟶ N)} (hf : n.Label a.val.face f) :
    (t.value a M).Relates (t.value a N) (E.map (P.act a f)) (fun c => (t.child c).act a f) :=
  t.actChild_relates a hf

/-- Compatibility over a flow, with specified child flows. -/
def Relates (u : VenueTag E Q) (p : P.Flow Q)
    (d : ∀ c, (t.child c).Flow (u.child c)) : Prop :=
  ∀ a M, (t.value a M).Relates (u.value (upSite p.le a) M) (E.map (p.push a M))
    (fun c => (d c).push a M)

theorem Relates.refl : t.Relates t (.refl _) (fun _ => .refl _) :=
  fun _ _ => FTag.Relates.idMap _

def Maps (u : VenueTag E Q) (p : P.Flow Q) : Prop :=
  ∀ a M, (t.value a M).Maps (u.value (upSite p.le a) M) (E.map (p.push a M))

variable {t} {u : VenueTag E Q} {v : VenueTag E R}
    {p p' : P.Flow Q} {d d' : ∀ c, (t.child c).Flow (u.child c)}

abbrev Maps.child (r : t.Maps u p) (c : Child) : (t.child c).Flow (u.child c) where
  le := p.le
  push a M := (r a M).child c
  res_push h M := ((t.res_relates h M).compMap (r _ M).relates).uniqueMap
      ((r _ M).relates.compMap (u.res_relates h M)) (p.res_push h M) c
  act_push a _ _ _ hf := ((t.act_relates a hf).compMap (r a _).relates).uniqueMap
      ((r a _).relates.compMap (u.act_relates (upSite p.le a) (hf.mono p.le le_rfl)))
      (p.act_push a hf) c

theorem Maps.relates (r : t.Maps u p) : t.Relates u p r.child :=
  fun a M => (r a M).relates

theorem Relates.trans {q : Q.Flow R} {g}
    (r : t.Relates u p d) (s : u.Relates v q g) :
    t.Relates v (p.trans q) (fun c => (d c).trans (g c)) :=
  fun a M => (r a M).compMap (s _ M)

theorem Relates.unique (r : t.Relates u p d) (s : t.Relates u p' d')
    (e : p = p') (c : Child) : d c = d' c := by
  subst p'
  exact Venue.Flow.ext fun a M => (r a M).unique (s a M) rfl c

abbrev narrowTo (u : VenueTag E Q) (h : n ≤ m) : VenueTag E (Q.narrowTo h) where
  value a := u.value (upSite h a)
  coeff a := u.coeff (upSite h a)
  res {a b} := u.res (a := upSite h a) (b := upSite h b)
  act a _ _ _ hf := u.act (upSite h a) (hf.mono h le_rfl)

theorem narrowTo_child (u : VenueTag E Q) (h : n ≤ m) (c : Child) :
    (u.narrowTo h).child c = (u.child c).narrowTo h := rfl

theorem Relates.widen (u : VenueTag E Q) (h : n ≤ m) :
    (u.narrowTo h).Relates u (Q.widenFlow h) (fun c => (u.child c).widenFlow h) :=
  fun _ _ => FTag.Relates.idMap _

end VenueTag
end BSD.P3.Formal

/-!
# Tagged transport systems

A tagged venue induces tags on systems of any transport. Children
are the systems of the child venue. Compatible on sectors
(both inclusion and projection) and on flow maps.
-/

namespace BSD.P3.Formal

open _root_.CategoryTheory CategoryTheory Limits Raw SharedCat

namespace FTag.Relates

variable {A : Type*} [Category* A] [Abelian A] {x : A} {t : FTag x}
  {e : x ⟶ x} {d : ∀ c, t.child c ⟶ t.child c}
  (r : t.Relates t e d) (S : IdemSplit e) (T : ∀ c, IdemSplit (d c))

/-- Restrict a tag to compatible idempotent summands. -/
abbrev summand (r : t.Relates t e d) (S : IdemSplit e) (T : ∀ c, IdemSplit (d c)) :
    FTag S.obj where
  child c := (T c).obj
  kb := (T .k).map _ t.kb
  ba := (T .b).map _ t.ba
  bf := (T .b).map _ t.bf
  ses := ((T .k).comm (T .b) _ r.kb.symm).isSES ((T .b).comm (T .f) _ r.bf.symm) t.ses
  mono := ((T .b).comm S _ r.ba).mono t.mono

theorem summand_ι :
    (r.summand S T).Relates t S.ι (fun c => (T c).ι) :=
  ⟨((T .k).comm (T .b) _ r.kb.symm).i.symm, ((T .b).comm S _ r.ba).i,
    ((T .b).comm (T .f) _ r.bf.symm).i.symm⟩

theorem summand_π :
    t.Relates (r.summand S T) S.π (fun c => (T c).π) :=
  ⟨((T .k).comm (T .b) _ r.kb.symm).r, ((T .b).comm S _ r.ba).r.symm,
    ((T .b).comm (T .f) _ r.bf.symm).r⟩

theorem summand_ba (h : IsIso t.ba) : IsIso (r.summand S T).ba :=
  letI : Epi (r.summand S T).ba := ((T .b).comm S _ r.ba).epi inferInstance
  letI := (r.summand S T).mono
  isIso_of_mono_of_epi _

end FTag.Relates

abbrev pushSplit {A B : Type*} [Category* A] [Category* B]
    {x : A} {e : x ⟶ x} (E : A ⥤ B) (S : IdemSplit e) : IdemSplit (E.map e) where
  obj := E.obj S.obj
  ι := E.map S.ι
  π := E.map S.π
  ι_π := by rw [← E.map_comp, S.ι_π, E.map_id]
  π_ι := by rw [← E.map_comp, S.π_ι]

namespace VenueTag

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    {E : A ⥤ B} [E.Additive]
    {n m : Node} {live : Set ℝ}
    {P : Venue live A n} {Q : Venue live A m}
    (t : VenueTag E P) (X : Transport n)

theorem projector_relates (a : n.Site live) :
    (t.value a X.A).Relates (t.value a X.A)
      (E.map (X.projector P a)) (fun c => X.projector (t.child c) a) :=
  t.act_relates a (X.label a.val.root_mem a.val.root_mem)

/-- Restrict tags to the transport sector. -/
abbrev sector (a : n.Site live) : FTag (E.obj ((X.system P).obj a)) :=
  (t.projector_relates X a).summand (pushSplit E (X.split P a))
    (fun c => X.split (t.child c) a)

theorem split_ι (a : n.Site live) :
    (t.sector X a).Relates (t.value a X.A)
      (E.map (X.split P a).ι) (fun c => (X.split (t.child c) a).ι) :=
  (t.projector_relates X a).summand_ι (pushSplit E (X.split P a)) _

theorem split_π (a : n.Site live) :
    (t.value a X.A).Relates (t.sector X a)
      (E.map (X.split P a).π) (fun c => (X.split (t.child c) a).π) :=
  (t.projector_relates X a).summand_π (pushSplit E (X.split P a)) _

theorem arrow_relates {a b : n.Site live} (h : a ≤ b) :
    (t.value a X.A).Relates (t.value b X.A)
      (E.map (X.arrow P h)) (fun c => X.arrow (t.child c) h) :=
  (t.res_relates h X.A).compMap (t.act_relates b (X.label (h.1 a.val.root_mem) b.val.root_mem))

theorem map_relates {a b : n.Site live} (f : a ⟶ b) :
    (t.sector X a).Relates (t.sector X b)
      (E.map ((X.system P).map f)) (fun c => (X.system (t.child c)).map f) :=
  (t.split_ι X a).compMap ((t.arrow_relates X (leOfHom f)).compMap (t.split_π X b))

abbrev system : Tags E (X.system P) where
  child c := X.system (t.child c)
  kb := ⟨fun a => (t.sector X a).kb, fun _ _ f => (t.map_relates X f).kb.symm⟩
  ba := ⟨fun a => (t.sector X a).ba, fun _ _ f => (t.map_relates X f).ba⟩
  bf := ⟨fun a => (t.sector X a).bf, fun _ _ f => (t.map_relates X f).bf.symm⟩
  ses := .of_app fun a => (t.sector X a).ses
  mono := (NatTrans.mono_iff_mono_app _).mpr fun a => (t.sector X a).mono

theorem system_ba (h : ∀ a, IsIso (t.value a X.A).ba) : IsIso (t.system X).ba :=
  (NatTrans.isIso_iff_isIso_app _).mpr fun a =>
    (t.projector_relates X a).summand_ba (pushSplit E (X.split P a))
      (fun c => X.split (t.child c) a) (h a)

theorem system_zero (c) (h : ∀ a, IsZero ((t.value a X.A).child c)) :
    IsZero ((t.system X).child c) :=
  Functor.isZero _ fun a => IsZero.of_mono (X.split (t.child c) a).ι (h a)

variable {t X} {u : VenueTag E Q} {Y : Transport m} {p : P.Flow Q} {d}

theorem Relates.entry (r : t.Relates u p d) (f : X.Hom Y) (a : n.Site live) :
    (t.value a X.A).Relates (u.value (upSite p.le a) Y.A)
      (E.map (f.entry p a)) (fun c => f.entry (d c) a) :=
  (r a X.A).compMap (u.act_relates (upSite p.le a) (f.label a.val.root_mem))

theorem Relates.app (r : t.Relates u p d) (f : X.Hom Y) (a : n.Site live) :
    ((t.system X).app a).Relates ((u.system Y).app (upSite p.le a))
      (E.map ((f.systemMap p).app a)) (fun c => (f.systemMap (d c)).app a) :=
  (t.split_ι X a).compMap ((r.entry f a).compMap (u.split_π Y _))

end VenueTag

end BSD.P3.Formal

/-!
# Tests on flag maps

Relations can be tested after projection. The property of preserving
flags can be tested by precomposition, provided the incoming family
is jointly epic on children.
-/

namespace BSD.P3.Formal

open _root_.CategoryTheory CategoryTheory Limits Raw SharedCat

namespace FTag

variable {I J : Type*} {B : Type*} [Category* B] [Abelian B]
    {x y : B} {s : FTag x} {t : FTag y} {Z : I → B}

/-- Test the child arrow identification after a separating family of projections. -/
theorem Relates.of_test {f : x ⟶ y} {d : ∀ c, s.child c ⟶ t.child c}
    (u : ∀ i, FTag (Z i)) (p : ∀ i, y ⟶ Z i)
    (q : ∀ i c, t.child c ⟶ (u i).child c)
    (hp : ∀ i, t.Relates (u i) (p i) (q i))
    (ext_actual : ∀ {z} {a b : z ⟶ y}, (∀ i, a ≫ p i = b ≫ p i) → a = b)
    (ext_child : ∀ (c) {z} {a b : z ⟶ t.child c},
      (∀ i, a ≫ q i c = b ≫ q i c) → a = b)
    (h : ∀ i, s.Relates (u i) (f ≫ p i) (fun c => d c ≫ q i c)) :
    s.Relates t f d where
  kb := ext_child .b fun i => by rw [Category.assoc, (h i).kb, Category.assoc, ← (hp i).kb, Category.assoc]
  ba := ext_actual fun i => by rw [Category.assoc, ← (hp i).ba, ← Category.assoc, (h i).ba, Category.assoc]
  bf := ext_child .f fun i => by rw [Category.assoc, (h i).bf, Category.assoc, ← (hp i).bf, Category.assoc]

theorem Maps.of_test {f : x ⟶ y} {u : ∀ i, FTag (Z i)}
    {p : ∀ i, Z i ⟶ x} (hp : ∀ i, (u i).Maps s (p i))
    (ext : ∀ (c) {z} {a b : s.child c ⟶ z},
      (∀ i, (hp i).child c ≫ a = (hp i).child c ≫ b) → a = b)
    (h : ∀ i, (u i).Maps t (p i ≫ f)) : s.Maps t f := by
  have hk : (s.ka ≫ f) ≫ cokernel.π t.ka = 0 := ext .k fun i => by
    change (hp i).k ≫ _ = _
    rw [Category.assoc, (hp i).ka_assoc, ← Category.assoc (f := p i),
      ← (h i).ka_assoc, cokernel.condition, comp_zero, comp_zero]
  have hb : (s.ba ≫ f) ≫ cokernel.π t.ba = 0 := ext .b fun i => by
    change (hp i).b ≫ _ = _
    rw [Category.assoc, (hp i).ba_assoc, ← Category.assoc (f := p i),
      ← (h i).ba_assoc, cokernel.condition, comp_zero, comp_zero]
  exact .mk _ _ ((IsSES.cokernel _).lift_f _ hk) ((IsSES.cokernel _).lift_f _ hb)

theorem relates_incl {A : Type*} [Category* A] [Preadditive A] {E : A ⥤ B} [E.Additive]
    {a : A} {W : I → A}
    {u : FTag (E.obj a)} {v : ∀ i, FTag (E.obj (W i))}
    {p : ∀ i, a ⟶ W i} {q : ∀ c i, u.child c ⟶ (v i).child c}
    (P : Presents p) (Q : ∀ c, Presents (q c))
    (h : ∀ i, u.Relates (v i) (E.map (p i)) (fun c => q c i))
    (i) :
    (v i).Relates u (E.map (P.incl i)) (fun c => (Q c).incl i) := by
  refine .of_test v _ _ h (fun w => (P.map E).hom_ext w) (fun c _ _ _ w => (Q c).hom_ext w) ?_
  intro j
  rw [← E.map_comp]
  obtain rfl|ne := eq_or_ne i j
  · rw [P.incl_proj, E.map_id]
    exact (Relates.id _).congr rfl (fun c => ((Q c).incl_proj i).symm)
  · rw [P.incl_proj_ne ne, E.map_zero]
    exact (Relates.zero ..).congr rfl (fun c => ((Q c).incl_proj_ne ne).symm)

/-- If projections to sector factors are compatible with tags,
so are the corresponding inclusions. -/
theorem relates_split {A : Type*} [Category* A] [Preadditive A] {E : A ⥤ B} [E.Additive]
    {V : I → A} {W : J → A} {k : J → I}
    {u : ∀ i, FTag (E.obj (V i))} {v : ∀ j, FTag (E.obj (W j))}
    {p : ∀ j, V (k j) ⟶ W j} {q : ∀ c j, (u (k j)).child c ⟶ (v j).child c}
    (P : SplitsOver V k p) (Q : ∀ c, SplitsOver (fun i => (u i).child c) k (q c))
    (h : ∀ j, (u (k j)).Relates (v j) (E.map (p j)) (fun c => q c j))
    (j) :
    (v j).Relates (u (k j)) (E.map (P.incl j)) (fun c => (Q c).incl j) := by
  have eq (i) (z : {j // k j = i}) :
      (u i).Relates (v z.val) (E.map (eqToHom (by rw [z.property]) ≫ p z.val))
        (fun c => eqToHom (by rw [z.property]) ≫ q c z.val) := by
    obtain ⟨l,rfl⟩ := z
    simpa using h l
  exact relates_incl (P (k j)) (fun c => Q c (k j)) (eq (k j)) ⟨j,rfl⟩

end FTag
end BSD.P3.Formal

end OAI.NumberTheory.BirchSwinnertonDyer
