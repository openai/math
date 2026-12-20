module
public import OAI.NumberTheory.BSD.Cat.Ultra.Flatten
public import OAI.NumberTheory.BSD.Cat.Ultra.Square.Basic
public import OAI.NumberTheory.BSD.Cat.Ultra.Square.Monoidal

/-!
# Squares for iterated ultraproducts

1. `Composes.extend`: given a flattening on third transport R in
   the sense of `Composes` (for families with *all* rows admitted),
   extend it to a `Flattens`.
2. `Square.flatten`: a square between flattened transports from
   squares on rows and on outer transports. All horizontal transports
   are assumed ultra; no assumption on vertical maps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport
open Obj Filter BSD
open scoped Topology

variable {ι : Type*} {τ : ι → Type*}
variable {C : (Σ i, τ i) → Stage} {D : ι → Stage} {E : Stage}
variable {P : Transport D E}
variable {u : Ultrafilter ι} {Q : ∀ i, Transport (fun j => C ⟨i,j⟩) (D i)}
variable {R : Transport C E}
variable {X X' X'' : ∀ k, (C k).Obj} {Y Y' Y'' : ∀ i, (D i).Obj} {x x' x'' : E.Obj}


namespace Composes

variable (A : P.Composes Sigma.mk Q R)

/-- A link works if it compares to an all-rows link by arrows in
both directions, transferring identities through both row links and
flat links. -/
def Works (l : Rows u Q X Y) (b : P.Link Y x) (r : R.Link X x) : Prop :=
  ∃ (W : ∀ z, (C z).Obj) (m : ∀ i, (Q i).Link (fun j => W ⟨i,j⟩) (Y i))
    (p : ∀ z, W z ⟶ₒ X z) (q : ∀ z, X z ⟶ₒ W z),
    (Rows.all m).relHom l p (fun i => (Y i).id) ∧ (A.link m b).relHom r p x.id ∧
    l.relHom (.all m) q (fun i => (Y i).id) ∧ r.relHom (A.link m b) q x.id

theorem works_all (l : ∀ i, (Q i).Link (fun j => X ⟨i,j⟩) (Y i)) (b : P.Link Y x) :
    A.Works (.all l) b (A.link (X := X) l b) (u := u) :=
  ⟨X, l, _, _, Rows.rel_id _, Link.rel_id _, Rows.rel_id _, Link.rel_id _⟩

variable {A}
variable {l : Rows u Q X Y} {b : P.Link Y x} {r : R.Link X x}
variable {l' : Rows u Q X' Y'} {b' : P.Link Y' x'} {r' : R.Link X' x'}

section Monoidal

variable [∀ k, (C k).Tensor] [∀ i, (D i).Tensor] [E.Tensor]
variable [P.Monoidal] [∀ i, (Q i).Monoidal] [R.Monoidal]

theorem Works.tens (hm : A.IsMonoidal)
    (hr : A.Works l b r) (hr' : A.Works l' b' r') :
    A.Works (l.tens l') (b.tens b') (r.tens r') := by
  obtain ⟨W,m,p,q,hj,hk,hv,hw⟩ := hr
  obtain ⟨W',m',p',q',hj',hk',hv',hw'⟩ := hr'
  refine ⟨fun z => W z ⊗ₒ W' z, fun i => (m i).tens (m' i),
    fun z => p z ⊗ₕ p' z, fun z => q z ⊗ₕ q' z, ?_, ?_, ?_, ?_⟩
  · exact (Eventually.and hj hj').mono fun _ a _ h => by
      simpa only [id_tens_id] using! (a.1 trivial h.1).tens (a.2 trivial h.2)
  · rw [hm.link_tens]
    simpa only [id_tens_id] using hk.tens hk'
  · exact (Eventually.and hv hv').mono fun _ a h _ => by
      simpa only [id_tens_id] using! (a.1 h.1 trivial).tens (a.2 h.2 trivial)
  · rw [hm.link_tens]
    simpa only [id_tens_id] using hw.tens hw'

end Monoidal

variable {s : ι → ℝ} {v : ∀ i, Ultrafilter (τ i)} {t : ∀ i, τ i → ℝ}
variable {w : (Σ i, τ i) → ℝ}

section

variable [P.Exact]

theorem relHom_eventually (h : P.Ultra u s)
    {m : ∀ i, (Q i).Link (fun j => X ⟨i,j⟩) (Y i)}
    {m' : ∀ i, (Q i).Link (fun j => X' ⟨i,j⟩) (Y' i)}
    {f : ∀ z, X z ⟶ₒ X' z} {g a}
    (hl : (Rows.all m).relHom (.all m') f g (u := u))
    (hb : b.relHom b' g a) :
    (A.link m b).relHom (A.link m' b') f a := by
  let := h.strict
  apply A.relHom (fun i => (m i).rel_map (m' i) _)
  exact h.hom_congr hb (Eventually.mono hl fun i hi => (hi trivial trivial).eq.symm)

theorem Works.relHom (h : P.Ultra u s)
    (hr : A.Works l b r) (hr' : A.Works l' b' r')
    {f g a} (hl : l.relHom l' f g) (hb : b.relHom b' g a) :
    r.relHom r' f a := by
  obtain ⟨W,m,p,q,hj,hk,-,-⟩ := hr
  obtain ⟨W',m',p',q',-,-,hv,hw⟩ := hr'
  exact hw.of_comp_injective Function.injective_id <|
    hk.of_comp_surjective Function.surjective_id <|
      relHom_eventually h (hv.comp (hl.comp hj)) hb

theorem Works.unique (h : P.Ultra u s) {r' : R.Link X x}
    (hr : A.Works l b r) (hr' : A.Works l b r') : r = r' :=
  Link.eq_of_rel_id (Works.relHom h hr hr' l.rel_id b.rel_id)

end

variable [∀ i, (Q i).Exact] (k : ∀ i, (Q i).Ultra (v i) (t i))
variable (A)

include k in
theorem fill (l : Rows u Q X Y) :
    ∃ (W : ∀ z, (C z).Obj) (m : ∀ i, (Q i).Link (fun j => W ⟨i,j⟩) (Y i))
      (p : ∀ z, W z ⟶ₒ X z) (q : ∀ z, X z ⟶ₒ W z),
      (Rows.all m).relHom l p (fun i => (Y i).id) ∧
      l.relHom (.all m) q (fun i => (Y i).id) ∧
      ∀ᶠ z in (uSum u v : Filter _), Function.Bijective (p z) ∧ q z ∘ₒ p z = (W z).id := by
  have aux i : ∃ (W : ∀ j, (C ⟨i,j⟩).Obj) (m : (Q i).Link W (Y i))
      (p : ∀ j, W j ⟶ₒ X ⟨i,j⟩) (q : ∀ j, X ⟨i,j⟩ ⟶ₒ W j), ∀ hi : l.dom i,
      m.relHom (l.link i hi) p (Y i).id ∧
      (l.link i hi).relHom m q (Y i).id ∧
      ∀ j, Function.Bijective (p j) ∧ q j ∘ₒ p j = (W j).id := by
    by_cases hi : l.dom i
    · exact ⟨_, l.link i hi, _, _, fun _ =>
        ⟨Link.rel_id _, Link.rel_id _, fun _ => ⟨Function.bijective_id, rfl⟩⟩⟩
    obtain ⟨W, ⟨m⟩⟩ := (k i).lift (Y i)
    exact ⟨W, m, 0, 0, fun h => (hi h).elim⟩
  choose W m p q h using aux
  exact ⟨fun z => W z.1 z.2, m, fun z => p z.1 z.2, fun z => q z.1 z.2,
    Eventually.of_forall fun i _ hi => (h i hi).1,
    Eventually.of_forall fun i hi _ => (h i hi).2.1,
    eventually_uSum.mpr (l.large.mono fun i hi => .of_forall (h i hi).2.2)⟩

variable [R.Exact] (j : R.Ultra (uSum u v) w)

include k j in
theorem exists_works (l : Rows u Q X Y) (b : P.Link Y x) :
    ∃ r, A.Works l b r := by
  obtain ⟨W,m,p,q,hp,hq,he⟩ := fill k l
  let := j.strict
  obtain ⟨r, hr⟩ := j.exists_patch (A.link m b) p (he.mono fun _ h => h.1) (.refl _)
  refine ⟨r, W, m, p, q, hp, hr, hq, hr.of_comp_surjective Function.surjective_id ?_⟩
  exact j.hom_congr (Link.rel_id _) (he.mono fun _ h => h.2.symm)

variable [P.Exact] (h : P.Ultra u s) (hw : ∀ z, w z = s z.1 * t z.1 z.2)

/-- Extend to partial row links. -/
def extend : P.Flattens u Q R where
  link l b := (A.exists_works k j l b).choose
  relHom := Works.relHom h (A.exists_works k j _ _).choose_spec (A.exists_works k j _ _).choose_spec
  exists_rows a := h.exists_rows k hw (j.bounded a)

theorem works_extend (l : Rows u Q X Y) (b : P.Link Y x) :
    A.Works l b ((A.extend k j h hw).link l b) :=
  (A.exists_works k j l b).choose_spec

theorem extend_link (l : ∀ i, (Q i).Link (fun j => X ⟨i,j⟩) (Y i)) (b : P.Link Y x) :
    (A.extend k j h hw).link (.all l) b = A.link (X := X) l b :=
  Works.unique h (A.works_extend ..) (A.works_all ..)

theorem extend_composes : (A.extend k j h hw).composes = A := by
  suffices ∀ B C : P.Composes Sigma.mk Q R, @Composes.link _ _ _ _ _ _ _ _ _ _ B =
      @Composes.link _ _ _ _ _ _ _ _ _ _ C → B = C by
    apply this
    funext X Y x l b
    exact A.extend_link k j h hw _ _
  rintro ⟨b,_⟩ ⟨c,_⟩ he
  change @b = @c at he
  cases he
  rfl

include k j h hw in
theorem exists_flattens : ∃ B : P.Flattens u Q R, B.composes = A :=
  ⟨_, A.extend_composes k j h hw⟩

variable {A}
variable [∀ z, (C z).Tensor] [∀ i, (D i).Tensor] [E.Tensor]
variable [P.Monoidal] [∀ i, (Q i).Monoidal] [R.Monoidal]

theorem IsMonoidal.extend (hm : A.IsMonoidal) :
    (A.extend k j h hw).IsMonoidal where
  link_unit := by rw [extend_link, hm.link_unit]
  link_tens _ _ _ _ :=
    Works.unique h (A.works_extend ..)
      (Works.tens hm (A.works_extend ..) (A.works_extend ..))

include k j h hw in
theorem IsMonoidal.exists_flattens (hm : A.IsMonoidal) :
    ∃ B : P.Flattens u Q R, B.composes = A ∧ B.IsMonoidal :=
  ⟨_, A.extend_composes k j h hw, hm.extend k j h hw⟩

end Composes

end OAI.NumberTheory.ShaFiniteness.Stage.Transport

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport.Square
open Obj

variable {ι : Type*} {κ : Type*} {C : ι → Stage} {D : κ → Stage} {C' D' : Stage}
variable (ρ : κ → ι) (L : ∀ j, AddFun (C (ρ j)) (D j)) (R : AddFun C' D')
variable (T : Transport C C') (B : Transport D D')

/-- Constructing squares via a candidate for compatibility.
`Test.square`, `Test.compat_iff`.
-/
structure Test where
  rel {X x Y y}
    (l : ∀ j, (L j).Link (X (ρ j)) (Y j)) (r : R.Link x y) (t : T.Link X x) (b : B.Link Y y) : Prop
  exists_bottom {X x} {Y : ∀ j, (D j).Obj} {y}
    (l : ∀ j, (L j).Link (X (ρ j)) (Y j)) (r : R.Link x y) (t : T.Link X x) : ∃ b, rel l r t b
  relHom {X x Y y X' x' Y' y'}
    {l : ∀ j, (L j).Link (X (ρ j)) (Y j)} {r : R.Link x y} {t : T.Link X x} {b : B.Link Y y}
    {l' : ∀ j, (L j).Link (X' (ρ j)) (Y' j)} {r' : R.Link x' y'} {t' : T.Link X' x'} {b' : B.Link Y' y'}
    {f g k m} :
    rel l r t b → rel l' r' t' b' → t.relHom t' f g →
      (∀ j, (l j).relHom (l' j) (f (ρ j)) (k j)) → r.relHom r' g m → b.relHom b' k m

variable {ρ L R T B}

namespace Test

variable (p : Test ρ L R T B)
variable {X X' : ∀ i, (C i).Obj} {x : C'.Obj} {Y : ∀ j, (D j).Obj} {y : D'.Obj}
variable {l : ∀ j, (L j).Link (X (ρ j)) (Y j)} {r : R.Link x y} {t : T.Link X x} {b : B.Link Y y}

def base (h : T.adm X) : B.Link (fun j => (L j).obj (X (ρ j))) (R.obj (T.obj h)) :=
  (p.exists_bottom (fun j => (L j).root _) (R.root _) (T.root h)).choose

theorem rel_base (h : T.adm X) :
    p.rel (fun j => (L j).root _) (R.root _) (T.root h) (p.base h) :=
  (p.exists_bottom ..).choose_spec

def square : Square ρ L R T B where
  adm h := (p.base h).adm
  app h := (p.base h).iso.symm
  naturality h k f := Sq.vinv
    (Sq.mk (p.relHom (p.rel_base h) (p.rel_base k)
      (T.root_rel_map h k f)
      (fun j => (L j).root_rel_map (f (ρ j)))
      (R.root_rel_map _)).comm) |>.w

theorem compat (h : p.rel l r t b) : p.square.Compat l r t b := by
  have hl j : ((L j).root _).relHom (l j) (X (ρ j)).id (l j).iso.hom := by
    apply (AddFun.Link.relHom_iff ..).mpr
    rw [AddFun.map_id, Hom.comp_id]; rfl
  have hr : (R.root _).relHom r t.iso.hom (r.iso.hom ∘ₒ R.map t.iso.hom) :=
    (AddFun.Link.relHom_iff ..).mpr rfl
  exact ⟨(p.relHom (p.rel_base t.adm) h t.root_rel.hom hl hr).eq⟩

theorem compat_iff : p.square.Compat l r t b ↔ p.rel l r t b := by
  refine ⟨fun h => ?_, p.compat⟩
  obtain ⟨b', hb⟩ := p.exists_bottom l r t
  rwa [h.bottom_unique (p.compat hb)]

end Test

end OAI.NumberTheory.ShaFiniteness.Stage.Transport.Square

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport.Square
open Obj Filter BSD

variable {ι : Type*} {τ : ι → Type*}
variable {C C' : (Σ i, τ i) → Stage} {D D' : ι → Stage} {E E' : Stage}
variable {P : Transport D E} {P' : Transport D' E'}
variable {Q : ∀ i, Transport (fun j => C ⟨i,j⟩) (D i)}
variable {Q' : ∀ i, Transport (fun j => C' ⟨i,j⟩) (D' i)}
variable {R : Transport C E} {R' : Transport C' E'}
variable {u : Ultrafilter ι}
variable {L : ∀ z, AddFun (C z) (C' z)} {M : ∀ i, AddFun (D i) (D' i)} {F : AddFun E E'}
variable (σ : ∀ i, Square (fun j => j) (fun j => L ⟨i,j⟩) (M i) (Q i) (Q' i))
variable (ω : Square (fun i => i) M F P P')

/-- Compatibility predicate for flattening monoidal squares,
specified on all-row links. -/
def Matches (A : P.Composes Sigma.mk Q R) (A' : P'.Composes Sigma.mk Q' R')
    (S : Square (fun z => z) L F R R') : Prop :=
  ∀ ⦃X : ∀ z, (C z).Obj⦄ ⦃X' : ∀ z, (C' z).Obj⦄
    ⦃Y : ∀ i, (D i).Obj⦄ ⦃Y' : ∀ i, (D' i).Obj⦄ ⦃x x'⦄
    ⦃l : ∀ z, (L z).Link (X z) (X' z)⦄
    ⦃m : ∀ i, (M i).Link (Y i) (Y' i)⦄ ⦃r : F.Link x x'⦄
    ⦃t : ∀ i, (Q i).Link (fun j => X ⟨i,j⟩) (Y i)⦄
    ⦃t' : ∀ i, (Q' i).Link (fun j => X' ⟨i,j⟩) (Y' i)⦄
    ⦃b : P.Link Y x⦄ ⦃b' : P'.Link Y' x'⦄,
    (∀ i, (σ i).Compat (fun j => l ⟨i,j⟩) (m i) (t i) (t' i)) → ω.Compat m r b b' →
    S.Compat l r (A.link t b) (A'.link t' b')

section

variable (A : P.Flattens u Q R) (A' : P'.Flattens u Q' R')

def flattenTest : Test (fun z => z) L F R R' where
  rel {X x X' x'} l r a a' :=
    ∃ (Y : ∀ i, (D i).Obj) (Y' : ∀ i, (D' i).Obj)
      (m : ∀ i, (M i).Link (Y i) (Y' i))
      (t : Rows u Q X Y) (t' : Rows u Q' X' Y')
      (b : P.Link Y x) (b' : P'.Link Y' x'),
      A.link t b = a ∧ A'.link t' b' = a' ∧ ω.Compat m r b b' ∧
      ∀ᶠ i in (u : Filter ι), ∀ hi hi',
        (σ i).Compat (fun j => l ⟨i,j⟩) (m i) (t.link i hi) (t'.link i hi')
  exists_bottom {X x X' x'} l r a := by
    obtain ⟨Y,t,b,rfl⟩ := A.complete a
    let m i := (M i).root (Y i)
    let t' : Rows u Q' X' _ := ⟨_, t.large, fun i hi =>
      (σ i).bottom (fun j => l ⟨i,j⟩) (m i) (t.link i hi)⟩
    exact ⟨_, Y, _, m, t, t', b, _, rfl, rfl, ω.compat_bottom m r b,
      .of_forall fun i _ _ => (σ i).compat_bottom ..⟩
  relHom {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f _ k n} h h' ht hl hr := by
    obtain ⟨_,_,m₁,t₁,t₁',b₁,b₁',rfl,rfl,c₁,d₁⟩ := h
    obtain ⟨_,_,m₂,t₂,t₂',b₂,b₂',rfl,rfl,c₂,d₂⟩ := h'
    obtain ⟨p, hp⟩ := t₁.exists_map t₂ f
    have e i := (m₁ i).rel_map (m₂ i) (p i)
    refine A'.relHom ?_ ((c₁.relHom c₂ ((A.relHom_iff hp).mp ht) e).mp hr)
    unfold Rows.relHom at hp ⊢
    filter_upwards [d₁, d₂, t₁.large, t₂.large, hp] with i ci cj hi hj hi'
    exact fun h₁ h₂ =>
      ((ci hi h₁).relHom (cj hj h₂) (hi' hi hj) (fun j => hl ⟨i,j⟩)).mp (e i)

def flatten : Square (fun z => z) L F R R' :=
  (flattenTest σ ω A A').square

theorem flatten_matches :
    Matches σ ω A.composes A'.composes (flatten σ ω A A') := by
  intro X X' Y Y' x x' l m r t t' b b' h k
  exact (flattenTest σ ω A A').compat
    ⟨Y, Y', m, .all t, .all t', b, b', rfl, rfl, k, .of_forall fun i _ _ => h i⟩

variable [∀ z, (C z).Tensor] [∀ z, (C' z).Tensor]
variable [∀ i, (D i).Tensor] [∀ i, (D' i).Tensor] [E.Tensor] [E'.Tensor]
variable [∀ z, (L z).Monoidal] [∀ i, (M i).Monoidal] [F.Monoidal]
variable [P.Monoidal] [∀ i, (Q i).Monoidal] [R.Monoidal]
variable [P'.Monoidal] [∀ i, (Q' i).Monoidal] [R'.Monoidal]

variable {σ ω A A'}

theorem IsMonoidal.flatten (h : ∀ i, (σ i).IsMonoidal) (k : ω.IsMonoidal)
    (p : A.IsMonoidal) (q : A'.IsMonoidal) :
    (flatten σ ω A A').IsMonoidal where
  unit := by
    rw [← p.composes.link_unit, ← q.composes.link_unit]
    exact flatten_matches σ ω A A' (fun i => (h i).unit) k.unit
  tens g g' := by
    unfold Square.flatten at g g' ⊢
    rw [Test.compat_iff] at g g' ⊢
    obtain ⟨_,_,m₁,t₁,t₁',b₁,b₁',rfl,rfl,c₁,d₁⟩ := g
    obtain ⟨_,_,m₂,t₂,t₂',b₂,b₂',rfl,rfl,c₂,d₂⟩ := g'
    exact ⟨_, _, fun i => (m₁ i).tens (m₂ i), t₁.tens t₂, t₁'.tens t₂',
      b₁.tens b₂, b₁'.tens b₂', p.link_tens .., q.link_tens .., k.tens c₁ c₂,
      (d₁.and d₂).mono fun i d hi hi' => (h i).tens (d.1 hi.1 hi'.1) (d.2 hi.2 hi'.2)⟩

end

variable [∀ z, (C z).Tensor] [∀ z, (C' z).Tensor]
variable [∀ i, (D i).Tensor] [∀ i, (D' i).Tensor] [E.Tensor] [E'.Tensor]
variable [∀ z, (L z).Monoidal] [∀ i, (M i).Monoidal] [F.Monoidal]
variable [P.Monoidal] [∀ i, (Q i).Monoidal] [R.Monoidal]
variable [P'.Monoidal] [∀ i, (Q' i).Monoidal] [R'.Monoidal]
variable [P.Exact] [∀ i, (Q i).Exact] [R.Exact]
variable [P'.Exact] [∀ i, (Q' i).Exact] [R'.Exact]
variable {σ ω}

/-- If two flattenings agree with composition, monoidally,
there is a square on the flattenings matching the constituent squares. -/
theorem exists_flatten {v : ∀ i, Ultrafilter (τ i)}
    {A : P.Composes Sigma.mk Q R} {A' : P'.Composes Sigma.mk Q' R'}
    (hP : P.Ultra u) (hQ : ∀ i, (Q i).Ultra (v i)) (hR : R.Ultra (uSum u v))
    (hP' : P'.Ultra u) (hQ' : ∀ i, (Q' i).Ultra (v i)) (hR' : R'.Ultra (uSum u v))
    (p : A.IsMonoidal) (q : A'.IsMonoidal)
    (h : ∀ i, (σ i).IsMonoidal) (k : ω.IsMonoidal) :
    ∃ S : Square (fun z => z) L F R R', Matches σ ω A A' S ∧ S.IsMonoidal := by
  obtain ⟨B, rfl, g⟩ := p.exists_flattens hQ hR hP (fun _ => (one_mul _).symm)
  obtain ⟨B', rfl, g'⟩ := q.exists_flattens hQ' hR' hP' (fun _ => (one_mul _).symm)
  exact ⟨flatten σ ω B B', flatten_matches σ ω B B', IsMonoidal.flatten h k g g'⟩

end OAI.NumberTheory.ShaFiniteness.Stage.Transport.Square
