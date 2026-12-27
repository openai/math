module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Regular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Put
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.WindInterval
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
import Mathlib.CategoryTheory.Abelian.CommSq
import OAI.NumberTheory.BirchSwinnertonDyer.FiberKernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Preservation
import OAI.NumberTheory.BirchSwinnertonDyer.LongExact


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

open SharedCat

namespace Mayer

section

variable [Abelian C]

lemma ses {P L R M : C} {l : P ⟶ L} {r : P ⟶ R} {f : L ⟶ M} {g : R ⟶ M}
    (pb : IsPullback l r f g) (epi : Epi f) :
    IsSES (biprod.lift l r) (biprod.desc f (-g)) := by
  have ep : Epi (biprod.desc f (-g)) := epi_of_epi_fac (biprod.inl_desc f (-g))
  have t : pb.shortComplex'.ShortExact :=
    { exact := pb.exact_shortComplex'
      mono_f := pb.mono_shortComplex'_f
      epi_g := ep }
  exact t.ses


variable {D : Type u'} [Category.{v'} D] [Abelian D]

lemma exactAt (F : C ⥤ CochainComplex D ℤ) [F.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {P L R M : C} {l : P ⟶ L} {r : P ⟶ R} {f : L ⟶ M} {g : R ⟶ M}
    (pb : IsPullback l r f g) (epi : Epi f) (n : ℤ)
    (left : (F.obj L).ExactAt n) (right : (F.obj R).ExactAt n)
    (overlap : (F.obj M).ExactAt (n-1)) :
    (F.obj P).ExactAt n :=
  ((ses pb epi).map F).les.exactAt₁ n overlap
    (((IsSES.biprod_inl L R).map F).les.exactAt₂ n left right)

end

/-- Possibly degenerate subdivision. -/
def Square (A B D E : Subtype p) :=
  CutLike A.val B.val D.val E.val ∨ (A = B ∧ A = D ∧ A = E)

namespace Square

variable {A B D E : Subtype p}

lemma arrows (h : Square A B D E) : A ≤ B ∧ A ≤ D ∧ B ≤ E ∧ D ≤ E := by
  obtain h|⟨rfl,rfl,rfl⟩ := h
  · exact ⟨h.left,h.right,h.ml,h.mr⟩
  · simp

omit [Group G] in
lemma same (h : Square A B D E) : B.val.face = E.val.face ∧ B.val.root = E.val.root := by
  rcases h with ⟨c,_,b,_,e⟩|⟨rfl,rfl,rfl⟩
  · rw [← b, ← e]; exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩

lemma pb (h : Square A B D E)
    {X : Subtype p ⥤ C} (hx : Subdivision X)
    (l : A ⟶ B) (r : A ⟶ D) (u : B ⟶ E) (v : D ⟶ E) :
    IsPullback (X.map l) (X.map r) (X.map u) (X.map v) := by
  rcases h with h|⟨rfl,rfl,rfl⟩
  · exact h.pb hx l r u v
  · rw [Subsingleton.elim l (𝟙 _),Subsingleton.elim r (𝟙 _),
      Subsingleton.elim u (𝟙 _),Subsingleton.elim v (𝟙 _)]
    exact .of_horiz_isIso ⟨rfl⟩

end Square

section
variable [Abelian C] [LinearOrder ι] {J : Finset ι}

def Pass (X : Subtype p ⥤ C) (e : Insertion p J) : Prop :=
  ∀ n : ℤ, n < J.card → ((cubeFr J).cochain (e.diagram X)).ExactAt n

lemma Pass.square {X : Subtype p ⥤ C} (hx : Subdivision X) (ep : EpicShrink X)
    {e a b c : Insertion p J}
    (sq : ∀ j, Square (e.stars.obj j) (a.stars.obj j) (b.stars.obj j) (c.stars.obj j))
    (left : Pass X a) (right : Pass X b) (overlap : Pass X c) :
    Pass X e := by
  let l : e.stars ⟶ a.stars := { app j := homOfLE (sq j).arrows.1 }
  let r : e.stars ⟶ b.stars := { app j := homOfLE (sq j).arrows.2.1 }
  let f : a.stars ⟶ c.stars := { app j := homOfLE (sq j).arrows.2.2.1 }

  let g : b.stars ⟶ c.stars := { app j := homOfLE (sq j).arrows.2.2.2 }
  have pb : IsPullback (Functor.whiskerRight l X) (Functor.whiskerRight r X)
      (Functor.whiskerRight f X) (Functor.whiskerRight g X) :=
    .of_forall_isPullback_app fun j => (sq j).pb hx _ _ _ _
  intro n hn
  exact exactAt (cubeFr J).cochainFunctor pb
    ((NatTrans.epi_iff_epi_app _).mpr (fun j => ep (f.app j) (sq j).same.1 (sq j).same.2))
    n (left _ hn) (right _ hn) (overlap _ (by omega))

end

end Mayer

omit [Group G] in
section

namespace Aster

variable {A : Aster ι G} {i : ι} {s : Finset ι}

lemma put_old (w) (h : A.Leaf i) : (A.put w s).Leaf i :=
  ⟨(mem_put ..).mpr (.inl h.1),h.2⟩

lemma put_setWind (w) (u) (hi : i ∉ s) :
    (A.setWind i u).put w s = (A.put w s).setWind i u := by
  classical
  refine Aster.ext rfl rfl ?_
  funext j
  obtain rfl|n := eq_or_ne j i
  · simp [put_wind,hi]
  · rw [setWind_wind_of_ne _ n,put_wind,put_wind,setWind_wind_of_ne _ n]

end Aster

lemma BinaryCut.put_like (c : BinaryCut ι G) (w) {s} (hi : c.i ∉ s) :
    CutLike (c.parent.put w s) (c.left.put w s) (c.right.put w s) (c.meet.put w s) := by
  classical
  let e : BinaryCut ι G := {
    c with
    parent := c.parent.put w s
    leaf := Aster.put_old _ c.leaf
    hi := by rw [Aster.put_wind,_root_.ite_eq_right hi]; exact c.hi
  }
  exact ⟨e,rfl,(Aster.put_setWind _ _ hi).symm,(Aster.put_setWind _ _ hi).symm,
    (Aster.put_setWind _ _ hi).symm⟩

lemma Habitat.put_down (hp : Habitat b p) {A : Aster ι G} {i} (hi : A.Leaf i)
    {w} {J : Finset ι} (n : i ∉ J) (good : ∀ s, s ⊆ J → p (A.put w s))
    {u} (k : b.palette.good u) (le : u ≤ A.wind i) :
    ∀ s, s ⊆ J → p ((A.setWind i u).put w s) := by
  classical
  intro s sub
  have h : i ∉ s := mt (@sub i) n
  rw [Aster.put_setWind _ _ h]
  exact hp.down (good s sub) (Aster.put_old w hi) k (by rwa [Aster.put_wind,_root_.ite_eq_right h])

end

namespace Mayer

variable [Abelian C] [LinearOrder ι] {J : Finset ι} {X : Subtype p ⥤ C}

lemma Pass.induction (hp : Habitat b p) (hx : Subdivision X) (ep : EpicShrink X)
    {d : ℝ} (pos : 0 < d) (w)
    (short : ∀ (e : Insertion p J), e.w = w → b.Short d e.base → Pass X e) :
    ∀ (e : Insertion p J), e.w = w → Pass X e := by
  suffices ∀ A : Subtype p, ∀ dj g, Pass X (⟨A.val,w,dj,g⟩ : Insertion p J) by
    rintro ⟨A,u,dj,g⟩ h
    change u = w at h
    subst u
    exact this ⟨A,g ∅ (Finset.empty_subset _)⟩ dj g
  refine hp.uniform pos _ (fun A s dj g => short _ rfl s) ?_
  intro c k _ l r m dj g
  have n := Finset.disjoint_left.mp dj c.leaf.1
  obtain ⟨u,v,t⟩ := (k.mono hp.valid).palette
  refine Pass.square hx ep ?_ (l dj (hp.put_down c.leaf n g u c.u_le))
    (r dj (hp.put_down c.leaf n g v c.v_le))
    (m dj (hp.put_down c.leaf n g t (c.both_u.trans c.u_le)))
  intro s
  exact Or.inl (c.put_like w (fun h => n (s.property h)))

end Mayer

namespace Proof

variable [Abelian C] [LinearOrder ι] {X : Subtype p ⥤ C}
variable {ℓ : ℝ} {bw : ι → ℝ}

lemma span_insert (h : Span b p q ℓ) (s : AcyclicInsert X ℓ bw)
    (E : Extension X h.incl) (k : EpicShrink E.wide) :
    AcyclicInsert E.wide ℓ bw := by
  intro J e big
  refine Mayer.Pass.induction h.large E.subdiv k h.pos e.w ?_ e rfl
  intro a w t
  have r : a.Large ℓ bw := by intro i hi; rw [w]; exact big i hi
  have g j (sub : j ⊆ J) : p (a.base.put a.w j) :=
    h.cover (a.good j sub)
      ⟨h.large.valid _ (a.good j sub),
       Aster.put_leaves (P:=fun _ => ShortWind ℓ) t.2 (fun i hi => (r i (sub hi)).1.1)⟩
  exact s.transport E.iso.symm { a with good := g } r

lemma insert_extend (h : Stage b ℓ p) (E : Extension X h.valid)
    (s : AcyclicInsert X ℓ bw) (k : EpicShrink E.wide) :
    AcyclicInsert E.wide ℓ bw :=
  span_insert h.span s E k

end Proof

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
