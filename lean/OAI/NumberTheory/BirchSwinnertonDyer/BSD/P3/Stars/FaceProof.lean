module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Vase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Awning

/-!
# Reduction to exact face and fixed root

Given compatible values on small stars at one root on face s,
extend them uniquely to larger stars on that face,
or even on all faces containing s.

First extend directly to stars receiving from a tiny fixed star
(an original star with extra short windows). This is unambiguous:
if two tiny fixed stars share a mask point, we can cover both by
a common sender, using monochrome plateaux in the small horizon.
And every sufficiently short star receives from a tiny fixed one,
using similar plateaux. Now apply extension from thick subloci.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

namespace FaceNarrow

open Real Filter

variable {s : Finset ι} {i : ι} {ℓ : ℝ}

def Here (p : Aster ι G → Prop) (s : Finset ι) (A : Subtype p) := A.val.face = s
def Over (p : Aster ι G → Prop) (s : Finset ι) (A : Subtype p) := s ⊆ A.val.face
def AtRoot (p : Aster ι G → Prop) (s : Finset ι) (i : ι) (A : Subtype p) :=
  A.val.face = s ∧ A.val.root = i

/-- Sender for short stars containing x (or empty). -/
lemma canopy (hi : i ∈ s) (hs : (↑s : Set ι) ⊆ b.axes)
    (pos : 0 < ℓ) (x : Box ι G) (R : ℝ) (hr : 0 ≤ R) :
    ∃ A : Aster ι G, A.face = s ∧ A.root = i ∧ b.Short ℓ A ∧
      ∀ B, s ⊆ B.face → B.Bounded R R → Fine (ℓ/5) B.face B.mask →
        (B.mask.Nonempty → x ∈ B.mask) → A ≤ B := by
  let a (j : ι) : Awning :=
    ⟨⟨x.t j - x.t i - ℓ/5,x.t j - x.t i + ℓ/5,R + exp R * R + 1,
      by linarith,by positivity⟩,ℓ/5,by positivity⟩
  refine ⟨⟨s,i,hi,fun j _ => (a j).window⟩,rfl,rfl,
    ⟨⟨hs,fun j => b.palette.const _⟩,fun j _ => (a j).short G (by
      dsimp [Awning.span,a]; linarith)⟩, ?_⟩
  intro B l k f u
  refine ⟨l, ?_⟩
  intro y hy
  refine ⟨fun j hj => hy.1 j (l hj), ?_⟩
  intro j hj
  change _ + _ < (a j).window (y.t j - y.t i)
  have pi := l hi
  have pj := l hj.1
  have w := abs_lt.mp (f y hy x (u ⟨y,hy⟩) j pj i pi)
  rw [(a j).core (by constructor <;> dsimp [a] <;> linarith)]
  obtain ⟨t,d⟩ := k _ hy
  exact lt_of_le_of_lt
    (add_le_add (d j pj i pi hj.2)
      (mul_le_mul (exp_le_exp.mpr (abs_le.mp (t i pi j pj)).2)
        (d i pi j pj hj.2.symm) (hy.1 _ pi).le (exp_pos _).le))
    (lt_add_one _)

def Tiny (s : Finset ι) (i : ι) (ℓ : ℝ) (A : Subtype p) :=
  AtRoot p s i A ∧ Fine (ℓ/5) A.val.face A.val.mask

lemma sender (hp : Stage b ℓ p) (hi : i ∈ s) (hs : (↑s : Set ι) ⊆ b.axes)
    {B} (k : b'.Short (ℓ/100) B) (l : s ⊆ B.face) :
    ∃ A : Subtype p, Tiny s i ℓ A ∧ A.val ≤ B := by
  have := hp.pos
  obtain ⟨R,r,t⟩ := ((eventually_ge_atTop 0).and k.1.eventually_bounded).exists
  have hh : ∃ x, B.mask.Nonempty → x ∈ B.mask := by
    by_cases h : B.mask.Nonempty
    · exact ⟨_, fun _ => h.choose_spec⟩
    exact ⟨⟨0,0,1⟩,fun j => (h j).elim⟩
  obtain ⟨x,hx⟩ := hh
  obtain ⟨A,f,g,a,u⟩ := canopy hi hs (by positivity : 0 < ℓ/10) x R r
  have fa : Fine (ℓ/5) A.face A.mask :=
    (Aster.fine (by positivity) a.2).weaken (by linarith) le_rfl le_rfl
  have fb : Fine (ℓ/10/5) B.face B.mask :=
    (Aster.fine (by positivity) k.2).weaken (by linarith) le_rfl le_rfl
  exact ⟨⟨A,hp.short_le _ (b.short_le (by linarith) _ a)⟩, ⟨⟨f,g⟩,fa⟩,u B l t fb hx⟩

lemma common (hp : Stage b ℓ p) (hi : i ∈ s)
    {A B : Subtype p} (a : Tiny s i ℓ A) (d : Tiny s i ℓ B)
    {x} (ax : x ∈ A.val.mask) (bx : x ∈ B.val.mask) :
    ∃ C : Subtype p, AtRoot p s i C ∧ C ≤ A ∧ C ≤ B := by
  have v := hp.valid _ A.property
  have w := hp.valid _ B.property
  obtain ⟨R,r,t,u⟩ := ((eventually_ge_atTop 0).and
    (v.eventually_bounded.and w.eventually_bounded)).exists
  obtain ⟨C,f,g,c,k⟩ := canopy hi (a.1.1 ▸ v.1) hp.pos x R r
  exact ⟨⟨_,hp.short_le _ c⟩, ⟨f,g⟩,
    k _ a.1.1.ge t a.2 (fun _ => ax), k _ d.1.1.ge u d.2 (fun _ => bx)⟩

def Direct (p : Aster ι G → Prop) (s : Finset ι) (i : ι) (ℓ : ℝ) (B : Aster ι G) :=
  ∃ A : Subtype p, Tiny s i ℓ A ∧ A.val ≤ B

def ClosedTrim (R : Subtype p → Prop) :=
  ∀ ⦃A B⦄, R A → Trim A.val B.val → R B

variable {R : Subtype p → Prop} {S : Subtype q → Prop}

lemma thick (hp : Stage b ℓ p) (hi : i ∈ s)
    (hs : (↑s : Set ι) ⊆ b'.axes → (↑s : Set ι) ⊆ b.axes)
    (cs : ClosedTrim S) (over : S ≤ Over q s) :
    Thick b' S (fun B => S B ∧ Direct p s i ℓ B.val) where
  sub _ t := t.1
  trim := cs
  short A a := by
    have := hp.pos
    refine ⟨ℓ/100,by positivity,fun B t k => ⟨cs a t, ?_⟩⟩
    have l := over B (cs a t)
    exact sender hp hi (hs (fun _ j => k.1.1 (l j))) k l

variable {X : Subtype q ⥤ C} {T : C}

lemma subdiv (hx : Subdivision X) (le : p ≤ q) : Subdivision ((restrict le).obj X) :=
  ⟨fun A => hx.empty (widen le A),fun c a => hx.pullback c (a.mono le)⟩

lemma value (hp : Stage b ℓ p) (hi : i ∈ s) (le : p ≤ q)
    (hx : Subdivision X) (fix : AtRoot p s i ≤ R)
    (x : Section ((restrict le).obj X) R T)
    (B : Subtype q) (d : Direct p s i ℓ B.val) :
    ∃ f : T ⟶ X.obj B, ∀ A, ∀ a : Tiny s i ℓ A, ∀ g : widen le A ⟶ B,
      x.proj A (fix _ a.1) ≫ X.map g = f := by
  obtain ⟨C,c,k⟩ := d
  let h : widen le C ⟶ B := homOfLE k
  refine ⟨x.proj C (fix _ c.1) ≫ X.map h,?_⟩
  intro A a g
  rcases Set.eq_empty_or_nonempty B.val.mask with z | ⟨y,hy⟩
  · exact (hx.empty B z).eq_of_tgt _ _
  obtain ⟨D,w,l,r⟩ := common hp hi a c (g.le.2 hy) (k.2 hy)
  erw [← x.w (homOfLE l) (fix _ w), ← x.w (homOfLE r) (fix _ w),
    Category.assoc, Category.assoc]
  exact congrArg (x.proj D (fix _ w) ≫ ·)
    ((X.map_comp (homOfLE l : widen le D ⟶ _) g).symm.trans
      (X.map_comp (homOfLE r : widen le D ⟶ _) h))

lemma bijective (hp : Domain b p) (hq : Domain b' q) (hi : i ∈ s)
    (hs : (↑s : Set ι) ⊆ b'.axes → (↑s : Set ι) ⊆ b.axes)
    (le : p ≤ q) (hx : Subdivision X)
    (k : R ≤ S ∘ widen le)
    (cr : ClosedTrim R) (cs : ClosedTrim S)
    (fix : AtRoot p s i ≤ R) (over : S ≤ Over q s) (T) :
    Function.Bijective (fun x : Section X S T => x.narrow le k) := by
  obtain ⟨ℓ,a⟩ := hp
  have w := (thick a hi hs cs over).bijective hq.habitat hx T
  constructor
  · intro x y e
    apply w.injective
    ext B d
    change x.proj _ d.1 = y.proj _ d.1
    obtain ⟨A,t,f⟩ := d.2
    let g : widen le A ⟶ B := homOfLE f
    rw [← x.w g (k _ (fix _ t.1)), ← y.w g (k _ (fix _ t.1))]
    exact congrArg (· ≫ X.map g) (Section.ext_iff_proj.mp e A (fix _ t.1))
  · intro x
    choose p' h using value a hi le hx fix x
    obtain ⟨y,e⟩ := w.surjective ⟨fun B d => p' B d.2, by
      intro B C g d u
      obtain ⟨A,t,k⟩ := d.2
      let f : widen le A ⟶ B := homOfLE k
      erw [← h B _ A t f, Category.assoc, ← X.map_comp f g]
      exact h C _ A t _⟩
    refine ⟨y,?_⟩
    apply ((thick a hi id cr (fun A t => over _ (k _ t))).bijective
      a.domain.habitat (subdiv hx le) T).injective
    ext B d
    obtain ⟨A,t,l⟩ := d.2
    exact (Section.ext_iff_proj.mp e (widen le B) ⟨k _ d.1,d.2⟩).trans
      ((h _ _ A t (homOfLE l)).symm.trans (x.w (homOfLE (l : A ≤ B)) ..))

omit [Group G] in
section
lemma ch : ClosedTrim (Here p s) := fun _ _ a t => t.face.symm.trans a
lemma co : ClosedTrim (Over p s) := fun _ _ a t => Finset.Subset.trans a t.face.le
lemma cf : ClosedTrim (AtRoot p s i) :=
  fun _ _ a t => ⟨ch a.1 t,t.root.symm.trans a.2⟩
lemma fh : AtRoot p s i ≤ Here p s := fun _ a => a.1
lemma ho : Here p s ≤ Over p s := fun _ a => a.ge
end

lemma over_bijective (hp : Domain b p) (hq : Domain b' q) (le : p ≤ q)
    (hx : Subdivision X) (axes : b.axes = b'.axes) (hs : s.Nonempty) (T) :
    Function.Bijective (fun x : Section X (Over q s) T =>
      x.narrow le (show Over p s ≤ _ from fun _ => id)) := by
  obtain ⟨i,hi⟩ := hs
  exact bijective hp hq hi (by rw [axes]; exact id) le hx _ co co (fh.trans ho) le_rfl _

lemma empty_rep (x : Section X (Here q ∅) T) (h : IsZero T) : x.Represents where
  hom_ext _ := h.eq_of_tgt _ _
  liftExists _ := ⟨h.from_ _,fun A a => (A.val.nonempty.ne_empty a).elim⟩

lemma here_rep (hq : Domain b' q) (hx : Subdivision X)
    (hs : s.Nonempty) (x : Section X (Over q s) T) :
    (x.shrink ho).Represents ↔ x.Represents := by
  obtain ⟨i,hi⟩ := hs
  exact x.narrow_represents le_rfl (R := Here q s) ho
    (bijective hq hq hi id _ hx _ ch co fh le_rfl)

end FaceNarrow

namespace Proof
open FaceNarrow

variable {K : Finset ι ⥤ C}

lemma represents_fixed_iff {X : Subtype p ⥤ C} (c : FaceCone X K)
    (hp : Domain b p) (hX : Subdivision X) (s) (i) (hi : i ∈ s) :
    (c.fixed s i).Represents ↔ (c.here s).Represents :=
  (c.here s).narrow_represents le_rfl (R:=AtRoot p s i) fh
    (FaceNarrow.bijective hp hp hi id _ hX _ cf ch le_rfl ho)

lemma represents_over_iff {X : Subtype p ⥤ C} (c : FaceCone X K)
    (hp : Domain b p) (hX : Subdivision X) (s : Finset ι) (hs : s.Nonempty) :
    (c.over s).Represents ↔ (c.here s).Represents :=
  (here_rep hp hX hs (c.over s)).symm

lemma represents_reduce_iff {X : Subtype q ⥤ C} (c : FaceCone X K)
    (hp : Domain b p) (hq : Domain b' q) (le : p ≤ q) (hX : Subdivision X)
    (s : Finset ι) (hs : (↑s : Set ι) ⊆ b'.axes → (↑s : Set ι) ⊆ b.axes) :
    ((c.reduce le).here s).Represents ↔ (c.here s).Represents := by
  obtain rfl|⟨i,hi⟩ := s.eq_empty_or_nonempty
  · exact iff_of_true (empty_rep _ c.empty) (empty_rep _ c.empty)
  exact (c.here s).narrow_represents le (R:=Here p s) (fun _ => id)
    (FaceNarrow.bijective hp hq hi hs _ hX _ ch ch fh ho)


private def zero_leg {X : Subtype p ⥤ C} {R} {T} (h : IsZero T) : Section X R T where
  proj _ _ := h.to_ _
  w _ _ _ := h.eq_of_src _ _

private lemma cone_ext {X : Subtype p ⥤ C} (c d : FaceCone X K)
    (h : ∀ s, c.over s = d.over s) : c = d := by
  cases c; cases d; congr
  funext s; exact congrArg Section.proj (h s)

lemma exists_enlarge {X : Subtype q ⥤ C}
    (hp : Domain b p) (hq : Domain b' q) (le : p ≤ q) (hX : Subdivision X)
    (axes : b.axes = b'.axes) (c : FaceCone ((restrict le).obj X) K) :
    ∃ c' : FaceCone X K, c'.reduce le = c := by
  have a (s) : ∃ x : Section X (Over q s) (K.obj s),
      x.narrow le le_rfl = c.over s := by
    obtain rfl|hs := s.eq_empty_or_nonempty
    · exact ⟨zero_leg c.empty,
        Section.ext_iff_proj.mpr (fun _ _ => c.empty.eq_of_src _ _)⟩
    exact (over_bijective hp hq le hX axes hs _).surjective (c.over s)
  choose x e using a
  refine ⟨⟨c.empty,fun {s} => (x s).proj, ?_, fun {s} _ _ f k => (x s).w f k _⟩,
    cone_ext _ _ e⟩
  intro s t k A h
  obtain rfl|hs := s.eq_empty_or_nonempty
  · exact c.empty.eq_of_src _ _
  let l : Over q t ≤ Over q s := fun _ => k.trans
  suffices (x t).pre (K.map (homOfLE k)) = (x s).shrink l from
    Section.ext_iff_proj.mp this A h
  apply (over_bijective hp hq le hX axes (hs.mono k) _).injective
  change ((x t).narrow le le_rfl).pre _ = ((x s).narrow le le_rfl).shrink (fun _ => k.trans)
  rw [e,e]
  exact Section.ext_iff_proj.mpr (c.map_proj k)

lemma face_nonempty [HasZeroMorphisms C] [HasLimitsOfSize.{0,0} C] {X : Subtype p ⥤ C}
    (hp : Domain b p) (hX : Subdivision X) : Nonempty (FaceLimit X) := by
  have t (s : Finset ι) : ∃ T, ∃ x : Section X (Over p s) T,
      (x.shrink ho).Represents ∧ (s.Nonempty → x.Represents) ∧ (s = ∅ → IsZero T) := by
    obtain rfl|hs := s.eq_empty_or_nonempty
    · have z : IsZero (⊤_ C) :=
        (IsZero.iff_id_eq_zero _).mpr (terminalIsTerminal.hom_ext _ _)
      exact ⟨_,zero_leg z,empty_rep _ z,fun h => (h.ne_empty rfl).elim,fun _ => z⟩
    let V := Vase.chosen X (Over p s)
    exact ⟨_,V.leg,(here_rep hp hX hs _).mpr V.rep, fun _ => V.rep,
      fun e => (hs.ne_empty e).elim⟩
  choose T x p' q z using t
  have a (s t : Finset ι) (l : s ⊆ t) : ∃ f : T s ⟶ T t, ∀ A h,
      f ≫ (x t).proj A h = (x s).proj A (l.trans h) := by
    obtain rfl|hs := s.eq_empty_or_nonempty
    · exact ⟨0,fun _ _ => (z _ rfl).eq_of_src _ _⟩
    exact (q t (hs.mono l)).liftExists ((x s).shrink (fun _ => l.trans))
  choose f k using a
  let D : Finset ι ⥤ C := {
    obj := T
    map l := f _ _ l.le
    map_id _ := (p' _).hom_ext (fun A e => (k _ _ _ A e.ge).trans (Category.id_comp _).symm)
    map_comp _ _ := (p' _).hom_ext (fun A e => by
      rw [Category.assoc]
      simp only [Section.shrink, k])
  }
  let c : FaceCone X D :=
    ⟨z _ rfl, fun {s} => (x s).proj,k _ _, fun {s} _ _ l h => (x s).w l h _⟩
  exact ⟨(show c.Complete from ⟨p',q⟩).toFaceLimit⟩

end Proof

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
