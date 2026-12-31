module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Post
public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Incline.Roll
public import OAI.NumberTheory.Langlands.Probe.Shape
public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.Loan
public import OAI.NumberTheory.Langlands.CpxCost
import OAI.NumberTheory.Langlands.Price.Rank
import OAI.NumberTheory.Langlands.Price.Mass
import OAI.NumberTheory.Langlands.DG.Exact
public import OAI.NumberTheory.Langlands.DG.StableDiag

/-!
# A flattened platform on the paid pencil

Overlap staircase calculus. Reading from left to right:

* a paid object maps to a superposition, isomorphic at left;
* a second paid object maps to a second superposition, isomorphic in middle;
* a flat object maps to these superpositions, isomorphic respectively
  in the middle and on the right.

Construct at the level of the pencil's tester objects; then see it
after applying a representation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Lightbox

open _root_.CategoryTheory DG LatticeModifications Collapse

variable {L : Shape} {A B : DGCat.{0}}

structure Slots (L : Shape) where
  left : L.Obj → Prop
  mid : L.Obj → Prop
  right : L.Obj → Prop

def Slots.Ladder (S : Slots L) {X X' : Diag L A} (f : X ⟶ X') (Y : Diag L A) :=
  ∃ (D D' : Diag L A) (u : X ⟶ D) (u' : X' ⟶ D')
    (v : Y ⟶ D) (e : D ⟶ D'),
    u ≫ e = f ≫ u' ∧
    (∀ x, S.left x → IsIso (atV u x)) ∧
    (∀ x, S.mid x → IsIso (atV v x)) ∧
    (∀ x, S.mid x → IsIso (atV u' x)) ∧
    (∀ x, S.right x → IsIso (atV (v ≫ e) x))

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj


section

variable {C D : Type} [SmallCategory C] [SmallCategory D]
    {X Y Z X' Y' Z' : C} {f : X ⟶ X'} {g : Y ⟶ Y'} {h : Z ⟶ Z'}

/-- Isomorphic arrows. -/
def Like (f : X ⟶ X') (g : Y ⟶ Y') :=
  ∃ (i : X ≅ Y) (j : X' ≅ Y'), i.hom ≫ g = f ≫ j.hom

namespace Like

theorem trans (e : Like f g) (e' : Like g h) : Like f h := by
  obtain ⟨i,j,s⟩ := e
  obtain ⟨a,b,t⟩ := e'
  exact ⟨i ≪≫ a,j ≪≫ b,by rw [Iso.trans_hom,Iso.trans_hom,
    Category.assoc,t,← Category.assoc,s, Category.assoc]⟩

theorem right {g : X ⟶ Y'} (i : X' ≅ Y') (w : f ≫ i.hom = g) : Like f g :=
  ⟨Iso.refl _,i,(Category.id_comp _).trans w.symm⟩

theorem symm (e : Like f g) : Like g f := by
  obtain ⟨i,j,s⟩ := e
  exact ⟨i.symm,j.symm,by rw [Iso.symm_hom,Iso.symm_hom, Iso.inv_comp_eq,
    ← Category.assoc,s, Category.assoc,Iso.hom_inv_id, Category.comp_id]⟩

theorem map (e : Like f g) (F : C ⥤ D) : Like (F.map f) (F.map g) := by
  obtain ⟨i,j,s⟩ := e
  exact ⟨F.mapIso i,F.mapIso j,
    (F.map_comp ..).symm.trans (s ▸ F.map_comp _ _)⟩


theorem aligned (e : Aligned f g) : Like f g := by
  cases e
  exact right (Iso.refl _) (Category.comp_id _)

open Limits in
theorem zero [HasZeroMorphisms C] (e : Like f g) (z : g = 0) : f = 0 := by
  obtain ⟨i,j,s⟩ := e
  rw [← cancel_mono j.hom,← s,z,comp_zero, zero_comp]

end Like
end

namespace Slots.Ladder

variable {S : Slots L} {X X' Z Z' Y : Diag L A} {f : X ⟶ X'} {g : Z ⟶ Z'}

private lemma combine {U V W : Diag L A} (i : U ≅ V) {u : V ⟶ W} {x : L.Obj}
    (h : IsIso (atV u x)) :
    IsIso (atV (i.hom ≫ u) x) := by
  rw [atV_comp]
  have : IsIso (atV i.hom x) := (isoV i x).isIso_hom
  infer_instance

theorem like (h : S.Ladder f Y) (l : Like g f) : S.Ladder g Y := by
  obtain ⟨D,D',u,u',v,e,w,a,b,c,d⟩ := h
  obtain ⟨i,j,s⟩ := l
  exact ⟨D,D',i.hom ≫ u,j.hom ≫ u',v,e,
    by rw [Category.assoc,w,← Category.assoc,s,Category.assoc],
    fun x k => combine i (a x k), b, fun x k => combine j (c x k),d⟩

private lemma post_iso (E : Enh A B) (x) (h : IsIso (atV f x)) :
    IsIso (atV (postMap E f) x) := by
  rw [atV_postMap]
  infer_instance


theorem post (h : S.Ladder f Y) (E : Enh A B) : S.Ladder (postMap E f) (E.comp Y) := by
  obtain ⟨D,D',u,u',v,e,w,a,b,c,d⟩ := h
  exact ⟨_,_,postMap E u,postMap E u',postMap E v,postMap E e,
    by rw [← postMap_comp,w,postMap_comp],
    fun x k => post_iso E x (a x k),
    fun x k => post_iso E x (b x k),
    fun x k => post_iso E x (c x k),
    fun x k => by rw [← postMap_comp]; exact post_iso E x (d x k)⟩

end Slots.Ladder

section

private lemma mark_like (m : Mark A) {X Y : Diag L A} (i : X ≅ Y) :
    Like (m.on X) (m.on Y) := by
  rw [← m.rows_arrow,← m.rows_arrow]
  exact ⟨i,(m.rows L).h.mapIso i,(m.rows L).naturality _⟩

open Incline Incline.Roll

variable {C : Type} [SmallCategory C] [Preadditive C] [Linear ℚ C]

def Steps (S : Slots (cpx C).bar) (l : C → ℤ) (p : Profile) (d : ℚ) :=
  ∀ (x : (cpx C).Obj) i,
    (S.left x → p (l (x.cell i)) ≤ 0) ∧
    (S.mid x → 0 ≤ p (l (x.cell i)) ∧ p (l (x.cell i)) ≤ d) ∧
    (S.right x → d ≤ p (l (x.cell i)))


variable [Stable A] [MoritaLaw]
    {S : Slots (cpx C).bar}
    {P : Enh (cpx C) A} {l : C → ℤ} {R : Incline A} {p : Profile} {d : ℚ}

theorem Steps.ladder (h : Steps S l p d) (r : R.Roll l P) {m}
    (a : R.After m d) : S.Ladder (m.on P) (r.diag p) := by
  let z := horizontal 0
  let w := bump z d
  have wz (n) : w n = d := zero_add d
  have zw : z ≤ w := fun n => (wz n).symm ▸ a.choose
  obtain ⟨j,t⟩ := r.after a z zw
  refine Slots.Ladder.like ?_ ((mark_like m r.at_zero.some.symm).trans (.right j t))
  let pad (v : Profile) : Profile :=
    ⟨fun n => v n ⊔ p n,fun _ _ g => sup_le_sup (v.monotone g) (p.monotone g)⟩
  have e : pad z ≤ pad w := fun n => sup_le_sup (zw n) le_rfl
  have b (v) : v ≤ pad v := fun _ => le_sup_left
  have c : p ≤ pad z := fun _ => le_sup_right
  refine ⟨_,_,r.advance (b z),r.advance (b w),
    r.advance c,r.advance e,by rw [r.trans,r.trans],
    ?_,?_,?_,?_⟩
  · exact fun x g => r.isIso_at _ _ (fun i => (sup_eq_left.mpr ((h x i).1 g)).symm)
  · exact fun x g => r.isIso_at _ _ (fun i => (sup_eq_right.mpr ((h x i).2.1 g).1).symm)
  · exact fun x g => r.isIso_at _ _ (fun i =>
      (sup_eq_left.mpr (((h x i).2.1 g).2.trans (wz _).ge)).symm)
  · intro x g
    rw [r.trans]
    exact r.isIso_at _ _ (fun i => (sup_eq_right.mpr ((wz _).le.trans ((h x i).2.2 g))).symm)

end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Lightbox


end

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Lightbox

open _root_.CategoryTheory DG LatticeModifications Collapse

variable {K L L' : Shape} {A B : DGCat.{0}}

/-- Read a representation via a two-level pencil. -/
@[instance_reducible] def field (P : Diag L (K ⤇ A)) (B : DGCat.{0}) :
    Strict (A ⇉ B) (L ⤇ (K ⤇ B)) :=
  (P.pre _).comp (postFunctor K A B)

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

private lemma pull (P : Diag L (K ⤇ A)) (B : DGCat.{0}) (r : L'.Hom L) :
    field ((r.pull _).obj P) B = (r.pull _).comp (field P B) := by
  rw [field,DGCat.Obj.pull_pre,Strict.comp_assoc,field]

variable {X Y : Enh A B}

lemma pull_aligned (P : Diag L (K ⤇ A)) (r : L'.Hom L) (f : X ⟶ Y) :
    Aligned ((field ((r.pull _).obj P) B).h.map f)
      ((r.pull _).h.map ((field P B).h.map f)) :=
  (Aligned.strict (pull ..) f).trans (Aligned.comp_strict ..)

private lemma quote_align (P : Diag L (K ⤇ A)) (f : X ⟶ Y) :
    Aligned ((field P B).h.map f) (preMap P (post2 K f)) := by
  unfold field
  exact (Aligned.comp_strict ..).trans (((preMap_aligned ..).trans ((post2_aligned ..).map _)).symm)

private lemma back (P : Diag L (K ⤇ A)) (X : Enh A B) (m : Mark A) :
    Aligned ((field P B).h.map (m.before X))
      (postMap (X.post K) ((m.rows K).on P)) :=
  (quote_align P (m.before X)).trans (m.columns P X)


lemma field_obj (F : Diag L (K ⤇ A)) (X : Enh A B) :
    (field F B).obj X = (X.post K).comp F :=
  (Strict.comp_obj _ _ _).trans (congrArg (F.pre _).obj (postFunctor_obj X K))

private lemma back_like (F : Diag L (K ⤇ A)) {m : Mark A}
    {g : X ⟶ Y} (c : Like g (m.before X)) :
    Like ((field F B).h.map g) (postMap (X.post K) ((m.rows K).on F)) :=
  (c.map (field F B).h).trans (.aligned (back F X m))

lemma Slots.Ladder.show {m : Mark A}
    {P F : Diag L (K ⤇ A)} {S : Slots L}
    (h : S.Ladder ((m.rows K).on P) F) {g : X ⟶ Y}
    (c : Like g (m.before X)) :
    S.Ladder ((field P B).h.map g) ((field F B).obj X) := by
  rw [field_obj]
  exact (h.post (X.post K)).like (back_like P c)

lemma Slots.Ladder.through {m : Mark A}
    {r : L'.Hom L} {P : Diag L (K ⤇ A)}
    {F : Diag L' (K ⤇ A)} {S : Slots L'}
    (h : S.Ladder ((m.rows K).on ((r.pull _).obj P)) F)
    {g : X ⟶ Y} (c : Like g (m.before X)) :
    S.Ladder ((r.pull _).h.map ((field P B).h.map g)) ((field F B).h.obj X) :=
  (h.show c).like (.aligned (pull_aligned ..).symm)


private lemma erase {T U : Diag L A} {x} {f : T ⟶ U} {m : Mark B}
    {P : Diag L B} {H : Enh B A}
    (z : m.arrow (P.ob x) = 0) (c : Like f (postMap H (m.on P))) :
    atV f x = 0 := by
  have w := c.map (vert _ x).h
  refine w.zero ?_
  change atV _ _ = _
  rw [atV_postMap,Mark.atV_on,z,Functor.map_zero]

lemma erases (F : Diag L (K ⤇ A)) {m : Mark A}
    {x} (z : (m.rows K).arrow (F.ob x) = 0)
    {g : X ⟶ Y} (c : Like g (m.before X)) :
    atV ((field F B).h.map g) x = 0 :=
  erase z (back_like F c)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Lightbox
end

/-!
# Climbing the flattened pencil

A two-level tester pencil (integer mesh on a paid axis, over an auxiliary
shape). Flatten: at mesh level i relax by i units. This won't in general
preserve analytic mesh relations — the result is only a platform,
on raw line complexes, rather than a probe.
If width per fee is chosen right, this concentrates all the needed overlap
comparisons into a single loan.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Lightbox

open _root_.CategoryTheory DG LatticeModifications Collapse
open Limits Probe Incline

variable (d : Unit → ℕ)

abbrev Row := Unit → ℤ
abbrev Rod := cpx (Probe.Line ℤ d)
abbrev Mill := shape ℤ d
abbrev node (x : Row) : (Rod d).Obj := corner d x
abbrev boundary (x : Row) := ks d x () (h := 1) zero_le_one
@[instance_reducible] def route : (Rod d).bar.Hom (Mill d) := (Probe.spec ℤ d).incl

abbrev top : ℤ := (d () : ℤ) + 1

def loc (a : Probe.Line ℤ d) := a.level ()

lemma rises : Rises (loc d) := by
  intro a b f h
  by_contra n
  apply h
  refine Probe.Line.coeff.injective ?_
  ext m
  exact (n (m.le ())).elim


def survey : Slots (Rod d).bar where
  left y := ∃ x : Row, x () ≤ 0 ∧ y = node d x
  mid y := ∃ x : Row, 0 ≤ x () ∧ x () ≤ top d ∧ y = node d x
  right y := ∃ x : Row, top d ≤ x () ∧ y = node d x

def rise (b : ℚ≥0) : Profile :=
  ⟨fun i => i * (b:ℚ), fun _ _ h => mul_le_mul_of_nonneg_right
    (by exact_mod_cast h) b.property⟩

lemma steps (b : ℚ≥0) : Steps (survey d) (loc d) (rise b) (rise b (top d)) := by
  have z : rise b 0 = 0 := by change (↑(0:ℤ) : ℚ) * _ = 0; norm_num
  intro y i
  refine ⟨?_,?_,?_⟩
  · rintro ⟨x,h,rfl⟩
    exact ((rise b).monotone h).trans z.le
  · rintro ⟨x,l,h,rfl⟩
    exact ⟨z.ge.trans ((rise b).monotone l),(rise b).monotone h⟩
  · rintro ⟨x,h,rfl⟩
    exact (rise b).monotone h

lemma reaches (x : Row) (s) :
    let i := loc d ((boundary d x).cell s)
    x () ≤ i ∧ i ≤ x () + top d := by
  change _ ≤ (Probe.Koszul.level d x () 1 s) () ∧
    (Probe.Koszul.level d x () 1 s) () ≤ _
  simp only [Probe.Koszul.level,Pi.add_apply]

  simpa using And.intro
    (show 0 ≤ ∑ j, Koszul.weight d () (1:ℤ) s j from
      Finset.sum_nonneg fun _ _ => by unfold Koszul.weight; split <;> omega)
    (show ∑ j, Koszul.weight d () (1:ℤ) s j ≤ top d from
      calc
        _ ≤ ∑ _ : Fin (d () + 1), (1:ℤ) :=
          Finset.sum_le_sum fun _ _ => by unfold Koszul.weight; split <;> omega
        _ = _ := by simp [top])

variable {d} {C : DGCat.{0}}

/-- Properties on an auxiliary category (before application of a
representation). The boundary at each address looks regular mod fee. -/
structure Platform (m : Mark C) (P : Diag (Mill d) C)
    (F : Enh (Rod d) C) : Prop where
  ladder : (survey d).Ladder (m.on (((route d).pull C).obj P)) F
  drop x : m.arrow (F.ob (boundary d x)) = 0

lemma platform [MoritaLaw] [Stable C] (P : Diag (Mill d) C)
    (b : ℚ≥0) {R : Incline C} {m}
    (a : R.After m (rise b (top d))) (c : R.Clear (((route d).pull C).obj P)) :
    ∃ F, Platform m P F ∧
      ∀ x, Nonempty (F.ob (node d x) ≅ R.ob (rise b (x ())) (P.ob (corner d x))) := by
  obtain ⟨r⟩ := R.roll _ _ (rises d) c
  refine ⟨r.diag (rise b),⟨(steps d b).ladder r a,?_⟩,fun x => ⟨r.vertex ..⟩⟩

  intro x
  refine r.kill a _ _ (Probe.kills P ..) (rise b (x () + top d))
    (fun i => (rise b).monotone (reaches d x i).2) (fun i => ?_)
  refine le_trans ?_ (add_le_add ((rise b).monotone (reaches d x i).1) le_rfl)
  change (↑(x () + top d) : ℚ) * _ ≤ (x () : ℚ) * _ + (top d : ℚ) * _
  rw [Int.cast_add,add_mul]

private lemma cost {C : TriCat.{0}} (p : Price C) {X Y : C}
    {i : X ⟶ Y} {r : Y ⟶ X} (h : i ≫ r = 𝟙 _) : p.mass X ≤ p.mass Y :=
  p.mass_le_of_r_le fun q => by
    rw [← p.rk_id,← h]
    exact (p.rk_comp_le_right ..).trans (p.rk_le_source ..)

variable [Stable C]

noncomputable def count (d : Unit → ℕ) : ℝ :=
  Fintype.card (Fin (d () + 1) → Bool)

lemma count_pos : 0 < count d :=
  Nat.cast_pos.mpr Fintype.card_pos

lemma cube (p : Price C.triCat) (Y : Enh (Rod d) C) (x : Row) {v : ℝ}
    (c : ∀ y : Row, x () ≤ y () → y () ≤ x () + top d →
      p.mass (Y.ob (node d y)) ≤ v) :
    p.mass (Y.ob (boundary d x)) ≤ count d * v :=
  (p.mass_tw Y.exact _).trans <| calc
    _ ≤ ∑ _ : (boundary d x).idx, v := Finset.sum_le_sum fun i _ =>
      c _ (reaches d x i).1 (reaches d x i).2
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; rfl


private lemma fee {A : DGCat.{0}} [Stable A] {K : Shape} (p : Price C.triCat)
    (F : A.Obj ⥤ Diag K C)
    (ex : @TriCat.Exact A.triCat (K ⤇ C).triCat F)
    {m : Mark A} {X Y} (h : m.Loan Y X)
    (x) (z : atV (F.map (m.arrow X)) x = 0) :
    p.mass ((F.obj X).ob x) ≤ p.mass ((F.obj Y).ob x) := by
  obtain ⟨_,_,t⟩ := h.retract _ (ex.comp (vert C x).exact) (by rw [Functor.comp_map]; exact z)
  exact cost p t

lemma loan {A : DGCat.{0}} [Stable A] (p : Price C.triCat)
    (F : A.Obj ⥤ Enh (Rod d) C)
    (ex : @TriCat.Exact A.triCat (_ ⇉ C).triCat F)
    {m : Mark A} {X Y} (h : m.Loan Y X)
    (x : Row) (z : atV (F.map (m.arrow X)) (boundary d x) = 0)
    {v : ℝ}
    (c : ∀ y : Row, x () ≤ y () → y () ≤ x () + top d →
      p.mass ((F.obj Y).ob (node d y)) ≤ v) :
    p.mass ((F.obj X).ob (boundary d x)) ≤ count d * v :=
  (fee p F ex h _ z).trans (cube p (F.obj Y) _ c)


end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Lightbox
end

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Lightbox

open _root_.CategoryTheory DG LatticeModifications Collapse

variable {d : Unit → ℕ}
    {A C : DGCat.{0}}

/-- Probing with a flattened projection. -/
structure Auditor (m : Mark A) (H : A.Obj ⥤ Diag (Mill d) C)
    (J : A.Obj ⥤ Enh (Rod d) C) : Prop where
  stairs {X Y} (g : X ⟶ Y) : Like g (m.arrow X) →
    (survey d).Ladder (((route d).pull C).h.map (H.map g)) (J.obj X)
  erase X x : atV (J.map (m.arrow X)) (boundary d x) = 0

variable {K : Shape}
    {P : Diag (Mill d) (K ⤇ A)} {F : Enh (Rod d) (K ⤇ A)}

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj Strict.h
set_option backward.isDefEq.lazyProjDelta false in
theorem Platform.audit {m : Mark A} (h : Platform (m.rows K) P F)
    (r : Mark (A ⇉ C)) (mr : ∀ X, Like (r.arrow X) (m.before X)) :
    Auditor r (field P C).h (field F C).h :=
  ⟨fun _ l => h.ladder.through (r := route d) (l.trans (mr _)),
   fun X x => erases F (h.drop x) (mr X)⟩

variable {B : DGCat.{0}}

/-- The mark remains on the original stage.
After mapping to the auditor we still have stairs. -/
lemma Auditor.by {m : Mark A} {H : A.Obj ⥤ Diag (Mill d) C}
    {J} (h : Auditor m H J)
    {n : Mark B} {f : B.Obj ⥤ A.Obj} (b : n.Backs m f) (x) :
    (survey d).Ladder (((route d).pull C).h.map (H.map (f.map (n.arrow x))))
      (J.obj (f.obj x)) := by

  obtain ⟨i,w⟩ := b x
  exact h.stairs _ (.right i w)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Lightbox
