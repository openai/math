module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BaseEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Class
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.PathsSpec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Combine
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ConeLes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rect

/-! # Constant roofs from cones -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open CategoryTheory

open Common
open scoped Common.Analytic
namespace Dia

section
variable {A B : Type*} [Category* A] [Category* B] {L : A ⥤ B} {R : B ⥤ A} (u : L ⊣ R)

private lemma triangle_left (D : Dia A) :
    (D.nat u.unit).map L ≫ᵈ (D.map L).nat u.counit = (D.map L).id := by
  let v : L ⟶ L ⋙ R ⋙ L := Functor.whiskerRight u.unit L
  let w : L ⋙ R ⋙ L ⟶ L := L.whiskerLeft u.counit
  have h : v ≫ w = 𝟙 L := NatTrans.ext (funext u.left_triangle_components)
  exact (D.nat_comp v w).symm.trans (congrArg D.nat h)

private lemma triangle_right (E : Dia B) :
    (E.map R).nat u.unit ≫ᵈ (E.nat u.counit).map R = (E.map R).id := by
  let v : R ⟶ R ⋙ L ⋙ R := R.whiskerLeft u.unit
  let w : R ⋙ L ⋙ R ⟶ R := Functor.whiskerRight u.counit R
  have h : v ≫ w = 𝟙 R := NatTrans.ext (funext u.right_triangle_components)
  exact (E.nat_comp v w).symm.trans (congrArg E.nat h)

abbrev Hom.adj {D : Dia A} {E : Dia B} (g : D.map L ⟶ᵈ E) :
    D ⟶ᵈ E.map R :=
  D.nat u.unit ≫ᵈ g.map R

lemma Hom.adj_counit {D : Dia A} {E : Dia B} (g : D.map L ⟶ᵈ E) :
    (g.adj u).map L ≫ᵈ E.nat u.counit = g := by
  erw [Hom.adj, Hom.map_post, Hom.post_assoc, naturality₀ g u.counit,
    ← Hom.post_assoc, triangle_left]

  exact g.id_post

end

variable {k R S : Type} [CommRing k] [CommRing R] [CommRing S]
variable (a : k →+* R) (ha : a.Smooth)

lemma fiberRestrict_counit (B : Dia (QP k)) {q : k →+* S} (x : (Sch.spec a).pt q) :
    (B.bc a).fiberRestrict a ha x ≫ᵈ (B.restrictCounit a ha).bc q =
      (B.bcTransport x.2).hom := by
  obtain ⟨b,rfl⟩ := x
  let u := QP.restrictAdj a ha
  have eq : (B.bc a).restrictIncl a ha ≫ᵈ (B.restrictCounit a ha).bc a =
      (B.bc a).id :=
    triangle_right u B
  rw [bcTransport_rfl]
  exact (Hom.map_post _ _ (QP.baseChange b)).symm.trans
    (congrArg (fun g => g.bc b) eq)


variable (x : (Sch.spec a).pt (.id k))
variable {D : Dia (QP R)} {B : Dia (QP k)}

/-- Inclusion from fiber at a rational point. -/
abbrev includeFiber (D : Dia (QP R)) (a : k →+* R) (ha : a.Smooth)
    (x : (Sch.spec a).pt (.id k)) :
    D.bc x.1 ⟶ᵈ D.restrict a ha :=
  D.fiberRestrict a ha x

/-- Adjunction producing a constant roof. -/
lemma ledge_adjunction (g : D.restrict a ha ⟶ᵈ B) :
    ∃ (f : D ⟶ᵈ B.bc a) (r : (B.bc a).restrict a ha ⟶ᵈ (B.bc a).bc x.1)
      (e : B.Iso ((B.bc a).bc x.1)),
      ((B.bc a).includeFiber a ha x ≫ᵈ r) = ((B.bc a).bc x.1).id ∧
      (f.restrict a ha ≫ᵈ r) = g ≫ᵈ e.hom := by
  let e : ((B.bc a).bc x.1).Iso B := B.bcTransport x.2
  refine ⟨g.adj (QP.restrictAdj a ha), B.restrictCounit a ha ≫ᵈ e.inv, e.symm, ?_, ?_⟩
  · have h : (B.bc a).includeFiber a ha x ≫ᵈ B.restrictCounit a ha = e.hom :=
      fiberRestrict_counit ..
    rw [← Hom.post_assoc, h, e.hom_inv]
  · rw [← Hom.post_assoc]
    exact congrArg (· ≫ᵈ e.inv) (g.adj_counit (QP.restrictAdj a ha))

private lemma exact_post {A D E C : Dia (QP k)} (u : A ⟶ᵈ D)
    (b : ConeView u C) (z : C.Iso E) (e : k →+* ℂ) :
    Function.Exact (((b.ι ≫ᵈ z.hom).pt e).B ℚ) ((u.pt e).B ℚ) := by
  let F := QP.ptFunctor e
  unfold Hom.pt Hom.B
  rw [Hom.map_post, Hom.ev_post]
  have hz := (z.map F).ev_bijective (Sing ℚ)
  have hb := ((b.map F).les (Sing ℚ)).left
  intro y
  refine (hb y).trans ?_
  exact hz.2.exists

lemma threaded_bc_spec (B : Dia (QP k)) (e : k →+* ℂ) :
    (B.bc a).Threaded (.spec a e) := by
  apply Threaded.bc
  exact (B.fibered_const e).threaded.of_eq _ _root_.id (fun y => y.2) continuous_id


section
variable (e : k →+* ℂ) (i : ℤ)

abbrev height (D : Dia (QP k)) (e : k →+* ℂ) (i : ℤ) : Type :=
  ((D.pt e).B ℚ).slice i

variable {A B C D : Dia (QP k)}

abbrev Hom.height (f : A ⟶ᵈ B) (e : k →+* ℂ) (i : ℤ) :
    B.height e i →ₗ[ℚ] A.height e i :=
  ((f.pt e).B ℚ).sliceQ i

lemma Hom.height_post (f : A ⟶ᵈ B) (g : B ⟶ᵈ C) (x) :
    (f ≫ᵈ g).height e i x = f.height e i (g.height e i x) := by
  unfold height pt Hom.B
  rw [map_post,ev_post]
  rfl

lemma Hom.height_id (A : Dia (QP k)) (x) : A.id.height e i x = x := by
  unfold height pt Hom.B
  rw [map_id,ev_id]
  rfl

lemma Hom.height_add (f g : A ⟶ᵈ B) (x) :
    (f + g).height e i x = f.height e i x + g.height e i x := by
  unfold height pt Hom.B
  rw [Hom.map_add,ev_add]
  rfl

lemma Hom.height_zero (x) : (0 : A ⟶ᵈ B).height e i x = 0 := by
  unfold height pt Hom.B
  rw [Hom.map_zero,ev_zero]
  rfl

theorem height_lift (f : A ⟶ᵈ B) (g : A ⟶ᵈ C) (x) :
    (plusLift f g).height e i x =
      f.height e i ((B.inl C).height e i x) + g.height e i ((B.inr C).height e i x) := by
  rw [plusLift,Hom.height_add,Hom.height_post,Hom.height_post]

theorem height_plus_zero (x : (B.plus C).height e i) :
    (B.inl C).height e i x = 0 ∧ (B.inr C).height e i x = 0 ↔ x = 0 := by
  constructor
  · rintro ⟨l,r⟩
    rw [← Hom.height_id _ _ _ x, ← plus_total, Hom.height_add, Hom.height_post,Hom.height_post,
      l,r,map_zero,map_zero,add_zero]
  · rintro rfl; simp

open Function

theorem height_joint {f : A ⟶ᵈ B} {g : A ⟶ᵈ C} {m : B.plus C ⟶ᵈ D}
    (h : Exact (m.height e i) ((plusLift f g).height e i))
    (x y) :
    f.height e i x + g.height e i y = 0 ↔
      ∃ z, (B.inl C).height e i (m.height e i z) = x ∧ (B.inr C).height e i (m.height e i z) = y := by
  constructor
  · intro a
    let w := (B.plusFst C).height e i x + (B.plusSnd C).height e i y
    have l : (B.inl C).height e i w = x := by
      unfold w
      rw [map_add, ← Hom.height_post, ← Hom.height_post, inl_fst,inl_snd,
        Hom.height_id,Hom.height_zero,add_zero]
    have r : (B.inr C).height e i w = y := by
      unfold w
      rw [map_add, ← Hom.height_post, ← Hom.height_post, inr_fst,inr_snd,
        Hom.height_id,Hom.height_zero,zero_add]
    obtain ⟨z,hz⟩ := (h w).mp (by rw [height_lift,l,r,a])
    exact ⟨z,by rw [hz,l],by rw [hz,r]⟩
  · rintro ⟨z,rfl,rfl⟩
    rw [← height_lift,h.apply_apply_eq_zero]

theorem height_joint_left {f : A ⟶ᵈ B} {g : A ⟶ᵈ C} {m : B.plus C ⟶ᵈ D}
    (h : Exact (m.height e i) ((plusLift f g).height e i))
    (x) :
    f.height e i x ∈ (g.height e i).range ↔ x ∈ ((B.inl C ≫ᵈ m).height e i).range := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨z,l,_⟩ := (height_joint _ _ h x (-y)).mp (by rw [map_neg,hy,add_neg_cancel])
    exact ⟨z,by rw [Hom.height_post,l]⟩
  · rintro ⟨z,rfl⟩
    rw [Hom.height_post]
    refine ⟨-((B.inr C).height e i (m.height e i z)),?_⟩
    rw [map_neg,eq_comm, ← add_eq_zero_iff_eq_neg]
    exact (height_joint _ _ h _ _).mpr ⟨z,rfl,rfl⟩

end

section
variable {X : Type} [TopologicalSpace X] (τ : Param R X) (t : X)

variable {F C Q : Dia (QP R)}

abbrev roofB (w : F.restrict a ha ⟶ᵈ Q.bc x.1) (e : k →+* ℂ) :
    ((Q.pt (e.comp x.1)).B ℚ).Hom ((F.total (.spec a e)).B ℚ) :=
  (w.pt e).B ℚ

/-- The first constant roof, at one place. All classes of Q-fiber
lift to Q-total; composite g to F-total has image precisely those
classes coming on F-fiber from C-fiber. -/
structure Ledge (f : F ⟶ᵈ C) (l : F ⟶ᵈ Q)
    (g : ((Q.pt (τ t)).B ℚ).Hom ((F.total τ).B ℚ)) : Prop where
  threaded : Q.Threaded τ
  lifts : ∃ u : ((Q.pt (τ t)).B ℚ).Hom ((Q.total τ).B ℚ),
    (∀ z, Q.toFiber τ ℚ t (u z) = z) ∧
    ∀ z, (l.total τ).B ℚ (u z) = g z
  image (i : ℤ) (z) :
    (F.toFiber τ ℚ t).sliceQ i z ∈ (f.height (τ t) i).range ↔ z ∈ (g.sliceQ i).range

variable {τ t} {f : F ⟶ᵈ C} {l : F ⟶ᵈ Q}
variable {g : ((Q.pt (τ t)).B ℚ).Hom ((F.total τ).B ℚ)}
variable (h : Ledge τ t f l g)
include h

lemma Ledge.down (i) (z) :
    l.height (τ t) i z = (F.toFiber τ ℚ t).sliceQ i (g.sliceQ i z) := by

  obtain ⟨u,p,q⟩ := h.lifts
  have en := toFiber_natural τ ℚ l t (u z)
  rw [p,q] at en
  exact Subtype.ext en

lemma Ledge.zero (i) (van : Subsingleton (C.height (τ t) i)) (z) :
    (plusLift l f).height (τ t) i z = 0 := by
  let x := (Q.inl C).height (τ t) i z
  obtain ⟨y,e⟩ := (h.image _ _).mpr ⟨x,rfl⟩
  rw [height_lift,h.down,← e,← map_add,van.elim (_ + _) 0,map_zero]

end

variable {F C Q : Dia (QP R)}
variable (f : F ⟶ᵈ C)

private lemma ledge_square (e : k →+* ℂ) (l : F ⟶ᵈ Q) (t : Q.Threaded (.spec a e))
    (r : Q.restrict a ha ⟶ᵈ Q.bc x.1)
    (hr : Q.includeFiber a ha x ≫ᵈ r = (Q.bc x.1).id)
    (im : ∀ i z, (F.includeFiber a ha x).height e i z ∈ ((f.bc x.1).height e i).range ↔
      z ∈ ((l.restrict a ha ≫ᵈ r).height e i).range) :
    Ledge (.spec a e) ((Sch.spec a).map e rfl x) f l
      (roofB a ha x (l.restrict a ha ≫ᵈ r) e) := by
  refine ⟨t,⟨roofB a ha x r e, ?_, ?_⟩,im⟩

  · have p := congrArg (fun u => ((Hom.pt u e).B ℚ)) hr
    unfold Hom.pt Hom.B at p
    rw [Hom.map_post, Hom.map_id, Hom.ev_post, Hom.ev_id] at p
    intro z
    exact DFunLike.congr_fun p z
  · have p := congrArg (fun u => u.B ℚ)
      (Hom.map_post (l.restrict a ha) r (QP.ptFunctor e))
    unfold Hom.B at p
    rw [Hom.ev_post] at p
    intro z
    exact DFunLike.congr_fun p.symm z
private theorem ledge_of_cone
    (c : ConeView (plusLift (F.includeFiber a ha x) (f.bc x.1)) B) :
    ∃ (Q : Dia (QP R)) (l : F ⟶ᵈ Q) (w : F.restrict a ha ⟶ᵈ Q.bc x.1),
      ∀ e : k →+* ℂ, Ledge (.spec a e) ((Sch.spec a).map e rfl x) f l (roofB a ha x w e) := by
  obtain ⟨l,r,z,hr,hz⟩ := ledge_adjunction a ha x ((F.restrict a ha).inl _ ≫ᵈ c.ι)
    (D := F)
  refine ⟨_, l, l.restrict a ha ≫ᵈ r, fun e =>
    ledge_square a ha x f e l (threaded_bc_spec a B e) r hr ?_⟩
  rw [hz,Hom.post_assoc]
  intro i
  exact height_joint_left e i (DG.exact_iff_slice.mp (exact_post _ c z e) i)

theorem exists_ledge :
    ∃ (Q : Dia (QP R)) (l : F ⟶ᵈ Q) (w : F.restrict a ha ⟶ᵈ Q.bc x.1),
      ∀ e : k →+* ℂ, Ledge (.spec a e) ((Sch.spec a).map e rfl x) f l (roofB a ha x w e) :=
  ledge_of_cone _ _ _ _ (plusLift (F.includeFiber a ha x) (f.bc x.1)).view

end Dia
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
