module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Test.Existence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Tabletop.Plate.Joint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Seat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Stats
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.IsFrame.Frame

/-!
Complete mixed systems with naturality and the quotients.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic
open _root_.CategoryTheory CategoryTheory Limits SharedCat MonoidalCategory

attribute [local instance 2000] Preorder.smallCategory

variable {C : Type*} [Category* C] [Abelian C] [Length C]
    [MonoidalCategory C] [TensorExact C]
variable {W : Wire C} {f : ℝ} {A I J K : Type}

open Test Box Log
namespace Tabletop

variable {D : Type*} [Category* D] [Abelian D] [Length D]
variable [Length.Complete C] [SymmetricCategory C]
variable (t : Tabletop W f A D)

attribute [local instance] Abelian.hasFiniteBiproducts

namespace Plate

open _root_.CategoryTheory.Functor CategoryTheory.Functor

variable [Length.Multiplicative C] {t} (p : t.Plate)

section
omit [Abelian C] [Length C] [MonoidalCategory C] [TensorExact C]
  [SymmetricCategory C] [Length.Complete C] [Length.Multiplicative C]
variable {J : Type*} [Preorder J] {P : J → Prop}
variable {U Z : J ⥤ C}

lemma extendZero (zu : ∀ j, ¬P j → IsZero (U.obj j)) (zv : ∀ j, ¬P j → IsZero (Z.obj j))
    (i : includePred P ⋙ U ≅ includePred P ⋙ Z) :
    ∃ e : U ≅ Z, ∀ j, e.app j.val = i.app (j : {j // P j}) := by
  classical
  let a (j) : U.obj j ≅ Z.obj j :=
    if h : P j then i.app ⟨j,h⟩ else (zu j h).iso (zv j h)
  have hm {j k} (f : j ⟶ k) : U.map f ≫ (a k).hom = (a j).hom ≫ Z.map f := by
    by_cases hj : P j
    swap
    · exact (zu j hj).eq_of_src ..
    by_cases hk : P k
    swap
    · exact (zv k hk).eq_of_tgt ..
    simp only [a,_root_.dite_eq_left hj,_root_.dite_eq_left hk]
    exact i.hom.naturality (homOfLE (show (⟨j,hj⟩ : Subtype P) ≤ ⟨k,hk⟩ from f.le))
  refine ⟨NatIso.ofComponents a hm, fun j => ?_⟩
  change a j.val = i.app j
  simp only [a,_root_.dite_eq_left j.property]

end

variable [Fintype I]

lemma prod_eq_zero {p : I → Pole} (h : ¬∀ i, 0 ≤ mass (p i)) :
    ∏ i, (mass (p i))⁺ = 0 := by
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (posPart_eq_zero.mpr hi.le)

variable (k : I ↪ A) (u : I → Label W)

abbrev weight := ∏ i, (u i).factor

omit [SymmetricCategory C] [Length.Complete C] in
lemma length_mix (b) : len ((mix u).obj b) = weight u * ∏ i, (mass (b i))⁺ :=
  (rect_len (f := fun i => (u i).factor) (fun i => (u i).lengths) b).trans
    Finset.prod_mul_distrib

omit [SymmetricCategory C] [Length.Complete C] in
lemma zero_mix (b) (h : ¬ ∀ i, 0 ≤ mass (b i)) : IsZero ((mix u ⋙ Ind.yoneda).obj b) :=
  Ind.yoneda.map_isZero (by rw [← len_eq_zero,length_mix,prod_eq_zero h,mul_zero])

variable [LinearOrder I]

structure Course extends Seat (p.V k u) where
  stat : Stat (RΓ X) (weight u)
  rect : mix u ⋙ Ind.yoneda ≅ rectangle I ⋙ H0 (RΓ X)
  compat (b : Bright I) :
    rect.app b.val = Ind.yoneda.mapIso ((p.brightIso k u).app b) ≪≫
      iso.app ((brightD I).obj b)

lemma seated : Nonempty (Course p k u) := by
  obtain ⟨M⟩ := Seat.nonempty (p.projective k u)
  let j : bright I ⋙ mix u ⋙ Ind.yoneda ≅ bright I ⋙ rectangle I ⋙ H0 (RΓ M.X) :=
    isoWhiskerRight (p.brightIso k u) Ind.yoneda ≪≫ isoWhiskerLeft (brightD I) M.iso
  have hw := M.frame.worksOn (indLen C) fun D h => ⟨_,⟨M.iso.app ⟨D,h⟩⟩⟩
  have stat : Stat (RΓ M.X) (weight u) := by
    let p (i : I) := Pole.H
    have hp (i) : 0 < mass (p i) := by change 0 < Pole.H.width; simp
    refine ⟨M.frame,hw,M.frame.agrees_rectangle hw (weight u) p hp ?_,M.models⟩
    change hLength (RΓ M.X) _ 0 = _
    refine (hLength_eq (j.app ⟨p,fun i => (hp i).le⟩)).trans ((length_mix u p).trans ?_)
    congr 1
    exact Finset.prod_congr rfl fun i _ => posPart_of_nonneg (hp i).le
  have zv (p : I → Pole) (h : ¬∀ i, 0 ≤ mass (p i)) :
      IsZero ((rectangle I ⋙ H0 (RΓ M.X)).obj p) := by
    refine stat.isZero_of_hLength_eq_zero (D := .rectangle p) (k := 0) ?_
    rw [stat.null_sections (.rectangle _)]
    simp only [Twist.width_rectangle,prod_eq_zero h,mul_zero]
  obtain ⟨rect,compat⟩ := extendZero (zero_mix u) zv j
  exact ⟨⟨M,stat,rect,compat⟩⟩

def course := (p.seated k u).some

def system : Mixed u :=
  ⟨RΓ (p.course k u).X,(p.course k u).stat,(p.course k u).rect⟩

def serving : Serving (p.system k u) :=
  ⟨p.V k u,(p.course k u).iso,p.opening k u,
    ((p.course k u).compat (refBright I)).symm⟩

abbrev chair := (p.course k u).toSeat

variable {u} {v : I → Label W} (h : u ≤ v)

abbrev courseMap : (p.system k u).R ⟶ (p.system k v).R :=
  RΓmap ((p.chair k u).map (p.chair k v) (p.grow k h))

lemma compatible (b : Bright I) :
    ((p.course k u).rect.app b.val).hom ≫ HomologicalComplex.homologyMap
      ((p.courseMap k h).app (.rectangle b.val)) 0 =
    Ind.yoneda.map (mixTo h b.val) ≫ ((p.course k v).rect.app b.val).hom := by
  erw [(p.course k u).compat b, (p.course k v).compat b, Iso.trans_hom,
    Iso.trans_hom, Category.assoc, (p.chair k u).natural (p.chair k v)
      (p.grow k h) ((brightD I).obj b),
    Functor.mapIso_hom, ← Ind.yoneda.map_comp_assoc, bright_grow,
    Ind.yoneda.map_comp_assoc]
  rfl

lemma quotient : Nonempty (HasQuotient (p.courseMap k h)) := by
  let a := t.serveMap k h
  have : Mono a := (NatTrans.mono_iff_mono_app _).mpr (fun X => t.serve_mono k h X)
  let c := cokernel.π a
  have : (cokernel a).Additive := by
    constructor
    intro X Y f g
    rw [← cancel_epi (c.app X)]
    rw [← c.naturality, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add,
      c.naturality f,c.naturality g]
  have hf : IsProjectiveFrame 0 0 FrameRule (p.raw k) := p.frame _
  obtain ⟨q⟩ := Seat.nonempty (hf.map (cokernel a))
  let b := whiskerLeft (p.raw k) c
  have s := (p.chair k u).ses (p.chair k v) q (a := p.grow k h) (b := b)
    (fun d => (IsSES.cokernel a).app ((p.raw k).obj d))
  exact ⟨⟨_,_,s.zero,s.shortExact,q.frame⟩⟩

def orderedMenu : Menu W I where
  sys u := p.system k u
  map h := p.courseMap k h
  id u := by
    have : p.grow k (le_refl u) = 𝟙 _ :=
      NatTrans.ext (funext (fun _ => t.serve_id ..))
    unfold courseMap
    rw [this,Seat.map_id,RΓmap_id]
    rfl
  comp {u v w} h g := by
    have : p.grow k h ≫ p.grow k g = p.grow k (h.trans g) :=
      NatTrans.ext (funext (fun _ => t.serve_comp ..))
    unfold courseMap
    erw [← RΓmap_comp, ← (p.chair k u).map_comp, this]
  compat {u v} h b := by
    by_cases hb : ∀ i, 0 ≤ mass (b i)
    · exact p.compatible k h ⟨b,hb⟩
    · exact (zero_mix u b hb).eq_of_src ..
  quotient g := p.quotient k g

lemma flipEq {C : Type*} [Category* C] {x y z w : C} {a : x ⟶ y} {b : z ⟶ w}
    {m : x ≅ z} {n : y ≅ w} (h : a ≫ n.hom = m.hom ≫ b) :
    b ≫ n.inv = m.inv ≫ a := by rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

def table : Table W A where
  menu {I} _ k :=
    letI : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
    p.orderedMenu k
  serve {I} _ k u :=
    letI : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
    p.serving k u
  split e k u := {
    iso := fun _ h => (p.share e k u h).symm
    natural := fun h g i => flipEq (p.share_natural e k u h g i)
    unit := by
      apply Iso.ext
      change (p.opening k u).hom ≫ (p.share e k u (.base e)).inv = _
      exact (Iso.comp_inv_eq _).mpr ((p.share_unit e k u).symm.trans
        (Category.assoc ..).symm)
  }

end Plate
end Tabletop

theorem dinner [Length.Complete C] [SymmetricCategory C] [Length.Multiplicative C]
    (h : Ready W f) (A : Type) [Infinite A] : Nonempty (Table W A) := by
  obtain ⟨D,_,_,_,_,B,⟨b⟩⟩ := Test.exists_test h A
  obtain ⟨p⟩ := (Tabletop.mk h B b).cook
  exact ⟨p.table⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic
