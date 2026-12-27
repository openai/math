module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DiagramTheory
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Cohomology
public import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Filtered colimits of DG theories

Concrete API. If `T` is contravariant on cofiltered `C`, a
`Theory.Sink T` is a receiving complex with the two obvious
elementwise axioms (any element comes from some stage; zero
can be detected at some stage). Such a sink has the colimit
property; this file also proves existence under the natural
(cofinal) smallness hypothesis.

We use this for pointed étale neighborhoods.
-/

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v u w

namespace BSD.Plate.Theory

variable {C : Type u} [Category.{v} C]

public structure Sink (T : Theory C) where
  obj : DG
  ι (i : C) : (T.obj i).Hom obj
  ι_pull {i j} (f : i ⟶ j) (x) : ι i (T.pull f x) = ι j x
  surj (x : obj) : ∃ i t, ι i t = x
  detect {i} (x) : ι i x = 0 → ∃ (j:C) (f : j ⟶ i), T.pull f x = 0

attribute [simp] Sink.ι_pull

variable {T U V : Theory C}

/-- Before DG structure. -/
structure Bare (T : Theory C) where
  carrier : Type
  app : ∀ i, T.obj i → carrier
  fac : ∀ {i j} (f : i ⟶ j) (x), app i (T.pull f x) = app j x
  cover : ∀ x, ∃ i t, app i t = x
  lift : ∀ {i} (x y), app i x = app i y → ∃ (j : C) (f : j ⟶ i), T.pull f x = T.pull f y

def Sink.bare (S : T.Sink) : Bare T where
  carrier := S.obj
  app i := S.ι i
  fac := S.ι_pull
  cover := S.surj
  lift x y h := by simpa only [map_sub, sub_eq_zero] using S.detect (x-y) (by simp [h])

variable [IsCofiltered C]

namespace Bare

attribute [simp] fac

variable {A : Type w} (s : Bare T) (r : Bare U)

theorem cover₂ (a : s.carrier) (b : r.carrier) :
    ∃ i x y, s.app i x = a ∧ r.app i y = b := by
  obtain ⟨i,x,rfl⟩ := s.cover a
  obtain ⟨j,y,rfl⟩ := r.cover b
  obtain ⟨k,f,g,-⟩ := IsCofilteredOrEmpty.cone_objs i j
  exact ⟨_, _, _, s.fac f x, r.fac g y⟩

theorem cover₃ (t : Bare V) (a : s.carrier) (b : r.carrier) (c : t.carrier) :
    ∃ i x y z, s.app i x = a ∧ r.app i y = b ∧ t.app i z = c := by
  obtain ⟨i,x,y,rfl,rfl⟩ := s.cover₂ r a b
  obtain ⟨j,z,rfl⟩ := t.cover c
  obtain ⟨k,f,g,-⟩ := IsCofilteredOrEmpty.cone_objs i j
  exact ⟨_, _, _, _, s.fac f x, r.fac f y, t.fac g z⟩

theorem desc₂ (h : ∀ i, T.obj i → U.obj i → A)
    (hh : ∀ {i j} (f : i ⟶ j) (x y), h i (T.pull f x) (U.pull f y) = h j x y) :
    ∃ φ : s.carrier → r.carrier → A, ∀ i x y, φ (s.app i x) (r.app i y) = h i x y := by
  have aux (i j x₁ x₂ y₁ y₂) (hx : s.app i x₁ = s.app j x₂)
      (hy : r.app i y₁ = r.app j y₂) : h i x₁ y₁ = h j x₂ y₂ := by
    obtain ⟨k,f,g,-⟩ := IsCofilteredOrEmpty.cone_objs i j
    obtain ⟨k',u,ex⟩ := s.lift (T.pull f x₁) (T.pull g x₂) (by simpa)
    obtain ⟨k'',v,ey⟩ := r.lift (U.pull u (U.pull f y₁)) (U.pull u (U.pull g y₂)) (by simpa)
    rw [← hh f, ← hh g, ← hh u, ← hh u _ (U.pull g y₂), ex,
      ← hh v, ey, hh]
  choose i x y ex ey using s.cover₂ r
  exact ⟨fun a b => h (i a b) (x a b) (y a b), fun _ _ _ => aux _ _ _ _ _ _ (ex ..) (ey ..)⟩

theorem desc (h : ∀ i, T.obj i → A)
    (hh : ∀ {i j} (f : i ⟶ j) x, h i (T.pull f x) = h j x) :
    ∃ φ : s.carrier → A, ∀ i x, φ (s.app i x) = h i x := by
  obtain ⟨g,hg⟩ := s.desc₂ s (fun i x _ => h i x) (fun f x _ => hh f x)
  exact ⟨fun a => g a a, fun i x => hg i x x⟩

include s in
theorem sink : Nonempty T.Sink := by
  obtain ⟨add, hadd⟩ := s.desc₂ s (fun i x y => s.app i (x+y)) (by intros; rw [← map_add, fac])
  obtain ⟨neg, hneg⟩ := s.desc (fun i x => s.app i (-x)) (by intros; rw [← map_neg, fac])
  obtain ⟨base⟩ : Nonempty C := IsCofiltered.nonempty
  let z := s.app base 0
  have hz (i) : s.app i 0 = z := by
    obtain ⟨k,f,g,-⟩ := IsCofilteredOrEmpty.cone_objs i base
    unfold z
    rw [← s.fac f, ← s.fac g, map_zero, map_zero]
  let : Add s.carrier := ⟨add⟩
  let : Zero s.carrier := ⟨z⟩
  let : Neg s.carrier := ⟨neg⟩
  change ∀ i x y, s.app i x + s.app i y = s.app i (x+y) at hadd
  change ∀ i x, -(s.app i x) = s.app i (-x) at hneg
  change ∀ i, s.app i 0 = 0 at hz
  let : AddCommGroup s.carrier :=
    { nsmul := nsmulRec
      zsmul := zsmulRec
      add_assoc a b c := by obtain ⟨_,_,_,_,rfl,rfl,rfl⟩ := s.cover₃ s s a b c; simp only [hadd, add_assoc]
      zero_add a := by obtain ⟨i,_,rfl⟩ := s.cover a; rw [← hz i, hadd, zero_add]
      add_zero a := by obtain ⟨i,_,rfl⟩ := s.cover a; rw [← hz i, hadd, add_zero]
      neg_add_cancel a := by obtain ⟨_,_,rfl⟩ := s.cover a; rw [hneg, hadd, neg_add_cancel, hz]
      add_comm a b := by obtain ⟨_,_,_,rfl,rfl⟩ := s.cover₂ s a b; rw [hadd,hadd,add_comm] }
  let e (i) : (T.obj i) →+ s.carrier := ⟨⟨s.app i, hz i⟩, fun _ _ => (hadd ..).symm⟩
  have op (o : ∀ i, (T.obj i) →+ (T.obj i))
      (ho : ∀ {i j} (f : i ⟶ j) x, o i (T.pull f x) = T.pull f (o j x)) :
      ∃ g : s.carrier →+ s.carrier, ∀ i x, g (s.app i x) = s.app i (o i x) := by
    obtain ⟨g,hg⟩ := s.desc (fun i x => s.app i (o i x)) (by intros; rw [ho,fac])
    refine ⟨⟨⟨g,?_⟩,?_⟩,hg⟩
    · rw [← hz base,hg,map_zero]
    · intro a b
      obtain ⟨i,x,y,rfl,rfl⟩ := s.cover₂ s a b
      change g _ = g _ + g _
      rw [hadd,hg,hg,hg,hadd,map_add]
  obtain ⟨d,hd⟩ := op (fun i => (T.obj i).d) (fun f => (T.pull f).d_apply₀)
  choose part hp using fun n => op (fun i => (T.obj i).part n) (fun f => (T.pull f).part_apply₀ n)
  let B : DG :=
    { carrier := s.carrier
      d := d
      part := part
      d_d a := by obtain ⟨_,_,rfl⟩ := s.cover a; rw [hd,hd,DG.d_d,hz]
      part_d n a := by obtain ⟨_,_,rfl⟩ := s.cover a; rw [hd,hp,hp,hd,DG.part_d]
      part_part m n a := by
        obtain ⟨_,_,rfl⟩ := s.cover a
        rw [hp,hp,hp,DG.part_part]
        split
        · rfl
        · exact hz _
      sum_part a := by
        obtain ⟨i,x,rfl⟩ := s.cover a
        obtain ⟨p,h⟩ := (T.obj i).sum_part x
        refine ⟨p, ?_⟩
        simp only [hp]
        exact (map_sum (e i) _ p).symm.trans (congrArg (e i) h) }
  let ι (i) : (T.obj i).Hom B := .mkZero (e i) (.of_part (fun n => hp n i)) (hd i)
  refine ⟨B, ι, s.fac, s.cover, fun {i} x h => ?_⟩
  obtain ⟨j,f,w⟩ := s.lift x 0 (h.trans (hz i).symm)
  exact ⟨_,f,w.trans (map_zero _)⟩

end Bare

public section

open Limits in
theorem nonempty_sink (T : Theory C) {I : Type w} [Small.{0} I]
    (src : I → C) (h : ∀ j, ∃ i, Nonempty (src i ⟶ j)) : Nonempty T.Sink := by
  let F : Cᵒᵖ ⥤ Type :=
    { obj j := T.obj j.unop
      map f := ↾(T.pull f.unop)
      map_id j := by ext x; exact T.pull_id _ _
      map_comp f g := by ext x; exact T.pull_comp _ _ _ }
  have : HasColimit F := by
    apply (Types.hasColimit_iff_small_colimitType _).mpr
    apply small_of_surjective (f := fun (p : Σ i, T.obj (src i)) =>
      F.ιColimitType (Opposite.op (src p.1)) p.2)
    intro a
    obtain ⟨j,x,rfl⟩ := F.ιColimitType_jointly_surjective a
    obtain ⟨i,⟨f⟩⟩ := h j.unop
    exact ⟨⟨i,T.pull f x⟩, F.ιColimitType_map f.op x⟩
  refine Bare.sink
    { carrier := colimit F
      app j := colimit.ι F (Opposite.op j)
      fac f x := colimit.w_apply F f.op x
      cover a := ?_
      lift {i} x y h := ?_ }
  · obtain ⟨j,x,h⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit F) a
    exact ⟨j.unop, x, h⟩
  · obtain ⟨j,f,e⟩ := (Types.FilteredColimit.isColimit_eq_iff'
      (colimit.isColimit F) (i := Opposite.op i) x y).mp h
    exact ⟨j.unop, f.unop, e⟩

namespace Sink

variable (s : T.Sink) (r : U.Sink) (v : V.Sink)
variable {A : DG} {k : ℤ}

theorem surj₂ (a : s.obj) (b : r.obj) :
    ∃ i x y, s.ι i x = a ∧ r.ι i y = b := s.bare.cover₂ r.bare a b

theorem surj₃ (a : s.obj) (b : r.obj) (c : v.obj) :
    ∃ i x y z, s.ι i x = a ∧ r.ι i y = b ∧ v.ι i z = c :=
  s.bare.cover₃ r.bare v.bare a b c

omit [IsCofiltered C] in
theorem surj_deg {a : s.obj} {k} (ha : s.obj.Deg k a) :
    ∃ i x, (T.obj i).Deg k x ∧ s.ι i x = a := by
  obtain ⟨i,x,hx⟩ := s.surj a
  exact ⟨i, by simpa only [sub_zero] using (s.ι i).lift_deg ha ⟨x,hx⟩⟩

section

variable (h : ∀ i, (T.obj i).Hom A k)
  (hh : ∀ {i j} (f : i ⟶ j) x, h i (T.pull f x) = h j x)
include hh

private theorem exists_desc : ∃ φ : s.obj.Hom A k, ∀ i x, φ (s.ι i x) = h i x := by
  obtain ⟨φ,hφ⟩ : ∃ φ : s.obj → A, ∀ i x, φ (s.ι i x) = h i x := s.bare.desc _ hh
  have hz : φ 0 = 0 := by
    obtain ⟨i⟩ : Nonempty C := IsCofiltered.nonempty
    simpa using hφ i 0
  let H : s.obj →+ A :=
    { toFun := φ
      map_zero' := hz
      map_add' x y := by
        obtain ⟨i,a,b,rfl,rfl⟩ := s.surj₂ s x y
        rw [← map_add, hφ, hφ, hφ, map_add] }
  have hφ : ∀ i x, H (s.ι i x) = h i x := hφ
  refine ⟨⟨H,.of_part ?_,?_⟩,hφ⟩
  · intro k x
    obtain ⟨i,a,rfl⟩ := s.surj x
    rw [hφ,(s.ι i).part_apply₀,hφ,(h i).part_apply]
  · intro x
    obtain ⟨i,a,rfl⟩ := s.surj x
    rw [hφ,(s.ι i).d_apply₀,hφ,(h i).d_apply]

def desc : s.obj.Hom A k := (s.exists_desc h hh).choose

@[simp]
theorem desc_apply (i x) : s.desc h @hh (s.ι i x) = h i x := (s.exists_desc h hh).choose_spec ..

end

def map (u : T.Hom U k) : s.obj.Hom r.obj k :=
  s.desc (fun i => (r.ι i).composeLeft (u.app i)) (by
    intro i j f x
    change r.ι i (u.app i _) = r.ι j (u.app j _)
    rw [u.natural, r.ι_pull])

@[simp]
theorem map_apply (u : T.Hom U k) (i x) :
    s.map r u (s.ι i x) = r.ι i (u.app i x) := by
  unfold map
  rw [desc_apply]
  rfl

private theorem exists_pair (p : T.Pair U V) :
    ∃ w : DG.Pair s.obj r.obj v.obj,
      ∀ i x y, w (s.ι i x) (r.ι i y) = v.ι i (p.app i x y) := by
  obtain ⟨w,hw⟩ : ∃ w : s.obj → r.obj → v.obj,
      ∀ i x y, w (s.ι i x) (r.ι i y) = v.ι i (p.app i x y) :=
    s.bare.desc₂ r.bare (fun i x y => v.ι i (p.app i x y))
      (by intro i j f x y; rw [← p.natural,v.ι_pull])
  refine ⟨.mk' w ?_ ?_ ?_ ?_,hw⟩
  · intro a b c
    obtain ⟨i,x,y,z,rfl,rfl,rfl⟩ := s.surj₃ s r a b c
    rw [← map_add,hw,hw,hw,map_add,AddMonoidHom.add_apply,map_add]
  · intro a b c
    obtain ⟨i,x,y,z,rfl,rfl,rfl⟩ := s.surj₃ r r a b c
    rw [← map_add,hw,hw,hw,map_add,map_add]
  · intro k l a b da db
    obtain ⟨i,x,y,rfl,rfl⟩ := s.surj₂ r a b
    rw [← da.eq, ← db.eq, (s.ι i).part_apply₀,(r.ι i).part_apply₀,hw]
    exact (v.ι i).deg₀ ((p.app i).deg (DG.deg_part ..) (DG.deg_part ..))
  · intro a b
    obtain ⟨i,x,y,rfl,rfl⟩ := s.surj₂ r a b
    rw [(s.ι i).d_apply₀,(s.ι i).odd_apply₀,(r.ι i).d_apply₀,
        hw,hw,hw,(v.ι i).d_apply₀,(p.app i).d_apply,map_add]

def pair (p : T.Pair U V) : DG.Pair s.obj r.obj v.obj :=
  (s.exists_pair r v p).choose

@[simp]
theorem pair_apply (p : T.Pair U V) (i x y) :
    s.pair r v p (s.ι i x) (r.ι i y) = v.ι i (p.app i x y) :=
  (s.exists_pair r v p).choose_spec ..

omit [IsCofiltered C] in
theorem ge {k} (h : ∀ i, (T.obj i).GE k) : s.obj.GE k := by
  intro n hn x dx
  obtain ⟨i,y,dy,rfl⟩ := s.surj_deg dx
  rw [h i hn dy,map_zero]

omit [IsCofiltered C] in
theorem H_surj (a : s.obj.H) : ∃ i x, (s.ι i).H x = a := by
  obtain ⟨x,hx,rfl⟩ := DG.exists_cl _ a
  obtain ⟨i,t,rfl⟩ := s.surj x
  obtain ⟨j,f,h⟩ := s.detect ((T.obj i).d t) (by rw [← DG.Hom.d_apply₀,hx.eq])
  rw [← DG.Hom.d_apply₀] at h
  refine ⟨j, DG.cl _ _ h, ?_⟩
  rw [DG.Hom.H_cl]
  exact DG.cl_congr (s.ι_pull f t)

omit [IsCofiltered C] in
@[simp]
theorem H_pull {i j} (f : i ⟶ j) (x) :
    (s.ι i).H ((T.pull f).H x) = (s.ι j).H x := by
  obtain ⟨t,ht,rfl⟩ := DG.exists_cl _ x
  simp

@[simp]
theorem H_map (u : T.Hom U k) (i x) :
    (s.map r u).H ((s.ι i).H x) =
     (r.ι i).H ((u.app i).H x) :=
  DG.Hom.H_comm (s.map_apply r u i) x

theorem H_detect {i} (x) (h : (s.ι i).H x = 0) :
    ∃ (j : C) (f : j ⟶ i), (T.pull f).H x = 0 := by
  obtain ⟨y,hy,rfl⟩ := DG.exists_cl _ x
  rw [DG.Hom.H_cl,DG.cl_eq_zero] at h
  obtain ⟨b,hb⟩ := h
  obtain ⟨j,t,rfl⟩ := s.surj b
  obtain ⟨k,f,g,-⟩ := IsCofilteredOrEmpty.cone_objs i j
  have e : s.ι k ((T.obj k).d (T.pull g t)) = s.ι k (T.pull f y) := by
    rw [← DG.Hom.d_apply₀, s.ι_pull,s.ι_pull,hb]
  obtain ⟨m,u,hu⟩ := s.bare.lift _ _ e
  refine ⟨m,u ≫ f,?_⟩
  rw [DG.Hom.H_cl,DG.cl_eq_zero,T.pull_comp, ← hu, ← DG.Hom.d_apply₀]
  exact DG.boundary_d ..

theorem qi_map (u : T.Hom U k) (h : ∀ i, (u.app i).QI) : (s.map r u).QI := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨i,t,rfl⟩ := s.H_surj x
    rw [H_map] at hx
    obtain ⟨j,f,hf⟩ := r.H_detect _ hx
    rw [← s.H_pull f t]
    have z : (T.pull f).H t = 0 := (h j).injective (by
      rw [map_zero, DG.Hom.H_comm (u.natural f) t, hf])
    rw [z,map_zero]
  · intro x
    obtain ⟨i,t,rfl⟩ := r.H_surj x
    obtain ⟨w,rfl⟩ := (h i).surjective t
    exact ⟨_, s.H_map r u i w⟩

end Sink
end

end BSD.Plate.Theory

end OAI.NumberTheory.BirchSwinnertonDyer
