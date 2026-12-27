module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Triangle

/-!
# Short exact sequences as strict triangles

Every short exact sequence yields a strict triangle and long exact sequence
on cohomology. This file also collects instances with subcomplexes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace DG
open Function

variable {A B C D A' B' C' : DG} {i j k : ℤ} {R S : Type} [CommRing R] [CommRing S]

variable {f : A.Hom B} {g : B.Hom C}

namespace SES

variable (s : SES f g)
include s

theorem triangle : Triangle f g where
  zero := s.zero
  liftQI := by
    rw [Hom.qi_iff,Hom.H_injective_iff,Hom.H_surjective_iff]
    constructor
    · rintro x _ ⟨y,e⟩
      have e1 : B.d y.1 = f x := congrArg Prod.fst e
      have e2 : g y.1 = C.d y.2 := sub_eq_zero.mp (congrArg Prod.snd e)
      obtain ⟨t,ht⟩ := s.surjective y.2
      obtain ⟨a,ha⟩ := (s.exact (y.1 - B.d t)).mp (by rw [map_sub,e2,← g.d_apply₀,ht,sub_self])
      exact ⟨a,s.injective (by rw [← f.d_apply₀,ha,map_sub,d_d,sub_zero,e1])⟩
    · intro y hy
      obtain ⟨e1,e2⟩ := (Hom.Fiber.cycle_iff g).mp hy
      obtain ⟨t,ht⟩ := s.surjective y.2
      obtain ⟨a,ha⟩ := (s.exact (y.1 - B.d t)).mp (by rw [map_sub,e2,← g.d_apply₀,ht,sub_self])
      refine ⟨a, f.cycle_of s.injective (ha.symm ▸ e1.sub (cycle_d ..)), (t,0),?_⟩
      ext <;> simp [ha,ht]

abbrev δ := s.triangle.δ

theorem les : LES f.H g.H s.δ := s.triangle.les

theorem cycle_lift_d {x y} (h : f x = B.d y) : A.Cycle x :=
  f.cycle_of s.injective (h.symm ▸ cycle_d ..)

theorem exists_lift_d {y} (h : C.Cycle (g y)) : ∃ x, A.Cycle x ∧ f x = B.d y := by
  obtain ⟨x,e⟩ := (s.exact (B.d y)).mp ((g.d_apply₀ y).symm.trans h)
  exact ⟨x,s.cycle_lift_d e,e⟩

theorem δ_eq {x z} (hz : C.Cycle z) (y : B) (e : g y = z) (h : f x = B.d y) :
    s.δ (C.cl z hz) = A.cl x (s.cycle_lift_d h) :=
  s.triangle.δ_eq _ _ y e h

theorem δ_eq_iff {x z} (hz : C.Cycle z) (hx : A.Cycle x) :
    s.δ (C.cl z hz) = A.cl x hx ↔ ∃ y, g y = z ∧ f x = B.d y := by
  constructor
  · intro e
    obtain ⟨y,ey,t,d⟩ := (s.triangle.δ_eq_iff hz hx).mp e
    obtain ⟨t,rfl⟩ := s.surjective t
    exact ⟨y - B.d t,by rw [map_sub,← g.d_apply₀,d,sub_sub_cancel],
      by rw [map_sub,d_d,sub_zero,ey]⟩
  · rintro ⟨y,e,d⟩
    exact s.δ_eq hz y e d

theorem δ_eq_zero {z} (hz : C.Cycle z) :
    s.δ (C.cl z hz) = 0 ↔ ∃ y, B.Cycle y ∧ g y = z := by
  rw [← cl_zero A,s.δ_eq_iff]
  simp [and_comm,Cycle,eq_comm]

end SES

theorem Hom.lift_boundary (g : B.Hom C i) (h : Surjective g) {z} (hz : C.Boundary z) :
    ∃ y, B.Boundary y ∧ g y = z := by
  obtain ⟨t,rfl⟩ := hz
  obtain ⟨y,rfl⟩ := h t
  exact ⟨_,(boundary_d B y).tw i,by rw [map_tw,g.map_d,tw_tw]⟩

theorem Hom.H_surjective_iff_lift (g : B.Hom C i) (h : Surjective g) :
    Surjective g.H ↔ ∀ z, C.Cycle z → ∃ y, B.Cycle y ∧ g y = z := by
  rw [g.H_surjective_iff]
  constructor
  · intro k z hz
    obtain ⟨y,hy,e⟩ := k z hz
    obtain ⟨t,ht,d⟩ := g.lift_boundary h e
    exact ⟨_,ht.cycle.add hy,by rw [map_add,d,sub_add_cancel]⟩
  · intro k z hz
    obtain ⟨y,hy,rfl⟩ := k z hz
    exact ⟨y,hy,by simp⟩

theorem Hom.surjective_qi_iff (g : B.Hom C) :
    Surjective g ∧ g.QI ↔
      ∀ x z, B.Cycle x → g x = C.d z → ∃ y, B.d y = x ∧ g y = z := by
  constructor
  · rintro ⟨h,q⟩ x z hx e
    obtain ⟨y,hy⟩ := g.H_injective_iff.mp q.injective x hx (e.symm ▸ boundary_d ..)
    obtain ⟨t,ht,d⟩ := (g.H_surjective_iff_lift h).mp q.surjective (z - g y)
      (by simp [Cycle,hy,e])
    exact ⟨t+y,by rw [map_add,ht.eq,zero_add,hy],by rw [map_add,d,sub_add_cancel]⟩
  · intro h
    have k (z) (hz : C.Cycle z) : ∃ y, B.Cycle y ∧ g y = z :=
      h 0 z (cycle_zero _) (by rw [map_zero,hz.eq])
    have s : Surjective g := by
      intro z
      obtain ⟨x,hx,e⟩ := k _ (cycle_d C z)
      obtain ⟨y,_,d⟩ := h x z hx e
      exact ⟨y,d⟩
    refine ⟨s,g.H_injective_iff.mpr ?_,(g.H_surjective_iff_lift s).mpr k⟩
    rintro x hx ⟨z,e⟩
    obtain ⟨y,d,_⟩ := h x z hx e.symm
    exact ⟨y,d⟩

theorem exact_iff_range {f : A.Hom B i} {g : B.Hom C j} :
    Exact f g ↔ f.range = g.ker :=
  ⟨fun e => Sub.ext fun _ => (e _).symm,
    fun e y => show y ∈ g.ker ↔ y ∈ f.range by rw [e]⟩

theorem Hom.ses_ker (g : B.Hom C) (h : Surjective g) : SES g.ker.ι g :=
  ⟨Sub.injective_ι _,exact_iff_range.mpr (Sub.range_ι _),h⟩

theorem Hom.ses_range (f : A.Hom B) (h : Injective f) : SES f f.range.mkQ :=
  ⟨h,exact_iff_range.mpr (Sub.ker_mkQ _).symm,f.range.surjective_mkQ⟩

theorem Hom.qi_iff_ker_acyclic (g : B.Hom C) (h : Surjective g) :
    g.QI ↔ g.ker.dg.Acyclic :=
  (g.ses_ker h).triangle.qi_right_iff_acyclic

theorem Hom.qi_iff_quot_acyclic (f : A.Hom B) (h : Injective f) :
    f.QI ↔ f.range.Quot.Acyclic :=
  (f.ses_range h).triangle.qi_left_iff_acyclic

namespace Sub

variable {s t u : A.Sub}

theorem ses (s : A.Sub) : SES s.ι s.mkQ :=
  ⟨s.injective_ι,exact_iff_range.mpr (by simp),s.surjective_mkQ⟩

@[simp] theorem range_inclusion (h : t ≤ s) :
    (inclusion h).range = t.comap s.ι := by
  apply Sub.ext
  intro x
  constructor
  · rintro ⟨x,rfl⟩
    exact x.prop
  · exact fun hx => ⟨⟨x,hx⟩,Subtype.ext rfl⟩

theorem ses_inclusion (h : t ≤ s) : SES (inclusion h) (s.π t) :=
  ⟨injective_inclusion h,exact_iff_range.mpr (by simp),s.surjective_π t⟩

@[simp] theorem ker_factor (h : t ≤ s) : (factor h).ker = s.map t.mkQ := by
  apply Sub.ext
  intro x
  constructor
  · obtain ⟨x,rfl⟩ := t.surjective_mkQ x
    intro hx
    exact ⟨x,by simpa using hx,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    simpa using hx

theorem ses_factor (h : t ≤ s) : SES (s.layerι t) (factor h) :=
  ⟨s.injective_layerι t,exact_iff_range.mpr (by simp),surjective_factor h⟩

def layerIncl (h : t ≤ s) (u : A.Sub) : (t.layer u).Hom (s.layer u) :=
  A.id.layer t u s u (fun _ hx => h hx) (fun _ _ hx => hx)

def layerProj (s : A.Sub) (h : u ≤ t) : (s.layer u).Hom (s.layer t) :=
  A.id.layer s u s t (fun _ hx => hx) (fun _ _ hx => h hx)

@[simp] theorem layerIncl_π (h : t ≤ s) (u : A.Sub) (x) :
    layerIncl h u (t.π u x) = s.π u (inclusion h x) :=
  A.id.layer_π ..

@[simp] theorem layerProj_π (s : A.Sub) (h : u ≤ t) (x) :
    layerProj s h (s.π u x) = s.π t x :=
  A.id.layer_π ..

theorem injective_layerIncl (h : t ≤ s) (u : A.Sub) : Injective (layerIncl h u) :=
  (A.id.layer_injective ..).mpr fun _ _ hx => hx

theorem surjective_layerProj (s : A.Sub) (h : u ≤ t) : Surjective (layerProj s h) := by
  intro x
  obtain ⟨x,rfl⟩ := s.surjective_π _ x
  exact ⟨_,layerProj_π s h x⟩

theorem ses_layer (h : t ≤ s) (k : u ≤ t) :
    SES (layerIncl h u) (layerProj s k) := by
  refine ⟨injective_layerIncl h u,fun x => ?_,surjective_layerProj s k⟩
  constructor
  · obtain ⟨x,rfl⟩ := s.surjective_π _ x
    rw [layerProj_π,π_eq_zero]
    intro hx
    exact ⟨_,layerIncl_π h u ⟨x,hx⟩⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨x,rfl⟩ := t.surjective_π _ x
    rw [layerIncl_π,layerProj_π,π_eq_zero]
    exact x.prop

theorem layerIncl_linear (R : Type) [CommRing R] [Module R A] [s.Linear R] [t.Linear R]
    (h : t ≤ s) (u : A.Sub) [u.Linear R] : (layerIncl h u).Linear R :=
  (A.id_linear R).layer _ _ _ _ _ _

theorem layerProj_linear (s : A.Sub) (R : Type) [CommRing R] [Module R A]
    [s.Linear R] [t.Linear R] [u.Linear R]
    (h : u ≤ t) : (layerProj s h).Linear R :=
  (A.id_linear R).layer _ _ _ _ _ _

end Sub

@[simp] theorem qi_raiser (A : DG) (i) : (A.raiser i).QI :=
  (A.raiser i).qi_of_bijective (A.bijective_raiser i)

@[simp] theorem qi_lower (A : DG) (i) : (A.lower i).QI :=
  (A.lower i).qi_of_bijective (A.bijective_lower i)

@[simp] theorem H_raiser_lower (A : DG) (i x) :
    (A.raiser i).H ((A.lower i).H x) = x :=
  Hom.H_leftInverse (A.raiser_lower i) x

@[simp] theorem H_lower_raiser (A : DG) (i x) :
    (A.lower i).H ((A.raiser i).H x) = x :=
  Hom.H_leftInverse (A.lower_raiser i) x

@[simp] theorem acyclic_raise : (A.raise i).Acyclic ↔ A.Acyclic :=
  (qi_lower ..).acyclic_iff

theorem SES.raise (s : SES f g) (i) : SES (f.raise i) (g.raise i) :=
  ⟨s.injective,s.exact,s.surjective⟩

theorem Triangle.raise (s : Triangle f g) (i) : Triangle (f.raise i) (g.raise i) :=
  (Triangle.equiv (A.raiser i) (B.raiser i) (C.raiser i) (fun _ => rfl) (fun _ => rfl)
    s.zero s.zero (qi_raiser A _) (qi_raiser B _) (qi_raiser C _)).mp s

namespace Hom

@[simp] theorem qi_fromRaise (u : A.Hom B i) : u.fromRaise.QI ↔ u.QI := by
  rw [fromRaise,qi_cast,(qi_lower ..).compose_right_iff]

@[simp] theorem qi_toRaise (u : A.Hom B i) : u.toRaise.QI ↔ u.QI := by
  rw [toRaise,qi_cast,(qi_raiser ..).compose_left_iff]

theorem fiber_ses (f : A.Hom B) : SES f.fiberIn.fromRaise f.fiberFst where
  injective := fun _ _ h => congrArg Prod.snd h
  exact x := ⟨fun h => ⟨x.2,Fiber.ext h.symm rfl⟩, by rintro ⟨x,rfl⟩; rfl⟩
  surjective x := ⟨(x,0),rfl⟩

theorem cone_ses (f : A.Hom B) : SES f.coneIn f.coneFst.toRaise where
  injective := fun _ _ h => congrArg Prod.snd h
  exact x := ⟨fun h => ⟨x.2,Cone.ext h.symm rfl⟩, by rintro ⟨x,rfl⟩; rfl⟩
  surjective x := ⟨(x,0),rfl⟩

theorem fiber_ses_δ (f : A.Hom B) (x) :
    f.fiber_ses.δ x = (B.raiser 1).H (f.H x) := by
  obtain ⟨x,hx,rfl⟩ := A.exists_cl x
  rw [H_cl,H_cl]
  exact f.fiber_ses.triangle.δ_eq _ _ (x,0) rfl
    (show (0,f x) = f.Fiber.d (x,0) by ext <;> simp [hx.eq])

theorem cone_ses_δ (f : A.Hom B) (x) :
    f.cone_ses.δ ((A.raiser (-1)).H x) = f.H x := by
  obtain ⟨x,hx,rfl⟩ := A.exists_cl x
  rw [H_cl,H_cl]
  exact f.cone_ses.triangle.δ_eq _ _ (x,0) rfl
    (show (0,f x) = f.Cone.d (x,0) by ext <;> simp [hx.eq])

end Hom

section Prod

variable (A B)

theorem ses_inl : SES (inl A B) (snd A B) where
  injective := fun _ _ h => congrArg Prod.fst h
  exact x := ⟨fun h => ⟨x.1,prod.ext rfl h.symm⟩, by rintro ⟨x,rfl⟩; rfl⟩
  surjective x := ⟨(0,x),rfl⟩

theorem ses_inr : SES (inr A B) (fst A B) where
  injective := fun _ _ h => congrArg Prod.snd h
  exact x := ⟨fun h => ⟨x.2,prod.ext h.symm rfl⟩, by rintro ⟨x,rfl⟩; rfl⟩
  surjective x := ⟨(x,0),rfl⟩

def HProd : (A.prod B).H.Hom (A.H.prod B.H) :=
  (fst A B).H.prod (snd A B).H

def prodH : (A.H.prod B.H).Hom (A.prod B).H :=
  (inl A B).H.coprod (inr A B).H

theorem HProd_apply (x) : HProd A B x = ((fst A B).H x,(snd A B).H x) := rfl

theorem prodH_apply (x) : prodH A B x = (inl A B).H x.1 + (inr A B).H x.2 := rfl

@[simp] theorem HProd_cl (x hx) :
    HProd A B ((A.prod B).cl x hx) =
      (A.cl x.1 (prod_cycle.mp hx).1, B.cl x.2 (prod_cycle.mp hx).2) := by
  simp [HProd_apply]

@[simp] theorem prodH_cl (x hx y hy) :
    prodH A B (A.cl x hx,B.cl y hy) =
      (A.prod B).cl (x,y) (prod_cycle.mpr ⟨hx,hy⟩) := by
  rw [prodH_apply]
  dsimp
  rw [Hom.H_cl,Hom.H_cl,← cl_add]
  apply cl_congr; ext <;> simp

@[simp] theorem HProd_prodH (x) : HProd A B (prodH A B x) = x := by
  rcases x with ⟨x,y⟩
  induction x using H_induction
  induction y using H_induction
  simp

@[simp] theorem prodH_HProd (x) : prodH A B (HProd A B x) = x := by
  induction x using H_induction
  simp

theorem bijective_HProd : Bijective (HProd A B) :=
  bijective_iff_has_inverse.mpr ⟨_,prodH_HProd A B,HProd_prodH A B⟩

theorem bijective_prodH : Bijective (prodH A B) :=
  bijective_iff_has_inverse.mpr ⟨_,HProd_prodH A B,prodH_HProd A B⟩

section
variable (R) [Module R A] [Module R B] [A.Linear R] [B.Linear R]
theorem HProd_linear : (HProd A B).Linear R :=
  (fst_linear A B R).H.prod (snd_linear A B R).H
theorem prodH_linear : (prodH A B).Linear R :=
  (inl_linear A B R).H.coprod (inr_linear A B R).H
end

variable {A B}

@[simp] theorem HProd_H_prod (u : C.Hom A i) (v : C.Hom B i) (x) :
    HProd A B ((u.prod v).H x) = (u.H x,v.H x) := by
  induction x using H_induction
  simp

@[simp] theorem H_coprod_prodH (u : A.Hom C i) (v : B.Hom C i) (x) :
    (u.coprod v).H (prodH A B x) = u.H x.1 + v.H x.2 := by
  rcases x with ⟨x,y⟩
  induction x using H_induction
  induction y using H_induction
  dsimp
  rw [prodH_cl,Hom.H_cl,Hom.H_cl,Hom.H_cl,← cl_add]
  rfl

theorem HProd_H_prodMap (u : A.Hom C i) (v : B.Hom D i) (x) :
    HProd C D ((u.prodMap v).H x) = (u.H ((HProd A B x).1), v.H ((HProd A B x).2)) := by
  induction x using H_induction
  simp

@[simp] theorem H_fst_prodH (x) : (fst A B).H (prodH A B x) = x.1 :=
  congrArg Prod.fst (HProd_prodH A B x)

@[simp] theorem H_snd_prodH (x) : (snd A B).H (prodH A B x) = x.2 :=
  congrArg Prod.snd (HProd_prodH A B x)

@[simp] theorem HProd_H_inl (A B : DG) (x) : HProd A B ((inl A B).H x) = (x,0) := by
  induction x using H_induction
  simp

@[simp] theorem HProd_H_inr (A B : DG) (x) : HProd A B ((inr A B).H x) = (0,x) := by
  induction x using H_induction
  simp

theorem H_prod_ext {x y} (h : (fst A B).H x = (fst A B).H y)
    (k : (snd A B).H x = (snd A B).H y) : x = y :=
  (bijective_HProd A B).1 (prod.ext h k)

@[simp] theorem Hom.qi_prodMap (u : A.Hom C i) (v : B.Hom D i) :
    (u.prodMap v).QI ↔ u.QI ∧ v.QI := by
  have e : HProd C D ∘ (u.prodMap v).H = (u.H.prodMap v.H) ∘ HProd A B :=
    funext (HProd_H_prodMap u v)
  rw [QI,← (bijective_HProd C D).of_comp_iff',e,(bijective_HProd A B).of_comp_iff]
  exact Prod.map_bijective (f:=u.H) (g:=v.H)

theorem Hom.QI.prodMap {u : A.Hom C i} {v : B.Hom D i} (hu : u.QI) (hv : v.QI) :
    (u.prodMap v).QI := (u.qi_prodMap v).mpr ⟨hu,hv⟩

@[simp] theorem acyclic_prod : (A.prod B).Acyclic ↔ A.Acyclic ∧ B.Acyclic := by
  rw [acyclic_iff,acyclic_iff,acyclic_iff]
  constructor
  · intro h
    constructor
    · intro a
      have e := H_fst_prodH (A:=A) (B:=B) (a,0)
      rw [h (prodH A B _),map_zero] at e
      exact e.symm
    · intro b
      have e := H_snd_prodH (A:=A) (B:=B) (0,b)
      rw [h (prodH A B _),map_zero] at e
      exact e.symm
  · rintro ⟨a,b⟩ x
    apply H_prod_ext
    · rw [map_zero]; exact a _
    · rw [map_zero]; exact b _

end Prod

end DG
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
