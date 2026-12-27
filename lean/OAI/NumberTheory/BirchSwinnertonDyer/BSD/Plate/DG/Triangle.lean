module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DGFiber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Cohomology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.LES

/-!
# Cone, fiber, and strict triangles

A strict triangle here is the data of two actual arrows `i p` composing
strictly to zero and such that the canonical lift of `i` to the fiber
of `p` is a quasi-isomorphism. Equivalently the map from the cone of
`i` is a quasi-isomorphism. There's a natural long exact sequence; our
sign on joining is the one giving positive differential for short exact
sequences of complexes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace DG
open Function

variable {A B C D A' B' C' : DG} {i j k : ℤ} {R S : Type} [CommRing R] [CommRing S]

namespace Hom

theorem exact_H_iff (f : A.Hom B i) (g : B.Hom C j) :
    Exact f.H g.H ↔
      (∀ x, A.Cycle x → C.Boundary (g (f x))) ∧
      (∀ y, B.Cycle y → C.Boundary (g y) → ∃ x, A.Cycle x ∧ B.Boundary (y - f x)) := by
  constructor
  · intro h
    constructor
    · intro x hx
      simpa using h.apply_apply_eq_zero (A.cl x hx)
    · intro y hy e
      obtain ⟨x,k⟩ := (h (B.cl y hy)).mp (by simpa)
      obtain ⟨x,hx,rfl⟩ := A.exists_cl x
      exact ⟨x,hx,by rwa [H_cl,eq_comm,cl_eq] at k⟩
  · rintro ⟨a,b⟩ y
    constructor
    · obtain ⟨y,hy,rfl⟩ := B.exists_cl y
      rw [H_cl,cl_eq_zero]
      intro e
      obtain ⟨x,hx,k⟩ := b y hy e
      exact ⟨A.cl x hx,by rwa [H_cl,eq_comm,cl_eq]⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨x,hx,rfl⟩ := A.exists_cl x
      simpa using a x hx

section

variable (f : A.Hom B)

theorem fiber_les : LES f.fiberFst.H f.H f.fiberIn.H where
  left := (exact_H_iff ..).mpr (by
    constructor
    · simp
    · rintro ⟨y,z⟩ hy ⟨x,hx⟩
      change A.d x = y at hx
      subst y
      have e : f (A.d x) = B.d z := ((Fiber.cycle_iff f).mp hy).2
      refine ⟨z - f x,by simp [Cycle,e],(x,0),?_⟩
      ext <;> simp)
  middle := (exact_H_iff ..).mpr (by
    constructor
    · exact fun x hx => ⟨x.2,((Fiber.cycle_iff f).mp hx).2.symm⟩
    · rintro y hy ⟨z,e⟩
      exact ⟨(y,z),(Fiber.cycle_iff f).mpr ⟨hy,e.symm⟩,by simp⟩)
  right := (exact_H_iff ..).mpr (by
    constructor
    · exact fun x hx => ⟨(x,0),by ext <;> simp [hx.eq]⟩
    · rintro y _ ⟨x,h⟩
      have e : f x.1 - B.d x.2 = y := congrArg Prod.snd h
      exact ⟨x.1,congrArg Prod.fst h,-x.2,by rw [← e,map_neg]; simp⟩)

theorem cone_les : LES f.H f.coneIn.H f.coneFst.H := by
  refine (LES.equiv A.H.id B.H.id f.coneToFiber.H ?_ ?_ ?_ bijective_id bijective_id
    (f.coneToFiber.qi_of_bijective f.coneToFiber_bijective)).mpr
    (f.fiber_les.rotate.tw_right 1)
  · intro; rfl
  · intro x
    induction x using H_induction
    simp
  · rw [← H_tw]
    intro x
    induction x using H_induction
    rw [H_cl,H_cl]
    simp

theorem qi_iff_fiber_acyclic : f.QI ↔ f.Fiber.Acyclic :=
  f.fiber_les.rotate.bijective_iff.trans acyclic_iff.symm

theorem qi_iff_cone_acyclic : f.QI ↔ f.Cone.Acyclic :=
  f.cone_les.bijective_iff.trans acyclic_iff.symm

section

variable (g : C.Hom D) (u : A.Hom C i) (v : B.Hom D i)
    (h : ∀ x, g (u x) = v (f x))

theorem fiberMap_qi (hu : u.QI) (hv : v.QI) : (f.fiberMap g u v h).QI := by
  refine f.fiber_les.bijective_left (g.fiber_les.tw_right i) _ _ _
    (H_comm (fun _ => rfl)) (H_comm h) ?_ hu hv
  rw [← H_tw]
  apply H_comm
  intro
  ext <;> simp

theorem coneMap_qi (hu : u.QI) (hv : v.QI) : (f.coneMap g u v h).QI := by
  refine f.cone_les.bijective_right (g.cone_les.tw_right i) u.H v.H _
    (H_comm h) (H_comm (by simp)) ?_ hu hv
  rw [← H_tw]
  apply H_comm
  simp

end
end

def fiberLift (g : B.Hom C) (f : A.Hom B i) (e : ∀ x, g (f x) = 0) :
    A.Hom g.Fiber i :=
  g.toFiber f 0 (fun _ _ _ => deg_zero ..) (by simp [e])

@[simp] theorem fiberLift_apply (g : B.Hom C) (f : A.Hom B i) (e x) :
    g.fiberLift f e x = (f x,0) := rfl

def coneDesc (f : A.Hom B) (g : B.Hom C i) (e : ∀ x, g (f x) = 0) :
    f.Cone.Hom C i where
  toAddMonoidHom := g.toAddMonoidHom.comp (.snd _ _)
  map_deg _ _ h := g.deg ((Cone.deg_iff f).mp h).2
  d_map x := by
    change C.d (g x.2) = tw i (g (f x.1 + B.d x.2))
    simp [e]

@[simp] theorem coneDesc_apply (f : A.Hom B) (g : B.Hom C i) (e x) :
    f.coneDesc g e x = g x.2 := rfl

theorem fiberLift_semilinear [Module R A] [Module S B] [Module S C] (g : B.Hom C)
    {f : A.Hom B i} {σ : R →+* S} (hf : f.Semilinear σ) (e) :
    (g.fiberLift f e).Semilinear σ := by
  intro r x
  ext <;> simp [hf.map_smul]

theorem coneDesc_semilinear [Module R A] [Module R B] [Module S C] (f : A.Hom B)
    {g : B.Hom C i} {σ : R →+* S} (hg : g.Semilinear σ) (e) :
    (f.coneDesc g e).Semilinear σ :=
  fun r x => hg r x.2

variable (f : A.Hom B) (g : B.Hom C) (e : ∀ x, g (f x) = 0)

theorem fiberLift_coneDesc (x) :
    g.fiberIn.H ((f.coneDesc g e).H x) =
      (g.fiberLift f e).H (f.coneFst.H x) := by
  obtain ⟨x,hx,rfl⟩ := f.Cone.exists_cl x
  rw [H_cl,H_cl,H_cl,H_cl,cl_eq]
  refine ⟨(x.2,0),?_⟩
  apply Fiber.ext
  · simp
    exact eq_neg_of_add_eq_zero_right ((Cone.cycle_iff f).mp hx).2
  · simp

theorem qi_fiberLift_iff_coneDesc :
    (g.fiberLift f e).QI ↔ (f.coneDesc g e).QI := by
  constructor
  · intro h
    exact f.cone_les.bijective_right g.fiber_les _ B.id.H _
      (H_comm (fun _ => rfl)) (H_comm (fun _ => rfl)) (fiberLift_coneDesc f g e) h (qi_id B)
  · intro h
    exact f.cone_les.bijective_left g.fiber_les _ B.id.H _
      (H_comm (fun _ => rfl)) (H_comm (fun _ => rfl)) (fiberLift_coneDesc f g e) (qi_id B) h

end Hom

structure Triangle (f : A.Hom B) (g : B.Hom C) : Prop where
  zero (x) : g (f x) = 0
  liftQI : (g.fiberLift f zero).QI

namespace Triangle

variable {f : A.Hom B} {g : B.Hom C}

theorem iff_lift (e : ∀ x, g (f x) = 0) :
    Triangle f g ↔ (g.fiberLift f e).QI :=
  ⟨fun s => s.liftQI,fun h => ⟨e,h⟩⟩

theorem iff_desc (e : ∀ x, g (f x) = 0) :
    Triangle f g ↔ (f.coneDesc g e).QI :=
  (iff_lift e).trans (f.qi_fiberLift_iff_coneDesc g e)

variable (s : Triangle f g)
include s

theorem descQI : (f.coneDesc g s.zero).QI := (iff_desc _).mp s

/-- Connecting morphism in the long exact sequence. -/
def δ : C.H.Hom A.H 1 :=
  - ((g.fiberLift f s.zero).H.inverse s.liftQI).composeLeft g.fiberIn.H

theorem lift_δ (x) : (g.fiberLift f s.zero).H (s.δ x) = -g.fiberIn.H x := by
  simp [δ]
  exact (g.fiberLift f s.zero).H.apply_inverse _ _

theorem δ_desc (x) : s.δ ((f.coneDesc g s.zero).H x) = -f.coneFst.H x := by
  apply s.liftQI.injective
  rw [s.lift_δ,map_neg,Hom.fiberLift_coneDesc]

theorem les : LES f.H g.H s.δ := by
  refine (LES.equiv (g.fiberLift f s.zero).H B.id.H C.id.H ?_
    ?_ ?_ s.liftQI (Hom.qi_id B) (Hom.qi_id C)).mpr
    (g.fiber_les.tw_right 1)
  · exact Hom.H_comm (fun _ => rfl)
  · exact Hom.H_comm (fun _ => rfl)
  · intro x
    rw [s.lift_δ]; simp

/-- Representative criterion for the connecting morphism. -/
theorem δ_eq_iff {x : A} {z : C} (hz : C.Cycle z) (hx : A.Cycle x) :
    s.δ (C.cl z hz) = A.cl x hx ↔ ∃ y, f x = B.d y ∧ C.Boundary (g y - z) := by
  rw [eq_comm,← s.liftQI.injective.eq_iff,s.lift_δ,Hom.H_cl,Hom.H_cl,← cl_neg,cl_eq,sub_neg_eq_add]
  constructor
  · rintro ⟨y,e⟩
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp at e1 e2
    exact ⟨y.1,e1.symm,y.2,by rw [← e2,sub_sub_cancel]⟩
  · rintro ⟨y,e,t,h⟩
    exact ⟨(y,t),by ext <;> simp [e,h]⟩

theorem δ_eq {x : A} {z : C} (hz : C.Cycle z) (hx : A.Cycle x)
    (y : B) (e : g y = z) (d : f x = B.d y) : s.δ (C.cl z hz) = A.cl x hx :=
  (s.δ_eq_iff hz hx).mpr ⟨y,d,by simp [e]⟩

/-- Representatives for any pair of classes related by the connecting morphism. -/
theorem representatives (c : C.H) :
    ∃ (x : A) (y : B), ∃ hx hz, f x = B.d y ∧ C.cl (g y) hz = c ∧ A.cl x hx = s.δ c := by
  obtain ⟨a,rfl⟩ := s.descQI.surjective c
  obtain ⟨t,h,rfl⟩ := f.Cone.exists_cl a
  obtain ⟨hx,e⟩ := (Hom.Cone.cycle_iff f).mp h
  refine ⟨-t.1,t.2,hx.neg,(f.coneDesc g s.zero).cycle h,?_,?_,?_⟩
  · rw [map_neg,eq_neg_of_add_eq_zero_left e,neg_neg]
  · rw [Hom.H_cl]; rfl
  · rw [s.δ_desc,Hom.H_cl,cl_neg]; rfl

theorem representatives_deg {c : C.H} (hc : C.H.Deg i c) :
    ∃ (x : A) (y : B), ∃ hx hz,
      A.Deg (i+1) x ∧ B.Deg i y ∧ f x = B.d y ∧ C.cl (g y) hz = c ∧ A.cl x hx = s.δ c := by
  obtain ⟨a,rfl⟩ := s.descQI.surjective c
  obtain ⟨t,h,d,rfl⟩ := ((f.coneDesc g s.zero).H.deg_of₀ s.descQI.injective hc).exists_cl
  obtain ⟨hx,e⟩ := (Hom.Cone.cycle_iff f).mp h
  obtain ⟨dx,dy⟩ := (Hom.Cone.deg_iff f).mp d
  refine ⟨-t.1,t.2,hx.neg,(f.coneDesc g s.zero).cycle h,dx.neg,dy,?_,?_,?_⟩
  · rw [map_neg,eq_neg_of_add_eq_zero_left e,neg_neg]
  · rw [Hom.H_cl]; rfl
  · rw [s.δ_desc,Hom.H_cl,cl_neg]; rfl

theorem qi_left_iff_acyclic : f.QI ↔ C.Acyclic :=
  s.les.bijective_iff.trans acyclic_iff.symm

theorem qi_right_iff_acyclic : g.QI ↔ A.Acyclic :=
  s.les.rotate.bijective_iff.trans acyclic_iff.symm

theorem δ_bijective_iff_acyclic : Bijective s.δ ↔ B.Acyclic :=
  s.les.rotate.rotate.bijective_iff.trans acyclic_iff.symm

section

variable {f' : A'.Hom B'} {g' : B'.Hom C'} (s' : Triangle f' g')
  (u : A.Hom A' i) (v : B.Hom B' i) (w : C.Hom C' i)
  (ef : ∀ x, f' (u x) = v (f x)) (eg : ∀ x, g' (v x) = w (g x))
include ef eg

theorem naturality (c) : s'.δ (w.H c) = tw i (u.H (s.δ c)) := by
  obtain ⟨x,y,hx,hz,e,rfl,d⟩ := s.representatives c
  rw [← d,Hom.H_cl,Hom.H_cl,← cl_tw]
  exact s'.δ_eq _ _ (v y) (eg y) (by rw [map_tw,ef,e,v.d_apply])

theorem naturality' (c) : tw i s'.δ (w.H c) = u.H (s.δ c) := by
  rw [Hom.tw_apply,s.naturality s' u v w ef eg,tw_tw]

include s'

theorem qi_left (hv : v.QI) (hw : w.QI) : u.QI :=
  s.les.bijective_left (s'.les.tw_right i) u.H v.H w.H (Hom.H_comm ef) (Hom.H_comm eg)
    (s.naturality' s' u v w ef eg) hv hw

theorem qi_middle (hu : u.QI) (hw : w.QI) : v.QI :=
  s.les.bijective_middle (s'.les.tw_right i) u.H v.H w.H (Hom.H_comm ef) (Hom.H_comm eg)
    (s.naturality' s' u v w ef eg) hu hw

theorem qi_right (hu : u.QI) (hv : v.QI) : w.QI :=
  s.les.bijective_right (s'.les.tw_right i) u.H v.H w.H (Hom.H_comm ef) (Hom.H_comm eg)
    (s.naturality' s' u v w ef eg) hu hv

omit s s'

theorem equiv (e : ∀ x, g (f x) = 0) (e' : ∀ x, g' (f' x) = 0)
    (hu : u.QI) (hv : v.QI) (hw : w.QI) :
    Triangle f g ↔ Triangle f' g' := by
  rw [iff_lift e,iff_lift e',Hom.QI,Hom.QI]
  have h : (g.fiberMap g' v w eg).H ∘ (g.fiberLift f e).H =
      (g'.fiberLift f' e').H ∘ u.H :=
    funext (Hom.H_comm (by simp [ef]))
  rw [← (g.fiberMap_qi g' v w eg hv hw).bijective.of_comp_iff',h,hu.bijective.of_comp_iff]

end

theorem δ_linear [Module R A] [Module R B] [Module R C]
    [A.Linear R] [B.Linear R] [C.Linear R]
    (hf : f.Linear R) (hg : g.Linear R) : s.δ.Linear R := by
  intro r x
  have e := s.naturality s (A.scale R r) (B.scale R r) (C.scale R r)
    (hf.map_smul r) (hg.map_smul r) x
  simpa using e


variable {f' : A'.Hom B'} {g' : B'.Hom C'} (s' : Triangle f' g')

theorem δ_pair_left (u : A.Pair D A') (v : B.Pair D B') (w : C.Pair D C')
    (ef : ∀ x y, f' (u x y) = v (f x) y) (eg : ∀ x y, g' (v x y) = w (g x) y)
    (c d) : s'.δ (w.H c d) = u.H (s.δ c) d := by
  obtain ⟨x,y,hx,hz,e,rfl,k⟩ := s.representatives c
  obtain ⟨t,ht,rfl⟩ := D.exists_cl d
  rw [← k,Pair.H_cl,Pair.H_cl]
  exact s'.δ_eq _ _ (v y t) (eg ..) (by simp [ef,e,ht.eq])

theorem δ_pair_right (u : D.Pair A A') (v : D.Pair B B') (w : D.Pair C C')
    (ef : ∀ x y, f' (u x y) = v x (f y)) (eg : ∀ x y, g' (v x y) = w x (g y))
    (d c) : s'.δ (w.H d c) = u.H (D.H.odd d) (s.δ c) := by
  obtain ⟨x,y,hx,hz,e,rfl,k⟩ := s.representatives c
  obtain ⟨t,ht,rfl⟩ := D.exists_cl d
  rw [← k,odd_cl,Pair.H_cl,Pair.H_cl]
  exact s'.δ_eq _ _ (v t y) (eg ..) (by simp [ef,e,ht.eq])

/-- Leibniz rule for the connecting morphism, for pairings on triangles
taking the product of left terms to zero (as with adjacent filtration
layers in the spectral sequence of a filtered complex). -/
theorem δ_leibniz {A'' B'' C'' : DG} {f'' : A''.Hom B''} {g'' : B''.Hom C''}
    (s'' : Triangle f'' g'')
    (p : B.Pair B' B'') (q : C.Pair C' C'') (u : A.Pair C' A'') (v : C.Pair A' A'')
    (e : ∀ x y, g'' (p x y) = q (g x) (g' y))
    (eu : ∀ x y, f'' (u x (g' y)) = p (f x) y)
    (ev : ∀ x y, f'' (v (g x) y) = p x (f' y))
    (c c') :
    s''.δ (q.H c c') = u.H (s.δ c) c' + v.H (C.H.odd c) (s'.δ c') := by
  obtain ⟨x,y,hx,hz,d,rfl,k⟩ := s.representatives c
  obtain ⟨x',y',hx',hz',d',rfl,k'⟩ := s'.representatives c'
  rw [← k,← k',odd_cl,Pair.H_cl,Pair.H_cl,Pair.H_cl,← cl_add]
  apply s''.δ_eq _ _ (p y y') (e ..)
  simp [eu,ev,d,d']

end Triangle

end DG
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
