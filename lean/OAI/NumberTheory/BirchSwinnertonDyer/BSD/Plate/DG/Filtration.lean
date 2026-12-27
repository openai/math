module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Cohomology

/-!
# Image filtration and strictness for subcomplexes

This file and Decal are scalar-free.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Function

namespace BSD.Plate.DG

variable {A B C : DG} {i j k : ℤ}

namespace Sub

variable {s s' : A.Sub} {t : B.Sub} {u : C.Sub}

/-- Induced filtration on cohomology. -/
def hIm (s : A.Sub) : A.H.Sub := s.ι.H.range

/-- Strict differential relative to a filtration step. -/
def Adapted (s : A.Sub) : Prop := Injective s.ι.H

instance {R : Type} [CommRing R] [Module R A] [A.Linear R] [s.Linear R] :
    s.hIm.Linear R :=
  Hom.Linear.linear_range (s.ι_linear R).H

theorem mem_hIm_range {x} : x ∈ s.hIm ↔ ∃ y, s.ι.H y = x := Iff.rfl

theorem hIm_range (s : A.Sub) (y) : s.ι.H y ∈ s.hIm := ⟨y,rfl⟩

theorem cl_hIm (s : A.Sub) {x} (hx : A.Cycle x) (hs : x ∈ s) : A.cl x hx ∈ s.hIm :=
  ⟨s.dg.cl ⟨x,hs⟩ (dg_cycle.mpr hx), s.ι.H_cl ..⟩

theorem mem_hIm {a} : a ∈ s.hIm ↔ ∃ x hx, x ∈ s ∧ A.cl x hx = a := by
  constructor
  · rintro ⟨b,rfl⟩
    obtain ⟨x,hx,rfl⟩ := s.dg.exists_cl b
    exact ⟨x,dg_cycle.mp hx,x.property,(s.ι.H_cl ..).symm⟩
  · rintro ⟨x,hx,hs,rfl⟩
    exact cl_hIm s hx hs

theorem hIm_deg {a} (ha : a ∈ s.hIm) (da : A.H.Deg i a) :
    ∃ x hx, x ∈ s ∧ A.Deg i x ∧ A.cl x hx = a := by
  obtain ⟨x,hx,hs,rfl⟩ := mem_hIm.mp ha
  exact ⟨_,hx.part i,s.part_mem hs i,deg_part ..,(part_cl hx i).symm.trans da.eq⟩

theorem cl_hIm_iff {x} (hx : A.Cycle x) :
    A.cl x hx ∈ s.hIm ↔ ∃ y ∈ s, A.Boundary (x-y) := by
  rw [mem_hIm]
  constructor
  · rintro ⟨y,hy,hs,e⟩
    exact ⟨y,hs,(cl_eq ..).mp e.symm⟩
  · rintro ⟨y,hs,h⟩
    exact ⟨y,by simpa using hx.sub h.cycle,hs,Eq.symm ((cl_eq ..).mpr h)⟩

theorem cl_mem_hIm {x} (hx : A.Cycle x) :
    A.cl x hx ∈ s.hIm ↔ x ∈ s ⊔ A.boundaries := by
  rw [cl_hIm_iff, Sub.mem_sup]
  exact exists_congr fun y ↦ and_congr_right fun _ ↦ by
    simp [← eq_sub_iff_add_eq', mem_boundaries]

theorem hIm_mono (le : s ≤ s') : s.hIm ≤ s'.hIm := by
  intro a ha
  obtain ⟨x,hx,hs,rfl⟩ := mem_hIm.mp ha
  exact cl_hIm s' hx (le hs)

@[simp] theorem hIm_bot : (⊥ : A.Sub).hIm = ⊥ := by
  ext a
  obtain ⟨x,hx,rfl⟩ := A.exists_cl a
  simp [cl_mem_hIm]

@[simp] theorem hIm_top : (⊤ : A.Sub).hIm = ⊤ := by
  ext a
  obtain ⟨x,hx,rfl⟩ := A.exists_cl a
  simp [cl_mem_hIm]

theorem adapted_iff :
    s.Adapted ↔ ∀ x ∈ s, A.Boundary x → ∃ y ∈ s, A.d y = x := by
  rw [Adapted, Hom.H_injective_iff]
  constructor
  · intro h x hs hx
    obtain ⟨y,e⟩ := h ⟨x,hs⟩ (dg_cycle.mpr hx.cycle) hx
    exact ⟨y,y.property, congrArg s.ι e⟩
  · intro h x _ hx
    obtain ⟨y,hs,e⟩ := h x x.property hx
    exact ⟨⟨y,hs⟩,dg_ext e⟩

theorem Adapted.lift (h : s.Adapted) {x} (hs : x ∈ s) (hx : A.Boundary x) :
    ∃ y ∈ s, A.d y = x :=
  adapted_iff.mp h x hs hx

theorem adapted_iff_deg :
    s.Adapted ↔ ∀ i x, A.Deg i x → x ∈ s → A.Boundary x → ∃ y ∈ s, A.d y = x := by

  rw [adapted_iff]
  refine ⟨fun h _ x _ ↦ h x, fun h x hs hx ↦ ?_⟩
  refine of_parts (fun x ↦ ∃ y ∈ s, A.d y = x) ⟨0,s.zero_mem,map_zero _⟩ ?_
    (fun i ↦ h i _ (deg_part ..) (s.part_mem hs i) (hx.part i))
  rintro _ _ ⟨y,hy,rfl⟩ ⟨z,hz,rfl⟩
  exact ⟨_,s.add_mem hy hz,map_add ..⟩

theorem Adapted.lift_deg (h : s.Adapted) {x} (hs : x ∈ s)
    (hx : A.Boundary x) (dx : A.Deg i x) :
    ∃ y ∈ s, A.Deg (i-1) y ∧ A.d y = x := by
  obtain ⟨y,hy,rfl⟩ := h.lift hs hx
  exact ⟨_,s.part_mem hy _,deg_part ..,(part_d ..).symm.trans dx.eq⟩

@[simp] theorem adapted_bot : (⊥ : A.Sub).Adapted := by simp [adapted_iff]

@[simp] theorem adapted_top : (⊤ : A.Sub).Adapted := by simp [adapted_iff, Boundary]

theorem qi_iff : s.ι.QI ↔ s.Adapted ∧ s.hIm = ⊤ :=
  and_congr Iff.rfl Hom.range_eq_top.symm

end Sub

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Sub

variable {s : A.Sub} {t : B.Sub} {u : C.Sub}

theorem Hom.hIm (f : A.Hom B i) (h : ∀ x ∈ s, f x ∈ t) {a} (ha : a ∈ s.hIm) :
    f.H a ∈ t.hIm := by
  obtain ⟨x,hx,hs,rfl⟩ := mem_hIm.mp ha
  rw [H_cl]
  exact cl_hIm t _ (h _ hs)

theorem Pair.hIm (p : A.Pair B C) (h : ∀ x ∈ s, ∀ y ∈ t, p x y ∈ u)
    {a b} (ha : a ∈ s.hIm) (hb : b ∈ t.hIm) :
    p.H a b ∈ u.hIm := by
  obtain ⟨x,hx,hs,rfl⟩ := mem_hIm.mp ha
  obtain ⟨y,hy,ht,rfl⟩ := mem_hIm.mp hb
  rw [H_cl]
  exact cl_hIm u _ (h _ hs _ ht)

namespace Sub

/-- Transport of the data relevant to purity for one filtration step. -/
structure Along (s : A.Sub) (t : B.Sub) (f : A.H → B.H) : Prop where
  bijective : Bijective f
  mem (x : A.H) : f x ∈ t.hIm ↔ x ∈ s.hIm
  adapted : s.Adapted ↔ t.Adapted

namespace Along

variable {f : A.H → B.H}

theorem apply (h : s.Along t f) {x} : x ∈ s.hIm → f x ∈ t.hIm :=
  (h.mem x).mpr

theorem refl (s : A.Sub) : s.Along s (fun x ↦ x) :=
  ⟨bijective_id,fun _ ↦ Iff.rfl,Iff.rfl⟩

theorem congr (h : s.Along t f) {g} (e : ∀ x, f x = g x) : s.Along t g :=
  funext e ▸ h

theorem trans (h : s.Along t f) {g} (k : t.Along u g) : s.Along u (fun x ↦ g (f x)) :=
  ⟨k.bijective.comp h.bijective, fun x ↦ (k.mem _).trans (h.mem x), h.adapted.trans k.adapted⟩

theorem symm (h : s.Along t f) {g} (l : LeftInverse g f) : t.Along s g := by
  have r := l.rightInverse_of_surjective h.bijective.surjective
  exact ⟨bijective_iff_has_inverse.mpr ⟨_,r,l⟩, fun y ↦ by rw [← h.mem,r y], h.adapted.symm⟩

theorem inverse {f : A.H.Hom B.H i} (h : s.Along t f) :
    t.Along s (f.inverse h.bijective) :=
  h.symm (f.inverse_apply _)

theorem of_square (hf : Bijective f) {g : s.dg.H → t.dg.H} (hg : Bijective g)
    (e : ∀ x, f (s.ι.H x) = t.ι.H (g x)) :
    s.Along t f := by
  refine ⟨hf, fun x ↦ ⟨?_,?_⟩, ?_⟩
  · rintro ⟨y,ey⟩
    obtain ⟨x,rfl⟩ := hg.2 y
    exact ⟨x,hf.1 ((e x).trans ey)⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,(e x).symm⟩
  · constructor
    · intro h y z e'
      obtain ⟨y,rfl⟩ := hg.2 y
      obtain ⟨z,rfl⟩ := hg.2 z
      exact congrArg g (h (hf.1 (by rwa [e,e])))
    · intro h x y xy
      exact hg.1 (h (by rw [← e,← e,xy]))

end Along
end Sub

theorem Hom.H_restrict (f : A.Hom B i) (s : A.Sub) (t : B.Sub) (h x) :
    f.H (s.ι.H x) = t.ι.H ((f.restrict s t h).H x) := by
  apply H_comm
  intro; rfl

theorem Hom.QI.along {f : A.Hom B i} (hf : f.QI)
    (h : ∀ x ∈ s, f x ∈ t) (q : (f.restrict s t h).QI) :
    s.Along t f.H :=
  .of_square hf.bijective q.bijective (f.H_restrict s t h)

theorem along_of_bijective {f : A.Hom B i} (hf : Bijective f)
    (h : ∀ x, f x ∈ t ↔ x ∈ s) :
    s.Along t f.H := by
  refine (f.qi_of_bijective hf).along (fun x ↦ (h x).mpr) (Hom.qi_of_bijective _ ⟨?_,?_⟩)
  · intro x y e
    exact dg_ext (hf.1 (congrArg t.ι e))
  · rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := hf.2 y
    exact ⟨⟨x,(h x).mp hy⟩,rfl⟩

theorem Sub.Adapted.qi_restrict (hs : s.Adapted)
    (f : A.Hom B i) (h : ∀ x ∈ s, f x ∈ t) (ha : s.Along t f.H) :
    (f.restrict s t h).QI := by
  constructor
  · intro x y e
    apply hs
    apply ha.bijective.injective
    rw [f.H_restrict s t h x,f.H_restrict s t h y,e]
  · intro y
    obtain ⟨a,e⟩ := ha.bijective.surjective (t.ι.H y)
    obtain ⟨x,rfl⟩ := (ha.mem a).mp ⟨_,e.symm⟩
    exact ⟨x, ha.adapted.mp hs ((f.H_restrict s t h x).symm.trans e)⟩

/-- Strictness at the source implies strictness at the target
if surjective on subcomplex cohomology, injective overall. -/
theorem Sub.Adapted.push (hs : s.Adapted)
    (f : A.Hom B i) (h : ∀ x ∈ s, f x ∈ t)
    (inj : Injective f.H) (surj : Surjective (f.restrict s t h).H) :
    t.Adapted := by
  intro x y e
  obtain ⟨x,rfl⟩ := surj x
  obtain ⟨y,rfl⟩ := surj y
  rw [hs (inj (show f.H (s.ι.H x) = f.H (s.ι.H y) by
    rwa [f.H_restrict s t h x,f.H_restrict s t h y]))]

theorem Sub.Adapted.pull (ht : t.Adapted)
    (f : A.Hom B i) (h : ∀ x ∈ s, f x ∈ t)
    (inj : Injective (f.restrict s t h).H) :
    s.Adapted := by
  intro x y e
  exact inj (ht (by rw [← f.H_restrict,← f.H_restrict,e]))

end BSD.Plate.DG

end OAI.NumberTheory.BirchSwinnertonDyer
