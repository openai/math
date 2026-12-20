module

public import OAI.NumberTheory.BSD.C08.Pose.Iso
public import OAI.NumberTheory.BSD.C08.Pose.Price
public import OAI.NumberTheory.BSD.C03.Interval
import OAI.NumberTheory.BSD.Cat.Env.Interval

/-!
# Descent along poses

Equivalence on objects and fibers; existence for admissible arrows;
isomorphism for matching endpoints.
-/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Pose.Desc

variable {C : Stage} {A B X Y : C.Obj} {P : A.Pose X} {Q : B.Pose Y}
variable {f f' : A ⟶ₒ B} {g g' : X ⟶ₒ Y}

theorem neg (d : P.Desc Q f g) : P.Desc Q (-f) (-g) := by
  intro a x h
  simpa [Coin] using congrArg Neg.neg (d h)

theorem sub (d : P.Desc Q f g) (d' : P.Desc Q f' g') :
    P.Desc Q (f-f') (g-g') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact d.add d'.neg

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Pose.Desc

namespace OAI.NumberTheory.BSD.AC.Bundle.Pose

variable {A : AC} {B C X Y : A.Bundle} {P : B.Pose X} {Q : C.Pose Y}
variable {f : B ⟶ᵦ C} {g : X ⟶ᵦ Y}

theorem Desc.neg (d : P.Desc Q f g) : P.Desc Q (-f) (-g) :=
  ⟨d.fiber.neg⟩

theorem Desc.sub {f' : B ⟶ᵦ C} {g' : X ⟶ᵦ Y} (d : P.Desc Q f g) (d' : P.Desc Q f' g') :
    P.Desc Q (f-f') (g-g') :=
  ⟨d.fiber.sub d'.fiber⟩

theorem adm_iff_obj : P.Adm Q f ↔ P.obj.Adm Q.obj f.obj := by
  have l := f.map_le_sat_iff P.good_lo Q.good_lo
  have h := f.map_le_sat_iff P.good_hi Q.good_hi
  rw [sat_lo, sat_lo] at l
  rw [sat_hi, sat_hi] at h
  exact ⟨fun a => ⟨l.mpr a.lo, h.mpr a.hi⟩,
         fun a => ⟨l.mp a.lo, h.mp a.hi⟩⟩

theorem Adm.obj (h : P.Adm Q f) : P.obj.Adm Q.obj f.obj := adm_iff_obj.mp h

private theorem square_of_obj (d : P.obj.Desc Q.obj f.obj g.obj) :
    ∃ j : P.bar ⟶ᵦ Q.bar, Q.π ∘ᵦ f = j ∘ᵦ P.π ∧ Q.ι ∘ᵦ g = j ∘ᵦ P.ι := by
  obtain ⟨j,hf,hg⟩ := d.square
  exact ⟨P.bar.ofObj Q.bar j, Hom.ext hf, Hom.ext hg⟩

theorem Desc.of_obj (d : P.obj.Desc Q.obj f.obj g.obj) : P.Desc Q f g := by
  obtain ⟨j,hf,hg⟩ := square_of_obj d
  exact .of_square j hf hg

section
variable (P Q f)

def desc (h : P.Adm Q f) : X ⟶ᵦ Y :=
  X.ofObj Y (P.obj.desc Q.obj f.obj h.obj)

theorem desc_obj (h : P.Adm Q f) :
    (P.desc Q f h).obj = P.obj.desc Q.obj f.obj h.obj := by
  rfl

theorem desc_spec (h : P.Adm Q f) : P.Desc Q f (P.desc Q f h) :=
  Desc.of_obj (P.obj.desc_spec Q.obj f.obj h.obj)

theorem desc_fiber (h : P.Adm Q f) :
    (P.desc Q f h).fiber = P.fiber.desc Q.fiber f.fiber h.fiber :=
  (P.desc_spec Q f h).fiber.unique (P.fiber.desc_spec Q.fiber f.fiber h.fiber)

theorem exists_desc (h : P.Adm Q f) : ∃ g, P.Desc Q f g := ⟨_, P.desc_spec Q f h⟩

end

theorem Desc.obj (d : P.Desc Q f g) : P.obj.Desc Q.obj f.obj g.obj := by
  rw [d.unique (P.desc_spec Q f d.adm), desc_obj]
  exact P.obj.desc_spec ..

theorem desc_iff_obj : P.Desc Q f g ↔ P.obj.Desc Q.obj f.obj g.obj :=
  ⟨Desc.obj, Desc.of_obj⟩

theorem Desc.square (d : P.Desc Q f g) :
    ∃ j : P.bar ⟶ᵦ Q.bar, Q.π ∘ᵦ f = j ∘ᵦ P.π ∧ Q.ι ∘ᵦ g = j ∘ᵦ P.ι :=
  square_of_obj d.obj

variable {e : B ≅ᵦ C} {u : X ≅ᵦ Y}

theorem DescIso.of_obj (d : P.obj.DescIso Q.obj e.obj u.obj) :
    P.DescIso Q e u :=
  ⟨Desc.of_obj d.hom, Desc.of_obj d.inv⟩

theorem DescIso.obj (d : P.DescIso Q e u) :
    P.obj.DescIso Q.obj e.obj u.obj :=
  ⟨d.hom.obj, d.inv.obj⟩

theorem DescIso.unique {v : X ≅ᵦ Y} (d : P.DescIso Q e u) (d' : P.DescIso Q e v) :
    u = v :=
  Iso.ext (Obj.Iso.ext fun x => congrArg (fun k => k.obj x) (d.hom.unique d'.hom))

theorem DescIso.of_hom (d : P.Desc Q e.hom u.hom) (h : e.fiber.hom.map P.hi = Q.hi) :
    P.DescIso Q e u := by
  refine .of_fiber (.of_iff fun a x => ⟨fun t => ?_, fun t => d.fiber t⟩)
  have ha : a ∈ P.fiber.hi := by
    rw [fiber_hi, ← e.fiber.hom.comap_map_of_injective e.fiber.injective P.hi, h]
    exact t.mem_hi
  obtain ⟨y,hy⟩ := P.fiber.mem_hi.mp ha
  rwa [u.fiber.injective (t.unique (d.fiber hy))]

theorem Desc.bijective (d : P.Desc Q f g) (hi : Injective f.obj) (hs : f.IsStrict)
    (hl : f.fiber.map P.lo = Q.lo) (hh : f.fiber.map P.hi = Q.hi) :
    Bijective g.obj :=
  d.obj.bijective hi
    (by rw [← sat_lo, ← sat_lo, ← f.sat_map hs hi, hl])
    (by rw [← sat_hi, ← sat_hi, ← f.sat_map hs hi, hh])

section
variable (P Q e)
variable (hl : e.fiber.hom.map P.lo = Q.lo) (hh : e.fiber.hom.map P.hi = Q.hi)
include hl hh

def descIso : X ≅ᵦ Y :=
  (P.desc Q e.hom ⟨hl.le,hh.le⟩).toIso
    ((P.desc_spec Q e.hom _).bijective e.obj.injective e.isStrict hl hh)

theorem descIso_hom : (P.descIso Q e hl hh).hom = P.desc Q e.hom ⟨hl.le,hh.le⟩ := by
  rfl

theorem descIso_spec : P.DescIso Q e (P.descIso Q e hl hh) :=
  DescIso.of_hom (by rw [descIso_hom]; exact P.desc_spec ..) hh

end

section
variable (P) (Q : B.Pose Y)
variable (hl : P.lo = Q.lo) (hh : P.hi = Q.hi)
include hl hh

def matchIso : X ≅ᵦ Y :=
  P.descIso Q (.refl _) (by simpa using hl) (by simpa using hh)

theorem matchIso_spec : P.DescIso Q (.refl _) (P.matchIso Q hl hh) :=
  P.descIso_spec ..

end

end OAI.NumberTheory.BSD.AC.Bundle.Pose

/-!
# Restricting a pose

Restrict to a saturated subobject (same bottom) or a bundle quotient
(same top). Descent and preimage formula.
-/

namespace OAI.NumberTheory.BSD.AC.Bundle.Pose

variable {A : AC} {B X Y : A.Bundle} (P : B.Pose X)

section
variable (f : Y ⟶ᵦ X) (hi : Injective f.obj) (hs : f.IsStrict)
include hi hs

/-- Move upper endpoint in by a saturated subobject. -/
def into : B.Pose Y where
  bar := P.bar
  π := P.π
  ι := P.ι ∘ᵦ f
  surjective := P.surjective
  injective := P.injective.comp hi
  strict := Hom.IsStrict.comp_mono P.strict hs P.injective

theorem Desc.into :
    (P.into f hi hs).Desc P B.id f := by
  refine .of_square (P.bar.id) ?_ ?_
  · exact (Hom.comp_id P.π).trans (Hom.id_comp P.π).symm
  · exact (Hom.id_comp (P.ι ∘ᵦ f)).symm

theorem into_pre (V) :
    (P.into f hi hs).pre V = P.pre (f.fiber.map V) :=
  congrArg P.π.fiber.comap (P.ι.fiber.comp_map f.fiber V)

theorem into_hi :
    (P.into f hi hs).hi = P.pre f.fiber.range :=
  P.into_pre f hi hs ⊤

theorem into_lo :
    (P.into f hi hs).lo = P.lo := by
  simp [lo, into_pre]

end

section
variable (U : X.Cut) (h : X.Good U)

def sub : B.Pose (X.sub U h) :=
  P.into (X.incl U h) (X.sat U).incl_injective (X.isStrict_incl h)

theorem Desc.incl :
    (P.sub U h).Desc P B.id (X.incl U h) :=
  Desc.into ..

theorem sub_pre (V) :
    (P.sub U h).pre V = P.pre (U.incl.map V) :=
  P.into_pre ..

theorem sub_lo :
    (P.sub U h).lo = P.lo :=
  P.into_lo ..

theorem sub_hi :
    (P.sub U h).hi = P.pre U := by
  rw [hi, sub_pre, Obj.Hom.map_top, Obj.Cut.range_incl]

end

private theorem of_diagram (f : X ⟶ᵦ Y) (hf : Surjective f.obj) {Z : A.Bundle}
    (i : Y ⟶ᵦ Z) (q : P.bar ⟶ᵦ Z)
    (hi : Injective i.obj) (hs : i.IsStrict) (hq : Surjective q.obj)
    (comm : i ∘ᵦ f = q ∘ᵦ P.ι)
    (ker : q.obj.ker = P.ι.obj.map f.obj.ker) :
    ∃ Q : B.Pose Y, P.Desc Q B.id f ∧ Q.hi = P.hi := by
  let Q : B.Pose Y := ⟨Z, q ∘ᵦ P.π, i, hq.comp P.surjective, hi, hs⟩
  have d : P.Desc Q B.id f := .of_square q (Hom.comp_id _) comm
  have k : Q.lo = P.pre f.fiber.ker := by
    rw [← ker_π]
    change (q.fiber.comp P.π.fiber).ker = _
    rw [Obj.Hom.ker_comp, ← q.generic_ker, ker, P.ι.generic_map, f.generic_ker]
    rfl
  refine ⟨Q,d,?_⟩
  rw [Pose.hi, ← Obj.Hom.range_eq_top.mpr (f.surjective_fiber hf), d.pre_range, k]
  simpa using P.pre_le f.fiber.ker

section
variable (f : X ⟶ᵦ Y) (hf : Surjective f.obj)
include hf

theorem exists_onto : ∃ Q : B.Pose Y, P.Desc Q B.id f ∧ Q.hi = P.hi := by
  obtain ⟨Z,i,q,hi,hq,comm,ker⟩ := P.isSatMono.pushout f hf
  exact of_diagram P f hf i q hi.1 hi.2 hq comm.symm ker

/-- Move lower endpoint in by a quotient. -/
def onto : B.Pose Y :=
  (P.exists_onto f hf).choose

theorem Desc.onto : P.Desc (P.onto f hf) B.id f :=
  (P.exists_onto f hf).choose_spec.1

theorem onto_hi : (P.onto f hf).hi = P.hi :=
  (P.exists_onto f hf).choose_spec.2

theorem onto_pre (V) :
    (P.onto f hf).pre V = P.pre (f.fiber.comap V) := by
  rw [(Desc.onto P f hf).pre_comap V, ← P.onto_hi f hf, id_fiber, Obj.Hom.id_comap,
      inf_eq_right.mpr ((P.onto f hf).pre_le _)]

theorem onto_lo : (P.onto f hf).lo = P.pre f.fiber.ker :=
  P.onto_pre f hf ⊥

end

variable (U : X.Cut) (h : X.Good U)

def quot : B.Pose (X.quot U h) :=
  P.onto (X.proj U h) (X.sat U).proj_surjective

theorem Desc.proj :
    P.Desc (P.quot U h) B.id (X.proj U h) :=
  Desc.onto ..

theorem quot_pre (V) :
    (P.quot U h).pre V = P.pre (U.proj.comap V) :=
  P.onto_pre ..

theorem quot_hi :
    (P.quot U h).hi = P.hi :=
  P.onto_hi ..

theorem quot_lo :
    (P.quot U h).lo = P.pre U := by
  rw [lo, quot_pre, Obj.Hom.comap_bot, Obj.Cut.ker_proj]

end OAI.NumberTheory.BSD.AC.Bundle.Pose

/-!
# Canonical interval poses
-/

namespace OAI.NumberTheory.BSD.AC.Bundle

variable {A : AC}

section

variable (B : A.Bundle) (L H : B.Cut) (hl : B.Good L) (hh : B.Good H) (h : L ≤ H)
include h

@[expose] def seg : B.Pose (B.interval L H hl hh) where
  bar := B.quot L hl
  π := B.proj L hl
  ι := B.intervalIncl L H hl hh
  surjective := (B.sat L).proj_surjective
  injective := B.intervalIncl_injective ..
  strict := B.isStrict_intervalIncl hl hh h

@[simp] theorem seg_lo : (B.seg L H hl hh h).lo = L :=
  (Pose.ker_π _).symm.trans L.ker_proj

@[simp] theorem seg_hi : (B.seg L H hl hh h).hi = H := by
  change L.proj.comap (L.proj.map H).incl.range = H
  rw [Obj.Cut.range_incl, Obj.Hom.comap_map, Obj.Cut.ker_proj, sup_eq_right.mpr h]

theorem Pose.Desc.cls :
    ((Pose.full B).sub H hh).Desc (B.seg L H hl hh h) B.id (B.cls L H hl hh) :=
  .of_square (B.proj L hl) rfl ((B.intervalIncl_cls ..).trans (by
    change _ = _ ∘ᵦ (B.id ∘ᵦ B.incl H hh)
    rw [Hom.id_comp]))

theorem seg_pre (U) : (B.seg L H hl hh h).pre U = L.pre H U := by
  have hu : (B.seg L H hl hh h).pre U ≤ H := by simpa using (B.seg L H hl hh h).pre_le U
  have e := (Pose.Desc.cls B L H hl hh h).pre_comap U
  rw [Pose.sub_pre, Pose.full_pre, Pose.sub_hi, Pose.full_pre, id_fiber, Obj.Hom.id_comap,
      inf_eq_right.mpr hu] at e
  exact e.symm

theorem seg_part (V) : (B.seg L H hl hh h).part V = L.part H V := by
  apply (B.seg L H hl hh h).pre_injective
  rw [Pose.pre_part', seg_lo, seg_hi, seg_pre, Obj.Cut.pre_part, inf_eq_right.mpr h,
      inf_comm V]

theorem Pose.Desc.intervalMap
    {C : A.Bundle} {L' H' : C.Cut} (hl' : C.Good L') (hh' : C.Good H') (h' : L' ≤ H')
    (f : B ⟶ᵦ C) (dl : f.fiber.map L ≤ L') (dh : f.fiber.map H ≤ H') :
    (B.seg L H hl hh h).Desc (C.seg L' H' hl' hh' h') f
      (f.intervalMap hl hh hl' hh' dl dh) :=
  .of_square (f.quotMap hl hl' dl)
    (f.quotMap_proj _ _ _).symm (f.intervalIncl_intervalMap ..)

end

namespace Pose

variable {B X : A.Bundle} (P : B.Pose X)

/-- Canonical isomorphism of an interval presentation with the canonical interval bundle. -/
def intervalIso : X ≅ᵦ B.interval P.lo P.hi P.good_lo P.good_hi :=
  P.matchIso (B.seg _ _ P.good_lo P.good_hi P.le)
    (B.seg_lo ..).symm (B.seg_hi ..).symm

theorem intervalIso_spec :
    P.DescIso (B.seg _ _ P.good_lo P.good_hi P.le) (.refl _) P.intervalIso :=
  P.matchIso_spec ..

theorem intervalIso_pre (U : X.Cut) :
    P.lo.pre P.hi (P.intervalIso.fiber.hom.map U) = P.pre U := by
  rw [← B.seg_pre _ _ P.good_lo P.good_hi P.le]
  simpa using (P.intervalIso_spec.map_pre U).symm

end Pose
end OAI.NumberTheory.BSD.AC.Bundle
