module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Cohomology

/-!
# Quasi-isomorphisms, injective complexes and the data of a derived model
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open Plate CategoryTheory

variable {X Y : Land} {A B C S : Box X} {i j k : ℤ}

/-! ## Quasi-isomorphisms -/

/-- Homogeneous quasi-isomorphism; `k` is degree (usually zero). -/
structure RawMap.QI (u : A.raw B) (k : ℤ) : Prop extends u.Closed k where
  bij (x : X.Pt) : (toClosed.hom x).QI

variable {u : A.raw B} {v : B.raw C}

theorem RawMap.Closed.qi_of_bij (hu : u.Closed i) (h : u.Bij) : u.QI i :=
  ⟨hu, fun x => DG.Hom.qi_of_bijective _ (h x)⟩

@[simp] theorem qi_rid (A : Box X) : (rid A).QI 0 :=
  (closed_rid A).qi_of_bij (by intro; exact Function.bijective_id)

namespace RawMap.QI

theorem closed (hu : u.QI i) : u.Closed i := hu.toClosed

theorem cast (hu : u.QI i) (e : i=j) : u.QI j := e ▸ hu

private theorem hom_comp (hv : v.Closed j) (hu : u.Closed i)
    (h : (v.comp u).Closed (i+j)) (x : X.Pt) :
    h.hom x = (hv.hom x).compose (hu.hom x) := by
  ext; rfl

theorem comp' (hv : v.QI j) (hu : u.QI i) : (v.comp u).QI (i+j) :=
  ⟨(hv.closed.comp hu.closed).cast (add_comm ..), fun x =>
    (congrArg DG.Hom.QI (hom_comp hv.closed hu.closed
      ((hv.closed.comp hu.closed).cast (add_comm ..)) x)).mpr
      ((hv.bij x).compose (hu.bij x))⟩

theorem comp (hv : v.QI j) (hu : u.QI i) : (v.comp u).QI (j+i) :=
  (hv.comp' hu).cast (add_comm ..)

theorem of_comp_left (hv : v.QI j) (hu : u.Closed i) (h : (v.comp u).QI (j+i)) :
    u.QI i :=
  ⟨hu, fun x => (hv.bij x).compose_left_iff.mp
     ((congrArg DG.Hom.QI (hom_comp hv.closed hu
        (h.closed.cast (add_comm ..)) x)).mp ((h.cast (add_comm ..)).bij x))⟩

theorem of_comp_right (hu : u.QI i) (hv : v.Closed j) (h : (v.comp u).QI (j+i)) :
    v.QI j :=
  ⟨hv, fun x => (hu.bij x).compose_right_iff.mp
     ((congrArg DG.Hom.QI (hom_comp hv hu.closed
        (h.closed.cast (add_comm ..)) x)).mp ((h.cast (add_comm ..)).bij x))⟩

theorem rp (hu : u.QI i) (f : Y ⟶ X) : (rp f u).QI i :=
  ⟨hu.closed.rp _, fun _ => hu.bij _⟩

end RawMap.QI

/-! ## Homotopy category K

Only need Hom groups `(A.raw B).H` and functor laws, no category instance. -/

def kcompPair : (B.raw C).H.Pair (A.raw B).H (A.raw C).H := mulPair.H

def kcomp (g : (B.raw C).H) (f : (A.raw B).H) : (A.raw C).H := kcompPair g f

def kid (A : Box X) : (A.raw A).H :=
  (A.raw A).cl (rid A) (closed_rid A).cyc

@[simp] theorem kcompPair_apply (g : (B.raw C).H) (f : (A.raw B).H) :
    kcompPair g f = kcomp g f := rfl

@[simp] theorem kcomp_cl (hv : (B.raw C).Cycle v) (hu : (A.raw B).Cycle u) :
    kcomp ((B.raw C).cl v hv) ((A.raw B).cl u hu) =
      (A.raw C).cl (v.comp u) (mulPair.cycle hv hu) :=
  mulPair.H_cl ..

variable (g : (B.raw C).H) (f : (A.raw B).H)

theorem kcomp_assoc (h : (C.raw S).H) :
    kcomp (kcomp h g) f = kcomp h (kcomp g f) := by
  induction h using DG.H_induction
  induction g using DG.H_induction
  induction f using DG.H_induction
  simp [raw.comp_assoc]

@[simp] theorem kid_comp : kcomp (kid B) f = f := by
  induction f using DG.H_induction
  simp [kid]

@[simp] theorem kcomp_id : kcomp f (kid A) = f := by
  induction f using DG.H_induction
  simp [kid]

@[simp] theorem deg_kid (A : Box X) : (A.raw A).H.Deg 0 (kid A) :=
  (closed_rid A).deg.cl _

@[simp] theorem kcomp_zero : kcomp g (0 : (A.raw B).H) = 0 :=
  map_zero (kcompPair g)
@[simp] theorem kzero_comp : kcomp (0 : (B.raw C).H) f = 0 :=
  map_zero (kcompPair.toAddMonoidHom.flip f)

@[simp] theorem kcomp_add (f' : (A.raw B).H) :
    kcomp g (f+f') = kcomp g f + kcomp g f' :=
  map_add (kcompPair g) ..
@[simp] theorem kadd_comp (g' : (B.raw C).H) :
    kcomp (g+g') f = kcomp g f + kcomp g' f :=
  map_add (kcompPair.toAddMonoidHom.flip f) ..

@[simp] theorem kcomp_sub (f' : (A.raw B).H) :
    kcomp g (f-f') = kcomp g f - kcomp g f' :=
  map_sub (kcompPair g) ..
@[simp] theorem ksub_comp (g' : (B.raw C).H) :
    kcomp (g-g') f = kcomp g f - kcomp g' f :=
  map_sub (kcompPair.toAddMonoidHom.flip f) ..

variable {g f}

theorem deg_kcomp (dg : (B.raw C).H.Deg j g) (df : (A.raw B).H.Deg i f) :
    (A.raw C).H.Deg (i+j) (kcomp g f) :=
  (kcompPair.deg dg df).cast (add_comm ..)

/-! ## Termwise injectives -/

/-- Termwise injectivity as one consequence for all degrees at once.
Extension tested on **raw** maps—not necessarily cycles. -/
structure Inj (I : Box X) : Prop where
  extend {A B : Box X} {u : A.raw B} (deg : (A.raw B).Deg 0 u)
    (mono : u.Monic) (t : A.raw I) : ∃ s : B.raw I, s.comp u = t

theorem Inj.extend_deg {I : Box X} (h : I.Inj) (du : (A.raw B).Deg 0 u)
    (mu : u.Monic) {t : A.raw I} (dt : (A.raw I).Deg k t) :
    ∃ s : B.raw I, (B.raw I).Deg k s ∧ s.comp u = t := by
  obtain ⟨s,rfl⟩ := h.extend du mu t
  refine ⟨_, DG.deg_part _ k s, ?_⟩
  exact Eq.trans (by simpa using (mulPair.part_right du k s).symm) dt.eq

/-- A termwise injective resolution preserving lower bounds. -/
structure Resolution (A : Box X) where
  obj : Box X
  embed : A.raw obj
  inj : obj.Inj
  monic : embed.Monic
  qi : embed.QI 0
  ge {i : ℤ} : A.RawGE i → obj.RawGE i

/-- Hom on derived complexes, presented by universal data.
This abstracts away the specific construction (maps up to homotopy
between injective resolutions). -/
structure DerivedModel (X : Land) where
  hom : Box X → Box X → DG
  zero_d {A B : Box X} (x : hom A B) : (hom A B).d x = 0
  comp {A B C : Box X} : (hom B C).Pair (hom A B) (hom A C)
  fromK {A B : Box X} : (A.raw B).H.Hom (hom A B)
  assoc {A B C S : Box X} (f : hom A B) (g : hom B C) (h : hom C S) :
    comp h (comp g f) = comp (comp h g) f
  id_comp {A B : Box X} (x : hom A B) : comp x (fromK (kid A)) = x
  comp_id {A B : Box X} (x : hom A B) : comp (fromK (kid B)) x = x
  functorial {A B C : Box X} (g : (B.raw C).H) (f : (A.raw B).H) :
    fromK (kcomp g f) = comp (fromK g) (fromK f)
  bij (A : Box X) {B : Box X} : B.Inj → Function.Bijective (fromK (A:=A) (B:=B))
  iso {A B : Box X} {k : ℤ} {u : A.raw B} (q : u.QI k) : ∃ t : hom B A,
    comp t (fromK ((A.raw B).cl u q.cyc)) = fromK (kid A) ∧
    comp (fromK ((A.raw B).cl u q.cyc)) t = fromK (kid B)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
