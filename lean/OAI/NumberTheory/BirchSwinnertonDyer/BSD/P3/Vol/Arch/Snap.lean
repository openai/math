module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Arch.Virtual

/-!
# Gauged realization

Synchronize possibly many gauges for the realization functor (from
the intrinsic category of virtual projectives to the matrix category),
both exact and at precision. This file covers sending arrows, the
canonical gauge, comparison between gauges, the tiny ideal test on
virtual morphisms, and reindexing.

Not asserting that objects in the precision category lift (we only
need fullness).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Arch
open CategoryTheory Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Type*} [Category C] [Preadditive C] [CostCat C] {W : C} {I J K : Type}
variable (A : Arch W I)

/-- Reduction from matrix category to precision category. -/
abbrev toPrec : A.exact.Cat ⥤ A.Cat :=
  A.fromExact.functor

/-- From virtual projectives to precision matrices. -/
@[instance_reducible] def build : A.Virtual ⥤ A.Cat :=
  A.realize ⋙ A.toPrec
instance : A.realize.IsEquivalence :=
  inferInstanceAs (A.trivialization.equiv.functor.IsEquivalence)

instance : A.build.Additive := by
  unfold build
  infer_instance

lemma build_map {X Y : A.Virtual} (f : X ⟶ Y) :
    A.build.map f = A.toPrec.map (A.realize.map f) := rfl

section
open Log.Proj

variable {P Q : A.exact.Cat}

lemma rel_toPrec_map (f : P ⟶ Q) :
    A.ctrl.Rel (A.toPrec.map f).mat f.mat :=
  A.fromExact.rel_mat_map f

lemma toPrec_map_eq_iff (f g : P ⟶ Q) :
    A.toPrec.map f = A.toPrec.map g ↔ A.ctrl.Rel f.mat g.mat := by
  rw [Hom.eq_iff]
  exact ⟨fun h => ((A.rel_toPrec_map f).symm.trans h).trans (A.rel_toPrec_map g),
    fun h => ((A.rel_toPrec_map f).trans h).trans (A.rel_toPrec_map g).symm⟩

lemma toPrec_map_zero_iff (f : P ⟶ Q) :
    A.toPrec.map f = 0 ↔ A.Small f.mat := by
  rw [← A.toPrec.map_zero P Q, toPrec_map_eq_iff, Hom.mat_zero, Control.Rel, sub_zero]

instance : A.toPrec.Full where
  map_surjective {P Q} f := by
    refine ⟨project P Q f.mat f.good, ?_⟩
    rw [Hom.eq_iff]
    refine (A.rel_toPrec_map _).trans ?_
    rw [mat_project]
    exact (f.left.mul_right (A.toPrec.obj P).good).trans f.right

instance : A.build.Full := by
  unfold build
  infer_instance

end

/-- A gauge identifying a virtual object with a concrete exact matrix
projective, simultaneously over the index set. -/
structure Snap (X : A.Virtual) (P : A.exact.Cat) where
  iso : X ≅ A.forget.obj P

/-- The canonical gauge supplied by the realization functor. -/
def snap (X : A.Virtual) : A.Snap X (A.realize.obj X) :=
  ⟨A.trivialization.equiv.unitIso.app X⟩

variable {A} {X Y Z : A.Virtual} {P Q R : A.exact.Cat}

namespace Snap

variable (x : A.Snap X P) (y : A.Snap Y Q) (z : A.Snap Z R)

/-- Send a virtual arrow to exact matrices in the given gauges. -/
def send (f : X ⟶ Y) : P ⟶ Q :=
  A.forget.preimage (x.iso.inv ≫ f ≫ y.iso.hom)

theorem map_send (f : X ⟶ Y) :
    A.forget.map (x.send y f) = x.iso.inv ≫ f ≫ y.iso.hom :=
  A.forget.map_preimage _

@[reassoc] theorem sq_send (f : X ⟶ Y) :
    x.iso.hom ≫ A.forget.map (x.send y f) = f ≫ y.iso.hom := by
  rw [map_send, Iso.hom_inv_id_assoc]

theorem send_eq (f : X ⟶ Y) (g : P ⟶ Q) :
    x.send y f = g ↔ x.iso.hom ≫ A.forget.map g = f ≫ y.iso.hom := by
  rw [← x.sq_send y f, cancel_epi, A.forget.map_injective.eq_iff, eq_comm]

theorem send_bijective : Function.Bijective (x.send y) := by
  constructor
  · intro f g h
    rw [send_eq, sq_send, cancel_mono] at h
    exact h.symm
  · intro g
    exact ⟨x.iso.hom ≫ A.forget.map g ≫ y.iso.inv, (x.send_eq y ..).mpr (by simp)⟩

theorem snap_send (f : X ⟶ Y) :
    (A.snap X).send (A.snap Y) f = A.realize.map f :=
  (send_eq ..).mpr (A.trivialization.equiv.unitIso.hom.naturality f).symm

theorem send_mat (f : X ⟶ Y) (i : I) :
    (x.send y f).mat i = (x.iso.inv.raw i ≫ f.raw i ≫ y.iso.hom.raw i).matrix :=
  congrArg (fun g => (VP.Hom.raw g i).matrix) (x.map_send y f)

@[simp] theorem send_id : x.send x (𝟙 _) = 𝟙 _ := by
  rw [send_eq]
  simp

/-- Also useful right-to-left, collapsing composites through
intermediate choices of gauges. -/
theorem send_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    x.send z (f ≫ g) = x.send y f ≫ y.send z g := by
  rw [send_eq, A.forget.map_comp, sq_send_assoc, sq_send, Category.assoc]

@[simp] theorem send_zero : x.send y 0 = 0 := by
  rw [send_eq]
  simp

@[simp] theorem send_add (f g : X ⟶ Y) :
    x.send y (f + g) = x.send y f + x.send y g := by
  rw [send_eq, A.forget.map_add, Preadditive.comp_add, sq_send, sq_send,
    Preadditive.add_comp]

def sendEquiv : (X ⟶ Y) ≃+ (P ⟶ Q) where
  toEquiv := Equiv.ofBijective _ (x.send_bijective y)
  map_add' := x.send_add y

def sendIso (e : X ≅ Y) : P ≅ Q where
  hom := x.send y e.hom
  inv := y.send x e.inv
  hom_inv_id := by rw [← send_comp, e.hom_inv_id, send_id]
  inv_hom_id := by rw [← send_comp, e.inv_hom_id, send_id]

/-- Represent a virtual arrow at precision, in given gauges. -/
def rep (f : X ⟶ Y) : A.toPrec.obj P ⟶ A.toPrec.obj Q :=
  A.toPrec.map (x.send y f)

theorem rep_surjective : Function.Surjective (x.rep y) :=
  A.toPrec.map_surjective.comp (x.send_bijective y).2

theorem snap_rep (f : X ⟶ Y) :
    (A.snap X).rep (A.snap Y) f = A.build.map f := by
  rw [rep, snap_send, build_map]

@[simp] theorem rep_id : x.rep x (𝟙 _) = 𝟙 _ := by
  rw [rep, send_id, A.toPrec.map_id]

theorem rep_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    x.rep z (f ≫ g) = x.rep y f ≫ y.rep z g := by
  unfold rep
  rw [← A.toPrec.map_comp, ← send_comp]

@[simp] theorem rep_zero : x.rep y 0 = 0 := by
  rw [rep, send_zero, A.toPrec.map_zero]

@[simp] theorem rep_add (f g : X ⟶ Y) :
    x.rep y (f + g) = x.rep y f + x.rep y g := by
  unfold rep
  rw [← A.toPrec.map_add, ← send_add]

def repAddHom : (X ⟶ Y) →+ (A.toPrec.obj P ⟶ A.toPrec.obj Q) :=
  ⟨⟨x.rep y, x.rep_zero y⟩, x.rep_add y⟩

def repIso (e : X ≅ Y) : A.toPrec.obj P ≅ A.toPrec.obj Q :=
  A.toPrec.mapIso (x.sendIso y e)

theorem repIso_hom (e : X ≅ Y) : (x.repIso y e).hom = x.rep y e.hom := rfl
theorem repIso_inv (e : X ≅ Y) : (x.repIso y e).inv = y.rep x e.inv := rfl

variable (t : A.Snap X Q)

/-- Gauge change. -/
def cmp : P ≅ Q := x.sendIso t (.refl _)

theorem cmp_hom : (x.cmp t).hom = x.send t (𝟙 _) := rfl
theorem cmp_inv : (x.cmp t).inv = t.send x (𝟙 _) := rfl

/-- Its reduction. -/
def cmpP : A.toPrec.obj P ≅ A.toPrec.obj Q := A.toPrec.mapIso (x.cmp t)

theorem cmpP_hom : (x.cmpP t).hom = x.rep t (𝟙 _) := rfl
theorem cmpP_inv : (x.cmpP t).inv = t.rep x (𝟙 _) := rfl

variable {P' Q' : A.exact.Cat}

theorem cmp_naturality (x' : A.Snap X P') (y' : A.Snap Y Q') (f : X ⟶ Y) :
    x.send y f ≫ (y.cmp y').hom = (x.cmp x').hom ≫ x'.send y' f := by
  rw [cmp_hom, cmp_hom, ← send_comp, ← send_comp, Category.comp_id, Category.id_comp]

theorem cmpP_naturality (x' : A.Snap X P') (y' : A.Snap Y Q') (f : X ⟶ Y) :
    x.rep y f ≫ (y.cmpP y').hom = (x.cmpP x').hom ≫ x'.rep y' f := by
  rw [cmpP_hom, cmpP_hom, ← rep_comp, ← rep_comp, Category.comp_id, Category.id_comp]

theorem rep_eq_iff (f g : X ⟶ Y) :
    x.rep y f = x.rep y g ↔ A.build.map f = A.build.map g := by
  rw [← cancel_mono (y.cmpP (A.snap Y)).hom, x.cmpP_naturality y (A.snap X) _ f,
    x.cmpP_naturality y (A.snap X) _ g, cancel_epi, snap_rep, snap_rep]

end Snap

/-- Vanishing in the precision category, on virtual arrows. -/
def Tiny (A : Arch W I) {X Y : A.Virtual} (f : X ⟶ Y) : Prop :=
  A.build.map f = 0

namespace Snap

variable (x : A.Snap X P) (y : A.Snap Y Q)

theorem rep_eq_zero_iff (f : X ⟶ Y) : x.rep y f = 0 ↔ A.Tiny f := by
  rw [← x.rep_zero y, rep_eq_iff, A.build.map_zero]; rfl

theorem tiny_iff (f : X ⟶ Y) :
    A.Tiny f ↔ A.Small (x.send y f).mat := by
  rw [← x.rep_eq_zero_iff y f, rep, toPrec_map_zero_iff]

end Snap

section Presented
variable (A) {p : ∀ i, Presentation (X.raw i)} {q : ∀ i, Presentation (Y.raw i)}

def presented (hp : X.Licensed p) :
    A.Snap X (A.trivialization.presentObj hp) :=
  ⟨A.trivialization.presentIso hp⟩

theorem presented_send_mat (hp : X.Licensed p) (hq : Y.Licensed q) (f : X ⟶ Y) :
    ((A.presented hp).send (A.presented hq) f).mat = present p q f.raw :=
  MF.ext ((A.presented hp).send_mat _ f)

theorem tiny_iff_small (hp : X.Licensed p) (hq : Y.Licensed q) (f : X ⟶ Y) :
    A.Tiny f ↔ A.Small (present p q f.raw) := by
  rw [(A.presented hp).tiny_iff (A.presented hq), presented_send_mat]

theorem tiny_iff_weight (hs : A.strict = false)
    (hp : X.Licensed p) (hq : Y.Licensed q) (f : X ⟶ Y) :
    A.Tiny f ↔ ScaledMWeight A.u A.T (fun i => -(A.prec i)) (present p q f.raw) := by
  rw [(A.presented hp).tiny_iff (A.presented hq), ← A.presented_send_mat hp hq]
  exact ⟨fun h => h.wt, fun h =>
    ⟨((A.presented hp).send (A.presented hq) f).good, h, by simp [hs]⟩⟩

theorem tiny_iff_concrete (hs : A.strict = false)
    (hx : X.IsConcrete) (hy : Y.IsConcrete) (f : X ⟶ Y) :
    A.Tiny f ↔ ScaledMWeight A.u A.T (fun i => -(A.prec i)) (VP.matrices f.raw) := by
  rw [A.tiny_iff_weight hs hx hy, present_taut]
  rfl

/-- Realize by literal idempotent matrices, if tautological charts are licensed. -/
@[instance_reducible] def bare (hx : X.IsConcrete) : A.exact.Cat where
  n i := (X.raw i).shape
  e := VP.pmatrix X.raw
  good := A.trivialization.iff.mpr ⟨hx.good, X.over⟩
  idem :=
    Control.Rel.of_eq (C := A.exact.ctrl) hx.good.row hx.good.row
      (MF.ext fun i => (X.raw i).proj_idem)

lemma concrete_forget (P : A.exact.Cat) : (A.forget.obj P).IsConcrete := rfl

def concrete (hx : X.IsConcrete) : A.Snap X (A.bare hx) where
  iso := {
    hom := ⟨fun i => 𝟙 (X.raw i), X.over,
      (VP.good_iff_concrete hx (A.concrete_forget _) _).mpr hx.good⟩
    inv := ⟨fun i => 𝟙 (X.raw i), X.over,
      (VP.good_iff_concrete (A.concrete_forget _) hx _).mpr hx.good⟩
    hom_inv_id := VP.Hom.ext fun i => Category.id_comp (𝟙 (X.raw i))
    inv_hom_id := VP.Hom.ext fun i => Category.id_comp (𝟙 (X.raw i))
  }

theorem concrete_send_mat (hx : X.IsConcrete) (hy : Y.IsConcrete) (f : X ⟶ Y) :
    ((A.concrete hx).send (A.concrete hy) f).mat = VP.matrices f.raw := by
  refine MF.ext fun i => ?_
  rw [Snap.send_mat]
  change (𝟙 _ ≫ f.raw i ≫ 𝟙 _).matrix = (f.raw i).matrix
  rw [Category.id_comp, Category.comp_id]

end Presented

/-! ## Reindexing -/

/-- Ability to change parameters and supports, also respecting
the target precision. -/
structure Pass (A : Arch W I) (r : J → I) (B : Arch W J) : Prop where
  le : (A.budget.comp r).Le B.budget
  sub : ∀ j, A.S (r j) ≤ B.S j
  reindex : Reindex A.ctrl r B.ctrl

variable {B : Arch W J} {D : Arch W K} {r : J → I} {s : K → J}

theorem pass_of_prec (h : (A.budget.comp r).Le B.budget)
    (s : ∀ j, A.S (r j) ≤ B.S j)
    (hp : A.strict = false → B.strict = false ∧ ∀ j, B.prec j ≤ A.prec (r j)) :
    A.Pass r B := by
  refine ⟨h, s, (A.rePull r).trans <|
    (A.pull r).weakenScaled B h.rel h.scaleRatio' h.scaleRatio s ?_⟩
  intro hs
  exact ⟨(hp hs).1, _, Poly.const B.u 0, fun j => by simpa using (hp hs).2 j⟩

theorem pass_pull (A : Arch W I) (r : J → I) : A.Pass r (A.pull r) :=
  ⟨.rfl, fun _ => le_rfl, A.rePull r⟩

variable (h : A.Pass r B) (k : B.Pass s D)

namespace Pass

include h in
theorem exact : A.exact.Pass r B.exact :=
  ⟨h.le, h.sub, A.changeBudget B r h.le h.sub⟩

theorem id (A : Arch W I) : A.Pass id A := pass_pull A _

include h k in
theorem trans : A.Pass (fun i => r (s i)) D :=
  ⟨(h.le.comp s).trans k.le, fun i => (h.sub _).trans (k.sub i), h.reindex.trans k.reindex⟩

abbrev v : A.Virtual ⥤ B.Virtual := VP.pull r h.le h.sub

abbrev p : A.Cat ⥤ B.Cat := h.reindex.functor

abbrev e : A.exact.Cat ⥤ B.exact.Cat := h.exact.p

theorem p_toPrec_map (f : P ⟶ Q) :
    h.p.map (A.toPrec.map f) = B.toPrec.map (h.e.map f) :=
  (A.fromExact.map_map h.reindex f).trans
    (h.exact.reindex.map_map B.fromExact f).symm

theorem p_map_map {M N : A.Cat} (f : M ⟶ N) :
    k.p.map (h.p.map f) = (h.trans k).p.map f :=
  h.reindex.map_map k.reindex f

theorem e_map_map (f : P ⟶ Q) : k.e.map (h.e.map f) = (h.trans k).e.map f := rfl

theorem v_map_map (f : X ⟶ Y) : k.v.map (h.v.map f) = (h.trans k).v.map f := rfl

theorem v_forget_map (f : P ⟶ Q) :
    h.v.map (A.forget.map f) = B.forget.map (h.e.map f) := rfl

end Pass

namespace Snap

variable (x : A.Snap X P) (y : A.Snap Y Q)

/-- Pull back a gauge. Strict on composites. -/
def pull : B.Snap (h.v.obj X) (h.e.obj P) := ⟨h.v.mapIso x.iso⟩

theorem pull_hom : (x.pull h).iso.hom = h.v.map x.iso.hom := rfl
theorem pull_pull : (x.pull h).pull k = x.pull (h.trans k) := rfl

theorem pull_send (f : X ⟶ Y) :
    h.e.map (x.send y f) = (x.pull h).send (y.pull h) (h.v.map f) := by
  symm
  rw [send_eq, pull_hom, pull_hom, ← h.v_forget_map]
  change h.v.map _ ≫ h.v.map _ = h.v.map _ ≫ h.v.map _
  rw [← h.v.map_comp, ← h.v.map_comp, sq_send]

theorem pull_rep (f : X ⟶ Y) :
    h.p.map (x.rep y f) = (x.pull h).rep (y.pull h) (h.v.map f) := by
  rw [rep, rep, h.p_toPrec_map, pull_send]

end Snap

namespace Pass

theorem tiny {f : X ⟶ Y} (hf : A.Tiny f) : B.Tiny (h.v.map f) := by
  rw [← ((A.snap X).pull h).rep_eq_zero_iff ((A.snap Y).pull h),
    ← Snap.pull_rep, ((A.snap X).rep_eq_zero_iff (A.snap Y) f).mpr hf, h.p.map_zero]

def realizeIso : (A.realize ⋙ h.e) ≅ (h.v ⋙ B.realize) :=
  NatIso.ofComponents (fun X => ((A.snap X).pull h).cmp (B.snap (h.v.obj X))) (by
    intro X Y f
    simp only [Functor.comp_map]
    rw [← Snap.snap_send, ← Snap.snap_send, Snap.pull_send]
    exact Snap.cmp_naturality ..)

theorem realizeIso_hom (X : A.Virtual) :
    h.realizeIso.hom.app X =
      ((A.snap X).pull h).send (B.snap _) (𝟙 (h.v.obj X)) := rfl

theorem realizeIso_inv (X : A.Virtual) :
    h.realizeIso.inv.app X =
      (B.snap _).send ((A.snap X).pull h) (𝟙 (h.v.obj X)) := rfl

theorem realizeIso_trans (X : A.Virtual) :
    k.e.map (h.realizeIso.hom.app X) ≫ k.realizeIso.hom.app (h.v.obj X) =
      (h.trans k).realizeIso.hom.app X := by
  rw [realizeIso_hom, realizeIso_hom]
  erw [Snap.pull_send k, ← Snap.send_comp, Category.comp_id, k.v.map_id]
  rfl

theorem realizeIso_id (X : A.Virtual) :
    (id A).realizeIso.hom.app X = 𝟙 (A.realize.obj X) :=
  (A.snap X).send_id

def buildIso : (A.build ⋙ h.p) ≅ (h.v ⋙ B.build) :=
  NatIso.ofComponents (fun X => ((A.snap X).pull h).cmpP (B.snap (h.v.obj X))) (by
    intro X Y f
    simp only [Functor.comp_map]
    rw [← Snap.snap_rep, ← Snap.snap_rep]
    erw [Snap.pull_rep h]
    exact Snap.cmpP_naturality ..)

theorem buildIso_hom (X : A.Virtual) :
    h.buildIso.hom.app X =
      ((A.snap X).pull h).rep (B.snap _) (𝟙 (h.v.obj X)) := rfl

theorem buildIso_inv (X : A.Virtual) :
    h.buildIso.inv.app X =
      (B.snap _).rep ((A.snap X).pull h) (𝟙 (h.v.obj X)) := rfl

theorem buildIso_trans (X : A.Virtual) :
    k.p.map (h.buildIso.hom.app X) ≫ k.buildIso.hom.app (h.v.obj X) =
      (h.trans k).buildIso.hom.app X := by
  rw [buildIso_hom, buildIso_hom]
  erw [Snap.pull_rep k, ← Snap.rep_comp, Category.comp_id, k.v.map_id]
  rfl

theorem buildIso_id (X : A.Virtual) :
    (id A).buildIso.hom.app X = 𝟙 (A.build.obj X) :=
  (A.snap X).rep_id

theorem buildIso_app (X : A.Virtual) :
    h.buildIso.app X = B.toPrec.mapIso (h.realizeIso.app X) := rfl

end Pass
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Arch
