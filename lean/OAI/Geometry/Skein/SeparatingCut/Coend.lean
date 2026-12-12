import OAI.Geometry.Skein.SeparatingCut.Cutting

/-!
The difference of the two cylinder actions presents the separating coend. Cutting a filling at
successive levels gives equal classes in this quotient.
-/

/-!
## A signed crossing

Here is the geometry of a single cylinder crossing, including identifying the changes to the
two ends as ordinary compositions.
-/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

namespace RelativeFilling
variable {S : Ambient} {a b m n : Boundary S}

/-- `CanCut` at two cuts, at strictly increasing levels. -/
structure SuccessiveCuts (F : RelativeFilling a b) (m n : Boundary S) : Prop where
  start : F.CanCut m
  finish : F.CanCut n
  order : m.time < n.time

namespace SuccessiveCuts
variable {F : RelativeFilling a b} (h : SuccessiveCuts F m n)

lemma rise : (F.upper h.start).CanCut n where
  lt := h.order
  gt := h.finish.gt
  free := .of_clear fun _ e => h.finish.free.clear (List.mem_filter.mp e).1
  collar := h.finish.collar

lemma fall : (F.lower h.finish).CanCut m where
  lt := h.start.lt
  gt := h.order
  free := .of_clear fun _ e => h.start.free.clear (List.mem_filter.mp e).1
  collar := h.start.collar

def upperEnd := F.upper h.finish

def lowerEnd := F.lower h.start

def cylinder := (F.upper h.start).lower h.rise

lemma rise_upper : (F.upper h.start).upper h.rise = h.upperEnd := by
  refine RelativeFilling.ext ?_ rfl
  simp only [upperEnd, upper_slots, List.filter_filter]
  apply List.filter_congr
  intro s _
  by_cases e : up n.time s = true
  · exact by simp [e, up_iff.mpr ((up_iff.mp e).mono h.order.le)]
  simp [Bool.eq_false_iff.mpr e]

lemma fall_lower : (F.lower h.finish).lower h.fall = h.lowerEnd := by
  refine RelativeFilling.ext ?_ rfl
  simp only [lowerEnd, lower_slots, List.filter_filter]
  apply List.filter_congr
  intro s _
  have e := mt (fun g => up_iff.mpr ((up_iff (s := s) (t := n.time) |>.mp g).mono h.order.le))
  simp only [down]
  grind

lemma fall_upper : (F.lower h.finish).upper h.fall = h.cylinder := by
  refine RelativeFilling.ext ?_ rfl
  simp [cylinder, Bool.and_comm]

def sign := F.cutSign m.time * (F.upper h.start).cutSign n.time

lemma via :
    SignedPerm Slot.h F.slots (h.upperEnd.slots ++ h.cylinder.slots ++ h.lowerEnd.slots) h.sign :=
  (F.cut_via h.start).trans <| (by
    have q := (F.upper h.start).cut_via h.rise
    rw [h.rise_upper] at q
    exact q.suffixWith _)

lemma sign_finish : h.sign =
    F.cutSign n.time * (F.lower h.finish).cutSign m.time := by
  have q := (F.lower h.finish).cut_via h.fall
  rw [h.fall_upper, h.fall_lower] at q
  have v := (F.cut_via h.finish).trans (q.prefixWith _)
  rw [← List.append_assoc] at v
  exact h.via.unique v F.nodup

lemma upper_action :
    (F.upper h.start).cls =
      (F.upper h.start).cutSign n.time • glueRelative h.upperEnd.cls h.cylinder.cls := by
  have e := (F.upper h.start).cutAt_glueRelative h.rise
  rw [cutAt, h.rise_upper] at e
  exact e.symm

/-- At the lower end, after crossing, we have the cylinder acting on k (up to the corresponding
sign). -/
lemma lower_action :
    (F.lower h.finish).cls =
      (F.lower h.finish).cutSign m.time • glueRelative h.cylinder.cls h.lowerEnd.cls := by
  have e := (F.lower h.finish).cutAt_glueRelative h.fall
  rw [cutAt, h.fall_lower, h.fall_upper] at e
  exact e.symm

variable {A : Type*} [AddCommGroup A] [Module ℂ A]

lemma cutAt_start (place : RelativeModule m b →ₗ[ℂ] RelativeModule a m →ₗ[ℂ] A) :
    F.cutAt h.start place =
      h.sign • place (glueRelative h.upperEnd.cls h.cylinder.cls) h.lowerEnd.cls := by
  rw [cutAt, h.upper_action, map_smul, LinearMap.smul_apply, smul_smul]
  rfl

lemma cutAt_finish (place : RelativeModule n b →ₗ[ℂ] RelativeModule a n →ₗ[ℂ] A) :
    F.cutAt h.finish place =
      h.sign • place h.upperEnd.cls (glueRelative h.cylinder.cls h.lowerEnd.cls) := by
  rw [cutAt, h.lower_action, map_smul, smul_smul, h.sign_finish]
  rfl

end SuccessiveCuts
end RelativeFilling

end

end OAI.Geometry.Skein.SeparatingCut

/-! ## First calculation in the sewing bar -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open scoped TensorProduct

variable {S : Ambient}

abbrev UpperModule (m : Cut S) := RelativeModule m.face S.hi

abbrev LowerModule (m : Cut S) := RelativeModule S.lo m.face

/-- Cylinder fillings. -/
abbrev Cylinder (m n : Cut S) := RelativeModule m.face n.face

namespace BarStart

abbrev L0term (m : Cut S) := UpperModule m ⊗[ℂ] LowerModule m

abbrev L0 (S : Ambient) := DirectSum (Cut S) L0term

abbrev L1term (p : Cut S × Cut S) :=
  UpperModule p.2 ⊗[ℂ] (Cylinder p.1 p.2 ⊗[ℂ] LowerModule p.1)

abbrev L1 (S : Ambient) := DirectSum (Cut S × Cut S) L1term

instance (S : Ambient) : AddCommGroup (L0 S) :=
  @DirectSum.instAddCommGroup _ (@L0term S) (fun _ => inferInstance)

instance (S : Ambient) : AddCommGroup (L1 S) :=
  @DirectSum.instAddCommGroup _ (@L1term S) (fun _ => inferInstance)

open scoped Classical

/-- Length zero. -/
def length0 (m : Cut S) : UpperModule m →ₗ[ℂ] LowerModule m →ₗ[ℂ] L0 S :=
  (TensorProduct.mk ℂ (UpperModule m) (LowerModule m)).compr₂ (DirectSum.lof ℂ _ L0term m)

def length1 {m n : Cut S}
    (z : UpperModule n) (c : Cylinder m n) (k : LowerModule m) : L1 S :=
  DirectSum.lof ℂ _ L1term (m, n) (z ⊗ₜ[ℂ] (c ⊗ₜ[ℂ] k))

def actUpper (m n : Cut S) : L1term (m, n) →ₗ[ℂ] L0term m :=
  (TensorProduct.map (TensorProduct.lift glueRelative) LinearMap.id).comp
    (TensorProduct.assoc ℂ (UpperModule n) (Cylinder m n) (LowerModule m)).symm.toLinearMap

def actLower (m n : Cut S) : L1term (m, n) →ₗ[ℂ] L0term n :=
  TensorProduct.map LinearMap.id (TensorProduct.lift glueRelative)

/-- The bar differential at length one. -/
def d (S : Ambient) : L1 S →ₗ[ℂ] L0 S :=
  DirectSum.toModule ℂ _ _ fun p =>
    let i := p.1; let j := p.2
    (DirectSum.lof ℂ _ L0term i).comp (actUpper i j) -
    (DirectSum.lof ℂ _ L0term j).comp (actLower i j)

lemma d_length1 {m n : Cut S}
    (z : UpperModule n) (c : Cylinder m n) (k : LowerModule m) :
    d S (length1 z c k) =
      length0 m (glueRelative z c) k - length0 n z (glueRelative c k) := by
  simp [d, length0, length1, actUpper, actLower]

section
variable (m n : Cut S) (F : ClosedFilling S) (h : F.SuccessiveCuts m.face n.face)

/-- The length-one term for *this geometric crossing*. -/
def witness : L1 S :=
  h.sign • length1 (m := m) (n := n) h.upperEnd.cls h.cylinder.cls h.lowerEnd.cls

theorem crossing :
    d S (witness m n F h) =
      F.cutAt h.start (length0 m) - F.cutAt h.finish (length0 n) := by
  rw [witness, map_smul, d_length1, h.cutAt_start, h.cutAt_finish, smul_sub]

end

variable {A : Type*} [AddCommGroup A] [Module ℂ A]

lemma L0_ext {f g : L0 S →ₗ[ℂ] A}
    (h : ∀ (m : Cut S) z k, f (length0 m z k) = g (length0 m z k)) : f = g := by
  refine DirectSum.linearMap_ext ℂ ?_
  intro i
  apply TensorProduct.ext'
  intro z k
  exact h i z k

lemma L1_ext {f g : L1 S →ₗ[ℂ] A}
    (h : ∀ (m n : Cut S) (z : UpperModule n) (c : Cylinder m n) (k : LowerModule m),
      f (length1 z c k) = g (length1 z c k)) :
    f = g := by
  refine DirectSum.linearMap_ext ℂ ?_
  intro p
  apply TensorProduct.ext
  apply LinearMap.ext
  intro z
  apply TensorProduct.ext'
  intro c k
  exact h p.1 p.2 z c k

end BarStart

end

end OAI.Geometry.Skein.SeparatingCut

/-! Working with all actual links *and* with slice heights as indices. -/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open BarStart

variable (S : Ambient)

abbrev Coend := L0 S ⧸ LinearMap.range (d S)

structure Balanced (A : Type*) [AddCommGroup A] [Module ℂ A] where
  pair (m : Cut S) : UpperModule m →ₗ[ℂ] LowerModule m →ₗ[ℂ] A
  balance {m n : Cut S} (z : UpperModule n) (c : Cylinder m n) (k : LowerModule m) :
    pair m (glueRelative z c) k = pair n z (glueRelative c k)

namespace Coend

def project : L0 S →ₗ[ℂ] Coend S :=
  (LinearMap.range (d S)).mkQ

@[simp] lemma project_d (u : L1 S) : project S (d S u) = 0 :=
  Submodule.Quotient.mk_eq_zero _ |>.mpr ⟨u, rfl⟩

variable {S}

/-- Ordinary length zero in the coend. -/
def pair (m : Cut S) : UpperModule m →ₗ[ℂ] LowerModule m →ₗ[ℂ] Coend S :=
  (length0 m).compr₂ (project S)

def universal (S : Ambient) : Balanced S (Coend S) where
  pair := pair
  balance z c k := sub_eq_zero.mp <| by
    have e := project_d S (length1 z c k)
    rw [d_length1, map_sub] at e
    exact e

section Lift
open scoped Classical
variable {A : Type*} [AddCommGroup A] [Module ℂ A]

def lift0 (u : Balanced S A) : L0 S →ₗ[ℂ] A :=
  DirectSum.toModule ℂ _ A fun i => TensorProduct.lift (u.pair i)

lemma lift0_length0 (u : Balanced S A) (m : Cut S) (z) (k) :
    lift0 u (length0 m z k) = u.pair m z k := by
  simp [lift0, length0]

/-- Descend a balanced map. -/
def lift (u : Balanced S A) : Coend S →ₗ[ℂ] A :=
  (LinearMap.range (d S)).liftQ (lift0 u) <| by
    rw [LinearMap.range_le_ker_iff]
    refine L1_ext fun m n z c k => ?_
    rw [LinearMap.comp_apply, d_length1, map_sub, lift0_length0, lift0_length0,
      u.balance, sub_self, LinearMap.zero_apply]

@[simp] theorem lift_pair (u : Balanced S A) (m : Cut S) (z) (k) :
    lift u (pair m z k) = u.pair m z k :=
  lift0_length0 ..

lemma linear_ext {f g : Coend S →ₗ[ℂ] A}
    (h : ∀ m z k, f (pair m z k) = g (pair m z k)) : f = g := by
  have e : f.comp (project S) = g.comp (project S) :=
    L0_ext fun m z k => h m z k
  apply LinearMap.ext
  intro x
  obtain ⟨t, rfl⟩ := Submodule.mkQ_surjective _ x
  exact DFunLike.congr_fun e _

end Lift

section

variable (S)

/-- Glue back into the closed X. -/
def gluing : Balanced S (RelativeModule S.lo S.hi) where
  pair _ := glueRelative
  balance := glueRelative_assoc

def attach := lift (gluing S)

end

section
variable (F : ClosedFilling S) (m : Cut S) (h : F.CanCut m.face)

def split := F.cutAt h (pair m)

lemma map_split {A : Type*} [AddCommGroup A] [Module ℂ A] (u : Balanced S A) :
    lift u (split F m h) = F.cutAt h (u.pair m) := by
  simp [split, RelativeFilling.cutAt]

lemma attach_split : attach S (split F m h) = F.cls := by
  rw [attach, map_split]
  exact F.cutAt_glueRelative ..

lemma crossing {m n : Cut S} {F : ClosedFilling S} (h : F.SuccessiveCuts m.face n.face) :
    split F m h.start = split F n h.finish := by
  have e := project_d S (witness m n F h)
  rw [BarStart.crossing, map_sub, RelativeFilling.cutAt, RelativeFilling.cutAt, map_smul,
      map_smul] at e
  exact sub_eq_zero.mp e

end

theorem split_eq (F : ClosedFilling S) (m n : Cut S)
    (h : F.CanCut m.face) (e : F.CanCut n.face) :
    split F m h = split F n e := by
  rcases lt_trichotomy m.time n.time with l | l | l
  · exact Coend.crossing ⟨h, e, l⟩
  · cases Boundary.cut_unique h.collar e.collar l
    rfl
  · exact Eq.symm (Coend.crossing ⟨e, h, l⟩)

theorem split_glue (m : Cut S) (F : RelativeFilling m.face S.hi) (G : RelativeFilling S.lo m.face) :
    split (F.glue G) m (F.glue_ready G) = pair m F.cls G.cls :=
  RelativeFilling.glue_cutAt ..

end Coend

end

end OAI.Geometry.Skein.SeparatingCut
