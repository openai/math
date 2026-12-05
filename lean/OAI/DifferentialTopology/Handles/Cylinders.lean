module

public import OAI.DifferentialTopology.Handles.ProductTrace

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X Y Z W : Type}
 [TopologicalSpace X] [CompactSpace X] [T2Space X]
 [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
 [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
 [TopologicalSpace W] [CompactSpace W] [T2Space W]

/-- The unit interval as a type. -/
abbrev timeParameter := ↥unitInterval

abbrev cylinderSlice (X : Type) (t : timeParameter) := fun x : X => (x, t)
lemma cylinderSlice_continuousInjection (X : Type) [TopologicalSpace X] (t : timeParameter) :
    ContinuousInjection (cylinderSlice X t) :=
  (ContinuousInjection.identity X).carry _

def cylinderTrace (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] : Trace X X :=
  (cylinderSlice_continuousInjection X 0).trace (cylinderSlice_continuousInjection X 1)

@[simp]
lemma reverse_cylinderTrace (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    (cylinderTrace X).reverse = cylinderTrace X := by
  rw [cylinderTrace, reverse_trace]
  refine trace_iff.mpr
    ⟨(Homeomorph.refl X).prodCongr unitInterval.symmHomeomorph, ?_,?_⟩ <;> simp [cylinderSlice]

lemma cylinderTrace_homeomorphTrace (e : X ≃ₜ Y) :
    cylinderTrace X •• homeomorphTrace e = homeomorphTrace e •• cylinderTrace Y := by
  rw [cylinderTrace, cylinderTrace, homeomorphTrace_left, homeomorphTrace_right]
  refine trace_iff.mpr ⟨e.prodCongr (.refl _),?_,?_⟩ <;> simp [cylinderSlice]

def firstHalf (t : timeParameter) : timeParameter :=
  ⟨t.val/2, by have h := t.prop; constructor <;> rcases h with ⟨u, v⟩ <;> linarith⟩
def secondHalf (t : timeParameter) : timeParameter :=
  ⟨(1+t.val)/2, by have h := t.prop; constructor <;> rcases h with ⟨u, v⟩ <;> linarith⟩
lemma lo_continuousInjection : ContinuousInjection firstHalf := by
  refine ⟨by unfold firstHalf; fun_prop, fun x y e => Subtype.ext ?_⟩
  replace e := congr_arg Subtype.val e
  change x.val/2 = y.val/2 at e
  linarith
lemma hi_continuousInjection : ContinuousInjection secondHalf := by
  refine ⟨by unfold secondHalf; fun_prop, fun x y e => Subtype.ext ?_⟩
  replace e := congr_arg Subtype.val e
  change (1+x.val)/2 = (1+y.val)/2 at e
  linarith

@[simp] lemma lo_zero : firstHalf 0 = 0 := by ext; simp [firstHalf]
@[simp] lemma hi_one : secondHalf 1 = 1 := by ext; norm_num [secondHalf]

lemma lo_hi (t d : timeParameter) : firstHalf t = secondHalf d ↔ t = 1 ∧ d = 0 := by
  constructor
  · intro e
    replace e := congr_arg Subtype.val e
    change t.val/2 = (1+d.val)/2 at e
    have a := t.prop.2; have b := d.prop.1
    constructor <;> ext
    · change t.val = 1; linarith
    · change d.val = 0; linarith
  · rintro ⟨rfl, rfl⟩
    ext; simp [firstHalf, secondHalf]

lemma lo_cover : JointlySurjective firstHalf secondHalf := by
  intro t
  have a := t.prop.1; have b := t.prop.2
  rcases le_total t.val (1/2) with h|h
  · exact .inl ⟨⟨2*t.val, by constructor <;> linarith⟩, Subtype.ext (by simp [firstHalf])⟩
  · exact .inr ⟨⟨2*t.val-1, by constructor <;> linarith⟩, Subtype.ext (by simp [secondHalf])⟩

lemma lo_compactPushout (X : Type) [TopologicalSpace X] :
    CompactPushout (cylinderSlice X 1) (cylinderSlice X 0) (Prod.map id firstHalf) (Prod.map id secondHalf) := by
  refine ⟨⟨(ContinuousInjection.identity _).prod lo_continuousInjection, (ContinuousInjection.identity _).prod hi_continuousInjection,?_⟩,
    cylinderSlice_continuousInjection X _, cylinderSlice_continuousInjection X _,?_⟩
  · rintro ⟨x, s⟩ ⟨y, t⟩
    simp [cylinderSlice, lo_hi]
    grind
  · rintro ⟨x, t⟩
    rcases lo_cover t with ⟨s, rfl⟩|⟨s, rfl⟩
    · exact .inl ⟨(x, s), rfl⟩
    · exact .inr ⟨(x, s), rfl⟩

@[simp]
lemma cylinderTrace_cylinderTrace (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    cylinderTrace X •• cylinderTrace X = cylinderTrace X := by
  rw [cylinderTrace, compose_via_pushout (lo_compactPushout X)]
  apply trace_congr <;> simp [cylinderSlice]

/-- An isotopic change of marking has no effect after composing with
a cylinder on that end. -/
lemma cylinder_comp_of_isotopy (e : X ≃ₜ X) {h : X × timeParameter → X}
    (zero : ∀ x, h (x, 0) = x)
    (one : ∀ x, h (x, 1) = e x)
    (c : Continuous h) (b : ∀ t, Function.Bijective (fun x => h (x, t))) :
    cylinderTrace X •• homeomorphTrace e = cylinderTrace X := by
  have p : ContinuousInjection (fun z => (h z, z.2)) := by
    refine ⟨c.prodMk continuous_snd,?_⟩
    intro ⟨x, t⟩ ⟨y, u⟩ d
    obtain ⟨d, rfl⟩ := Prod.mk.inj d
    exact congr_arg (·, t) ((b t).1 d)
  obtain ⟨g, w⟩ := p.exists_homeomorph (by
    intro ⟨x, t⟩
    obtain ⟨y, rfl⟩ := (b t).2 x
    exact ⟨(y, t), rfl⟩)
  rw [cylinderTrace, homeomorphTrace_right]
  apply trace_iff.mpr
  refine ⟨g,?_,?_⟩
  · intro x
    simpa [cylinderSlice, zero] using congrFun w (x, 0)
  · intro x
    simpa [cylinderSlice, one] using congrFun w (e.symm x, 1)

def CommutesWithCylinder (s : Trace X Y) := cylinderTrace X •• s = s •• cylinderTrace Y

lemma CommutesWithCylinder.mul {s : Trace X Y} {t : Trace Y Z} (a : CommutesWithCylinder s)
    (b : CommutesWithCylinder t) :
    CommutesWithCylinder (s •• t) := by
  unfold CommutesWithCylinder at *
  rw [← trace_assoc, a, trace_assoc s, b, trace_assoc]

lemma CommutesWithCylinder.rev {s : Trace X Y} (a : CommutesWithCylinder s) :
    CommutesWithCylinder s.reverse := by
  simpa [CommutesWithCylinder] using congr_arg Trace.reverse a.symm

lemma commutesWithCylinder_cylinderTrace : CommutesWithCylinder (cylinderTrace X) := rfl

def Trace.withCylinder (s : Trace X Y) : Trace X Y := cylinderTrace X •• s

omit [CompactSpace Y] [T2Space Y] in
@[simp]
lemma withCylinder_twice (s : Trace X Y) : s.withCylinder.withCylinder = s.withCylinder := by
  simp [Trace.withCylinder,← trace_assoc]

lemma CommutesWithCylinder.withCylinder_right {s : Trace X Y} (a : CommutesWithCylinder s) :
    s.withCylinder = s •• cylinderTrace Y := a

lemma CommutesWithCylinder.withCylinder {s : Trace X Y} (a : CommutesWithCylinder s) :
    CommutesWithCylinder s.withCylinder := commutesWithCylinder_cylinderTrace.mul a

lemma CommutesWithCylinder.reverse_withCylinder {s : Trace X Y} (a : CommutesWithCylinder s) :
    (s.withCylinder).reverse = s.reverse.withCylinder := by
  rw [a.withCylinder_right, reverse_mul, reverse_cylinderTrace]; rfl

omit [CompactSpace Z] [T2Space Z] in
lemma CommutesWithCylinder.mul_withCylinder {s : Trace X Y} (a : CommutesWithCylinder s)
    (t : Trace Y Z) :
    (s •• t).withCylinder = s.withCylinder •• t.withCylinder := by
  unfold CommutesWithCylinder Trace.withCylinder at *
  rw [← trace_assoc, a,← trace_assoc, trace_assoc s (cylinderTrace Y) (cylinderTrace Y), cylinderTrace_cylinderTrace]
end DifferentialTopology.Handles

end

end

end OAI
