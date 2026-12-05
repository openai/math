module

public import OAI.GeometricTopology.CircleHomeomorphism.Families
public import OAI.GeometricTopology.TorusCompression.AngleMarks
public import OAI.DifferentialTopology.CircleCoordinates

namespace OAI

@[expose] public section

/-!
Parametrizations on the unit interval that identify just the two endpoints induce
homeomorphisms between the image spaces.
-/

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace GeometricTopology

local notation "J" => Icc (0:ℝ) 1
def SameAngle (s t : ℝ) : Prop :=
  s = t ∨ s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0

structure PeriodicCurve {X : Type}[TopologicalSpace X] (f : ℝ → X) : Prop where
 cont : ContinuousOn f J
 eq_iff {s t} : s ∈ J → t ∈ J → (f s = f t ↔ SameAngle s t)
 surj (x : X) : ∃ s ∈ J, f s = x

variable {X Y : Type}[TopologicalSpace X][TopologicalSpace Y] [T2Space X][T2Space Y]
 {f : ℝ → X} {g : ℝ → Y}
namespace PeriodicCurve
variable (a : PeriodicCurve f) (b : PeriodicCurve g)
include a

omit [T2Space X] in
lemma endpoints_eq : f 0 = f 1 := a.eq_iff (by simp) (by simp)|>.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))

omit [T2Space Y] in
/-- pull along partial retracement of a loop -/
theorem continuous_of_comp {j : X → Y} (p : ContinuousOn (fun t => j (f t)) J) : Continuous j := by
 let l : unitInterval → X := (J).domRestrict f
 have k : Continuous l := continuousOn_iff_continuous_domRestrict.mp a.cont
 exact (k.isClosedMap.isQuotientMap k
    (by intro x; obtain ⟨t, i, u⟩ := a.surj x; exact ⟨⟨t, i⟩, u⟩)).continuous_iff.mpr
      (continuousOn_iff_continuous_domRestrict.mp p)

-- Retracing f with new tied markings; need not injective.
def parameter (x : X) : ℝ := (a.surj x).choose
def push (m : ℝ → Y) (x : X) : Y := m (a.parameter x)
omit [TopologicalSpace Y] [T2Space X] [T2Space Y] in
lemma push_apply (m : ℝ → Y) (e : m 0 = m 1) {t} (i : t ∈ J) : a.push m (f t) = m t := by
 unfold push
 rcases (a.eq_iff (a.surj (f t)).choose_spec.1 i).mp (a.surj _).choose_spec.2 with h | h | h
 · rw[show a.parameter _ = t from h]
 · rw[show a.parameter (f t) = 0 from h.1, h.2, e]
 rw[show a.parameter (f t) = 1 from h.1, h.2, e]

omit [T2Space Y] in
lemma push_cont (m : ℝ → Y) (e : m 0 = m 1) (c : ContinuousOn m J) : Continuous (a.push m) :=
 a.continuous_of_comp (c.congr (fun _ i => a.push_apply _ e i))

omit [T2Space Y] in
lemma push_family {Q : Type}[TopologicalSpace Q][CompactSpace Q][T2Space Q] {m : Q → ℝ → Y}
   (e :∀ q, m q 0 = m q 1)
   (c : ContinuousOn (uncurry m) (univ ×ˢ J)) :
   Continuous fun p : Q×X => a.push (m p.1) p.2 := by
 let k := univ (α := Q) ×ˢ J
 let := isCompact_iff_compactSpace.mp
    (show IsCompact k from isCompact_univ.prod isCompact_Icc)
 let l : k → Q×X := k.domRestrict (fun x => (x.1, f x.2))
 have h : Continuous l := continuousOn_iff_continuous_domRestrict.mp
    (continuous_fst.continuousOn.prodMk (a.cont.comp continuous_snd.continuousOn (fun _ i => i.2)))
 exact (h.isClosedMap.isQuotientMap h
     (by rintro ⟨q, x⟩; obtain ⟨t, j, rfl⟩ := a.surj x; exact ⟨⟨(q, t), ⟨trivial, j⟩⟩, rfl⟩)).continuous_iff.mpr
     ((continuousOn_iff_continuous_domRestrict.mp c).congr (fun x => (a.push_apply _ (e _) x.prop.2).symm))

include b
omit [T2Space X] [T2Space Y] in
lemma push_inv (x : X) : b.push f (a.push g x) = x := by
 obtain ⟨t, i, rfl⟩ := a.surj x
 rw [a.push_apply _ b.endpoints_eq i, b.push_apply _ a.endpoints_eq i]

def homeomorphOfParametrizations : X≃ₜ Y:=⟨⟨a.push g,b.push f,a.push_inv b,b.push_inv a⟩,
    a.push_cont _ b.endpoints_eq b.cont, b.push_cont _ a.endpoints_eq a.cont⟩
lemma homeomorph_apply {t} (i : t ∈ J) : a.homeomorphOfParametrizations b (f t) = g t :=
    a.push_apply _ b.endpoints_eq i
@[simp] lemma homeomorph_symm : (a.homeomorphOfParametrizations b).symm = b.homeomorphOfParametrizations a := rfl

end PeriodicCurve

open TorusEmbedding DifferentialTopology
lemma circleAt_eq_fourierCharacter (t : ℝ) : TorusCompression.circleAt t = circleEquiv.symm
    (circleParam t) := by
 unfold TorusCompression.circleAt TorusCompression.angleEquiv; congr 1
 erw[AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
 unfold circleParam Real.fourierChar
 simp only [div_one]
 rfl
@[fun_prop] theorem continuous_fourierCharacter : Continuous circleParam := continuous_iff_continuousAt.mpr fun x => (smoothAt_circleParam x).continuousAt

structure IncreasingLift (h : ℝ → ℝ) : Prop where
  cont : ContinuousOn h J
  mono : StrictMonoOn h J
  add_one : h 1 = h 0+1

namespace IncreasingLift
variable {m : ℝ → ℝ} (a : IncreasingLift m)
include a

lemma character_endpoints_eq : circleParam (m 1) = circleParam
    (m 0) := by rw[a.add_one, circleParam_add, circleParam_one, mul_one]

theorem periodicCurve_complexCircle : PeriodicCurve (fun r => circleParam (m r)) := by
 have lo : (0 : ℝ) ∈ J := by simp
 have hi : (1 : ℝ) ∈ J := by simp
 have i := a.mono
 refine ⟨continuous_fourierCharacter.comp_continuousOn a.cont, ?_, ?_⟩
 · intro s t l k
   have q := i.monotoneOn lo l l.1; have u := i.monotoneOn l hi l.2
   have v := i.monotoneOn lo k k.1; have w := i.monotoneOn k hi k.2
   have p := a.add_one
   constructor
   · rcases lt_trichotomy |m s-m t| 1 with h|h|h
     · exact fun p => Or.inl (i.injOn l k ((circleParam_eq_of_close h).mp p))
     · intro _
       refine Or.inr ?_
       by_cases e : 0 ≤ m s-m t
       · rw [abs_of_nonneg e] at h
         exact Or.inr ⟨i.injOn l hi (by linarith), i.injOn k lo (by linarith)⟩
       rw [abs_of_nonpos (le_of_not_ge e)] at h
       exact Or.inl ⟨i.injOn l lo (by linarith), i.injOn k hi (by linarith)⟩
     exfalso; rcases lt_abs.mp h with h|h<;>linarith
   rintro (rfl|⟨rfl, rfl⟩|⟨rfl, rfl⟩)
   · rfl
   · exact a.character_endpoints_eq.symm
   exact a.character_endpoints_eq
 intro x
 obtain ⟨y, j, rfl⟩ := circleParam_Ico (m 0) x
 obtain ⟨z, k, d⟩ := intermediate_value_Icc (a := 0) (b := 1)
    zero_le_one a.cont (show y ∈ _ from ⟨j.1, a.add_one.symm ▸ j.2.le⟩)
 exact ⟨z, k, by rw [d]⟩

theorem periodicCurve_squareBoundary : PeriodicCurve (fun r => TorusCompression.circleAt (m r)) := by
 refine ⟨TorusCompression.continuous_circleAt.comp_continuousOn a.cont, fun {s t} h u =>?_, fun x =>?_⟩
 ·
   erw [circleAt_eq_fourierCharacter, circleAt_eq_fourierCharacter, circleEquiv.symm.injective.eq_iff]
   exact a.periodicCurve_complexCircle.eq_iff h u
 obtain ⟨t, h, y⟩ := a.periodicCurve_complexCircle.surj (circleEquiv x)
 exact ⟨t, h, by rw[circleAt_eq_fourierCharacter, y, circleEquiv.symm_apply_apply]⟩

end IncreasingLift

lemma increasingLift_add (k : ℝ) : IncreasingLift (fun t => k+t) :=
    ⟨by fun_prop, (strictMono_id.const_add k).strictMonoOn _, by ring⟩

end GeometricTopology

end

end

end OAI
