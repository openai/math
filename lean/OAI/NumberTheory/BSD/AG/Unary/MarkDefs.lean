module
public import OAI.NumberTheory.BSD.AG.Widths.Sq
public import OAI.NumberTheory.BSD.AG.Marks.Defs
public import OAI.NumberTheory.BSD.AG.Stage.Split
public import OAI.NumberTheory.BSD.AG.Metric.SupOrd
public import OAI.NumberTheory.BSD.AG.Metric.UnaryDefs
public import OAI.NumberTheory.BSD.AG.Unary.CurveDefs

noncomputable section
set_option autoImplicit false

-- Avoid expensive failed scalar restriction searches on MarkVal.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem

namespace OAI.NumberTheory.BSD.AG
open RankCircuits RankCircuits.EC ShaFiniteness

public section
namespace stage

variable (E : Geo) (A : Type) [CommRing A] (i : Axis)

/-- Theta-power presentation of the line in width `n • i.sq`. -/
abbrev uLine (n : ℕ) : Line (stage E A false {i}) :=
  n • (Curve.θ _).pull (coord E A false {i} i)

theorem pull_uLine_axis (n : ℕ) :
    (uLine E A i n).pull (axis E A i) = n • Curve.θOver (i.color.geo E) (Spec A) := by
  rw [uLine, Line.nsmul_pull, ← Line.pull_comp, coord_comp_axis]
  rfl

theorem pull_θOver_coordBase (n : ℕ) :
    (n • Curve.θOver (i.color.geo E) (Spec A)).pull (coordBase E A false {i} i) =
      uLine E A i n := by
  rw [Line.nsmul_pull, Curve.θOver, ← Line.pull_comp]
  rfl

variable [Algebra A ℂ]

/-- Specialization of section values to complex points. -/
def toSF : Val (stage E A false {i}) →ₐ[A] (Pt → ℂ) where
  toFun s := Curve.toSF _ A ((axis E A i).val s)
  map_add' _ _ := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_one' := rfl
  commutes' _ := rfl

theorem toSF_eq (s : Val (stage E A false {i})) :
    toSF E A i s = Curve.toSF (i.color.geo E) A ((axis E A i).val s) := by rfl

theorem toSF_apply (s : Val (stage E A false {i})) (P : Pt) :
    toSF E A i s P =
      s (axis E A i (R := .of ℂ) (algebraMap A ℂ, Curve.ofPt (i.color.geo E) P)) := by rfl

theorem toSF_coordBase (s : Val (Curve.over (i.color.geo E) (Spec A))) :
    toSF E A i ((coordBase E A false {i} i).val s) = Curve.toSF (i.color.geo E) A s := by
  rw [toSF_eq]
  change Curve.toSF _ _ (((coordBase ..).comp _).val s) = _
  rw [coordBase_comp_axis]
  rfl

variable [Curve.ToSFAPI] {E A i}

theorem toSF_mem [Smooth (i.color.geo E) A] {n : ℕ} {s}
    (hs : (uLine E A i n).Section s) :
    toSF E A i s ∈ Sects (i.color.geo E) 1 n := by
  rw [toSF_eq]
  apply Curve.ToSFAPI.sect_spec
  rw [← pull_uLine_axis]
  exact hs.pull _

theorem toSF_inj [Smooth (i.color.geo E) A]
    (ha : Function.Injective (algebraMap A ℂ)) {n : ℕ} {s t}
    (hs : (uLine E A i n).Section s) (ht : (uLine E A i n).Section t) :
    toSF E A i s = toSF E A i t → s = t := by
  have hs' := hs.pull (axis E A i)
  have ht' := ht.pull (axis E A i)
  rw [pull_uLine_axis] at hs' ht'
  rw [toSF_eq, toSF_eq]
  intro h
  have h' := congrArg ((coordBase E A false {i} i).val ·)
    (Curve.ToSFAPI.inj ha hs' ht' h)
  let r := (axis E A i).comp (coordBase E A false {i} i)
  change r.val s = r.val t at h'
  rw [show r = _ from axis_comp_coordBase_singleton] at h'
  exact h'

theorem toSF_cov {n : ℕ} (F : Amb) {f} (hf : f ∈ Sects (i.color.geo E) 1 n) :
    Covariant (fun g => (i.color.geo E).auto g) F f ↔
      ∃ s, (uLine E F i n).Section s ∧ toSF E F i s = f := by
  rw [Curve.ToSFAPI.cov F hf]
  constructor
  · rintro ⟨s,hs,rfl⟩
    refine ⟨_, ?_, toSF_coordBase E F i s⟩
    rw [← pull_θOver_coordBase]
    exact hs.pull _
  · rintro ⟨s,hs,rfl⟩
    refine ⟨_, ?_, (toSF_eq E F i s).symm⟩
    rw [← pull_uLine_axis]
    exact hs.pull _

end stage
open stage

variable (E : Geo) (i : Axis) (n : ℕ)

def toS : MarkVal →ₗ[Kalg] (Pt → ℂ) :=
  (stage.toSF E Kalg i).toLinearMap ∘ₗ decode (uLine E Kalg i n)

theorem toS_eq (s : MarkVal) :
    toS E i n s = stage.toSF E Kalg i (decode (uLine E Kalg i n) s) := by rfl

def ofS : (Pt → ℂ) →ₗ[Kalg] MarkVal :=
  let incl := (sections E false (n • i.sq)).subtype
  incl ∘ₗ MarkLift.back (toS E i n ∘ₗ incl)

theorem ofS_mem (f) : ofS E i n f ∈ sections E false (n • i.sq) :=
  Subtype.property (MarkLift.back _ f)

theorem toS_ofS_of_eq {s} (hs : s ∈ sections E false (n • i.sq)) {f}
    (he : toS E i n s = f) : toS E i n (ofS E i n f) = f := by
  let g := toS E i n ∘ₗ (sections E false (n • i.sq)).subtype
  change g (MarkLift.back g f) = f
  rw [MarkLift.apply_back, MarkLift.project_of_mem (M := LinearMap.range g) ⟨⟨s,hs⟩, he⟩]

class ToSAPI : Prop where
  realized_uLine (E : Geo) (i : Axis) (n : ℕ) :
    realized (uLine E Kalg i n) = sections E false (n • i.sq)
  toS_mem (E : Geo) (i : Axis) (n : ℕ) (s : MarkVal) :
    toS E i n s ∈ Sects (i.color.geo E) 1 n
  toS_cov (E : Geo) (i : Axis) (n : ℕ) (s : MarkVal) :
    Covariant (fun g => (i.color.geo E).auto g) alg (toS E i n s)
  toS_encode {E : Geo} {i : Axis} {n : ℕ} {r}
    (hr : (uLine E Kalg i n).Section r) :
    toS E i n (encode (uLine E Kalg i n) r) = stage.toSF E Kalg i r
  toS_markZ (E : Geo) (i : Axis) :
    toS E i 1 (markZ E i) = sigmaS
  toS_markX (E : Geo) (i : Axis) :
    toS E i 2 (markX E i) = xS (i.color.geo E)
  toS_markY (E : Geo) (i : Axis) :
    toS E i 3 (markY E i) = yS (i.color.geo E)
  toS_one (E : Geo) (i : Axis) : toS E i 0 1 = 1
  toS_mul {E : Geo} {i : Axis} {n m : ℕ} {s t}
    (hs : s ∈ sections E false (n • i.sq))
    (ht : t ∈ sections E false (m • i.sq)) :
    toS E i (n+m) (s*t) = toS E i n s * toS E i m t
  toS_pow {E : Geo} {i : Axis} {n : ℕ} {s}
    (hs : s ∈ sections E false (n • i.sq)) (k : ℕ) :
    toS E i (k*n) (s^k) = toS E i n s ^ k
  toS_inj {E : Geo} {i : Axis} {n : ℕ} {s t}
    (hs : s ∈ sections E false (n • i.sq))
    (ht : t ∈ sections E false (n • i.sq)) :
    toS E i n s = toS E i n t → s = t
  toS_ofS {E : Geo} {i : Axis} {n : ℕ} {f}
    (hf : f ∈ Sects (i.color.geo E) 1 n)
    (hc : Covariant (fun g => (i.color.geo E).auto g) alg f) :
    toS E i n (ofS E i n f) = f
  ofS_toS {E : Geo} {i : Axis} {n : ℕ} {s}
    (hs : s ∈ sections E false (n • i.sq)) :
    ofS E i n (toS E i n s) = s
  basis {E : Geo} {i : Axis} {n : ℕ} {ι : Type} [Fintype ι]
    (b : Module.Basis ι ℂ (Sects (i.color.geo E) 1 n))
    (hb : ∀ j, Covariant (fun g => (i.color.geo E).auto g) alg (b j).val) :
    ∃ a : Module.Basis ι Kalg (sections E false (n • i.sq)),
      ∀ j, toS E i n (a j).val = (b j).val

export ToSAPI (realized_uLine toS_mem toS_cov toS_encode toS_markZ toS_markX toS_markY
  toS_one toS_mul toS_pow toS_inj toS_ofS ofS_toS)

class ToSSupAPI : Prop where
  supS_toS (E : Geo) (i : Axis) (n : ℕ) (w : World) (s : MarkVal) :
    supS (i.color.geo E) n w (toS E i n s) = supOrd E (n • i.sq) w s

export ToSSupAPI (supS_toS)

variable {E i n} [ToSAPI]

/-- Recognize the marker encoding of a unary section via `toS`. -/
theorem eq_encode_iff_toS {s r}
    (hs : s ∈ sections E false (n • i.sq))
    (hr : (uLine E Kalg i n).Section r) :
    s = encode (uLine E Kalg i n) r ↔ toS E i n s = stage.toSF E Kalg i r := by
  rw [← toS_encode hr]
  have ht := encode_mem hr
  rw [realized_uLine] at ht
  exact ⟨congrArg _, toS_inj hs ht⟩

end
end OAI.NumberTheory.BSD.AG
