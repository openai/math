module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.SmoothBoundary
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Meridian

/-!
# Polylogarithmic growth along vertical rays
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open Tangent Filter _root_.Topology
open scoped unitInterval

variable {D U D' U' : Hall}

open Coefficients PurePeriod

lemma trace_imray {p : ℂ → Prop} (h : ∀ᶠ z in high, p z) :
    ∃ f : I → ℂ, Filter.map f (𝓝[>] 0) = imray ∧
      ContinuousOn f (Set.Ioi 0) ∧ (∀ i, 0 < i → p (f i)) := by
  obtain ⟨M,_,hM⟩ := high_basis.eventually_iff.mp h
  refine ⟨(fun x : ℝ => (x:ℂ) * Complex.I) ∘ (· + M) ∘ Inv.inv ∘ Subtype.val,
    ?_, ?_, ?_⟩
  · have s : Subtype.val '' Set.Ioi (0:I) = Set.Ioc 0 1 := by
      ext x
      constructor
      · rintro ⟨i,h,rfl⟩; exact ⟨h,i.prop.2⟩
      · rintro ⟨a,b⟩; exact ⟨⟨_,a.le,b⟩,a,rfl⟩
    rw [← Filter.map_map,← Filter.map_map,← Filter.map_map, IsInducing.subtypeVal.map_nhdsWithin_eq,s,
      show (0:I).val = 0 from rfl,nhdsWithin_Ioc_eq_nhdsGT zero_lt_one,
      show Filter.map Inv.inv (𝓝[>] (0:ℝ)) = atTop from inv_nhdsGT_zero,
      map_add_atTop_eq]
    rfl
  · exact (Complex.continuous_ofReal.mul continuous_const).comp_continuousOn
      ((continuous_subtype_val.continuousOn.inv₀ (fun i hi => (show 0 < (i : ℝ) from hi).ne')).add
        continuousOn_const)
  · intro i hi; apply hM
    change M < Complex.im _
    simp
    exact hi

private lemma soft_of_big {X F : Type} [Norm F] {l : Filter X} {B d : X → ℝ}
    {f : X → F} (h : f =O[l] d) (k : Soft l B d) : Soft l B f := by
  obtain ⟨c,_,hc⟩ := h.exists_pos
  exact Soft.of_le ((Soft.const c).mul k.norm) hc.bound

variable {n : Type} [DecidableEq n] [Fintype n] {L : Coeff U n} {C : Coast D U}

open scoped Matrix.Norms.Elementwise in
omit [DecidableEq n] in
private lemma entry_soft {X : Type} {l : Filter X} {B d : X → ℝ} {f : X → Matrix n n ℂ}
    (h : f =O[l] d) (k : Soft l B d) (i j) : Soft l B (fun x => f x i j) :=
  (soft_of_big h k).lin (entryLinearMap ℂ ℂ i j)

lemma gentle_soft
    (h : Gentle D U C.edge L) (x) (a : C.Wave x) (B : I → ℝ)
    (w : Soft (𝓝[>] 0) B a.ray.z) :
    ∀ i j, Soft (𝓝[>] 0) B (fun t => (L.P (a.lift t)).val i j) ∧
      Soft (𝓝[>] 0) B (fun t => ((L.P (a.lift t))⁻¹).val i j) := by
  obtain ⟨k,p,r⟩ := h x a
  have s := ((Soft.const 1).add w.norm).pow k
  exact fun i j => ⟨entry_soft p s i j, entry_soft r s i j⟩

lemma soft_imray : Soft imray Complex.im (fun z => z) := by
  rw [imray, Soft.map_iff]
  exact Soft.self.mono_norm (.of_forall fun x => by simp)

open scoped Matrix.Norms.Operator in
lemma gentle_polylog
    (h : Gentle D U C.edge L) (x : D.Pt) {a : ℂ → U.Mark} {z : ℂ → ℂ}
    (xa : Tendsto (fun t => C.wet (a t)) high (𝓝 (C.base.pt x)))
    (w : Soft imray Complex.im z)
    (ha : ∀ᶠ t in high, ContinuousAt a t)
    (hz : ∀ᶠ t in high, ContinuousAt z t)
    (e : ∀ᶠ t in high, Puiseux.q (z t) = C.wet (a t) C.t) :
    Polylog (fun t => L.P (a t)) := by
  obtain ⟨f,m,cf,s⟩ := trace_imray (ha.and (hz.and e))
  let r := C.wave x (a ∘ f) (z ∘ f)
    (fun i hi => (s i hi).1.comp_continuousWithinAt (cf i hi))
    (fun i hi => (s i hi).2.1.comp_continuousWithinAt (cf i hi))
    (xa.comp (m.le.trans imray_le_high))
    (fun i hi => (s i hi).2.2)
  have k := gentle_soft h x r (Complex.im ∘ f) (w.comp m.le)
  rw [Polylog,← m, Soft.map_iff,Soft.map_iff]
  exact ⟨Soft.matrix fun i j => (k i j).1, Soft.matrix fun i j => (k i j).2⟩
