module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Height.TaylorCoordinates
public import OAI.AlgebraicGeometry.ZilberPink.Transport.Height.PrescribedBranch
import all OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.ScalarCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.ScalarCosts

/-!
Endpoint bills on the torsor. Includes adaptations of Nib.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Port

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open scoped TensorProduct

variable {E : IntermediateField ℚ ℂ} {P : Plane E}
  {p : Port P} {d : ℕ+} {G : Type} [Group G] {F : Torsor P.A G}

open HodgeBounds.PuiseuxBounds HahnSeries HodgeBounds.CompositeHeights VolumeComparison
open Plane Arith Puiseux

structure LocalHeightBound (w : Ink) (e : ℕ+) (f : F →+* Puiseux Bool qbar) : Prop where
  spot (v : Town) :
    Bill (mesh e) v.base v.cHom (w.h v) 0 (w.s v) (f (algebraMap _ _ P.w))
  run (y : F) : ∃ (q : ℕ) (o : Airy qbar), ∀ (v : Town) k,
    Bill (mesh e) v.base v.cHom (w.h v) (pin e (k + q)) (o v + w.s v * k)
      (PowerSeries.coeff k (slide f y))

variable (p) in
def arc : Polynomial qbar := if p.cusp then Polynomial.X else 0

variable (p) in
def TaylorLift (σ : E →+* qbar) (e : ℕ+) (f : F →+* Puiseux Bool qbar) : Prop :=
  Lit (C.comp σ) sX (p.c + curve e p.arc) f

lemma uX_base (d : ℕ+) : uX ^ (d:ℕ) = HodgeBounds.CompositeHeights.w d := by
  rw [uX_pow]; rfl

variable {w : Ink} {e : ℕ+} {σ : E →+* qbar}

lemma Cap.Pipe.wick {c : p.Cap d F} {φ} (t : c.Pipe σ φ)
    (eq : p.cusp → d = e) :
    p.TaylorLift σ e (φ.comp (p.take d F)) := by
  constructor
  · intro a; rw [RingHom.comp_apply,reach_k,t.1.k]
  · rw [RingHom.comp_apply,reach_s,t.1.s]
  · rw [RingHom.comp_apply,reach_w,map_add,map_pow,map_c,map_add,map_pow,map_c,t.1.u,arc]
    split
    · rw [curve_X,uX_base,eq ‹_›]
    · rw [zero_pow d.pos.ne',map_zero]

lemma LocalHeightBound.push {f : F →+* _} (m : LocalHeightBound w e f) (g : G) :
    LocalHeightBound w e (F.push g f) := by
  constructor
  · intro v; simpa [Torsor.push_apply] using m.spot v
  · intro y
    rw [slide_push,Torsor.push_apply]
    exact m.run _

lemma LocalHeightBound.raw {f : F →+* _} (m : LocalHeightBound w e f) (y : F) :
    ∃ (q : ℕ) (o : Airy qbar), ∀ (v : Town),
      Bill (mesh e) v.base v.cHom (w.h v) (pin e q) (o v) (f y) := by
  obtain ⟨q,o,h⟩ := m.run y
  exact ⟨q,o, fun v => by
    simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply,center_slide] using h v 0⟩

lemma TaylorLift.spot {f : F →+* _} (hf : p.TaylorLift σ e f) (w : Ink) (v : Town) :
    Bill (mesh e) v.base v.cHom (w.h v) 0 (w.s v) (f (algebraMap _ _ P.w)) := by
  rw [hf.3,arc]; split
  · rw [p.c_zero ‹_›,zero_add,curve_X]
    have pe : 0 ≤ peg e + 0 := by rw [add_zero]; rintro (_|_) <;> simp [peg]
    apply bill_single pe
    rw [map_one,norm_one,Real.one_le_exp_iff]
    exact add_nonneg (w.s.nonneg _) (depth_nonneg _ (w.nn _) pe)
  · rw [map_zero,add_zero]
    unfold c bit; split
    · exact bill_one.mono_b (w.s.nonneg _)
    exact bill_zero

structure AdelicReserve (e : ℕ+) (w : Ink) (a : Airy qbar) : Prop where
  enough : ∃ b : Airy qbar,
    ∀ v : Town, a v + infinity v.base ≤ b v ∧ wild v.base e.val ≤ b v ∧
      25 * b v ≤ w.z v

private lemma from_tone (c : p.Cap d F) {a} (h : p.LocalRadiusBounds d F σ a)
    (fuel : AdelicReserve e w a)
    (eq : d = if p.cusp then e else 1)
    {φ} (t : Tone σ φ) (calm : c.Placid φ) :
    ∃ f : F →+* _, p.TaylorLift σ e f ∧ LocalHeightBound w e f := by
  obtain ⟨b,bg⟩ := fuel.enough

  obtain ⟨P'⟩ := thread_exists (r := d) (u := p.arc) (cusp := p.cusp) e
    (fun x => eq.trans (ite_eq_right x)) (fun x => eq.trans (ite_eq_left x))
    (by unfold arc; split <;> simp) (by intro x; simp [arc,x])
  have support := calm.support_tone c σ t
  let χ := φ.comp (p.take d F)
  have reg (y : F) : Regular (p.cusp) (χ y) :=
    fun g i hi => (support _ i hi).2 g
  let τ : F →+* PowerSeries (Puiseux Bool qbar) := {
    toFun := fun y => P'.stroke (χ y)
    map_one' := by rw [map_one,P'.stroke_one]
    map_zero' := by rw [map_zero,P'.stroke_zero]
    map_add' _ _ := by rw [map_add,P'.stroke_add]
    map_mul' _ _ := by rw [map_mul,P'.stroke_mul (reg _) (reg _)]
  }
  let f := PowerSeries.constantCoeff.comp τ
  have kt (z) : P'.stroke (C z) = PowerSeries.C (C z) :=
    P'.stroke_stationary (by simp [C_apply,HahnSeries.mem_support,coeff_single])
  have k (z) : τ (algebraMap _ _ (P.k z)) = PowerSeries.C (C (σ z)) := by
    change P'.stroke (φ _) = _
    rw [reach_k,t.k,RingHom.comp_apply,kt]
  have s : τ (algebraMap _ _ P.s) = PowerSeries.C sX := by
    change P'.stroke (φ _) = _
    rw [reach_s,t.s]
    exact P'.stroke_stationary (by simp [sX,pair])

  have ww : τ (algebraMap _ _ P.w) = PowerSeries.C (p.c + curve e p.arc) + PowerSeries.X := by
    have hc : P'.stroke p.c = PowerSeries.C p.c := by
      unfold Port.c bit; split
      · rw [P'.stroke_one,map_one]
      rw [P'.stroke_zero,map_zero]
    change P'.stroke (φ _) = _
    rw [reach_w,map_add,map_pow,map_c,map_add,map_pow,map_c,t.u,uX_base,
      P'.stroke_add,hc,P'.stroke_w,map_add,add_assoc]
  have hf : p.TaylorLift σ e f := by constructor <;> simp [f,k,s,ww]
  have sl : Plane.slide f = τ :=
    Plane.Lit.identify hf ⟨k,s,ww⟩ (fun _ => rfl)
  refine ⟨_, hf, hf.spot w, fun y => ?_⟩
  obtain ⟨B,hB⟩ := h.rate c t (p.take d F y)
  obtain ⟨q,o,hq⟩ := voice_bill (χ y) a a.nonneg B (fun i hi => (support _ i hi).1) hB b
    (fun v => (bg v).1)
  refine ⟨q,o + b.scale (25 * q) (by positivity),fun v j => ?_⟩
  rw [sl]
  have dvd : d.val ∣ e.val := by rw [eq]; split <;> simp
  obtain ⟨_,wildb,z⟩ := bg v
  have le : 20 * b v ≤ 25 * b v := by gcongr; exact b.nonneg v; norm_num
  refine (P'.rate (reg y) (hq v) ((wild_dvd e.ne_zero dvd _).trans wildb) wildb
    ?_ j (le.trans (z.trans (w.zs v))) (w.z.nonneg v) (.inl (le.trans z))).mono_b ?_

  · intro n
    apply le_trans _ (Real.one_le_exp_iff.mpr (mul_nonneg (b.nonneg v) (by positivity)))
    unfold arc; split
    · rw [Polynomial.coeff_X]; split <;> simp
    simp
  · change _ ≤ (o v + (25 * q) * b v) + _
    exact add_le_add (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_right (z.trans (w.zs v)) (by positivity))

variable [FiniteDimensional ℚ E] [Finite G]

lemma TaylorLift.meter (c : p.Cap d F) {a} (h : p.LocalRadiusBounds d F σ a)
    (fuel : AdelicReserve e w a) (eq : d = if p.cusp then e else 1)
    {f : F →+* _} (hf : p.TaylorLift σ e f) : LocalHeightBound w e f := by
  obtain ⟨_,t,calm⟩ := c.tone σ
  obtain ⟨g,j,m⟩ := from_tone c h fuel eq t calm
  have := plainCountable P
  have := coreDomain Bool qbar
  obtain ⟨k,rfl⟩ := (F.unique_push g f (Plane.Lit.base j hf)).exists
  exact m.push _

end OAI.AlgebraicGeometry.ZilberPink.Transport.Port
