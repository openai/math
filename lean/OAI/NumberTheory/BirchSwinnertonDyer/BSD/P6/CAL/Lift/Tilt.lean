module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Calculus of the raising and lowering derivatives
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter Asymptotics Set MeasureTheory UpperHalfPlane
open CongruenceSubgroup
open scoped Topology ComplexConjugate ModularForm MatrixGroups Manifold Real
local notation "ii" => Complex.I

theorem near (z : ℍ) : Tendsto (fun w => ofComplex w) (𝓝 (z : ℂ)) (𝓝 z) := by
  simpa using (mdifferentiableAt_ofComplex z.im_pos).continuousAt.tendsto

namespace Writes

variable {f g : ℍ → ℂ} {z : ℍ} {d b d' b' : ℂ}

theorem has (h : Writes f z d b) : HasFDerivAt (f ∘ ofComplex) (stroke (d,b)) z := h

theorem continuousAt (h : Writes f z d b) : ContinuousAt f z := by
  simpa [Function.comp_def] using h.has.continuousAt.comp continuous_coe.continuousAt

theorem congr (h : Writes f z d b) (e : g =ᶠ[𝓝 z] f) : Writes g z d b :=
  h.has.congr_of_eventuallyEq (e.comp_tendsto (near z))

theorem adjust (h : Writes f z d b) (e : d = d') (k : b = b') : Writes f z d' b' :=
  e ▸ k ▸ h

theorem unique (h : Writes f z d b) (k : Writes f z d' b') : d = d' ∧ b = b' := by
  have e := h.has.unique k.has
  have hw (w : ℂ) : d*w - b*conj w = d'*w - b'*conj w := by
    rw [← div_left_inj' (show 2*ii ≠ 0 from mul_ne_zero (by norm_num) Complex.I_ne_zero),
      ← stroke_apply, ← stroke_apply, e]
  have u := hw 1
  have v := hw ii
  simp only [map_one, Complex.conj_I] at u v
  constructor
  · linear_combination u / 2 - ii*v/2 + (d+b-d'-b') * Complex.I_sq/2
  · linear_combination -u / 2 - ii*v/2 + (d+b-d'-b') * Complex.I_sq/2

theorem const (c : ℂ) (z : ℍ) : Writes (fun _ => c) z 0 0 :=
  (hasFDerivAt_const c (z : ℂ)).congr_fderiv (map_zero stroke).symm

theorem add (h : Writes f z d b) (k : Writes g z d' b') :
    Writes (fun x => f x + g x) z (d+d') (b+b') :=
  (h.has.add k.has).congr_fderiv (map_add stroke (d,b) (d',b')).symm

theorem sub (h : Writes f z d b) (k : Writes g z d' b') :
    Writes (fun x => f x - g x) z (d-d') (b-b') :=
  (h.has.sub k.has).congr_fderiv (map_sub stroke (d,b) (d',b')).symm

theorem neg (h : Writes f z d b) : Writes (fun x => -f x) z (-d) (-b) :=
  h.has.neg.congr_fderiv (map_neg stroke (d,b)).symm

theorem mul (h : Writes f z d b) (k : Writes g z d' b') :
    Writes (fun x => f x * g x) z (d * g z + f z * d') (b * g z + f z * b') := by
  refine (h.has.mul k.has).congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  simp [stroke_apply]
  ring

theorem const_mul (h : Writes f z d b) (c : ℂ) :
    Writes (fun x => c * f x) z (c*d) (c*b) := by
  simpa using (const c z).mul h

theorem cnj (h : Writes f z d b) :
    Writes (fun x => conj (f x)) z (conj b) (conj d) := by
  refine (Complex.conjCLE.hasFDerivAt.comp _ h.has).congr_fderiv
    (ContinuousLinearMap.ext fun w => ?_)
  simp [stroke_apply,map_ofNat]
  ring

theorem hol {a : ℂ} (h : HasDerivAt (f ∘ ofComplex) a z) :
    Writes f z (2*ii*a) 0 := by
  refine (h.hasFDerivAt.restrictScalars ℝ).congr_fderiv
    (ContinuousLinearMap.ext fun w => ?_)
  simp [stroke_apply]
  field_simp

theorem coe (z : ℍ) : Writes (fun x => (x : ℂ)) z (2*ii) 0 := by
  have h := (hasDerivAt_id (z : ℂ)).congr_of_eventuallyEq
    (eventuallyEq_coe_comp_ofComplex z.im_pos)
  simpa using hol (z := z) h

theorem im (z : ℍ) : Writes (fun x => (x.im : ℂ)) z 1 1 := by
  refine (Complex.ofRealCLM.hasFDerivAt.comp _
    (Complex.imCLM.hasFDerivAt.comp _ (coe z).has)).congr_fderiv
    (ContinuousLinearMap.ext fun w => ?_)
  simp [stroke_apply]
  exact Complex.im_eq_sub_conj w

theorem post (h : Writes f z d b) {G : ℂ → ℂ} {e}
    (k : HasDerivAt G e (f z)) :
    Writes (fun x => G (f x)) z (e*d) (e*b) := by
  have k' : HasDerivAt G e ((f ∘ ofComplex) z) := by simpa using k
  refine ((k'.hasFDerivAt.restrictScalars ℝ).comp _ h.has).congr_fderiv
    (ContinuousLinearMap.ext fun w => ?_)
  simp [stroke_apply]
  ring

theorem pre (M : ℍ → ℍ) (h : Writes f (M z) d b) {e}
    (k : HasDerivAt (fun w => (M (ofComplex w) : ℂ)) e z) :
    Writes (fun x => f (M x)) z (e*d) (conj e*b) := by
  have h' : HasFDerivAt (f ∘ ofComplex) (stroke (d,b)) (M (ofComplex z) : ℂ) := by
    simpa using h.has
  have v := h'.comp (z : ℂ) (f := fun w => (M (ofComplex w) : ℂ)) (k.hasFDerivAt.restrictScalars ℝ)
  simp only [Function.comp_def,ofComplex_apply] at v
  refine v.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  simp [stroke_apply]
  ring

theorem exp (h : Writes f z d b) :
    Writes (fun x => Complex.exp (f x)) z (Complex.exp (f z)*d) (Complex.exp (f z)*b) :=
  h.post (Complex.hasDerivAt_exp _)

theorem cpow (h : Writes f z d b) (e : f z ∈ Complex.slitPlane) (s : ℂ) :
    Writes (fun x => f x ^ s) z (s * f z ^ (s-1) * d) (s * f z ^ (s-1) * b) :=
  h.post (by simpa using (hasDerivAt_id (f z)).cpow_const (c := s) e)

theorem inv (h : Writes f z d b) (e : f z ≠ 0) :
    Writes (fun x => (f x)⁻¹) z (-(f z ^ 2)⁻¹*d) (-(f z ^ 2)⁻¹*b) :=
  h.post (hasDerivAt_inv e)

theorem div (h : Writes f z d b) (k : Writes g z d' b') (e : g z ≠ 0) :
    Writes (fun x => f x / g x) z ((d*g z-f z*d')/(g z)^2) ((b*g z-f z*b')/(g z)^2) := by
  simp only [div_eq_mul_inv]
  exact (h.mul (k.inv e)).adjust (by field_simp; ring) (by field_simp; ring)

theorem sum {ι : Type*} {F : ι → ℍ → ℂ} {d b : ι → ℂ} {s : Finset ι}
    (h : ∀ i ∈ s, Writes (F i) z (d i) (b i)) :
    Writes (fun x => ∑ i ∈ s, F i x) z (∑ i ∈ s, d i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0 z
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun i e => h i (Finset.mem_insert_of_mem e))

theorem limit {ι : Type*} {l : Filter ι} [l.NeBot] {F D B : ι → ℍ → ℂ}
    {d b : ℍ → ℂ} {s : Set ℍ} (hs : s ∈ 𝓝 z)
    (hw : ∀ i x, x ∈ s → Writes (F i) x (D i x) (B i x))
    (hf : TendstoUniformlyOn F f l s)
    (hd : TendstoUniformlyOn D d l s)
    (hb : TendstoUniformlyOn B b l s) :
    Writes f z (d z) (b z) := by
  have hdb : TendstoUniformlyOn (fun i x => (D i x, B i x)) (fun x => (d x, b x)) l s := by
    intro u hu
    exact (tendsto_id.prodMk tendsto_id).eventually (hd.prodMk hb u hu)
  have ct := (stroke.uniformContinuous.comp_tendstoUniformlyOn hdb).comp ofComplex
  have nb := inter_mem (show ofComplex ⁻¹' s ∈ 𝓝 (z : ℂ) from near z hs)
    (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  obtain ⟨t, st, ot, tz⟩ := mem_nhds_iff.mp nb
  have v := hasFDerivAt_of_tendstoUniformlyOn (g := f ∘ ofComplex)
    (f := fun i => F i ∘ ofComplex) ot
    (ct.mono fun w e => (st e).1) ?_ (fun w e => hf.tendsto_at (st e).1) tz
  · simpa [Writes, Function.comp_apply] using v
  · intro i w e
    have h := (hw i (ofComplex w) (st e).1).has
    have a : (ofComplex w : ℂ) = w := by rw [ofComplex_apply_of_im_pos (st e).2]
    rw [a] at h
    exact h

end Writes

variable {f g d b d' b' : ℍ → ℂ}

namespace Drawn

theorem continuous (h : Drawn f d b) : Continuous f :=
  continuous_iff_continuousAt.mpr fun z => (h.writes z).continuousAt

theorem adjust (h : Drawn f d b) (e : ∀ z, d z = d' z) (k : ∀ z, b z = b' z) :
    Drawn f d' b' :=
  funext e ▸ funext k ▸ h

theorem const (c : ℂ) : Drawn (fun _ => c) (fun _ => 0) (fun _ => 0) :=
  ⟨Writes.const _,continuous_const,continuous_const⟩

theorem add (h : Drawn f d b) (k : Drawn g d' b') :
    Drawn (fun z => f z + g z) (fun z => d z + d' z) (fun z => b z + b' z) :=
  ⟨fun z => (h.writes z).add (k.writes z), h.up.add k.up, h.down.add k.down⟩

theorem mul (h : Drawn f d b) (k : Drawn g d' b') :
    Drawn (fun z => f z * g z) (fun z => d z * g z + f z * d' z)
      (fun z => b z * g z + f z * b' z) :=
  ⟨fun z => (h.writes z).mul (k.writes z),
    (h.up.mul k.continuous).add (h.continuous.mul k.up),
    (h.down.mul k.continuous).add (h.continuous.mul k.down)⟩

theorem const_mul (h : Drawn f d b) (c : ℂ) :
    Drawn (fun z => c*f z) (fun z => c*d z) (fun z => c*b z) := by
  simpa using (const c).mul h

theorem cnj (h : Drawn f d b) :
    Drawn (fun z => conj (f z)) (fun z => conj (b z)) (fun z => conj (d z)) :=
  ⟨fun z => (h.writes z).cnj,
    Complex.continuous_conj.comp h.down,
    Complex.continuous_conj.comp h.up⟩

theorem pre (h : Drawn f d b) (M : ℍ → ℍ) {e : ℍ → ℂ}
    (ce : Continuous e)
    (k : ∀ z : ℍ, HasDerivAt (fun w => (M (ofComplex w) : ℂ)) (e z) z) :
    Drawn (fun z => f (M z)) (fun z => e z * d (M z)) (fun z => conj (e z) * b (M z)) := by
  have c : Continuous M := by
    rw [isEmbedding_coe.continuous_iff,continuous_iff_continuousAt]
    intro z
    simpa [Function.comp_def] using (k z).continuousAt.comp continuous_coe.continuousAt
  exact ⟨fun z => Writes.pre M (h.writes _) (k z),
    ce.mul (h.up.comp c),
    (Complex.continuous_conj.comp ce).mul (h.down.comp c)⟩

theorem hol (h : MDiff f) :
    Drawn f (fun z => 2*ii*deriv (f ∘ ofComplex) z) (fun _ => 0) := by
  have hf := UpperHalfPlane.mdifferentiable_iff.mp h
  have hi := isOpen_upperHalfPlaneSet
  refine ⟨fun z => Writes.hol ((hf.differentiableAt (hi.mem_nhds z.im_pos)).hasDerivAt),
    ?_, continuous_const⟩
  exact continuous_const.mul ((hf.deriv hi).continuousOn.comp_continuous continuous_coe
    (fun z => z.im_pos))

theorem of_hasDeriv (h : ∀ z : ℍ, HasDerivAt (f ∘ ofComplex) (d z) z) :
    Drawn f (fun z => 2*ii*d z) (fun _ => 0) := by
  have hf : MDiff f := fun z =>
    UpperHalfPlane.mdifferentiableAt_iff.mpr (h z).differentiableAt
  exact (hol hf).adjust (fun z => by rw [(h z).deriv]) (fun _ => rfl)

theorem sum {ι : Type*} {F d b : ι → ℍ → ℂ} {s : Finset ι}
    (h : ∀ i ∈ s, Drawn (F i) (d i) (b i)) :
    Drawn (fun x => ∑ i ∈ s, F i x) (fun x => ∑ i ∈ s, d i x)
      (fun x => ∑ i ∈ s, b i x) :=
  ⟨fun z => Writes.sum (fun i e => (h i e).writes z),
    continuous_finsetSum _ fun i e => (h i e).up,
    continuous_finsetSum _ fun i e => (h i e).down⟩

theorem limit {ι : Type*} {l : Filter ι} [l.NeBot] {F D B : ι → ℍ → ℂ}
    (h : ∀ i, Drawn (F i) (D i) (B i))
    (hlim : ∀ z, ∃ s ∈ 𝓝 z, TendstoUniformlyOn F f l s ∧
      TendstoUniformlyOn D d l s ∧ TendstoUniformlyOn B b l s) :
    Drawn f d b := by
  constructor
  · intro z
    obtain ⟨s,hs,a,c,e⟩ := hlim z
    exact Writes.limit hs (fun i x _ => (h i).writes x) a c e
  · refine continuous_iff_continuousAt.mpr fun z => ?_
    obtain ⟨s,hs,_,c,_⟩ := hlim z
    exact (c.continuousOn (Frequently.of_forall fun i => (h i).up.continuousOn)).continuousAt hs
  · refine continuous_iff_continuousAt.mpr fun z => ?_
    obtain ⟨s,hs,_,_,c⟩ := hlim z
    exact (c.continuousOn (Frequently.of_forall fun i => (h i).down.continuousOn)).continuousAt hs

theorem tsum {ι : Type*} {F d b : ι → ℍ → ℂ}
    (h : ∀ i, Drawn (F i) (d i) (b i))
    (hb : ∀ z, ∃ s ∈ 𝓝 z, ∃ r, Summable r ∧ ∀ i x, x ∈ s →
      ‖F i x‖ ≤ r i ∧ ‖d i x‖ ≤ r i ∧ ‖b i x‖ ≤ r i) :
    Drawn (fun x => ∑' i, F i x) (fun x => ∑' i, d i x) (fun x => ∑' i, b i x) := by
  refine limit (l := atTop) (fun s => sum (s := s) (fun i _ => h i)) ?_
  intro z
  obtain ⟨s,hs,r,hr,hh⟩ := hb z
  exact ⟨s,hs,
    tendstoUniformlyOn_tsum hr (fun i x e => (hh i x e).1),
    tendstoUniformlyOn_tsum hr (fun i x e => (hh i x e).2.1),
    tendstoUniformlyOn_tsum hr (fun i x e => (hh i x e).2.2)⟩

end Drawn

namespace Draws

theorem continuous (h : Draws f b) : Continuous f := h.choose_spec.continuous

theorem down (h : Draws f b) : Continuous b := h.choose_spec.down

theorem adjust (h : Draws f b) (k : ∀ z, b z = b' z) : Draws f b' := funext k ▸ h

theorem const (c : ℂ) : Draws (fun _ => c) (fun _ => 0) := (Drawn.const c).draws

theorem hol (h : MDiff f) : Draws f (fun _ => 0) := (Drawn.hol h).draws

theorem add (h : Draws f b) (k : Draws g b') :
    Draws (fun z => f z + g z) (fun z => b z + b' z) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,k⟩ := k
  exact (h.add k).draws

theorem mul (h : Draws f b) (k : Draws g b') :
    Draws (fun z => f z * g z) (fun z => b z * g z + f z * b' z) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,k⟩ := k
  exact (h.mul k).draws

theorem const_mul (h : Draws f b) (c : ℂ) :
    Draws (fun z => c*f z) (fun z => c*b z) := by
  simpa using (const c).mul h

theorem pre (h : Draws f b) (M : ℍ → ℍ) {e : ℍ → ℂ}
    (ce : Continuous e)
    (k : ∀ z : ℍ, HasDerivAt (fun w => (M (ofComplex w) : ℂ)) (e z) z) :
    Draws (fun z => f (M z)) (fun z => conj (e z) * b (M z)) := by
  obtain ⟨_,h⟩ := h
  exact (h.pre M ce k).draws

theorem sum {ι : Type*} {F b : ι → ℍ → ℂ} {s : Finset ι}
    (h : ∀ i ∈ s, Draws (F i) (b i)) :
    Draws (fun x => ∑ i ∈ s, F i x) (fun x => ∑ i ∈ s, b i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun i e => h i (Finset.mem_insert_of_mem e))

end Draws

theorem Shadow.continuous {c} (hs : Shadow c f g) : Continuous g := hs.draws.continuous

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift
