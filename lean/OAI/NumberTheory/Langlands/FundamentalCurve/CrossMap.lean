module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FormsCross
public import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.SingleTheory
public import OAI.NumberTheory.Langlands.FundamentalCurve.StablePull
import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.Compatible.CrossHilbert
import OAI.Analysis.Langlands.HilbRepGram

/-!
# Mapping properties of stable height

Given destination vectors with compatible independent real pairing,
one obtains a correspondingly scaled isometry on stable height.
In particular, stable height is functorial for transport of actions commuting
with moves and scaling physical heights up to bounded errors.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Meter

open Analysis.Langlands

open scoped InnerProductSpace
open CategoryTheory Forms Shadow

lemma scaleGram {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {ι : Type*} (v : ι → E) (w : ι → F)
    (hd : DenseRange v) {c : ℝ} (hc : 0 < c)
    (h : ∀ i j, (⟪w i, w j⟫_ℂ).re = c * (⟪v i, v j⟫_ℂ).re)
    (hi : ∀ i, ∃ j, v j = Complex.I • v i ∧ w j = Complex.I • w i) :
    ∃ f : E →L[ℂ] F, (∀ x, ‖f x‖ = √c * ‖x‖) ∧ ∀ i, f (v i) = w i := by
  have hz : (√c : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hc).ne'
  have hg (i j) : ⟪w i, w j⟫_ℂ = c * ⟪v i, v j⟫_ℂ := by
    apply Complex.ext
    · simp [h]
    · obtain ⟨k,hv,hw⟩ := hi i
      simpa [hv, hw, inner_smul_left] using h k j
  obtain ⟨g, hg⟩ := extend_gram (𝕜 := ℂ) v (fun i => (√c : ℂ)⁻¹ • w i)
    (hd.mono Submodule.subset_span) fun i j => by
      rw [inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal, hg]
      have he : (√c : ℂ) * (√c : ℂ) = c := by exact_mod_cast Real.mul_self_sqrt hc.le
      rw [← he, mul_assoc, inv_mul_cancel_left₀ hz, inv_mul_cancel_left₀ hz]
  refine ⟨(√c : ℂ) • g.toContinuousLinearMap, fun x => ?_, fun i => ?_⟩
  · simp [norm_smul, abs_of_nonneg]
  · change (√c : ℂ) • g (v i) = _
    rw [hg, smul_smul, mul_inv_cancel₀ hz, one_smul]

variable {k W : Type} [Field k] [Points k] {P : Pool W}
  {d : Model k P} {m : Meter k d.R}

/-- Map between pools; moves need not coincide. -/
lemma Through.liftSt
    {W' : Type} {P' : Pool W'} {e : Model k P'} {n : Meter k e.R}
    [Points.HeightAPI k]
    [m.Regular] [m.Carries m.height] [m.HasSt d]
    [n.Regular] [n.Carries n.height] [n.HasSt e]
    {c : ℝ} {f : d.R → e.R} (h : m.Through n c f) (hc : 0 < c)
    (hm : m.Compatible d)
    (hlift : ∀ {R : CommAlgCat.{0} k} (ρ : R →ₐ[k] d.R),
      m.Rational ρ → ∃ ρ' : R →ₐ[k] e.R, ∀ a, ρ' a = f (ρ a))
    (a b : P'.Move) (hab : ∀ i j, a i ≠ b j)
    (ha : ∀ z, m.rat z → f (d.move P.fork.l z) = e.move a (f z))
    (hb : ∀ z, m.rat z → f (d.move P.fork.r z) = e.move b (f z)) :
    ∃ g : m.St d →L[ℂ] n.St e, (∀ x, ‖g x‖ = √c * ‖x‖) ∧
      ∀ {R : CommAlgCat.{0} k} {ρ : R →ₐ[k] d.R} {ρ' : R →ₐ[k] e.R},
        m.Rational ρ → (∀ a, ρ' a = f (ρ a)) → ∀ p,
        g (m.v d ρ p) = n.v e ρ' p := by
  let I := Σ R : CommAlgCat.{0} k, Σ ρ : R →ₐ[k] d.R, Σ ρ' : R →ₐ[k] e.R,
    { _p : Phi R // m.Rational ρ ∧ ∀ x, ρ' x = f (ρ x) }
  let v : I → m.St d := fun i => m.v d i.2.1 i.2.2.2.1
  let w : I → n.St e := fun i => n.v e i.2.2.1 i.2.2.2.1
  have tr {R : CommAlgCat.{0} k} {ρ : R →ₐ[k] d.R} {ρ' : R →ₐ[k] e.R}
      (hr : m.Rational ρ) (hρ : ∀ x, ρ' x = f (ρ x)) :
      n.Rational ρ' := fun x => by rw [hρ]; exact h.rat (hr x)
  have hd : DenseRange v := by
    apply (m.dense_v d).mono
    rintro _ ⟨R,ρ,hr,p,rfl⟩
    obtain ⟨ρ',hρ⟩ := hlift ρ hr
    exact ⟨⟨R,ρ,ρ',p,hr,hρ⟩,rfl⟩
  have hip (i j) : (⟪w i, w j⟫_ℂ).re = c * (⟪v i, v j⟫_ℂ).re := by
    obtain ⟨R,ρ,ρ',p,hr,hρ⟩ := i
    obtain ⟨S,σ,σ',q,hs,hσ⟩ := j
    have ht := hm.rat_pair hr hs
    obtain ⟨τ',hτ⟩ := hlift _ ht
    dsimp only [v,w]
    rw [hr.v_inner d hs ht (left R S) (right R S) _ _ P.fork.apart
        (pair_left d ρ σ) (pair_right d ρ σ),
      ← h.bil ht hτ]
    apply (tr hr hρ).v_inner e (tr hs hσ) (tr ht hτ) _ _ _ _ hab
    · intro x
      rw [hτ, pair_left, hρ, ha _ (hr x)]
    · intro x
      rw [hτ, pair_right, hσ, hb _ (hs x)]
  obtain ⟨g,hg,gv⟩ := scaleGram v w hd hc hip (by
    rintro ⟨R,ρ,ρ',p,hr,hρ⟩
    exact ⟨⟨R,ρ,ρ',Phi.i p,hr,hρ⟩, hr.v_i d p, (tr hr hρ).v_i e p⟩)
  exact ⟨g,hg,fun hr hρ p => gv ⟨_,_,_,p,hr,hρ⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Meter

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Scores

open Forms Shadow TimeGroup Meter CategoryTheory

variable {G : Ground} {A : Arena G} {k W : Type} [Field k] {P : Pool W} {d : Model k P}
  (s : Scores A d.R) [s.Play d]

lemma through_move (a : P.Move) : Through (s.meter k) (s.meter k) 1 (d.move a) where
  nonneg := zero_le_one
  one := map_one _
  mul _ _ := map_mul _ _ _
  rat := (s.pres_move a).rat
  bound := by
    refine ⟨0, fun x hx => ?_⟩
    change |s.height (d.move a x) - 1 * s.height x| ≤ 0
    rw [(s.pres_move a).height hx]
    simp

lemma through_tr (z : G.Z) : Through (s.meter k) (s.meter k) (scale z) (s.tr z) where
  nonneg := (scale_pos z).le
  one := by simpa using s.tr_clear z (s.clear_algebraMap (1 : k))
  mul := s.mul.tr z
  rat := s.rat_tr z
  bound := by
    refine ⟨0, fun x hx => ?_⟩
    change |s.height (s.tr z x) - scale z * s.height x| ≤ 0
    rw [s.height_tr z hx]
    simp

lemma through_conj {u v : d.R} (hu : s.rat u) (uv : u*v = 1) (vu : v*u = 1) :
    Through (s.meter k) (s.meter k) 1 (fun x => u * x * v) := by
  have hv := (s.inverse uv vu).rat hu
  refine ⟨zero_le_one, by simpa, fun {x y} _ _ => ?_, fun hx => ?_, s.height u + s.height v,
    fun x hx => ?_⟩
  · simp only [mul_assoc]
    rw [← mul_assoc v u, vu, one_mul]
  · exact s.mul.rat (s.mul.rat hu hx) hv
  · have b {x y z} (hx : s.rat x) (hy : s.rat y) (hz : s.rat z) :
        s.height (x*y*z) ≤ s.height x + s.height y + s.height z :=
      (s.mul.height (s.mul.rat hx hy) hz).trans (add_le_add (s.mul.height hx hy) le_rfl)
    have h := b hv (s.mul.rat (s.mul.rat hu hx) hv) hu
    have he : v * (u*x*v) * u = x := by
      rw [← mul_assoc, ← mul_assoc, vu, one_mul, mul_assoc, vu, mul_one]
    rw [he] at h
    change |s.height (u*x*v) - 1 * s.height x| ≤ _
    rw [abs_le]
    constructor <;> linarith only [b hu hx hv, h]

variable [Points k] [Points.HeightAPI k]
  [(s.meter k).Regular] [(s.meter k).Carries (s.meter k).height]

lemma meter_compatible : (s.meter k).Compatible d where
  exists_rat := ⟨CommAlgCat.of k k, Algebra.ofId k d.R, fun x => (s.clear_algebraMap x).rat⟩
  rat_move hr a x := (s.pres_move a).rat (hr x)
  rat_pair hr hs := Rational.joint s.rat_add
    (fun x => (s.pres_move _).rat (hr x))
    (fun y => (s.pres_move _).rat (hs y)) _
  q_map hr ht f a hf p := by rw [(s.through_move a).q_map hr ht f hf, one_mul]
  q_i _ _ := Reading.q_i _ _ _

lemma hasSt : (s.meter k).HasSt d := s.meter_compatible.hasSt

lemma hasStPull : s.HasStPull := by
  have := s.hasSt
  apply s.hasStPull_of
  intro z
  obtain ⟨g,hg,gv⟩ := (s.through_tr z).liftSt (scale_pos z) s.meter_compatible
    (fun ρ hr => ⟨s.translate z ρ hr, s.translate_apply z hr⟩)
    _ _ P.fork.apart (fun _ => (s.pres_move _).tr z) (fun _ => (s.pres_move _).tr z)
  exact ⟨g,hg,gv⟩

open scoped InnerProductSpace

set_option backward.isDefEq.respectTransparency.types false in
lemma v_conj {R : CommAlgCat.{0} k} {ρ ρ' : R →ₐ[k] d.R}
    (hr : (s.meter k).Rational ρ)
    {u v : d.R} (hu : s.rat u) (uv : u*v = 1) (vu : v*u = 1)
    (hf : ∀ x, ρ' x = u * ρ x * v) (p : Phi R) :
    (s.meter k).v d ρ' p = (s.meter k).v d ρ p := by
  have := s.hasSt
  have h := s.meter_compatible
  have hr' : (s.meter k).Rational ρ' := fun x => by
    rw [hf]; exact (s.through_conj hu uv vu).rat (hr x)
  let a := d.move P.fork.l u
  let b := d.move P.fork.l v
  have ab : a*b = 1 := by rw [← map_mul, uv, map_one]
  have ba : b*a = 1 := by rw [← map_mul, vu, map_one]
  have hc := s.through_conj ((s.pres_move _).rat hu) ab ba
  let x := (s.meter k).v d ρ p
  let x' := (s.meter k).v d ρ' p
  have he {σ : R →ₐ[k] d.R} (hs : (s.meter k).Rational σ) :
      (⟪x', (s.meter k).v d σ p⟫_ℂ).re = (⟪x, (s.meter k).v d σ p⟫_ℂ).re := by
    have ht (z) : pair d ρ' σ z * a = a * pair d ρ σ z := by
      induction z using TensorProduct.inductionOn with
      | add _ _ ih jh => rw [map_add, map_add, add_mul, mul_add, ih, jh]
      | tmul r s =>
        simp only [pair, joint, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, hf, map_mul]
        rw [mul_assoc, ← Meter.commute d u, ← mul_assoc, mul_assoc _ b, ba, mul_one, mul_assoc]
    have ht' (z) : pair d ρ' σ z = a * pair d ρ σ z * b := by
      rw [← ht, mul_assoc, ab, mul_one]
    rw [h.inner_v hr' hs, h.inner_v hr hs, cross, cross]
    simpa using hc.bil (h.rat_pair hr hs) ht' (Phi.map (left R R) p) (Phi.map (right R R) p)
  change x' = x
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  rw [inner_sub_right, inner_sub_left, inner_sub_left]
  simp only [RCLike.re_to_complex]
  rw [Complex.sub_re, Complex.sub_re, Complex.sub_re, he hr', he hr]
  ring
