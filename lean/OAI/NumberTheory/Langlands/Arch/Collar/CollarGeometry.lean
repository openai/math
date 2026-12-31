module

public import OAI.NumberTheory.Langlands.Arch.Detection
public import OAI.NumberTheory.Langlands.ArchIndCell
import OAI.NumberTheory.Langlands.ParabolicLemmas
import OAI.NumberTheory.Langlands.Decompose
import OAI.NumberTheory.Langlands.AdSmooth
import OAI.LieTheory.Langlands.Ops

/-!
# Geometry for Whittaker restriction to the open cell

The main goal here is Levi equivariance. One ingredient is measure preservation
under conjugation by unipotent elements of the Levi; we deduce what we need
from invariance of the quotient integral (`kMean_shift` + cell measure).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Arch.Collar

open LieTheory.Langlands

open MGL _root_.MeasureTheory

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] {n : ℕ}
  {ι : Type} [Fintype ι] [LinearOrder ι]
  (s : Blocks n ι) (ψ : AddCharacter K)

local notation "U" => s.unipotent K
local notation "G" => MGL n K
local notation "S" => s.lowerSpec K

public def phase : U →ₜ* ℂ where
  toMonoidHom := ψ.whit.comp (Subgroup.inclusion s.unipotent_le_unip)
  continuous_toFun :=
    ψ.continuous_whit.comp (Continuous.subtype_mk continuous_subtype_val _)

public lemma smooth_phase : Smooth (phase s ψ) := isC_monoidHom _

omit [LocalFld K] [IsArch K] in
public lemma phase_apply (y : U) : phase s ψ y = ψ.whit ⟨_,s.unipotent_le_unip y.prop⟩ := by rfl

/-! ## Single-block elements -/

-- Given u, construct lower p with all needed properties.
omit [IsArch K] in
private lemma single (i : ι) (u : unip (s.size i) K) :
    ∃ (p : s.lower K) (x : unip n K), p.val = x.val ∧
      (S).proj p = Pi.mulSingle i u.val ∧ (S).half p = 1 ∧ ψ.whit x = ψ.whit u := by
  let m : ∀ i, MGL (s.size i) K := Pi.mulSingle i u.val
  have hm (j) : m j ∈ unip (s.size j) K := by
    by_cases h : j = i
    · subst j
      simp [m]
    · simp [m, h]
  refine ⟨⟨_,s.block_mem_lower m⟩, ⟨_,(s.block_mem_unip m).mpr hm⟩,
    rfl, s.lowerProj_block m, ?_, ?_⟩
  · have hd (j) : detNorm (m j) = 1 := by
      change uvol (det (m j)) = 1
      rw [det_of_mem_unip (hm j), map_one]
    rw [s.lowerSpec_half, s.lowerProj_block, s.delta_apply]
    simp [hd]
  · simp only [AddCharacter.whit_apply, s.simpleSum_block]
    rw [Finset.sum_eq_single i]
    · simp [m]
    · intro j _ h
      simp [m, h]
    · simp

omit [LocalFld K] [IsArch K] in
private lemma conjug (x : unip n K) :
    ∃ r : U ≃ₜ U, (∀ y, y.val * x.val = x.val * (r y).val) ∧
      ∀ y, phase s ψ (r y) = phase s ψ y := by
  have hm := s.borel_le_parabolic (unip_le_borel x.prop)
  let r : U ≃ₜ U :=
    { toFun := fun y => ⟨_,s.conj_mem_unipotent ((s.parabolic K).inv_mem hm) y.prop⟩
      invFun := fun y => ⟨_,s.conj_mem_unipotent hm y.prop⟩
      left_inv := fun y => Subtype.ext (by simp [mul_assoc])
      right_inv := fun y => Subtype.ext (by simp [mul_assoc])
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hr (y : U) : y.val * x.val = x.val * (r y).val := by
    simp [r,mul_assoc]
  refine ⟨r,hr,fun y => ?_⟩
  let j := Subgroup.inclusion (s.unipotent_le_unip (R := K))
  have e : j y * x = x * j (r y) := Subtype.ext (hr y)
  rw [phase_apply, phase_apply]
  change ψ.whit (j (r y)) = ψ.whit (j y)
  apply mul_left_cancel₀ (ψ.whit_ne_zero x)
  rw [← map_mul, ← e, map_mul, mul_comm]

/-! ## Conjugation and the cell measure -/

variable [HasArchCell]

private lemma density {b : U → ℝ} (hb : Continuous b)
    (hb₀ : ∀ y, 0 ≤ b y) (sb : HasCompactSupport b) :
    ∃ f : G → ℂ, Continuous f ∧
      (∀ p x, f ((S).emb p * x) = ((S).half p : ℂ)^2 * f x) ∧
      ∀ y : U, f y.val = b y := by
  let u (y : U) : ℂ := Real.sqrt (b y)
  have su : HasCompactSupport u :=
    (sb.comp_left Real.sqrt_zero).comp_left Complex.ofReal_zero
  obtain ⟨w,hw,-⟩ := (s.cellProps K).mkSection (HilbRep.trivial _) u
    (Complex.continuous_ofReal.comp hb.sqrt) su
  let f : G → ℂ := fun x => (w.val x : ℂ)^2
  refine ⟨f, (show Continuous (w.val : G → ℂ) from w.prop.1).pow 2, ?_, ?_⟩
  · intro p x
    have h : w.val ((S).emb p * x) = ((S).half p : ℂ) * (w.val x : ℂ) :=
      w.prop.2 p x
    unfold f
    rw [h, mul_pow]
  · intro y
    unfold f
    rw [hw]
    change (Real.sqrt (b y) : ℂ)^2 = _
    rw [← Complex.ofReal_pow, Real.sq_sqrt (hb₀ y)]

private lemma integral_conj [MeasurableSpace (s.unipotent K)] {b : U → ℝ} (hb : Continuous b)
    (hb₀ : ∀ y, 0 ≤ b y) (sb : HasCompactSupport b)
    (p : s.lower K) (hp : (S).half p = 1) (r : U ≃ₜ U)
    (hr : ∀ y, y.val * p.val = p.val * (r y).val)
    {dy : Measure U} (hd : (S).IsCellMeasure U dy) :
    (∫ y, (b (r y) : ℂ) ∂dy) = ∫ y, (b y : ℂ) ∂dy := by
  obtain ⟨f,hf,tf,bf⟩ := density s hb hb₀ sb
  let g x := f (x * p.val)
  have tg (q) (x) : g ((S).emb q * x) = ((S).half q : ℂ)^2 * g x := by
    unfold g
    rw [mul_assoc, tf]
  have bg (y : U) : g y.val = (b (r y) : ℂ) := by
    unfold g
    rw [hr]
    change f ((S).emb p * _) = _
    rw [tf, hp, bf]
    simp
  have h : (S).kMean g = (S).kMean f := IndSpec.kMean_shift hf tf _
  rw [(hd g (hf.comp (continuous_id.mul continuous_const)) tg).2, (hd f hf tf).2] at h
  simpa only [bg,bf] using h

/-- Once a functional L on the Levi side represents the restriction of T
on sections given by vector times scalar bump times phase, L is a Whittaker
functional on each factor. -/
public lemma equivariance [MeasurableSpace (s.unipotent K)]
    {dy : Measure U} (hd : (S).IsCellMeasure U dy)
    {τ : HilbRep (∀ i, MGL (s.size i) K)}
    {b : U → ℝ} (hb : Continuous b) (hb₀ : ∀ y, 0 ≤ b y) (sb : HasCompactSupport b)
    (eb : (∫ y, (b y : ℂ) ∂dy) = 1)
    (lift : ∀ v : τ.Smooth, ∃ f, ∀ y : U,
      (S).sect τ f y.val = ((b y : ℂ) * phase s ψ y) • v.val)
    {T : (s.lowerInd τ).Smooth →L[ℂ] ℂ} (hT : T ∈ wh ψ _)
    (L : τ.Smooth → ℂ)
    (restrict : ∀ c : U → ℂ, Continuous c → HasCompactSupport c → (∫ y, c y ∂dy) = 1 →
      ∀ (v : τ.Smooth) f, (∀ y : U, (S).sect τ f y.val = (c y * phase s ψ y) • v.val) →
        T f = L v)
    (i : ι) (u : unip (s.size i) K) (v : τ.Smooth) :
    L (τ.sρ (Pi.mulSingle i u.val) v) = ψ.whit u * L v := by
  obtain ⟨p,x,px,hp,hp',hx⟩ := single s ψ i u
  obtain ⟨r,hr,e⟩ := conjug s ψ x
  obtain ⟨f,hf⟩ := lift v
  let c (y : U) : ℂ := b y
  have hc : Continuous c := Complex.continuous_ofReal.comp hb
  have sc : HasCompactSupport c := sb.comp_left Complex.ofReal_zero
  have er := (integral_conj s hb hb₀ sb p hp' r (by simpa only [px] using hr) hd).trans eb
  rw [← hx, ← restrict c hc sc eb _ f hf, ← hT]
  refine (restrict (c ∘ r) (hc.comp r.continuous) (sc.comp_homeomorph r) er _ _
    (fun y => ?_)).symm
  rw [(S).sect_sρ, hr, ← px]
  change (S).sect τ f ((S).emb p * _) = _
  rw [(S).sect_emb, hp', hp, Complex.ofReal_one, one_smul, hf, map_smul, e]
  rfl

/-! ## Constructing cell sections -/

variable {τ : HilbRep (∀ i, MGL (s.size i) K)}

private lemma mk_cell {β : U → ℂ} (hβ : Smooth β) (sβ : HasCompactSupport β)
    (w : U → τ)
    (hw : Smooth (fun x : (∀ i, MGL (s.size i) K) × U => τ.ρ x.1 (w x.2))) :
    ∃ f, ∀ y : U, (S).sect τ f y.val = β y • w y := by
  have h : Smooth (fun x : (∀ i, MGL (s.size i) K) × U => τ.ρ x.1 (β x.2 • w x.2)) := by
    simp only [map_smul]
    exact (hβ.comp_hom (.snd _ _)).smul hw
  exact ((s.cellProps K).mkSmooth τ (β • w) h sβ.smul_right).imp (fun _ h => h.1)

public lemma mk_lift {β : U → ℂ} (hβ : Smooth β) (sβ : HasCompactSupport β)
    (v : τ.Smooth) :
    ∃ f, ∀ y : U, (S).sect τ f y.val = β y • v.val :=
  mk_cell s hβ sβ (fun _ => v.val) (v.property.comp_hom
    (.fst (∀ i, MGL (s.size i) K) U))

public lemma mk_mult {β : U → ℂ} (hβ : Smooth β) (sβ : HasCompactSupport β)
    (f : (s.lowerInd τ).Smooth) :
    ∃ f', ∀ y : U, (S).sect τ f' y.val = β y • (S).sect τ f y.val := by
  apply mk_cell s hβ sβ (fun y => (S).sect τ f y.val)
  let M := ∀ i, MGL (s.size i) K
  let d : M →ₜ* ℂ :=
    { toFun := fun m => Real.sqrt (s.delta m)
      map_one' := by simp
      map_mul' := fun m m' => by rw [map_mul, Real.sqrt_mul (s.delta_pos _).le, Complex.ofReal_mul]
      continuous_toFun := Complex.continuous_ofReal.comp s.continuous_delta.sqrt }
  have eq (m : M) (g : G) :
      τ.ρ m ((S).sect τ f g) = d m • (S).sect τ f (s.block m * g) := by
    let p : s.lower K := ⟨_,s.block_mem_lower m⟩
    have ep : s.lowerProj p = m := s.lowerProj_block _
    change _ = d m • (S).sect τ f ((S).emb p * g)
    rw [(S).sect_emb, s.lowerSpec_half, s.lowerSpec_proj, ep]
    change _ = (Real.sqrt (s.delta m) : ℂ) • _
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀
      (Real.sqrt_pos_of_pos (s.delta_pos m)).ne', Complex.ofReal_one, one_smul]
  simp only [eq]
  refine ((isC_monoidHom d).comp_hom (.fst M U)).smul ?_
  let i : M →ₜ* G := ⟨s.block,s.continuous_block⟩
  let j : U →ₜ* G := ⟨(s.unipotent K).subtype,continuous_subtype_val⟩
  refine isC_iff_isCAt.mpr fun x => ?_
  exact ((S).smooth_sect τ f).comp_plotAt
    (((plotAt_coord x 0).map (i.comp (.fst M U))).mul
      ((plotAt_coord x 0).map (j.comp (.snd M U))))

end OAI.NumberTheory.Langlands.Arch.Collar
