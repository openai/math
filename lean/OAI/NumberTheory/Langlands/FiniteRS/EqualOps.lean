module

public import OAI.NumberTheory.Langlands.FiniteRS.EqualPivot
public import OAI.NumberTheory.Langlands.FiniteRS.Ratio
public import OAI.NumberTheory.Langlands.BZ.Irr.WhGeneric
public import OAI.NumberTheory.Langlands.Conjugate
import OAI.NumberTheory.Langlands.SmRep.DualLength
import OAI.NumberTheory.Langlands.SmRep.Conjugate
import OAI.NumberTheory.Langlands.Tilde
import OAI.NumberTheory.Langlands.FiniteRS.Crossing
import OAI.NumberTheory.Langlands.FiniteRS.JacquetGrowth

/-! # Equal-rank operations -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS

open Filter _root_.MeasureTheory Matrix BZ MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {m : ℕ} {ψ : AddCharacter K} {π τ : SmRep (MGL m K)}
  {W W' : MGL m K → ℂ} {Φ : (Fin m → K) → ℂ}
  [MeasurableSpace K] [BorelSpace K] {μ : Measure (MGL m K)}

abbrev eqRatio (ψ : AddCharacter K) (π τ : SmRep (MGL m K)) := ratio (d:=0) ψ π τ

section
omit [MeasurableSpace K] [BorelSpace K]

lemma Generic.generic (h : Generic ψ π) : (Irr.ofRep π).Generic :=
  (Irr.generic_ofRep_iff h.irred h.char).mpr h.wh

lemma generic_of (hi : π.Irred) (hψ : ψ ≠ 1) (h : (Irr.ofRep π).Generic) : Generic ψ π :=
  ⟨hψ,hi,(Irr.generic_ofRep_iff hi hψ).mp h⟩

lemma Generic.change (h : Generic ψ π) {ψ' : AddCharacter K} (hc : ψ' ≠ 1) : Generic ψ' π :=
  generic_of h.irred hc h.generic

lemma Generic.dual [Analysis] (h : Generic ψ π) : Generic ψ⁻¹ π.dual :=
  generic_of (h.irred.dual h.adm) (inv_ne_one.mpr h.char)
    (by rw [← Irr.dual_ofRep h.irred]; exact h.generic.dual)

lemma Generic.conjugate (h : Generic ψ π) : Generic ψ⁻¹ π.conjugate :=
  generic_of h.irred.conjugate (inv_ne_one.mpr h.char)
    (by rw [← Irr.conjugate_ofRep h.irred]; exact h.generic.conjugate)
end

section
variable [Analysis]

omit [BorelSpace K] in
lemma Good.dual_pair (g : Good (d:=0) ψ π τ μ) : Good (d:=0) ψ⁻¹ π.dual τ.dual μ :=
  ⟨g.pos,g.left.dual,g.right.dual,g.measure⟩


lemma Good.tilde_tests (g : Good (d:=0) ψ π τ μ) (t : Tests (d:=0) ψ π τ W W' Φ) :
    Tests (d:=0) ψ⁻¹ π.dual τ.dual (RS.tilde W) (RS.tilde W') (ψ.fourierVec Φ) :=
  ⟨tilde_mem g.left.irred g.left.adm t.hw,tilde_mem g.right.irred g.right.adm t.hw',
    sb_hat g.char t.sb⟩

lemma Good.eq_fe (g : Good (d:=0) ψ π τ μ) (t : Tests (d:=0) ψ π τ W W' Φ) :
    Mer.reflect 1 (primalZ (d:=0) μ (RS.tilde W) (RS.tilde W') (ψ.fourierVec Φ)) =
      eqRatio ψ π τ * primalZ (d:=0) μ W W' Φ := by
  have h := t.hat g.char
  rw [h.dual_equalZ g.char g.measure (g.dual_left.mono fun _ a => a h), g.fe t]
  simp [eqRatio]

lemma Good.ratio_reflect (g : Good (d:=0) ψ π τ μ) :
    Mer.reflect 1 (eqRatio ψ⁻¹ π.dual τ.dual) * eqRatio ψ π τ = 1 := by
  obtain ⟨_,_,_,t,e⟩ := g.test
  have a := g.dual_pair.eq_fe (g.tilde_tests t)
  rw [RS.tilde_involution, RS.tilde_involution, inversion g.char t.sb,e,map_one] at a
  simpa only [map_one,map_mul,g.eq_fe t,e,mul_one] using (congrArg (Mer.reflect 1) a.symm)

end

lemma cont_translate {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {l : Filter ℂ} (hl : (l ⊓ cocountable).NeBot) {z : ℂ} (ht : Tendsto (· + z) l l)
    {f f' : ℂ → X → ℂ} {p : Mer} (h : ∀ᶠ s in l, Value ν f p s)
    (e : ∀ s x, f' s x = f (s+z) x) :
    cont l ν f' = Mer.translate z p := by
  apply cont_eq hl
  filter_upwards [ht.eventually h] with s v
  exact ⟨by rw [funext (e s)]; exact v.integrable,(Mer.translate_mem_Reg ..).mpr v.reg,
    by rw [funext (e s)]; exact v.eq⟩

lemma right_translate (z : ℂ) : Tendsto (· + z) rightHalf rightHalf := by
  convert (left_reflect z).comp (right_reflect 0) using 1
  ext; simp [add_comm]

lemma left_translate (z : ℂ) : Tendsto (· + z) leftHalf leftHalf := by
  convert (right_reflect z).comp (left_reflect 0) using 1
  ext; simp [add_comm]

abbrev twistW (W : MGL m K → ℂ) (χ : LocalChar K) :=
  fun g => W g * χ (MGL.det g)


section Twist
variable {χ δ : LocalChar K} {z : ℂ}

omit [IsUltrametricDist K] [MeasurableSpace K] [BorelSpace K] in
private lemma mul_twistW (e : χ * δ = LocalChar.normPow K z) (g : MGL m K) :
    twistW W χ g * twistW W' δ g = W g * W' g * nu z g := by
  rw [twistW,twistW,mul_mul_mul_comm,← normPow_det,← e]
  rfl

variable [Analysis]

lemma Good.primal_twist (g : Good (d:=0) ψ π τ μ) (e : χ * δ = LocalChar.normPow K z)
    (t : Tests (d:=0) ψ π τ W W' Φ) :
    primalZ (d:=0) μ (twistW W χ) (twistW W' δ) Φ =
      Mer.translate z (primalZ (d:=0) μ W W' Φ) := by
  apply cont_translate right_neBot (right_translate _) (g.primal_right.mono fun _ h => h t)
  intro s x
  rw [primal_equal, primal_equal, RS.ieqFn, RS.ieqFn, mul_twistW e, nu_add]
  ring

private lemma dual_twist (g : Good (d:=0) ψ π τ μ) (e : χ * δ = LocalChar.normPow K z)
    (t : Tests (d:=0) ψ π τ W W' Φ) :
    dualZ (d:=0) ψ μ (twistW W χ) (twistW W' δ) Φ =
      Mer.translate z (dualZ (d:=0) ψ μ W W' Φ) := by
  apply cont_translate left_neBot (left_translate _) (g.dual_left.mono fun _ h => h t)
  intro s x
  rw [dual,dual,pivot_zero,mul_twistW e,
    show s+z-1+↑(0:ℕ)/2 = (s-1+↑(0:ℕ)/2)+z by ring, nu_add _ _ z]
  ring

lemma Good.ratio_twist (g : Good (d:=0) ψ π τ μ) (e : χ * δ = LocalChar.normPow K z) :
    eqRatio ψ (π.detTwist χ) (τ.detTwist δ) = Mer.translate z (eqRatio ψ π τ) := by
  obtain ⟨W,W',Φ,t,h⟩ := g.test
  have g' : Good (d:=0) ψ (π.detTwist χ) (τ.detTwist δ) μ :=
    ⟨g.pos,g.left.twist _,g.right.twist _,g.measure⟩
  have t' : Tests (d:=0) _ _ _ (twistW W χ) (twistW W' δ) Φ :=
    ⟨whittaker_detTwist t.hw _,whittaker_detTwist t.hw' _,t.sb⟩
  have a := g'.fe t'
  rw [g.primal_twist e t,dual_twist g e (t.hat g.char),g.fe t,h,map_one,mul_one,mul_one] at a
  exact a.symm

end Twist

section Conjugate

open scoped ComplexConjugate

omit [IsUltrametricDist K] [MeasurableSpace K] [BorelSpace K] in
lemma nu_conj (s : ℂ) (x : MGL m K) : nu (conj s) x = conj (nu s x) := by
  rw [nu_apply,nu_apply,Complex.cpow_conj,Complex.conj_ofReal]
  rw [Complex.arg_ofReal_of_nonneg (detNorm_pos x).le]
  exact Real.pi_pos.ne

omit [LocalFld K] [MeasurableSpace K] [BorelSpace K] in
private lemma tc (t : Tests (d:=0) ψ π τ W W' Φ) :
    Tests (d:=0) ψ⁻¹ π.conjugate τ.conjugate (conj ∘ W) (conj ∘ W') (conj ∘ Φ) :=
  ⟨whittaker_conjugate t.hw,whittaker_conjugate t.hw',
    .inl ⟨t.sb.lc.comp _,t.sb.compactSupport.comp_left (map_zero _)⟩⟩

omit [BorelSpace K] in
lemma Good.conjugate_pair (g : Good (d:=0) ψ π τ μ) :
    Good (d:=0) ψ⁻¹ π.conjugate τ.conjugate μ :=
  ⟨g.pos,g.left.conjugate,g.right.conjugate,g.measure⟩

variable [Analysis]

lemma hat_conj (h : ψ ≠ 1) : ψ⁻¹.fourierVec (conj ∘ Φ) = conj ∘ ψ.fourierVec Φ := by
  ext y
  simp [AddCharacter.fourierVec, AddCharacter.fourierVecWith, Fourier.haar_inv h,
    ← integral_conj, ← Circle.coe_inv_eq_conj]

lemma Good.primal_conj (g : Good (d:=0) ψ π τ μ) (t : Tests (d:=0) ψ π τ W W' Φ) :
    primalZ (d:=0) μ (conj ∘ W) (conj ∘ W') (conj ∘ Φ) =
      Mer.conjugate (primalZ (d:=0) μ W W' Φ) := by
  have ht : Tendsto conj rightHalf rightHalf := tendsto_comap_iff.mpr tendsto_comap
  apply mer_ext right_neBot
  filter_upwards [ht.eventually g.primal_right, g.conjugate_pair.primal_right] with s a b
  rw [(b (tc t)).eq, Mer.conjugate_apply, (a t).eq, ← integral_conj]
  simp [primal_equal,RS.ieqFn,nu_conj]

lemma Good.ratio_conj (g : Good (d:=0) ψ π τ μ) :
    eqRatio ψ⁻¹ π.conjugate τ.conjugate = Mer.conjugate (eqRatio ψ π τ) := by
  obtain ⟨_,_,_,t,e⟩ := g.test
  have a := g.conjugate_pair.eq_fe (tc t)
  have b := g.dual_pair.primal_conj (g.tilde_tests t)
  have c (W : MGL m K → ℂ) : RS.tilde (conj ∘ W) = conj ∘ RS.tilde W := rfl
  rw [g.primal_conj t,e,map_one,mul_one,hat_conj g.char,c,c,b] at a
  rw [← a, ← map_one (starRingEnd ℂ), ← Mer.conjugate_reflect, g.eq_fe t,e,mul_one]

end Conjugate
end OAI.NumberTheory.Langlands.FiniteRS
