module

public import OAI.NumberTheory.Langlands.FiniteRS.Crossing
public import OAI.NumberTheory.Langlands.FiniteRS.Ratio
public import OAI.NumberTheory.Langlands.BZ.Central
import OAI.NumberTheory.Langlands.FiniteRS.Average
import OAI.NumberTheory.Langlands.FiniteRS.LinkProject

/-! # Comparing the Rankin–Selberg ratio with the crossing -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FiniteRS
open _root_.MeasureTheory Filter BZ MGL
open scoped _root_.Topology

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {m d : ℕ} {ψ : AddCharacter K}

omit [LocalFld K] [IsUltrametricDist K] in
lemma scalar_minus : scalar (Fin m) (-1 : Kˣ) = -1 := by
  apply Units.ext
  change Matrix.scalar _ (-1 : K) = -1
  rw [map_neg,map_one]

omit [LocalFld K] [IsUltrametricDist K] in
lemma wh_center {τ : SmRep (MGL m K)} {ω : LocalChar K} (h : HasCentral τ ω)
    {V} (hV : V ∈ Whittaker ψ τ) (a : Kˣ) (g : MGL m K) :
    V (scalar _ a * g) = (ω a : ℂ) * V g := by
  refine Whittaker_induction_on hV ?_ ?_ ?_ ?_
  · intro L v; rw [whFn_apply,τ.ρ_mul,h,map_smul,smul_eq_mul,whFn_apply]
  · simp
  · intro _ _ h₁ h₂; simp [h₁,h₂,mul_add]
  · intro _ _ h; simp [h]; ring

omit [LocalFld K] [IsUltrametricDist K] in
lemma minus_center {τ : SmRep (MGL m K)} {ω : LocalChar K} (h : HasCentral τ ω)
    {V} (hV : V ∈ Whittaker ψ τ) :
    V (-1) = (ω (-1) : ℂ) * V 1 := by
  simpa only [scalar_minus,mul_one] using wh_center h hV (-1) 1


omit [LocalFld K] [IsUltrametricDist K] in
lemma sign_self (ω : LocalChar K) : (ω (-1) : ℂ) * (ω (-1) : ℂ) = 1 := by
  rw [← Units.val_mul, ← map_mul,neg_mul_neg,one_mul,map_one,Units.val_one]

omit [LocalFld K] [IsUltrametricDist K] in
lemma sign_inv (ω : LocalChar K) : (ω⁻¹ (-1) : ℂ) = (ω (-1) : ℂ) :=
  (Units.val_inv_eq_inv_val _).trans (inv_eq_of_mul_eq_one_right (sign_self ω))

variable [MeasurableSpace K] [BorelSpace K]
  {π : SmRep (MGL (m+d) K)} {σ τ : SmRep (MGL m K)}

omit [IsUltrametricDist K] in
lemma ratio_iso {π' : SmRep (MGL (m+d) K)} {τ' : SmRep (MGL m K)}
    (ψ : AddCharacter K) (h : π.IsIso π') (k : τ.IsIso τ') :
    ratio ψ π τ = ratio ψ π' τ' := by
  have e : Tests ψ π τ = Tests ψ π' τ' := by
    funext W Z Φ
    exact propext ⟨fun t => ⟨h.whittaker_eq ψ ▸ t.hw,k.whittaker_eq ψ⁻¹ ▸ t.hw',t.sb⟩,
      fun t => ⟨h.symm.whittaker_eq ψ ▸ t.hw,k.symm.whittaker_eq ψ⁻¹ ▸ t.hw',t.sb⟩⟩
  rw [ratio,e,ratio]


/-- The comparison theorem. Larger rank first. The character in the crossing is
`ψ` and the Fourier transform has positive `ψ` sign. With these conventions a
central sign (from the smaller rank) intervenes. -/
theorem compare_crossing [CrossingInput]
    {n} (h : m+d+m=n) (hm : 0 < m) (hp : Generic ψ π) (ht : Generic ψ⁻¹ τ)
    (hs : Generic ψ σ) (he : σ.IsIso τ.dual) :
    ∀ᶠ s in goodLeft, ∀ c, Crossing h ψ (positive π s) (negative σ s) c →
      ratio ψ π τ s = (central τ (-1) : ℂ) * c := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have p : Good ψ π τ (dQ ψ) := ⟨hm,hp,ht,dQ_measure _⟩
  obtain ⟨W,hW,V,hV,u⟩ := aim hp hs ht he
  filter_upwards [p.fe_value.filter_mono good_left,p.dual_left.filter_mono good_left,
      stable_shell h hm hp hs hW hV] with s fe val stab c hc
  obtain ⟨B,hB,coeff,hsum,jval⟩ := stab c hc
  obtain ⟨Z,Φ,a,t⟩ := u B hB
  have t' := t.hat hp.char
  have hi := (val t').integrable
  have unique := shell_sum (measurable_level.comp measurable_swap) hi
  have eq : (fun j => coeff j * link ψ V Z 1) = shell (dualMeasure ψ (dQ ψ) d)
      (level ∘ Prod.swap) (dual W Z (ψ.fourierVec Φ) s) := by

    funext j
    obtain ⟨r,ej,er⟩ := ((jval j).and
      (unclip hp.char a.couple hB hW t'.sb hi j)).exists
    rw [← ej]
    exact (average a r j s).symm.trans er
  rw [← eq,fe t,a.primalZ_eq t] at unique
  have cent := (hasCentral_of_irred ht.irred).dual.of_iso he.symm
  rw [minus_center cent hV,sign_inv,a.couple.left_one,a.one,mul_one,one_mul,mul_comm c] at hsum
  exact mul_right_cancel₀ a.link_ne (unique.unique (hsum.mul_right _))
end OAI.NumberTheory.Langlands.FiniteRS
