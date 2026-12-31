module

public import OAI.NumberTheory.Langlands.FiniteRS.UscShell
public import OAI.NumberTheory.Langlands.FiniteRS.RootsProof
import OAI.NumberTheory.Langlands.FiniteRS.JacquetGrowth
import OAI.NumberTheory.Langlands.ContinuousMonoidHom.ContinuousMonoidHomApply
import OAI.NumberTheory.Langlands.FiniteRS.Crossing

/-! # Poles of zeta integrals and orders of the ratio -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS

open Filter _root_.MeasureTheory Matrix.GeneralLinearGroup BZ MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {m : ℕ} {ψ : AddCharacter K} {π τ : SmRep (MGL m K)}
  {W W' : MGL m K → ℂ} {Φ : (Fin m → K) → ℂ} {ω χ : LocalChar K}

local notation "ϖ" => uniformizer K

/-- Euler factor clearing the scalar pole. -/
def resDen (ω χ : LocalChar K) (hm : 0 < m) : MerUnits :=
  MerUnits.affine (Units.mk0 (m:ℂ) (Nat.cast_ne_zero.mpr hm.ne')) 0
    (MerUnits.eulerPoly (resCard K) ((ω ϖ : ℂ) * χ ϖ))


lemma resDen_apply (hm : 0 < m) (s : ℂ) :
    resDen ω χ hm s = 1-res ω χ m s := by
  rw [resDen,MerUnits.affine_apply,MerUnits.eulerPoly_apply (one_lt_resCard K),
    add_zero, Units.val_mk0,Complex.cpow_neg,Complex.cpow_nat_mul,res,← normPow_det,
    det_scalar,Fintype.card_fin,map_pow,Units.val_pow_eq_pow_val,normPow_pi,inv_pow]

lemma ord_resDen (hm : 0 < m) (s : ℂ) :
    (resDen ω χ hm).ord s = if res ω χ m s = 1 then 1 else 0 := by
  have : (resDen ω χ hm).ord s = 0 ∨ (resDen ω χ hm).ord s = 1 := by
    rw [resDen,MerUnits.ord_affine,MerUnits.ord_eulerPoly (one_lt_resCard K)]
    split <;> simp
  have h : (resDen ω χ hm).ord s = 0 ↔ res ω χ m s ≠ 1 := by
    rw [MerUnits.ord_eq_zero_iff,resDen_apply,Ne,sub_eq_zero,eq_comm]
  split
  · next he => exact this.resolve_left (fun g => h.mp g he)
  · next he => exact h.mpr he

variable [Analysis] [MeasurableSpace K] [BorelSpace K] {μ : Measure (MGL m K)}

lemma Good.shellZ (g : Good (d:=0) ψ π τ μ)
    (hπ : HasCentral π ω) (hτ : HasCentral τ χ)
    (t : Tests (d:=0) ψ π τ W W' Φ) :
    primalZ (d:=0) μ W W' (band Φ) =
      (resDen ω χ g.pos).val * primalZ (d:=0) μ W W' Φ := by
  apply Mer.ext_right
  filter_upwards [g.primal_right] with s h

  have hd : (resDen ω χ g.pos).val ∈ Mer.Reg s := by
    rw [MerUnits.val_mem_Reg, ord_resDen]
    split <;> decide
  rw [(h t.toShell).eq,Mer.mul_apply_reg hd (h t).reg,(h t).eq]
  change traceI .. = resDen ω χ g.pos s * _
  rw [resDen_apply]
  exact trace_shell g.measure hπ hτ t (h t).integrable (h t.move).integrable

open scoped Classical

lemma Good.primal_ord (g : Good (d:=0) ψ π τ μ) (hc : Cuspidal π)
    (t : Tests (d:=0) ψ π τ W W' Φ) (P : MerUnits) (he : primalZ (d:=0) μ W W' Φ = P.val)
    (s : ℂ) :
    -(if (Irr.ofRep π).nu s = (Irr.ofRep τ).dual then 1 else 0) ≤ P.ord s := by
  have a := Irr.hasCentral_ofRep g.left.irred
  have b := Irr.hasCentral_ofRep g.right.irred
  let D := resDen (Irr.ofRep π).central (Irr.ofRep τ).central g.pos
  have q := g.shellZ a b t
  rw [he, ← map_mul] at q
  change _ = (D * P).val at q
  have v := shell_value g hc t s
  rw [q] at v
  have bound := MerUnits.val_mem_Reg.mp v.reg
  rw [MerUnits.ord_mul] at bound
  have d : D.ord s = _ := ord_resDen _ _
  split at d
  · next hr =>
      by_cases h : (D * P).ord s = 0
      · have v' : (D * P) s = traceI μ W W' (band Φ) s := v.eq
        rw [MerUnits.ord_eq_zero_iff,v'] at h

        have hi := shell_ne_iso g hc a b hr t h
        rw [ite_eq_left]
        · omega
        · rw [Irr.dual_ofRep g.right.irred,Irr.nu,Irr.twist_ofRep g.left.irred]
          exact (Irr.ofRep_eq_ofRep_iff (g.left.twist _).irred g.right.dual.irred).mpr hi
      · rw [MerUnits.ord_mul] at h
        split <;> omega
  · split <;> omega

omit [Analysis] [LocalFld K] [IsUltrametricDist K] [MeasurableSpace K] [BorelSpace K] in
lemma cusp_of (hi : π.Irred) {x : UPCusp K} (hp : Irr.ofRep π = x.toIrr) : Cuspidal π := by
  have hn : x.rank = m := by rw [← hp]; rfl
  subst m
  exact ((Irr.ofRep_eq_iff hi rfl).mp hp).bz_cuspidal_iff.mpr x.cuspidal

omit [MeasurableSpace K] [BorelSpace K] in
lemma res_of_dual {s : ℂ} {x y : Irr K} (h : x.nu s = y.dual) :
    res x.central y.central x.rank s = 1 := by
  rw [res,← normPow_det,det_scalar,Fintype.card_fin,map_pow,mul_right_comm]
  have a : x.central ϖ * LocalChar.normPow K s ϖ ^ x.rank = (y.central ϖ)⁻¹ := by
    simpa [Irr.central_dual,ContinuousMonoidHom.inv_apply] using congrArg (fun z : Irr K => z.central ϖ) h
  rw [← Units.val_mul,a,← Units.val_mul,inv_mul_cancel,Units.val_one]

variable {x y : UPCusp K}

lemma Good.primal_sharp (g : Good (d:=0) ψ π τ μ) (hp : Irr.ofRep π = x.toIrr)
    (s : ℂ) :
    ∃ W W' Φ, Tests (d:=0) ψ π τ W W' Φ ∧
      ∃ P : MerUnits, primalZ (d:=0) μ W W' Φ = P.val ∧
        P.ord s = -(if (Irr.ofRep π).nu s = (Irr.ofRep τ).dual then 1 else 0) := by
  by_cases h : (Irr.ofRep π).nu s = (Irr.ofRep τ).dual
  swap

  · obtain ⟨_,_,_,t,e⟩ := g.test
    exact ⟨_,_,_,t,1,by simpa using e,by rw [MerUnits.ord_one,ite_eq_right h,neg_zero]⟩
  have hc := cusp_of g.left.irred hp
  have hi : (π.conjugate.detTwist (.normPow K (-s))).IsIso τ := by
    apply (Irr.ofRep_eq_ofRep_iff (g.left.conjugate.twist _).irred g.right.irred).mp
    rw [← Irr.twist_ofRep g.left.conjugate.irred, ← Irr.conjugate_ofRep g.left.irred, hp,
      ← x.toIrr.dual_eq_conjugate x.unitary, ← hp]
    change (Irr.ofRep π).dual.nu (-s) = _
    rw [← Irr.dual_nu,h,Irr.dual_dual]
  obtain ⟨W,W',Φ,t,v⟩ := shell_positive g hc hi
  have e := g.shellZ (Irr.hasCentral_ofRep g.left.irred) (Irr.hasCentral_ofRep g.right.irred) t
  have q : primalZ (d:=0) μ W W' (band Φ) s = traceI μ W W' (band Φ) s :=
    (shell_value g hc t s).eq
  rw [← q, e] at v
  have hn : primalZ (d:=0) μ W W' Φ ≠ 0 := by intro h; simp [h] at v
  let P := MerUnits.ofMer _ hn
  refine ⟨_,_,_,t,P,rfl,?_⟩
  rw [show primalZ (d:=0) μ W W' Φ = P.val from rfl,← map_mul] at v
  have z := (MerUnits.ord_eq_zero_iff _ _).mpr v
  rw [MerUnits.ord_mul,ord_resDen,ite_eq_left (by exact res_of_dual h)] at z
  rw [ite_eq_left h]
  omega

/-- The expected order. -/
def wind (X Y : Irr K) (s : ℂ) : ℤ :=
  (if X.nu s = Y.dual then 1 else 0) - (if X.nu (s-1) = Y.dual then 1 else 0)

omit [MeasurableSpace K] [BorelSpace K] in
lemma wind_symm (X Y : Irr K) (s : ℂ) : wind X Y s = wind Y X s := by
  simp only [wind,nu_dual_symm X Y]

omit [MeasurableSpace K] [BorelSpace K] in
lemma wind_dual (X Y : Irr K) (s : ℂ) :
    wind X.dual Y.dual (1-s) = -wind X Y s := by
  simp only [wind,dual_nu_dual,show 1-s-1 = -s by ring, ← Irr.dual_nu, Irr.dual_injective.eq_iff,
    neg_sub]

lemma Good.ord_lower {d : ℕ} {π : SmRep (MGL (m+d) K)} (g : Good ψ π τ μ)
    (hp : Irr.ofRep π = x.toIrr) {R : MerUnits} (hr : ratio ψ π τ = R.val) (s : ℂ) :
    wind (Irr.ofRep π) (Irr.ofRep τ) s ≤ R.ord s := by
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · obtain ⟨_,_,_,t,P,hP,h⟩ := g.primal_sharp hp s
    have e := congrArg (Mer.reflect 1) (g.eq_fe t)
    rw [eqRatio,hr,hP,← map_mul, ← MerUnits.val_reflect] at e
    simp only [Mer.reflect_reflect,sub_self,Mer.translate_zero] at e
    have hp' : Irr.ofRep π.dual = x.dual.toIrr := by
      rw [← Irr.dual_ofRep g.left.irred,hp,x.toIrr_dual]

    have b := g.dual_pair.primal_ord (cusp_of g.left.dual.irred hp') (g.tilde_tests t) _ e (1-s)
    simp only [← Irr.dual_ofRep g.left.irred, ← Irr.dual_ofRep g.right.irred,
      dual_nu_dual, MerUnits.ord_reflect, sub_sub_cancel, MerUnits.ord_mul, h] at b
    unfold wind
    omega
  · have ne (z : ℂ) : (Irr.ofRep π).nu z ≠ (Irr.ofRep τ).dual := by
      intro h
      have a := congrArg Irr.rank h
      rw [Irr.rank_nu,Irr.rank_dual,Irr.rank_ofRep,Irr.rank_ofRep] at a
      omega
    obtain ⟨_,_,_,t,e⟩ := g.test
    rw [wind, ite_eq_right (ne s), ite_eq_right (ne _), sub_self, ← MerUnits.val_mem_Reg,
      ← hr, ← mul_one (ratio ψ π τ), ← e, ← g.fe t]
    exact (g.dual_cusp (t.hat g.char) (cusp_of g.left.irred hp) hd _).reg
end OAI.NumberTheory.Langlands.FiniteRS
