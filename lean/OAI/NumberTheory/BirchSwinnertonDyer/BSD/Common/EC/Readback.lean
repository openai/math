module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Cash
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Window
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Viscosity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Drops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Arithmetic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Measure

/-!
# Specialization readout

For n ≥ 2 or zero. We use the local condition `Rigid`: vanishing
of rational local H⁰ and H². In this range, magnitude of the
specialized columns can be read off from the determinant identity.
Crucially, we can also detect expected ranks from independence.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

open P4 Function

variable {p : Primes}

def carried (E : EC ℚ) (S : Finset Primes) (n : ℕ) (y : E.cofShape → ℤ)
    (z : Γ → E.cofShape → Λ p) (i : Fin 2) : Γ → E.cofShape → ℚ_[p] :=
  rinse (cash p n) (curry (E.columns S n y z i))

variable {E : EC ℚ} {S : Finset Primes} {n : ℕ} {y : E.cofShape → ℤ} {b : ℤ_[p]}
  {z : Γ → E.cofShape → Λ p}

lemma carried_fst :
    E.carried S n y z 0 =
      post ((E.cof.shift n).actQ p) (fun j => (y j : ℚ_[p])) := by
  change rinse _ (post _ _) = _
  rw [rinse_post, cash_gear]
  congr 1
  exact funext fun _ => map_intCast _ _

lemma carried_snd :
    E.carried S n y z 1 = (fun g j => (E.wound S n z g j : ℚ_[p])) := rfl

lemma Kato.carried_int (hk : E.Kato S n y b z) (i : Fin 2) :
    Relative S ((E.cof.shift n).act p) (rinse (weight p n) (curry (E.columns S n y z i))) := by
  rw [← weight_gear]
  fin_cases i
  · exact hk.mast.push (continuous_weight p n)
  · exact (hk.relative.smul _).push (continuous_weight p n)

lemma Eligible.mild (hs : E.Eligible p S) (n : ℕ) :
    (E.cof.shift n).Small S p := by
  have := ((show (SampleSeed.ell E).Supports S from hs.degree).falls n).small p
  rw [Finset.insert_eq_of_mem hs.mem] at this
  exact this

lemma rigid_positive (E : EC ℚ) (hn : 2 ≤ n) (p : Primes) : (E.cof.shift n).Rigid p :=
  ((SampleSeed.ell E).clean n hn).rigid p

variable {D : Screen (Λ p) (Γ × E.cofShape)}

theorem Window.readback {c h : Λ p} (f : E.Window S n y D b z c h)
    (hc : weight p n c ≠ 0) (hr : (E.cof.shift n).Rigid p) :
    (LinearIndependent ℚ_[p] (E.carried S n y z) ↔
      (E.cof.shift n).Full p ∧ weight p n h ≠ 0) ∧
    (LinearIndependent ℚ_[p] (E.carried S n y z) →
      (E.cof.shift n).Mag S p (E.carried S n y z) + (cash p n c).valuation =
        (cash p n h).valuation) := by
  have hp := f.kato.eligible.mem
  have hs := f.kato.eligible.mild n
  have md := f.model.map (weight p n)
  rw [weight_gear] at md
  -- Multiply the second specialized column to clear the window denominator.
  let r := ![1, weight p n c]
  let a (i) : ℚ_[p] := r i
  let v i := rinse (weight p n) (curry (E.columns S n y z i))
  have credit : (D.map (weight p n)).Credit (fun i => uncurry (r i • v i)) (weight p n h) := by
    intro u
    change wedge (fun i => r i • ((weight p n) ∘ E.columns S n y z i)) u = _
    rw [wedge_smul,wedge_map,show ∏ i, r i = weight p n c by simp [Fin.prod_univ_two,r],
      ← map_mul, f.equation, map_mul, D.psi_map]
  let w i := a i • E.carried S n y z i
  obtain ⟨eqv,mag⟩ := mag_single ((E.cof.shift n).repS hs) ((E.cof.shift n).matRep p).zInc.hom hp
    ((E.cof.shift n).matRep p).zLattice.injective
    (show Fintype.card (Fin 2) = _ from (Fintype.card_fin 2).trans E.card_shape.symm)
    _ _ md (fun i => r i • v i) (fun i => (f.kato.carried_int i).smul _) _ credit
    (LinearEquiv.refl _ _) (fun _ _ => by rw [act_eq]; rfl) w (by
      intro i g
      funext j
      exact (PadicInt.coe_mul _ _).symm)
  -- Undo scaling.
  have ha (i) : a i ≠ 0 := by fin_cases i <;> simp [a,r,hc]
  have undo (hw : LinearIndependent ℚ_[p] w) :
      ZWeight.Based p ((E.cof.shift n).prLift hs) (E.carried S n y z) := by
    rw [show E.carried S n y z = (fun i => (a i)⁻¹ • w i) from
        funext fun i => (inv_smul_smul₀ (ha i) _).symm]
    exact ((mag hw).1.scale _ (fun i => inv_ne_zero (ha i))).1
  rw [show LinearIndependent ℚ_[p] (E.carried S n y z) ↔ LinearIndependent ℚ_[p] w from
    ⟨fun hi => hi.group_smul (fun i => Units.mk0 _ (ha i)), fun hw => (undo hw).indep⟩]
  refine ⟨by rw [eqv,hr.full_iff hp hs], fun hi => ?_⟩
  rw [show cash p n c = ∏ i, a i from (by simp [a,r,Fin.prod_univ_two]; rfl),
      ← Coeff.Mag_scale hs (undo hi) a ha,
      Coeff.Mag_eq _ _ _ _ hs, show cash p n h = (weight p n h : ℚ_[p]) from rfl,
      PadicInt.valuation_coe]
  exact (mag hi).2

/-- Expected rank with local rigidity puts us on the open. -/
lemma Eligible.psi_full (hs : E.Eligible p S)
    (hd : Model S (E.gear p (wind n)) D)
    (hr : (E.cof.shift n).Rigid p) (hf : (E.cof.shift n).Full p) :
    ∃ u : Fin 2 → _, weight p n (D.psi u) ≠ 0 := by
  by_contra! h
  have md := hd.map (weight p n)
  rw [weight_gear] at md
  have hp := hs.mem
  have hs := hs.mild n
  have credit : (D.map (weight p n)).Credit
      (fun _ : Fin 2 => uncurry (0 : Γ → E.cofShape → ℤ_[p])) 1 :=
    fun u => by simp [wedge_fin_two, uncurry, D.psi_map, h]
  have li := (mag_single ((E.cof.shift n).repS hs) ((E.cof.shift n).matRep p).zInc.hom hp
    ((E.cof.shift n).matRep p).zLattice.injective
    (show Fintype.card (Fin 2) = _ from (Fintype.card_fin 2).trans E.card_shape.symm)
    _ _ md (fun _ => 0) (fun _ => Relative.zero) 1 credit (LinearEquiv.refl _ _)
    (fun _ _ => by rw [act_eq]; rfl)
    (fun _ => 0) (fun _ _ => (map_zero _).symm)).1.mpr ⟨(hr.full_iff hp hs).mp hf, one_ne_zero⟩
  exact li.ne_zero 0 rfl

lemma Kato.regular (hz : E.Kato S n y b z) (hd : Model S (E.gear p (wind n)) D)
    (hr : (E.cof.shift n).Rigid p) (hf : (E.cof.shift n).Full p) :
    ∃ c h, E.Window S n y D b z c h ∧ weight p n c ≠ 0 := by
  obtain ⟨u, hu⟩ := hz.eligible.psi_full hd hr hf
  exact ⟨_, _, hz.window hd u, hu⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
