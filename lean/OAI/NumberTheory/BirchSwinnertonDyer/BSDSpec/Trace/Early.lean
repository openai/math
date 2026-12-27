module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusMixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.FrameQ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Transfer

import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Direct
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Instance
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Transfer.Impl.Induced


set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

open Sums Transfer Impl Filter BSD NumberField
open scoped Abelian

variable {K : Type} [Field K] [NumberField K] [Places K]
    {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]
    {E : IntermediateField ℚ ℂ}
    {V : Rho (GalAbs K)}

-- Same eigenvalue test as in IsPure.excludes, here on actual summands.
private lemma odd_no_power (h : IsPure (standard K) ℓ E 1 V)
    (hs : V.Semisimple) (n : ℕ) :
    (chi K ℓ n).homDim V = 0 := by
  by_contra hx
  obtain ⟨W, e⟩ := hs.split_irred (Rho.irred_line _) hx
  obtain ⟨v, hv, hv'⟩ := ((FPlace.tendsto_p.eventually
    (eventually_cofinite_ne ℓ)).and h.pureAt).exists
  have hroot : cyclo K ℓ v.arithFrob ^ n ∈ V.roots v.arithFrob := by
    rw [e.roots_eq, Rho.roots_prod, Rho.roots_line]
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_singleton.mpr rfl))
  have he : (v.q : ℝ) ^ (n : ℝ) = (v.q : ℝ) ^ (1/2 : ℝ) := by
    simpa [cyclo_frob v hv] using hv'.abs _ hroot
  have hmono : StrictMono (fun x : ℝ ↦ (v.q : ℝ) ^ x) :=
    fun _ _ ↦ Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast v.one_lt_q)
  have : 2*n = 1 := by
    exact_mod_cast (show (2 : ℝ) * n = 1 by linarith [hmono.injective he])
  omega

private lemma mild_of_semisimple (h : IsPure (standard K) ℓ E 1 V)
    (hs : V.Semisimple) : Mild (seq (.id ℂ) V) (1/2) := by
  have : NumberField E := { to_charZero := inferInstance, to_finiteDimensional := h.finite }
  have hq := h.quality
  rw [Nat.cast_one] at hq
  obtain ⟨i, h', -, hsm⟩ := induced_compare (.id ℂ) (standard_goodQ K) (standard_goodQ ℚ) hq hs
  have hx (n : ℕ) : (chi ℚ ℓ n).homDim (V.induced i) = 0 :=
    (V.homDim_induced i ℓ n).trans (odd_no_power h hs n)
  obtain ⟨T, r, hw, -, hc⟩ := h'.exists_run (fun n => (hs.induced i).excludes _ (hx n)) (.id ℂ)
  have hr : Mild (aggregate FPlace.q r.atPlace) (1/2) := by
    rw [← hw]
    exact r.mild
  have hi : Mild (seq (.id ℂ) (V.induced i)) (1/2) :=
    hr.congr_eventually (aggregate_eventually (hc.mono fun _ hv => hv.symm))
  simpa only [add_sub_cancel] using hi.add hsm.mild

private lemma mild_unit (h : IsPure (standard K) ℓ E 1 V) :
    Mild (aggregate FPlace.q fun v => V.char v.arithFrob) (1/2) := by
  obtain ⟨hs, hc, hk⟩ := V.ss_spec
  simpa only [Impl.seq, RingHom.id_apply, hc] using mild_of_semisimple (h.of_char hc hk) hs

private lemma mild_smul {d : ℕ → ℂ} {α : ℝ} (h : Mild d α) (z : ℂ) :
    Mild (fun n => z * d n) α := by
  intro J hJ ε hε
  obtain ⟨k, C, hC, hc⟩ := h J hJ ε hε
  refine ⟨k, (‖z‖+1)*C, by positivity, fun X hX ψ hψ hs R hR hder => ?_⟩
  rw [test_smul, norm_mul, mul_assoc (‖z‖+1), mul_assoc (‖z‖+1)]
  exact mul_le_mul (by linarith) (hc X hX ψ hψ hs R hR hder) (norm_nonneg _) (by positivity)

/-- Class-weighted sums for pure weight one. -/
public lemma IsPure.mild_class (h : IsPure (standard K) ℓ E 1 V)
    {G : Type} [Group G] [Finite G]
    (π : GalAbs K →* G) (ho : IsOpen (π.ker : Set (GalAbs K)))
    {b : G → ℂ} (hb : ClassFn b) :
    Mild (aggregate FPlace.q fun v => V.char v.arithFrob * b (π v.arithFrob)) (1/2) := by
  let := Fintype.ofFinite G
  have g : GoodQ (FPlace.q : FPlace K → _) := standard_goodQ K
  apply hb.induction
  · exact (Growth.of_eventually_zero (Eventually.of_forall fun _ => by simp [aggregate]) _).small.mild
  · intro b c hb hc
    exact (hb.add hc).congr_eventually (Eventually.of_forall fun n => by
      rw [← g.aggregate_add]; simp [mul_add])
  · intro z b hb
    exact (mild_smul hb z).congr_eventually (Eventually.of_forall fun n => by
      rw [← aggregate_smul]; simp [mul_left_comm z])
  · intro θ _ _
    simpa only [Rho.char_tprod, Rho.char_pull] using
      mild_unit (h.tprod_sup (artin_pull ho θ).isPure_adjoin)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
