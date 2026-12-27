module
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.SchurGoal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.Places
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.Fixed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.All
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho.Semisimple.Tensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho.Exact

/-!
Global purity and semisimplicity. Comparing local factors to global spectra.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur
open Abelian

open BSD BSD.Common Filter

section Word
variable {ι G : Type} [Group G] {X : ι → Rho G} {d : ℕ} {V : Rho G}

lemma Word.semisimple (h : Word X d V) (hx : ∀ i, (X i).Semisimple) :
    V.Semisimple := by
  induction h with
  | zero => exact Representation.IsSemisimpleRepresentation.trivial
  | triv => exact Representation.IsSemisimpleRepresentation.trivial
  | letter i => exact hx i
  | prod _ _ a b => exact a.prod b
  | tprod _ _ a b => exact a.tprod b
  | summand _ i p hp a => exact a.of_injective i (Function.LeftInverse.injective hp)

variable (g : G) {q : ℕ}

lemma Word.pureAt (h : Word X d V) (hq : 0 < q)
    (hx : ∀ i, PureAt ⊤ q 1 ((X i).roots g)) :
    PureAt ⊤ q d (V.roots g) := by
  induction h with
  | zero => rw [Rho.roots_zero]; exact .zero
  | triv => rw [Rho.roots_triv]; exact .one
  | letter i => exact hx i
  | prod _ _ a b => rw [Rho.roots_prod]; exact a.add b
  | tprod _ _ a b => rw [Rho.roots_tprod]; exact a.tprod b hq
  | summand _ i p hp a =>
    have s := roots_subset i (Function.LeftInverse.injective hp) g
    exact ⟨fun _ => trivial, fun z hz => a.integral z (s hz), fun z hz => a.norm z (s hz)⟩

lemma Model.pureAt {E : IntermediateField ℚ ℂ} {r : Recipe ι}
    (h : Model X r d V) (hq : 0 < q)
    (hx : ∀ i, PureAt E q 1 ((X i).roots g)) :
    PureAt E q d (V.roots g) := by
  have a := h.word.pureAt g hq (fun i => (hx i).mono le_top)
  refine ⟨fun n => ?_, a.integral, a.norm⟩
  rw [V.sum_roots_pow, h.character]
  apply (mem_subfield ..).mpr
  intro σ hσ
  rw [show σ _ = σ.toRingHom _ from rfl, ← r.equivariant]
  congr 1
  funext i j
  rw [← pow_mul, ← Rho.sum_roots_pow]
  exact hσ _ ((hx i).moment _)

end Word

variable {K ι : Type} [Field K] [NumberField K] [Places K]
    {r : Recipe ι} {d : ℕ}
    {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]
    {V W : Rho (Galois K)}

lemma Realizes.pure [Finite ι] (A : ι → GS K) [∀ i, (A i).IsAV]
    (h : Realizes (fun i => (A i).spec) r d ℓ W) (e : W.dual.Iso V) :
    IsPure (standard K) ℓ ⊥ d V ∧ V.Semisimple := by
  have mv : Model (fun i => (A i).tateRep ℓ) r d V :=
    (((realizes_iff A r d ℓ W).mp h).to_dual.equiv e).replace fun _ => Rho.dual_dual _
  have soft i : Soft ℓ ((A i).tateRep ℓ) := (A i).soft_tateRep ℓ
  refine ⟨⟨inferInstance, (mv.word.soft soft).char, ?_, ?_⟩,
    mv.word.semisimple fun i => (A i).ρVC_isSemisimple ℓ⟩
  · filter_upwards [eventually_all.mpr (fun i => ((A i).pure_tateRep ℓ).unram)] with v hv
    exact mv.word.ker_le _ hv
  · filter_upwards [eventually_all.mpr (fun i => ((A i).pure_tateRep ℓ).pureAt)] with v hv
    exact mv.pureAt _ (FPlace.q_pos v) hv

variable {A : ι → Points K} {L : LocalData (standard K)}

lemma eventual_factors
    (hL : ∀ v, Local A r d (standard K) v (L v))
    (h : Realizes A r d ℓ W) (e : W.dual.Iso V)
    (p : IsPure (standard K) ℓ ⊥ d V)
    (τ : Rho (Galois K)) (ht : τ.Artin) :
    ∀ᶠ v : FPlace K in cofinite, twisted L τ v = (τ.dual.tprod V).roots v.arithFrob := by
  filter_upwards [FPlace.tendsto_p.eventually (eventually_cofinite_ne ℓ),
    p.unram, FPlace.eventually_inertia_le ht] with v hne hV hτ
  have hw : v.inertia ≤ W.ρ.ker := by rwa [← W.ker_dual, e.ker_eq]
  have iso : (τ.dual.tprod V).Iso (W.tprod τ).dual :=
    ((Rho.tprod_comm ..).trans (e.symm.tprod (.refl _))).trans (tensor_dual ..)
  rw [twisted, (hL v).eq_frob hne.symm h τ ht,
    frobPoly_unramified _ _ _ ((le_inf hw hτ).trans (Rho.le_ker_tprod ..)),
    iso.roots_eq, Rho.roots_dual, ← Rho.roots_inv]
  rfl

lemma valid_factors
    (hL : ∀ v, Local A r d (standard K) v (L v))
    (τ : Rho (Galois K)) (ht : τ.Artin)
    (hev : ∀ᶠ v : FPlace K in cofinite, twisted L τ v = (τ.dual.tprod V).roots v.arithFrob) :
    Log.Valid FPlace.q (twisted L τ) (d/2) := by
  refine ⟨?_, fun v => ((hL v).mixed τ ht ⊤ fun _ => trivial).abs⟩
  let D (v : FPlace K) := (twisted L τ v).card
  let n := (τ.dual.tprod V).dim
  have : {v | D v = n} ∈ cofinite := hev.mono fun v hv => by
    change (twisted L τ v).card = _
    rw [hv, Rho.card_roots]
  obtain ⟨N,hN⟩ := (this.image D).exists_le
  refine ⟨max n N, fun v => ?_⟩
  by_cases h : D v = n
  · exact h.le.trans (le_max_left ..)
  · exact (hN _ ⟨v,h,rfl⟩).trans (le_max_right ..)

lemma global_of_twisted
    (hL : ∀ v, Local A r d (standard K) v (L v))
    (h : Realizes A r d ℓ W) (e : W.dual.Iso V)
    (p : IsPure (standard K) ℓ ⊥ d V) (ss : V.Semisimple)
    (pole : ∀ τ : Rho (Galois K), τ.Artin → Pole.Twisted (standard K) ℓ ⊥ (d/2) V τ) :
    Global L ℓ d W V := by
  have e' : V.dual.Iso W := e.symm.dual.trans W.dual_dual
  refine ⟨ss, ss.dual.congr e', p, eventual_factors hL h e p, ?_, ?_⟩
  · intro τ ht
    have ev := eventual_factors hL h e p τ ht
    have det := (pole τ ht).2 _ (valid_factors hL τ ht ev)
      (ev.mono fun _ hv => by rw [hv, Rho.sum_roots])
    have mn : Pole.mult ℓ (d/2) V τ = Pole.mult ℓ (d/2) V.ss τ := by
      simp only [Pole.mult, Transfer.untwist]
      rw [(Rho.Iso.refl τ).homDim_eq (ss.iso_ss.twist _)]
    rw [mn]
    exact det
  · intro τ ht α
    unfold Pole.mult Transfer.untwist
    split
    · rw [ht.semisimple.homDim_comm (ss.twist _), Rho.homDim_eq_invDim,
        Rho.dual_twist, ← Rho.twist_tprod]
      have he (χ : Galois K →* ℂ) :
          invMonoidHom.comp (invMonoidHom.comp χ) = χ := by ext; exact inv_inv _
      rw [he]
      exact ((e'.twist _).tprod (.refl τ)).invDim_eq
    · rfl

theorem theoremAt_of_twisted [Finite ι]
    (A : ι → Points K) (h : ∀ i, (A i).IsAV) (r : Recipe ι) (d : ℕ)
    (pole : ∀ (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (V τ : Rho (Galois K)),
      IsMixed (standard K) ℓ ⊥ (d/2) V → τ.Artin →
        Pole.Twisted (standard K) ℓ ⊥ (d/2) V τ) :
    TheoremAt (standard K) A r d := by
  constructor
  · exact Classical.axiomOfChoice (exists_local (fun i => (h i).av.toGS) r d)
  · intro L hL ℓ _ W V hW e
    obtain ⟨p,ss⟩ := Realizes.pure (fun i => (h i).av.toGS) hW e
    exact global_of_twisted hL hW e p ss fun τ => pole _ _ _ p.isMixed

open scoped Topology

theorem log_proof (q d : ℕ) (Λ : Multiset ℂ) (hq : 1 < q) (hw : Weights q d Λ) :
    HasLog q d Λ := by
  have Q : 1 < (q : ℝ) := by exact_mod_cast hq
  have Q0 : 0 < (q : ℝ) := by positivity
  induction Λ using Multiset.induction with
  | empty =>
    refine ⟨_, fun _ _ => analyticAt_const, ?_, tendsto_const_nhds⟩
    simp [Log.factor]
  | cons x Λ ih =>
    obtain ⟨_,m,hm,e⟩ := hw x (by simp)
    obtain ⟨f,hf,ef,tf⟩ := ih fun y hy => hw y (Multiset.mem_cons.mpr (.inr hy))
    let g (s : ℂ) := 1 - x * (q : ℂ)^(-s)
    have hg (s) (hs : (d:ℝ)/2 < s.re) : g s ∈ Complex.slitPlane := by
      left
      unfold g
      rw [Complex.sub_re, Complex.one_re, sub_pos]
      apply (Complex.re_le_norm _).trans_lt
      rw [norm_mul, show ‖x‖ = _ from e (RingHom.id _), Complex.norm_natCast_cpow_of_pos (by omega),
        Complex.neg_re, ← Real.rpow_add Q0]
      exact Real.rpow_lt_one_of_one_lt_of_neg Q (by linarith [Nat.cast_le (α:=ℝ) |>.mpr hm])
    refine ⟨fun s => f s - Complex.log (g s), ?_, ?_, ?_⟩
    · intro s hs
      exact (hf s hs).sub ((analyticAt_const.sub (analyticAt_const.mul
        (analyticAt_const.cpow analyticAt_id.neg (by left; simp; omega)))).clog (hg s hs))
    · intro s hs
      rw [Complex.exp_sub, ← ef s hs, Complex.exp_log (Complex.slitPlane_ne_zero (hg s hs))]
      simp [Log.factor, g, div_eq_mul_inv]
    · have a : Tendsto (fun s : ℂ => (q : ℂ)^(-s)) (comap Complex.re atTop) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simp_rw [Complex.norm_natCast_cpow_of_pos (show 0 < q by omega), Complex.neg_re]
        exact (tendsto_rpow_atBot_of_base_gt_one _ Q).comp
          (tendsto_neg_atTop_atBot.comp tendsto_comap)
      simpa [g] using tf.sub ((a.const_mul x).const_sub 1 |>.clog (by simp))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur
