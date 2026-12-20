module
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Camp
public import OAI.NumberTheory.BSD.RADCOM.C02.Flight.Service
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Fixed
import all OAI.NumberTheory.HeckeWeil.T.Restrict
import OAI.NumberTheory.HeckeWeil.T.Core.Shift

/-!
# Preparation for the arithmetic camp

Produce a pricing venue with a common reference price on rational
tensors. Uses convergence for ordinary quotes by TPM and transfers
via scored-quote continuity (`Stamp.ColdTransfer`).
-/

noncomputable section

open OAI.NumberTheory.RankCircuits Filter Topology
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.BSD.RADCOM

open NumberField InfinitePlace in
public lemma CT.FieldOK.imaginary {F : NF} (hF : Tape.FieldOK F) : IsTotallyComplex F where
  isComplex _ := by
    refine not_isReal_iff_isComplex.mp (fun h => ?_)
    obtain ⟨i,hi⟩ := hF.imag
    have := sq_nonneg (embedding_of_isReal h i)
    rw [← map_pow, hi, map_neg, map_one] at this
    norm_num at this

namespace CT

open Fan OAI.NumberTheory.HeckeWeil.T TPM

private lemma exists_j : Nonempty (Site →ₗᵢ[ℝ] Base) := by
  have h : Module.finrank ℝ Site = 3 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × Plane)).finrank_eq]
    simp [Plane, Module.finrank_prod]
  let i : E →ₗᵢ[ℝ] Base := {
    toFun := fun x => .toLp 2 (0,x)
    map_add' := by intros; apply (WithLp.linearEquiv 2 ℝ _).injective; apply Prod.ext <;> simp
    map_smul' := by intros; apply (WithLp.linearEquiv 2 ℝ _).injective; apply Prod.ext <;> simp
    norm_map' _ := WithLp.norm_toLp_snd ..
  }
  exact ⟨i.comp (((stdOrthonormalBasis ℝ Site).reindex (finCongr h)).repr.toLinearIsometry)⟩

variable {F : NF} {M : Tape.WeightPlan} {A : Finset Nat.Primes}
variable {D : Deck E}

private lemma exists_kern (B : Board D F) (j : Site →ₗᵢ[ℝ] Base) :
    ∃ kern : Price Site (Tariff.cold ℚ),
      ∀ {X : Type} [Finite X] (L : OAI.NumberTheory.Transcendence.Tensor.Layout Site X) (T : X → ℚ)
        {d : ℝ}, 0 < d →
        B.cost (L.map (fun x => D.a.site (j (d • x)))) (fun x => T x) = d * kern.real L T := by
  obtain ⟨p⟩ := (B.μ .cold 1).nonempty
  refine ⟨(p.base.pull j.isometry).restrict (Rat.castHom ℂ), ?_⟩
  intro X _ L T d hd
  have e : (fun x => D.a.site (j (d • x))) =
      (d • ·) ∘ D.a.site ∘ ⇑j := by
    funext x
    rw [map_smul, D.a.site_smul hd.le]; rfl
  rw [e, OAI.NumberTheory.Transcendence.Tensor.Layout.map_comp,
    Primer.cost, B.hom _ _ hd, OAI.NumberTheory.Transcendence.Tensor.Layout.map_comp]
  congr 1
  have et : B.σ₀ ∘ (fun x => T x) = (Rat.castHom ℂ) ∘ T :=
    funext fun _ => map_ratCast _ _
  rw [et]
  exact (p.cold rfl _ _).symm.trans (p.rest _ _)

private lemma Camp.common [Stamp.ColdTransfer] (c : Camp F M A) (j : Site →ₗᵢ[ℝ] Base)
    (hc : ∀ {X : Type} [Finite X] (L : OAI.NumberTheory.Transcendence.Tensor.Layout Site X) (T : X → ℚ)
      {d : ℝ}, 0 < d →
      c.board.cost (L.map (fun x => c.deck.a.site (j (d • x)))) (fun x => T x) =
        d * c.kern.real L T)
    {τ : Type} (D : Stamp.Decor τ) : (c.venue D).Common := by
  intro i v w
  apply Stamp.ColdTransfer.common
  intro X _ L T r hr
  apply c.eventually_spec_of_all
  refine Eventually.of_forall fun n s => ?_
  let d := roomUnit M i n
  have hd : 0 < d := roomUnit_pos M i n
  have h : Tendsto (fun p => (c.price i v n p).real L (fun x => T x)) s.f
      (𝓝 (c.kern.real L T)) := by
    have t := (s.tendsto_cost (L.map (fun x => c.deck.a.site (j (d • x)))) (fun x => T x)).div_const d
    rw [hc _ T hd, mul_div_cancel_left₀ _ hd.ne'] at t
    refine t.congr fun p => ?_
    refine (div_eq_iff hd.ne').mpr (Eq.trans ?_ ((c.landing i v n p).rests j j.isometry L (fun x => T x)).symm)
    exact congrArg (p.2.price.real _) (funext fun _ => map_ratCast _ _)
  filter_upwards [h.eventually (eventually_mem_set.mpr hr)] with p hp
  exact Eventually.of_forall fun _ => hp

public theorem Camp.nonempty_common (tpm : TPM.Theorem) (land : LandingTheorem)
    [Stamp.ColdTransfer] {F : NF} (hF : Tape.FieldOK F) (M : Tape.WeightPlan)
    (A : Finset Nat.Primes) :
    ∃ c : Camp F M A, ∀ {τ : Type} (D : Stamp.Decor τ), (c.venue D).Common := by
  have := CT.FieldOK.imaginary hF
  obtain ⟨D, h⟩ := tpm.1 E
  obtain ⟨B⟩ := h F
  obtain ⟨t⟩ := tpm.2 B ut ut_le
  obtain ⟨j⟩ := exists_j
  obtain ⟨kern,hk⟩ := exists_kern B j
  choose price hp using fun (i : ℕ) (v : Tape.Local F A) (n : ℕ)
    (p : B.Packet (.fin v.val)) => land (by simp [E]) p.2 (roomUnit_pos M i n)
  let c : Camp F M A := ⟨D,B,t,kern,price,hp⟩
  exact ⟨c, c.common j hk⟩

end CT
end OAI.NumberTheory.BSD.RADCOM
