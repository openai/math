module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Sky
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Claim
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Climate
import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Cert.Build
import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Dial.Choice
import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Tests

/-!
# From contact to spectral tests

See the components:

* Den: denominator construction and concert
* Op: operator phase
* Build: whole trial construction
* Limit: passage to spectral tests
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE


open MeasureTheory Filter Topology

theorem contact_claim {ι : Type} [Fintype ι] {Good : (A : Type) → [Ring A] → Prop}
    {μ : Measure (Mom ι)} (climate : Climate μ)
    (h : ∀ A [Ring A], Good A → Contact μ A) :
    TestClaim Good ι := by
  intro T B E wide finite K C certs
  let : Finite wide := finite
  apply HasTrials.tests (K := K)
  intro σ τ _ _ P Q w budget M hM

  -- η is small, in particular padding output boxes by Mη is acceptable.
  have tight : ∀ᶠ η in 𝓝[>] (0:ℝ), M*η ≤ 1 :=
    (((continuous_const.mul continuous_id).tendsto (0:ℝ)).mono_left
      nhdsWithin_le_nhds).eventually (ge_mem_nhds (by simp))
  obtain ⟨η,htight,⟨δ,ζ,base⟩,q,hw,hq⟩ := (tight.and ((Dial.base B wide K C).and
    (padded Q (fun i => (w i).weight) K M hM budget))).exists

  -- Slice inputs according to δ.
  obtain ⟨κ,inst,t,ht,hb⟩ := tranches_exist hq (half_pos base.tol)
  have hd : δ ≤ 1 := by linarith only [base.small,base.unit]
  obtain ⟨r,hr,lay⟩ := t.layout base.tol hd ht

  -- Fix aspect e. Use input and output box masses at this aspect.
  obtain ⟨e,he,surplus⟩ := climate.choose hb hr
  obtain ⟨H,temp⟩ := climate.side e

  -- At sufficiently large L, tune and run.
  obtain ⟨W,hW,hW'⟩ := raise_pos (fun i => ((w i).weight : ℝ))
  obtain ⟨L₀,ok⟩ := eventually_atTop.mp
    (base.choose e H (∑ i, μ.real (block e (walls (q i))).inside) (M+1+W)
      (sub_pos.mpr surplus))
  obtain ⟨L,N,hL,hN,A,Atom,ring,fin,good,c,works⟩ := certs δ base.tol L₀
  obtain ⟨p,rfl,rfl,tune,gain,cost⟩ := ok L hL N hN
  obtain ⟨layout⟩ := lay p.e he N tune.N_pos
  have cheap (x : ℝ) (hx : x ≤ M+1+W) : x*p.β L < p.d :=
    (mul_le_mul_of_nonneg_right hx tune.β_pos.le).trans_lt gain
  exact c.build climate (h A good) layout tune htight
    (cheap _ (by linarith)).le (fun i => cheap _ (by linarith [hW' i]))
    hw temp cost works

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE
