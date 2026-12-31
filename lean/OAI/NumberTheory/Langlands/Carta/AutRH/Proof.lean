module

public import OAI.NumberTheory.Langlands.Carta.AutRHStatement
public import OAI.NumberTheory.Langlands.Carta.Dictionary
public import OAI.NumberTheory.Langlands.ProductAPI
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Ramanujan
import OAI.NumberTheory.Langlands.LFunctionContinuation
import OAI.NumberTheory.Langlands.HilbRepCentral
import OAI.NumberTheory.Langlands.RankOne
import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsBasic

/-! Proof of AutRH from the P6 results. -/

namespace OAI.NumberTheory.Langlands.Carta.AutRH

open Extensions

open _root_.MeasureTheory _root_.Topology

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]
variable {n m : ℕ}

/-! ### Passing to incomplete L-functions -/

private theorem order (f : MerUnits) (s : ℂ) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g s ∧ g s ≠ 0 ∧
      ∀ᶠ z in 𝓝 s, f z = (z - s) ^ f.ord s * g z := by
  obtain ⟨g, ha, hn, eq⟩ :=
    (meromorphicOrderAt_eq_int_iff (f.meromorphic s)).mp (f.meromorphicOrderAt_eq s)
  have hg : MeromorphicNFAt (fun z => (z - s) ^ f.ord s * g z) s :=
    Or.inr ⟨_, g, ha, hn, .of_forall fun _ => rfl⟩
  exact ⟨g, ha, hn, ((f.nf s).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hg).mp eq⟩

private theorem incomplete (D : EulerData F) (hc : D.HasContinuation) (ht : D.Tempered)
    (zeros : ∀ s, 0 < D.completedCentered.ord s → s.re = 1/2)
    (poles : ∀ s : ℂ, 0 < s.re → D.completedCentered.ord s < 0 →
      s.re = 1 ∧ D.completedCentered.ord s = -1)
    {S : Finset (FinPlace F)} {α : FinPlace F → Multiset ℂ}
    (ha : ∀ v ∉ S, D.roots v = α v) : IncompleteRH S α := by
  let E := D.omit S
  have c : E.HasContinuation := hc.omit S
  have g : E.HasGrowth 0 := ht.growth.omit S
  have ord {s : ℂ} (hs : 0 < s.re) : E.L.ord s = D.completedCentered.ord s := by
    rw [D.ord_completedCentered, ht.ord_completed hs]
    exact hc.ord_L_omit S ht.growth hs
  refine ⟨E.L, E.L.ord, ?_, order E.L, ?_, ?_⟩
  · intro s hs den
    have hs' : 0 + 1 < s.re := by simpa only [zero_add] using hs
    have eq (v) (h : v ∉ S) : (den v)⁻¹ = E.localFinite v s := by
      change _ = (D.omit S).localFinite v s
      rw [EulerData.localFinite_apply, EulerData.roots_omit, ite_eq_right h, ha v h]
    refine ⟨?_, c.L_ne_zero g hs', ?_⟩
    · intro v hv h
      apply g.localFinite_ne_zero v (zero_lt_one.trans hs)
      rw [← eq v hv, h, inv_zero]
    · have sub : Function.mulSupport (fun v => E.localFinite v s) ⊆ {v | v ∉ S} := by
        intro v hn hv
        apply hn
        change (D.omit S).localFinite v s = 1
        rw [EulerData.localFinite_apply, EulerData.roots_omit, ite_eq_left hv]
        simp
      exact ((hasProd_subtype_iff_of_mulSupport_subset sub).mpr (c.hasProd g hs')).congr_fun
        fun v => eq v.val v.property
  · intro s hs
    rw [ord hs]
    exact zeros s
  · intro s hs
    rw [ord hs]
    exact poles s hs

private theorem pole {P : UCusp F n} {Q : UCusp F m} (h : RS.PoleLaw P Q)
    (s : ℂ) (hs : 0 < s.re) (neg : (P.pair Q).completedCentered.ord s < 0) :
    s.re = 1 ∧ (P.pair Q).completedCentered.ord s = -1 := by
  by_cases he : ∃ c, RS.Exceptional P Q c
  · obtain ⟨c, hc⟩ := he
    have hp := h.exceptional c hc s
    dsimp only at hp
    split at hp
    · next h =>
        refine ⟨?_, hp⟩
        rcases h with rfl | rfl
        · simp at hs
        · simp
    · exact (neg.not_ge hp).elim
  · exact (neg.not_ge (h.regular he s)).elim

/-! ### Transferring the almost L² conclusion -/

private theorem transfer (v : Place F) (σ : Local n v) (τ : HilbDual (MGL n v.Comp))
    (iso : σ.IsIso τ.rep) (h : ShellEstimate v τ.rep) : AlmostL2 v σ := by
  obtain ⟨e, he⟩ := iso
  refine ⟨inferInstance, ⟨Measure.haar, inferInstance⟩, ?_, ?_⟩
  · intro z
    refine ⟨τ.central z, τ.central_unitary z, fun x => e.injective ?_⟩
    rw [he, τ.ρ_scalar, e.map_smul]
  · obtain ⟨z, hz, D, hd, hi⟩ := h
    refine ⟨z, hz, e ⁻¹' D, hd.preimage e.toHomeomorph.isOpenMap, ?_⟩
    intro x hx y hy p hp μ hμ
    have eq (g) : inner ℂ x (σ.ρ g y) = inner ℂ (e x) (τ.rep.ρ g (e y)) := by
      rw [← he, e.inner_map_map]
    simp_rw [eq]
    exact hi (e x) hx (e y) hy p hp μ

/-! ### Standard case via pairing with the trivial cusp -/

private theorem trivial_data (d : Dictionary F 1) (S : Finset (FinPlace F)) :
    ∃ π, (atlas F 1).Cusp π ∧ (atlas F 1).SatakeAway π S (fun _ => {1}) := by
  let π : Global F 1 := HilbRep.trivial _
  have hc : (atlas F 1).Cusp π := by
    refine (d.cusp π).mpr ⟨UCusp.trivial F, ?_⟩
    exact HilbRep.isIso_rep_mkDual HilbRep.trivial_unitary HilbRep.trivial_irred
  refine ⟨π, hc, fun v _ => ?_⟩
  let σ : Local 1 v.toPlace := HilbRep.trivial _
  have hs : (atlas F 1).Component π v σ :=
    ⟨HilbRep.trivial_unitary, HilbRep.trivial_irred, .id, fun _ _ => rfl⟩
  have fx : (atlas F 1).Fixed v σ (1 : ℂ) := fun _ _ => rfl
  obtain ⟨r, norm, he, hr⟩ := (d.charter.regular π hc).eigen v σ hs ⟨_, one_ne_zero, fx⟩
  have h := (he r).mpr rfl
  obtain ⟨z, rfl⟩ := Multiset.card_eq_one.mp h.card
  -- z is both on the unit circle and a count (eigenvalue on trivial), so z = 1.
  have hz := norm z (Multiset.mem_singleton_self z)
  have eq := h.eigen 1 le_rfl _ fx
  change (∑ _ : Satake.Cell 1 v.Comp 1, (1 : ℂ)) =
    (_ * ({z} : Multiset ℂ).esymm 1) * 1 at eq
  have val : (Fintype.card (Satake.Cell 1 v.Comp 1) : ℂ) = z := by
    simpa [Multiset.esymm, Multiset.powersetCard_one] using eq
  have h1 : z = 1 := by
    rw [← val, Complex.norm_natCast] at hz
    rw [← val]
    exact_mod_cast hz
  exact (hr _).mpr (by rw [h1])

/-! ### Putting it together -/

private theorem joint {A : Atlas F n} {B : Atlas F m} {π τ}
    (hp : A.Regular π) (hq : B.Regular τ) :
    ∃ S α β, A.SatakeAway π S α ∧ B.SatakeAway τ S β := by
  classical
  have h := Filter.eventually_cofinite.mp (hp.cofinite.and hq.cofinite)
  have both (v) (hv : v ∉ h.toFinset) : ∃ a b, A.SatakeMatch π v a ∧ B.SatakeMatch τ v b := by
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred, not_not] at hv
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hv
    exact ⟨a, b, ha, hb⟩
  choose! α β hα hβ using both
  exact ⟨_, α, β, hα, hβ⟩

public theorem of_inputs
    (d : ∀ n, [NeZero n] → Dictionary F n)
    (cusps : ∀ n, [NeZero n] → Nonempty (UCusp F n))
    (ram : _root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Ramanujan F ⊤)
    (estimate : ∀ n (v : Place F) (τ : HilbDual (MGL n v.Comp)),
      τ.Tempered → ShellEstimate v τ.rep)
    (rs : RS.ProductTheorem F)
    (rh : ∀ {n m : ℕ} [NeZero n] [NeZero m] (P : UCusp F n) (Q : UCusp F m),
      ∀ s, 0 < (P.pair Q).completedCentered.ord s → s.re = 1/2) :
    AutRH (atlas F) := by
  have pairRH {n m : ℕ} [NeZero n] [NeZero m] {π τ S α β}
      (hp : (atlas F n).Cusp π) (hq : (atlas F m).Cusp τ)
      (ha : (atlas F n).SatakeAway π S α) (hb : (atlas F m).SatakeAway τ S β) :
      IncompleteRH S (fun v => (α v).tensor (β v)) := by
    obtain ⟨P, i⟩ := ((d n).cusp π).mp hp
    obtain ⟨Q, j⟩ := ((d m).cusp τ).mp hq
    have := rs.main
    have law := (rs.product P Q).pair
    refine incomplete _ (RS.Theorem.completion P Q).continuation law.tempered (rh P Q)
      (pole (RS.Theorem.poles P Q)) ?_
    intro v hv
    obtain ⟨sp, ea⟩ := ((d n).satake P i v _).mp (ha v hv)
    obtain ⟨sq, eb⟩ := ((d m).satake Q j v _).mp (hb v hv)
    rw [ea, eb]
    exact law.roots v sp sq
  refine ⟨fun n _ => (d n).charter, ?_, ?_, ?_, ?_, pairRH⟩
  · intro n _
    obtain ⟨P⟩ := cusps n
    exact ⟨P.rep, ((d n).cusp _).mpr ⟨P, .refl _⟩⟩
  · intro n m _ _ π τ hp hq
    exact joint ((d n).charter.regular π hp) ((d m).charter.regular τ hq)
  · intro n _ π v σ hp hs
    obtain ⟨P, i⟩ := ((d n).cusp π).mp hp
    exact transfer v σ (P.loc v) (((d n).component P i v σ).mp hs)
      (estimate n v _ (ram n le_top P v))
  · intro n _ π S α hp ha
    obtain ⟨τ, hq, hb⟩ := trivial_data (d 1) S
    simpa [Multiset.tensor_singleton] using pairRH hp hq ha hb

end OAI.NumberTheory.Langlands.Carta.AutRH
