module

public import OAI.NumberTheory.BSD.C03.Lit.Region
import OAI.NumberTheory.BSD.Base

/-! # Compactness of choices of finite places

Given a spot on each number field (all over one rational finite place but
not assumed to form a compatible system), one can find a world such that
each region containing this world contains some chosen spot.
-/

open OAI.NumberTheory.ShaFiniteness Filter OAI.NumberTheory.RankCircuits EC

namespace OAI.NumberTheory.BSD.Lit

variable {p : Nat.Primes}

public theorem exists_cp_limit {ι : Type*} (u : Ultrafilter ι) (e : ι → ℂ ≃+* Cp p) :
    ∃ w : ℂ ≃+* Cp p, ∀ (F : Amb) [NumberField F], ∀ᶠ i in (u : Filter ι),
      ∀ x : F, e i x = w x := by
  have stable (F : Amb) [NumberField F] :
      ∃ g : FinEmb F p, ∀ᶠ i in (u : Filter ι), ∀ x : F, e i x = g x := by
    simp only [← Ultrafilter.frequently_iff_eventually, ← frequently_exists]
    exact Frequently.of_forall fun i =>
      ⟨(e i).toRingHom.comp F.val.toRingHom, fun _ => rfl⟩
  have point (x : Kalg) : ∃ y, ∀ᶠ i in (u : Filter ι), e i x = y := by
    obtain ⟨F, _, hx⟩ := exists_numberField x.property
    obtain ⟨g, hg⟩ := stable F
    exact ⟨_, hg.mono fun i hi => hi ⟨_, hx⟩⟩
  choose f hf using point
  let g : Kalg →+* Cp p := {
    toFun := f
    map_zero' := by obtain ⟨_, h⟩ := (hf 0).exists; rw [← h]; exact map_zero _
    map_one' := by obtain ⟨_, h⟩ := (hf 1).exists; rw [← h]; exact map_one _
    map_add' x y := by
      obtain ⟨i, h, hx, hy⟩ := ((hf (x + y)).and ((hf x).and (hf y))).exists
      rw [← h, ← hx, ← hy]; exact map_add (e i) x.val y.val
    map_mul' x y := by
      obtain ⟨i, h, hx, hy⟩ := ((hf (x * y)).and ((hf x).and (hf y))).exists
      rw [← h, ← hx, ← hy]; exact map_mul (e i) x.val y.val
  }
  obtain ⟨w, hw⟩ := extend_pair_Cp alg.val.toRingHom g
  refine ⟨w, fun F _ => ?_⟩
  obtain ⟨k, hk⟩ := stable F
  filter_upwards [hk] with i hi x
  let a : Kalg := ⟨_, le_alg F x.property⟩
  obtain ⟨_, hj, ha⟩ := (hk.and (hf a)).exists
  exact (hi x).trans ((hj x).symm.trans (ha.trans (hw a).symm))

public theorem exists_cp_spot_limit
    (v : ∀ F : Amb, [NumberField F] → Spot F (some p)) :
    ∃ w : ℂ ≃+* Cp p, ∀ r : Region ⊤, World.fin w ∈ r →
      ∃ (F : Amb) (_ : NumberField F), (v F).region le_top ≤ r := by
  have lifts (F : Amb) [NumberField F] :
      ∃ e : ℂ ≃+* Cp p, ∀ x : F, ‖e x‖ = (v F).abs x := by
    let : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
    obtain ⟨e, he⟩ := extend_pair_Cp F.val.toRingHom ((v F).rep : FinEmb F p)
    refine ⟨e, fun x => ?_⟩
    conv_rhs => rw [← (v F).mk_rep, Spot.mk_abs]
    exact congrArg norm (he x)
  choose e he using lifts
  let ι := {F : Amb // NumberField F}
  let : Nonempty ι := ⟨⟨⊥, inferInstance⟩⟩
  let : IsDirectedOrder ι := ⟨by
    rintro ⟨F, hF⟩ ⟨K, hK⟩
    exact ⟨⟨F ⊔ K, inferInstance⟩, show F ≤ _ from le_sup_left, show K ≤ _ from le_sup_right⟩⟩
  obtain ⟨w, hw⟩ := exists_cp_limit (Ultrafilter.of (atTop (α := ι)))
    (fun i => @e i.val i.property)
  refine ⟨w, fun r h => ?_⟩
  obtain ⟨K, -, hK, hf⟩ := r.budget.over_nf
  obtain ⟨⟨F, hF⟩, hi, hKF⟩ := ((hw K).and
    ((eventually_ge_atTop (⟨K, hK⟩ : ι)).filter_mono (Ultrafilter.of_le _))).exists
  change K ≤ F at hKF
  refine ⟨F, hF, Region.le_iff.mpr (fun z hz => (hf ?_).trans h)⟩
  intro x
  let y : F := ⟨_, hKF x.property⟩
  exact (((v F).mem_region _ z).mp hz y).symm.trans
    ((he F y).symm.trans (congrArg norm (hi x)))

end OAI.NumberTheory.BSD.Lit
