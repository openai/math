module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy.Shield
public import OAI.NumberTheory.Langlands.BUP.UltraAPI
import OAI.NumberTheory.Langlands.BUP.Matches.BandUltra
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy.Lens.Laws

/-! Shield inequality is closed under the observed bounded ultraproduct limit. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy

open CategoryTheory DG Filter Topology

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
  {K : BUP U C} {P : BUP.Prices C} [BUP.Law] [U.CI]
  (m : K.MatchesNow P)
  {vi : ∀ i, (C i).Obj → ℝ}
  {v : K.cat.Obj → ℝ} (hv : IsCharge (C := K.cat.triCat) v)
  (lim : ∀ X : K.pre.Obj, Tendsto (fun i => vi i (X.1 i)) U.f (𝓝 (v (K.ob X))))

local notation "Q" => K.nowPrice P m.priced

include hv lim

theorem shield {e : I → ℝ} {M α : ℝ} {X Z : K.pre.Obj} {f g : X ⟶ Z}
    (small : Tendsto e U.f (𝓝 0))
    (sh : ∀ᶠ i in U.f, Shield (P i) (vi i) M α (e i) ((K.eval i).h.map f) ((K.eval i).h.map g)) :
    Shield Q v M α 0 (K.q.h.map f) (K.q.h.map g) := by
  have row := sh.mono fun _ h => h.1
  have up : (Q).Capped v 1 := by
    refine ⟨hv, zero_le_one, fun A => ?_⟩
    obtain ⟨B, ⟨a⟩⟩ := m.valid.exists_rep A
    rw [← hv.iso a, ← (Q).mass_iso a]
    exact le_of_tendsto_of_tendsto (lim B).norm
      ((m.mass_limit (m.aligned_now B)).const_mul 1) (row.mono fun i h => h.bound _)
  refine ⟨up, fun ω => ?_⟩
  have obj (A : K.pre.Obj) :
      Tendsto (fun i => ω.bad (P i) (vi i) (A.1 i)) U.f (𝓝 (ω.bad Q v (K.ob A))) :=
    (m.mass_limit (m.aligned_now A)).add ((m.tendsto_bandHigh up row (fun _ _ => lim _)
      (m.aligned_now A) ω.a ω.b).const_mul _)
  let := m.valid.pre_stable
  have cone (h : X ⟶ Z) :
      Tendsto (fun i => ω.bad (P i) (vi i) ((C i).triCat.coneObj ((K.eval i).h.map h)))
        U.f (𝓝 (ω.bad Q v (K.cat.triCat.coneObj (K.q.h.map h)))) := by
    obtain ⟨A, _, t⟩ := K.pre.triCat.cone h
    rw [ω.bad_iso up (((K.cat.triCat.coneObj_tri _).choose_spec).cone_iso (K.q.exact t)).choose]
    refine (obj A).congr' (row.mono fun i hi => ?_)
    exact ω.bad_iso hi (((K.eval i).exact t).cone_iso
      ((C i).triCat.coneObj_tri _).choose_spec).choose
  rw [Lens.E, Lens.E, sub_sub_sub_cancel_right]
  refine le_of_tendsto_of_tendsto ((cone g).sub (cone f))
    ((small.const_mul 8).const_add _) (sh.mono fun i hi => ?_)
  have k := hi.2 ω
  rw [Lens.E, Lens.E, sub_sub_sub_cancel_right] at k
  exact k

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy
