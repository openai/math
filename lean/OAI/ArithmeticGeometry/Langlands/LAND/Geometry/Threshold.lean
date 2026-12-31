module

public import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Room
import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Scene.Extract
import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Lens.Rigid

/-!
# Uniform reservoir thresholds
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.LAND.Geometry

open Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : Bar E}

theorem Room.err_nonneg (R : Room b) : 0 ≤ R.e := by
  have h := R.bound 1 1
  simpa [profileOf,hist,energy_diagonal] using h

private theorem gather (p : Room b → ℝ → Prop)
    (h : ∀ m δ, 0 < δ → ∃ R : Room b, m ≤ R.pal ∧ R.e ≤ δ ∧ p R δ) :
    ∃ (S : Scene b) (δ : S.κ → ℝ), Tendsto δ S.u (𝓝 0) ∧ ∀ k, p (S.r k) (δ k) := by
  classical
  choose R hp he H using (fun k : Multiset E × ℕ => h k.1 _ (fleck_pos k.2))
  let u : Ultrafilter (Multiset E × ℕ) := Ultrafilter.of (atTop ×ˢ atTop)
  have hu : (u : Filter (Multiset E × ℕ)) ≤ atTop ×ˢ atTop := Ultrafilter.of_le (atTop ×ˢ atTop : Filter (Multiset E × ℕ))
  have hfst : Tendsto Prod.fst (u : Filter (Multiset E × ℕ)) atTop := tendsto_fst.mono_left hu
  have hsnd : Tendsto Prod.snd (u : Filter (Multiset E × ℕ)) atTop := tendsto_snd.mono_left hu
  have hδ := fleck_zero.comp hsnd
  exact ⟨{
    κ := Multiset E × ℕ
    u := u
    r := R
    ci := ⟨_,hsnd⟩
    pal := tendsto_atTop_mono hp hfst
    err := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ
      (fun k => (R k).err_nonneg) he
  }, _, hδ, H⟩

theorem getLens (h : ∀ m δ, 0 < δ → ∃ R : Room b, m ≤ R.pal ∧ R.e ≤ δ) :
    Nonempty (Lens b.f) := by
  obtain ⟨S,_⟩ := gather (fun (_ : Room b) _ => True) (by simpa using h)
  exact ⟨S.extract.choose⟩

theorem threshold (b : Bar E) (m : Profile E) {ε : ℝ} (hε : 0 < ε) :
    ∃ p, ∃ δ > 0, ∀ R : Room b, p ≤ R.pal → R.e ≤ δ →
      ∀ σ τ, R.Shows m σ τ δ → |R.d σ τ ^ 2 - mass b.f m| < ε := by
  by_contra! h
  obtain ⟨S,δ,hδ,H⟩ := gather (fun (R : Room b) δ =>
    ∃ σ τ, R.Shows m σ τ δ ∧ ε ≤ |R.d σ τ ^ 2 - mass b.f m|) h
  choose σ τ hστ he using H
  obtain ⟨l,hl⟩ := S.extract
  have lim := (hl (show S.Runs m σ τ from ⟨δ,hδ,.of_forall hστ⟩)).pow 2
  rw [l.rigid] at lim
  obtain ⟨k,hk⟩ := (Metric.tendsto_nhds.mp lim _ hε).exists
  exact (he k).not_gt hk

theorem thresholds (b : Bar E) {α : Type} [Finite α] (m : α → Profile E) {ε : ℝ} (hε : 0 < ε) :
    ∃ p, ∃ δ > 0, ∀ R : Room b, p ≤ R.pal → R.e ≤ δ →
      ∀ i σ τ, R.Shows (m i) σ τ δ → |R.d σ τ ^ 2 - mass b.f (m i)| < ε := by
  classical
  choose p δ hδ H using (fun i => threshold b (m i) hε)
  have he : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ i, e ≤ δ i := by
    exact eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (hδ i))
  obtain ⟨e,he',he⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and he).exists
  obtain ⟨q,hq⟩ := (eventually_all.mpr fun i => eventually_ge_atTop (p i)).exists
  refine ⟨q,e,he', fun R hp hr i σ τ h => H i R ((hq i).trans hp) (hr.trans (he i)) σ τ ?_⟩
  obtain ⟨t,ht,h⟩ := h
  exact ⟨t,ht.trans (he i),h⟩

end OAI.ArithmeticGeometry.Langlands.LAND.Geometry
