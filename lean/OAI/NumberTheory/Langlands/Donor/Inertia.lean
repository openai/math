module

public import OAI.NumberTheory.Langlands.Donor.Cyclo

/-! Time-zero stabilizer at a donor. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Donor

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  (d : Donor K)

def inertia : Subgroup K :=
  d.ω.stab.comap (MonoidHom.inr _ _)

lemma inertia_le : d.inertia ≤ d.good :=
  fun _ h => d.mem_good h

lemma exists_inertia (hc : IsClosed (d.ω.stab : Set (TimeGroup K)))
    {g : K} (hg : g ∈ d.good) :
    ∃ h ∈ d.inertia, d.chi h = d.chi g := by
  let H := (d.inertia.map d.chi.toMonoidHom).comap d.chi.toMonoidHom
  have : H.Normal := by unfold H; infer_instance
  have h : d.good ≤ H := by
    refine d.good_le ?_ (fun x hx => ⟨x,hx,rfl⟩)
    have hk : IsClosed (d.inertia : Set K) :=
      hc.preimage (continuous_const.prodMk continuous_id)
    exact (hk.isCompact.image d.chi.continuous).isClosed.preimage d.chi.continuous
  exact h hg

end OAI.NumberTheory.Langlands.Donor
