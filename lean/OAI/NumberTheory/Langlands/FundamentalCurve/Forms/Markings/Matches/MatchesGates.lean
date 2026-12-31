module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Markings
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Chart

/-! # Clock gates defining the numbered loci -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Markings
open CategoryTheory PrimeSpectrum Sites

variable {k : Type} [Field k] {D : Display k} {M : Markings D}
variable {X Y : D.Test}

/-- Gates whose vanishing loci on this test are exactly the numbered ones. -/
def Matches (M : Markings D) (X : D.Test) (r : ℕ → X.base.unop) : Prop :=
  ∀ i, basicOpen (r i) = (M i).on X

variable {r r' : ℕ → X.base.unop}

theorem Matches.map (h : Matches M X r) (f : Y ⟶ X) :
    Matches M Y (fun i => (baseMap f).unop (r i)) := by
  intro i
  rw [← (M i).map f, ← h]
  exact (preimage_basicOpen ..).symm

theorem Matches.dvd_pow (h : Matches M X r) (h' : Matches M X r') (i) :
    ∃ n : ℕ, 0 < n ∧ r i ∣ r' i ^ n := by
  obtain ⟨n,hn⟩ := (basicOpen_le_basicOpen_iff _ _).mp
    (show basicOpen (r' i) ≤ basicOpen (r i) by rw [h',h])
  exact ⟨n+1, by omega, (Ideal.mem_span_singleton.mp hn).trans
    (pow_dvd_pow _ (Nat.le_succ _))⟩

theorem Matches.approved [HaveComponent k]
    {c : Clock X.base.unop} (h : Matches M X c.r)
    (reach : ∀ Y, Nonempty (Y ⟶ X))
    (hd : Descends (Component.presheaf D) (X := X) c.component) :
    c.component ∈ M.approvals.approved X := by
  obtain ⟨x,hx⟩ := hd
  refine ⟨⟨gsec x, fun f => rsec_gsec x f, ?_⟩, hx⟩
  intro Y
  obtain ⟨f⟩ := reach Y
  rw [← rsec_gsec x f, hx]
  change M.Compatible Y (c.component.map (baseMap f).unop)
  rw [Clock.map_component, clock_compatible]
  exact fun i => (h.map f i).le

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Markings
