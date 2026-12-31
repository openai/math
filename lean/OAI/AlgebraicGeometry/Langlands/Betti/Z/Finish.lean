module

public import OAI.AlgebraicGeometry.Langlands.Betti.Z.Dia
public import OAI.AlgebraicGeometry.Langlands.Betti.Z.Measure

/-! # Diagonal seals: the two applications -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Z
open EtaleTheory HTheory CategoryTheory NumberTheory.Langlands.AG Space

variable {T B : HTheory ℂ ℂ}
variable {f : Map T B} {F : T.Filtration} {G : B.Filtration}

/-- De Rham laws with slices. -/
structure TicketPlus (F : T.Filtration) : Prop extends T.DRLaws F where
  good {X : Over (spec ℂ)} {d} (S : Square X d) (hd : 0 < d) :
    ∃ ρ : Resolution d S.diag, ProperSquare S ρ ∧ T.Excises ρ ∧ T.Reflects F ρ.π

def Resolutions : Prop :=
  ∀ ⦃X : Over (spec ℂ)⦄ ⦃d⦄ (S : Square X d), 0 < d →
    ∃ ρ : Resolution d S.diag, ProperSquare S ρ

lemma TicketPlus.resolutions (h : TicketPlus F) : Resolutions :=
  fun _ _ S hd => (h.good S hd).imp fun _ e => e.1

variable (g : Scope) (s : Sink B) (hf : Natural f)
include s hf

lemma Ticket.closed (h : Ticket T) (hc : Sharp (via f)) (res : Resolutions) : Closed f := by
  intro X d S
  rcases d.eq_zero_or_pos with rfl | hd
  · exact ⟨_, sealed_zero h.basic hf s S⟩
  obtain ⟨ρ, hs⟩ := res S hd
  have r : T.Residue ρ := ⟨h.excises S hd ρ, hd, ρ.basis h.basic h.bundles hd⟩
  exact ⟨_, sealed_residue h.basic r hs hf hc s⟩

include g in
lemma Ticket.comparison (h : Ticket T) (res : Resolutions)
    {c : Classes B} (hc : Sharp c) (m : Measure c)
    (hne : f m.sp 2 ≠ 0) :
    ScaleComparison c f := by
  obtain ⟨t, ht, e⟩ := m.matches g h.basic h.bundles hf hne
  exact ⟨(h.closed s hf (hc.matches ht e) res).bijective h.basic hf s g.toForms,
    t, ht, e⟩

lemma TicketPlus.layered (h : TicketPlus F) (hc : Sharp (via f)) : Layered f F := by
  intro X d S
  rcases d.eq_zero_or_pos with rfl | hd
  · exact ⟨_, sealed_zero h.basic hf s S, by rw [h.filtered.zero S.spY]; trivial⟩
  obtain ⟨ρ, hs, he, hr⟩ := h.good S hd
  have r : T.Residue ρ := ⟨he, hd, ρ.basis h.basic h.bundles hd⟩
  exact ⟨_, sealed_residue h.basic r hs hf hc s, h.toDRLaws.filtered_z r hr⟩

include g

theorem output (h : TicketPlus F) (hc : Sharp (normalized f))
    (t : Thin B G) (hp : Preserves f F G) : Output f F G := by
  have ne : -Complex.I ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  have a := h.layered s hf (hc.matches ne fun _ _ _ => rfl)
  have b := a.closed.bijective h.basic hf s g.toForms
  have m := g.measure h.basic h.bundles s hf b _ ne
  exact {
    bijective := b
    strict := a.strict hf g.toForms h.filtered hp t
    duality := a.duality h.basic hf s g.toForms h.filtered hp t
    sharp := hc
    measure := m
    etale := fun hE _ hn => hE.comparison g s hn h.resolutions hc m }

end OAI.AlgebraicGeometry.Langlands.Betti.Z
