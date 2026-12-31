module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Near
public import OAI.NumberTheory.Langlands.BlochKato.TP.CapOp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Matches

/-!
# Interlacing

If an operator has an inverse after paying more at a pin, it
interlaces with completion there.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op

open DC Function

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F G : Fabric R D} {K : Set D} {a b c d t r s : D} {e : ℝ →+o D}

theorem Matches.onCap {f : F.Op G K r} {g : F.Op G K s} (m : f.Matches g)
    (S) (i : a + r ≤ b) (j : a + s ≤ b) :
    f.capMap S i = g.capMap S j := by
  have h := congrArg (fun h => h.capMap S (add_sub_cancel a b).le)
    (m (le_sub_iff_add_le'.mpr i) (le_sub_iff_add_le'.mpr j))
  simpa only [capMap_pay] using h

private theorem lace_comp {f : F.Op G K r} {g : G.Op F K s}
    (m : (g.comp f).Matches (Op.id F K))
    (i : a + r ≤ b) (j : b + s ≤ c) (x : F.NearPin e K (c - a)) :
    Lace ((g.map j).comp (f.map i))
      ((g.capMap [e] j).comp (f.capMap [e] i))
      (F.slotCap [e] K _) (F.slotCap [e] K _) := by
  have h := sub_nonneg.mp x.monic.nonneg
  have h' := (add_zero a).le.trans h
  rw [← comp_map, ← capMap_comp, m.map _ h', m.onCap _ _ h', capMap_id]
  exact x.lace h

theorem lace (f : F.Op G K r) (g : G.Op F K s)
    (gf : (g.comp f).Matches (Op.id F K))
    (fg : (f.comp g).Matches (Op.id G K))
    (h : d + r ≤ t) (x : F.NearPin e K (t + s - d)) (y : G.NearPin e K (t + s - d)) :
    Lace (f.map h) (f.capMap [e] h) (F.slotCap [e] K _) (G.slotCap [e] K _) := by
  have close := lace_comp gf h le_rfl x
  refine ⟨?_, ?_, fun z => (f.capMap_slot _ _ z).symm, ?_, ?_⟩
  · intro a b j
    apply close.top
    rw [Hom.comp_f, LinearMap.comp_apply, LinearMap.comp_apply, j]
  · intro a b j
    apply close.bot
    rw [Hom.comp_f, LinearMap.comp_apply, LinearMap.comp_apply, j]
  · intro z u p
    obtain ⟨v, hv⟩ := close.lift (y := (g.map le_rfl).f z) (x' := u) (by
      rw [← capMap_slot, p]; rfl)
    have r' : t + s + r ≤ t + s + (t - d) := add_le_add le_rfl (le_sub_iff_add_le'.mpr h)
    have e' : t + s + (t - d) - t = t + s - d := by abel
    have q := lace_comp (e := e) fg (le_refl (t + s)) r' (e'.symm ▸ y)
    dsimp only [Hom.comp_f, LinearMap.comp_apply] at hv
    refine ⟨v, q.top ?_⟩
    rw [Hom.comp_f, LinearMap.comp_apply, LinearMap.comp_apply, hv]
  · intro z
    have e' : t - (d - s) = t + s - d := by abel
    obtain ⟨u, v, hv⟩ := (lace_comp (e := e) fg (sub_add_cancel d s).le h (e'.symm ▸ y)).fill z
    dsimp only [Hom.comp_f, LinearMap.comp_apply] at hv
    exact ⟨u, _, hv⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op
