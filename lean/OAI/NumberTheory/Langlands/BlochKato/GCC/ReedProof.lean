module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Enrichment.ReedAPI
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Fundamental
import OAI.LieTheory.Langlands.HWClosure
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.BlochKato.GCC.Reed.Rich
import OAI.NumberTheory.Langlands.BlochKato.GCC.Reed.Notes

/-! Closes enrichment from Fundamental. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Reed

open LieTheory.Langlands
open scoped Classical

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {G : Roof Γ}

private def back (g : G) : G.ker →ₜ* G.ker :=
  ⟨(MulAut.conjNormal g).symm.toMonoidHom, by
    rw [continuous_induced_rng]
    change Continuous (fun x : G.ker => g⁻¹ * x * g⁻¹⁻¹)
    fun_prop
  ⟩

private theorem multiplicity {H : Type} [Group H] [TopologicalSpace H]
    [IsCompactLie H] [ConnectedSpace H]
    {T : SubTor H} (hT : T.IsMax) (P : T.Chamber)
    {x : UDual H} {V : URep.Class H} (h : V.mult x = 1) {f : H → ℂ} (hf : ∀ g, V.char g = f g) :
    Once x f := by
  intro U hu
  have hu' : U.rep.Iso U.cl.toClass.out := by rw [URep.toClass_cl]; exact U.rep.out_cl.symm
  rw [FRep.Iso.homDim x.val.rep_iso hu']
  change U.cl.mult x = _
  rw [← h, ← Nat.cast_inj (R := ℤ), ← P.coeff_highest_add_rho hT,
    ← P.coeff_highest_add_rho hT]
  have e := (T.weights_eq_iff U.cl V).mpr fun t => by rw [URep.char_cl, hu, hf]
  simp only [SubTor.formalChar, e]

private theorem prepared [IsCompactLie G.ker] [ConnectedSpace G.ker]
    (r : Rich G) : Prepared G := by
  obtain ⟨S, hS⟩ := SubTor.exists_isMax G.ker
  obtain ⟨P⟩ := S.exists_chamber
  obtain ⟨D, d, e, act⟩ := r.plays
  let X : Score hS P D := ⟨exactLines hS P, r.clear hS P, e⟩
  let I := P.simple ⊕ D
  let R : Set I := Set.range Sum.inl
  let α : I → I → ℤ := Sum.elim X.root (fun _ => 0)
  refine ⟨I, inferInstance, ⟨{
    r := R
    wt := X.weight
    inj := X.inj_weight
    dom := fun v => by simpa only [R, I, Set.forall_mem_range] using X.dom_weight v
    cartan := ?_
    α := α
    independent := ?_
    second := ?_
    perm := ?_
    center := ?_
  }⟩⟩
  · intro J _ x y hy
    exact multiplicity hS P (X.cartan x y hy) (fun h => by
      rw [← URep.Class.charHom_apply, map_prod, Finset.prod_apply]
      rfl)
  · choose p hp using fun i : R => i.prop
    rw [show (fun i : R => α i.val) = X.root ∘ p from funext fun i => by rw [← hp i]; rfl]
    exact X.independent.comp _ (fun i j h => Subtype.ext (by rw [← hp i, ← hp j, h]))
  · rintro _ ⟨a, rfl⟩ x hx
    obtain ⟨y, ey, one⟩ := X.second a x (by simp [hx, basisWt])
    exact ⟨_, ey, multiplicity hS P one (fun h => by rw [URep.Class.char_mul]; rfl)⟩
  · intro g
    let M : G.ker ≃* G.ker := MulAut.conjNormal g
    obtain ⟨τ, hτ⟩ := act g
    obtain ⟨σ, hr, hw⟩ := X.perm (back g) M.symm.bijective τ (fun c d =>
      hτ c (linePull (back g) c) (fun x => by
        change c.toMul (M.symm (M x)) = _
        rw [M.symm_apply_apply]
        rfl) d)
    refine ⟨Equiv.sumCongr σ τ, fun i => ?_, ?_, fun x y h => hw x y fun u => ?_⟩
    · cases i <;> simp [R, I]
    · rintro _ ⟨a, rfl⟩
      exact hr a
    · exact (h _ _ (congrArg Subtype.val (M.apply_symm_apply u)).symm).symm
  · intro t ht
    exact X.center (phase t)
      (fun v w => by simp [phase, zpow_add, Finset.prod_mul_distrib])
      (fun a => ht (.inl a) ⟨_, rfl⟩)

end OAI.NumberTheory.Langlands.BlochKato.GCC.Reed

namespace OAI.NumberTheory.Langlands.BlochKato.GCC
open Reed
open scoped Classical

public theorem enrichment [Fundamental] : Enrichment where
  enrich G _ tilt X := by
    obtain ⟨v, iv, r, h⟩ := rich_window X tilt.line (by
      intro w _ T hT Q
      have := w.connected
      choose tune inv refl using fun a : Q.simple =>
        Fundamental.lift G.ker tilt.lift (pane w) w.surjective_k hT Q a.val a.prop
      exact ⟨⟨tune, inv, fun a b g x y e h => by
        simpa only [Subtype.val_inj] using refl a b.val b.prop g x y e h⟩⟩)
    have := v.connected
    exact ⟨v, inferInstance, prepared r, h⟩

end OAI.NumberTheory.Langlands.BlochKato.GCC
