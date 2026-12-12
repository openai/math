module

public import OAI.NumberTheory.EffectiveVojta.Transfer.PolynomialFamilies
public import OAI.NumberTheory.EffectiveVojta.Transfer.ParameterChoice

/-!
# Integral menus satisfy the full gain bound

The names and avoidances from external interpretation let us apply the transferred
effective estimate.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

open ManySortedModel

universe u

variable {C : Type u} {M : ManySortedModel C} [M.Basic] [M.NumberFieldTheory .rat] {H : M.R}

variable [AuxiliaryLaws M] [Rules M] [DetLaws M] [TowerLaws M] [FullLaws M]
  [Packing M .rat] [Packing M vec] [Packing M mat]

private theorem minor_integral (he : Estimate (T M))
    {I A : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype A]
    {h : Unlimited H} (P : Menu h I A) (hi : P.Integral)
    (g : M.Cost .rat)
    (hg : ∀ v, ∃ a, g v = M.logAbs (P.j a) v - full (P.y a) v) :
    Minor H (M.mean g) := by
  have : Nonempty A := ⟨P.base⟩
  let d := Fintype.card I
  let s := Fintype.card A
  let e : I ≃ Fin d := Fintype.equivFin I
  let e' : A ≃ Fin s := Fintype.equivFin A

  -- The generating chart; name the other coordinates.
  let x := P.y P.base
  have hx : jac P.D x ≠ 0 := P.jac_ne P.base
  obtain ⟨B, L, z, hB, hL, hz, hden, hnum⟩ :=
    named e h P.D x (fun p : A × I => P.y p.1 p.2)
      (fun _ => P.generates _ _) (fun _ => P.y_ne _ _)

  -- Choose a height bound and prepare the estimate parameters.
  obtain ⟨⟨a₀, i₀⟩, -, h0⟩ := Finset.exists_max_image _
    (fun p : A × I => M.height (P.y p.1 p.2)) Finset.univ_nonempty
  let H' := max H (M.height (P.y a₀ i₀))
  have hh' : H ≤ H' := le_max_left ..
  have hm : Modest H H' := (Modest.self h.nonneg).max (P.modest _ _)
  have ht (a i) : M.height (P.y a i) ≤ H' :=
    (h0 (a, i) (Finset.mem_univ _)).trans (le_max_right ..)
  refine minor_of_parameters h hh' hm
    ((hB.max (Limited.natCast d)).max (Limited.natCast s)) hL ?_
  intro n c D hn hbn hc hT hD hl ha
  obtain ⟨⟨hB', hd⟩, hs⟩ := (max_le_iff.mp hbn).imp_left max_le_iff.mp

  -- Encode the charts and their dlog matrices.
  let Y := bundle e' fun a => bundle e (P.y a)
  let η := bundle e' fun a => bundle e fun j => bundle e fun i =>
    ld (P.D j) (P.y a i)
  have hdet (a) : det d (η (idx M e' a)) = P.j a := by
    unfold η
    rw [bundle_apply, det_bundle]
    exact P.jacobian a

  -- Apply the estimate.
  refine he d s n c H' D (Nat.cast_pos.mpr Fintype.card_pos)
    (Nat.cast_pos.mpr Fintype.card_pos)
    (by rwa [M.ofNat_natCast]) (by rwa [M.ofNat_natCast])
    hn hc (h.nonneg.trans hh') hT (by rwa [M.ofNat_natCast])
    (bundle e x) (avoidance e h x (independent hx) ha D) ?_
    _ z _ ?_ hz (Rules.mono hden hB' hl)
    Y η ?_ ?_ ?_ g ?_
  · refine all_idx M e fun i => ?_
    rw [bundle_apply]
    exact ⟨hi _ _, ht _ _⟩
  · rw [det_bundle]
    exact det_diff_ne hx
  · refine all_idx M e' fun a => ?_
    rw [hdet]
    exact P.j_ne _
  · refine all_idx M e' fun a => all_idx M e fun i => ?_
    simp only [Y, bundle_apply]
    exact ⟨hi _ _, P.y_ne a i, ht a i⟩
  · refine all_idx M e' fun a => all_idx M e fun i => ?_
    simp only [Y, bundle_apply]
    refine ⟨_, Rules.mono (hnum (a, i)) hB' hl, all_idx M e (fun j => ?_)⟩
    simp only [η, bundle_apply, ld, mul_div_cancel₀ _ (P.y_ne a i),
      Derivation.leibniz, smul_eq_mul]
  · intro v
    obtain ⟨a, ha⟩ := hg v
    refine ⟨idx M e' a, idx_lt M e' a, ?_⟩
    simpa only [Y, hdet, bundle_apply, cost_bundle] using ha

theorem fullBound_integral (he : Estimate (T M)) (h : Unlimited H) :
    FullBound h True := by
  intro I A _ _ _ P hi g hg
  have : Nonempty A := ⟨P.base⟩
  cases isEmpty_or_nonempty I with
  | inl hempty =>
    -- In zero dimensions this is trivial.
    have g0 : g ≤ 0 := Cost.le_iff.mpr fun v => by
      obtain ⟨a, ha⟩ := hg v
      rw [← P.jacobian a, jac, Matrix.det_isEmpty, M.logAbs_one (K := .rat)] at ha
      exact ha.trans (sub_le_self _ ((Cost.nonneg_iff (M := M) (K := .rat)).mp (full_nonneg _) v))
    exact .of_nonpos h.nonneg (by simpa using M.mean_mono g0)
  | inr _ =>
    let z (a) := M.logAbs (P.j a) - full (P.y a)
    let f := Finset.univ.sup' Finset.univ_nonempty z
    apply (minor_integral he P (hi trivial) f ?_).of_le
    · apply M.mean_mono
      refine Cost.le_iff.mpr fun v => ?_
      obtain ⟨a, ha⟩ := hg v
      have ha' : g v ≤ z a v := by simpa [z] using ha
      exact ha'.trans (Cost.le_iff.mp (Finset.le_sup' z (Finset.mem_univ a)) v)
    · intro v
      simpa [f, z] using (Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun a => z a v)).imp (fun _ => And.right)

def fullBoundIntegral (hg : Jacobian.IntegerJacobianBound) : Event (fun M : ManySortedModel C =>
    ∀ [M.Basic] [M.NumberFieldTheory .rat] [AuxiliaryLaws M] {H : M.R} (h : Unlimited H), FullBound h True) := by
  event_upwards [estimate hg, rules, detLaws, towerLaws, fullLaws,
    packing .rat, packing vec, packing mat]
  intro M he hr hd ht hf hp₁ hp₂ hp₃ _ _ _ H h
  have : FullLaws M := hf
  intro I A _ _ _ P
  exact fullBound_integral he h P

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
