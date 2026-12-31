module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Supply
public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Arith.Common
public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Arith.NF
import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Arith.Assembly

/-!
# Enlarge the field to supply the rotor pair
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo

namespace Arith

open Module _root_.NumberField Filter Ports FRep

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {p : ℕ} [Fact p.Prime] {H : HilbRep (TimeGroup K)}

variable {E S D : Type} [Field E] [NumberField E]
  [Fintype D] [DecidableEq D]
  {σ : S ≃ (E →ₐ[ℚ] QpBar p)}
  {A : S → AbsGal ℚ →* Matrix D D (QpBar p)}
  {U : S → K → Matrix D D ℂ} {m : S → ℕ}
  {bad : Finset Nat.Primes} {r : ℕ}
  {ι : QpBar p ≃+* ℂ}

variable {E' S' : Type} [Field E'] [NumberField E']

/-- Enlarge an activated family by repeating coordinates along restriction. -/
private lemma enlarge_family
    (h : Family σ (Squadron.archEquiv σ ι) A U H m bad r)
    (σ' : S' ≃ (E' →ₐ[ℚ] QpBar p))
    (i : E →ₐ[ℚ] E') (j : S' → S)
    (e : ∀ t, (σ' t).comp i = σ (j t)) :
    Family σ' (Squadron.archEquiv σ' ι) (A ∘ j) (U ∘ j) H (m ∘ j) bad r := by
  let f (x : 𝓞 E) : 𝓞 E' := ⟨i x, IsIntegral.map i x.property⟩
  have eq (t : S') (x : 𝓞 E) : σ' t (f x) = σ (j t) x :=
    DFunLike.congr_fun (e t) _
  refine ⟨fun t => h.bright (j t), fun t => h.continuous (j t),
    ?_, h.pBad, fun q hq g hg t => h.unram q hq g hg (j t), ?_⟩
  · intro g u v
    refine Set.MapsTo.closure (f := fun y : S → QpBar p => y ∘ j) ?_
      (continuous_pi fun t => continuous_apply (j t)) (h.integral g u v)
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, funext fun t => eq _ _⟩
  · intro q hq n hn
    obtain ⟨a, ha⟩ := h.compat q hq n hn
    refine ⟨f ∘ a, ?_, ?_⟩
    · intro k y hy z hz hs t
      change _ = ι (σ' t (f (a k)))
      rw [eq]
      exact ha.arch k y hy z hz hs (j t)
    · intro k t
      change _ = σ' t (f (a k))
      rw [eq]
      exact ha.padic k (j t)

variable [PeriodRings] [LocalWDData]

lemma furnish [AnalyticOrders]
    (nf : NFGoal) (pp : PPGoal) (xp : XPGoal) (mk : MKGoal) :
    Supply := by
  classical
  rintro K _ _ _ _ H act p _ ι V geom ⟨E, S, D, _, _, _, _, _, _, σ, A, s, sq, hV⟩
  let m t := ((ofMatrix (A t)).ordL ι ∅).toNat
  have : Nonempty S := ⟨s⟩
  obtain ⟨U, bad, r, ht, h⟩ := sq.activate_arch act
  obtain ⟨E', _, _, i, t, F, _, n, _, c, ht', hF, hdeg, hc, hci, hne⟩ := nf (σ s) ι
  let j (t : E' →ₐ[ℚ] QpBar p) := σ.symm (t.comp i)
  have e := enlarge_family h (Equiv.refl _) i j (fun t => (σ.apply_symm_apply _).symm)
  have ej : j t = s := by simp [j, ht']
  let := Fintype.ofFinite (E' →ₐ[ℚ] QpBar p)
  refine assemble pp xp mk e t ?_ ?_ ?_ ?_ F c hF hdeg hci hne ?_
  · rw [hV.dim]
    exact (Module.finrank_eq_card_basis (ofMatrixBasis _)).symm
  · rw [Function.comp_apply, ej]
    exact hV
  · change _ = m (j t)
    rw [ej, (geom.normalization ι).iso hV]
  · rw [Function.comp_apply, ej]
    filter_upwards [ht s] with q hq
    intro y hy z hz k hk
    rw [hV.char]
    exact hq y hy z hz k hk
  · intro a
    simp [j, ht', hc]

end Arith

end OAI.NumberTheory.Langlands.BlochKato.TP.Solo
