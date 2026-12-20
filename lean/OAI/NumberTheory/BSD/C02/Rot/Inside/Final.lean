module

public import OAI.NumberTheory.BSD.C02.Rot.Exists
public import OAI.NumberTheory.BSD.C02.Rot.Inside.Spec

import OAI.NumberTheory.BSD.C02.Rot.Inside.Lines

/-! Obtaining final prices after extraction. -/

noncomputable section
namespace OAI.NumberTheory.BSD.C02.Rot.Inside

open HeckeWeil.T Transcendence.Tensor RankCircuits
open scoped Classical

private def asNA {K : Type} [Field K] {C : Tariff K} {p : Book Site K}
    (hp : Perfect rho C p) (hc : ¬ C.arch)
    (v : AbsoluteValue K ℝ) (hv : ∀ x, v x = C.abv x ^ C.lam)
    (hr : Invariant p) (pair : ∀ x y, p.rate {x,y} = rho x y) :
    NA v where
  W := p.rate
  price := hp.price hc v hv
  pair := pair
  val_shift := hp.val_shift hc v hv pair
  val_rot := hr

variable {F : NF} {h : Book Site F} {t : ℕ+}

private def cold (hg : Global rho h) (hr : Invariant h) : Cold F where
  toNA := asNA hg.perfect id _ (by simp [Tariff.cold]) hr hg.pair
  hom := hg.hom

private def hot (m : Market rho h Final t) (w : F.Pl) (i : m.Ω) : Hot w.1 t :=
  asNA (m.thermal (.inl w) i).perfect id (cpAV _ _) (fun _ => rfl)
    (m.extra _ i).1 (by
      intro x y
      rw [(m.extra (.inl w) i).2 x y (Or.inr id), Tariff.c_nonarch _ id, add_zero])

private def warm (m : Market rho h Final t) (σ : Arch F) (i : m.Ω) : Warm t where
  toBook := m.price (.inr σ) i
  perfect := (m.thermal (.inr σ) i).perfect
  val_rot := (m.extra (.inr σ) i).1
  pair x y := by
    simpa using! (m.extra (.inr σ) i).2 (loc x) (loc y) (Or.inl rfl)

private lemma pf (hg : Global rho h) (m : Market rho h Final t)
    {I : Type} [Finite I] (L : Layout Site I) (T : I → F) (hi : Integral T)
    (s : Finset F.Pl) :
    let D (v : Spot F) := m.mean.avg (fun i => (m.price v i).real L (v.emb ∘ T))
    ∑ w ∈ s, (h.real L T - D (.inl w)) ≤ ∑ σ : Arch F, (D (.inr σ) - h.real L T) := by
  let s' : Finset (Spot F) := s.disjSum Finset.univ
  have test : 0 ≤ ∑ v ∈ s', m.mean.avg (fun i => gap h v (m.price v i) L T) := by
    by_cases ht : T = 0
    · subst T
      have ez (v : Spot F) i : gap h v (m.price v i) L 0 = 0 := by
        rw [gap, show v.emb ∘ (0 : I → F) = 0 by ext; simp, hg.perfect.real_zero,
          (m.thermal v i).perfect.real_zero, sub_self]
      simp [ez]
    exact m.test (fun σ => by simp [s']) L ht hi
  dsimp only
  rw [← sub_nonneg, sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
  simp_rw [neg_sub]
  simpa only [gap, Mean.sub, Mean.const, s', Finset.sum_disjSum] using test

private def prices (hg : Global rho h) (hr : Invariant h)
    (m : ∀ t, Market rho h Final t) : PF F where
  cold := cold hg hr
  ζ t _ := (m t).Ω
  hot t := hot (m t)
  fin t _ := (m t).mean
  η t _ := (m t).Ω
  warm t := warm (m t)
  arch t _ := (m t).mean
  hot_dom L T t w i hi := ((m t).thermal (.inl w) i |>.dom L T).trans
    (add_le_of_nonpos_right (mass_nonpos id hi))
  warm_dom L T t σ i := by
    rw [← Tariff.mass]
    exact ((m t).thermal (.inr σ) i).dom L T
  pf L T hi t s := pf hg (m t) L T hi s

public theorem finish [Extracted] : InvariantPF where
  exists_pf F := by
    obtain ⟨h,hg,hr,hc⟩ := Extracted.prices F
    exact ⟨prices hg hr (fun t => (hc.market hg.perfect 0 t).some)⟩

end OAI.NumberTheory.BSD.C02.Rot.Inside
