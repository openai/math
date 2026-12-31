module

public import OAI.NumberTheory.Langlands.FRep.Delta
import OAI.NumberTheory.Langlands.FRep.FRepSimple

/-!
# Character descent using multiplicity-one and split restriction

Suppose simple representations of G over l have multiplicity-free restriction
to H (in the sense of a Hom bound). Suppose also we have a finite quotient Q of H,
through which the restriction of our given semisimple representation factors, and
the delta function on Q has been expressed via matrix coefficients rational over k.
Then for our representation, if its character lies over k, it descends.

We exhibit a nonzero descended summand, via translates of a coefficient. We get the
coefficient by convolving the character with one of the delta summands. On each
simple representation this works because a certain projector-like operator has rank
at most one, by multiplicity freeness.
-/

public section

namespace OAI.NumberTheory.Langlands.FRep

open Function

variable {k l : Type} [Field k] [Field l] {G H Q : Type} [Group G] [Group H] [Group Q]
  [Fintype Q] (r : H →* G) {π : H →* Q} {X Y : FRep l G}

private lemma rank_one {p : Module.End l X} (v : X) (h : ∀ x, ∃ c : l, c • v = p x) :
    X.HasCoefficient (fun g => LinearMap.trace l X (X.ρ g * p)) := by
  have : ∃ f : Module.Dual l X, ∀ x, f x • v = p x := by
    by_cases hv : v = 0
    · exact ⟨0, fun x => by obtain ⟨_, hx⟩ := h x; simp [← hx, hv]⟩
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one l hv
    exact ⟨f ∘ₗ p, fun x => by obtain ⟨_, hx⟩ := h x; simp [← hx, hf]⟩
  obtain ⟨f, hf⟩ := this
  refine ⟨v, f, fun g => ?_⟩
  have : X.ρ g * p = f.smulRight (X.ρ g v) :=
    LinearMap.ext fun x => by rw [Module.End.mul_apply, ← hf, map_smul]; rfl
  dsimp only
  rw [this, LinearMap.trace_smulRight]

private def Factors (π : H →* Q) (X : FRep l G) : Prop :=
  ∀ i j : H, π i = π j → X.ρ (r i) = X.ρ (r j)

omit [Fintype Q] in
private lemma Factors.sub (hx : Factors r π X) (e : Y.Embeds X) : Factors r π Y := by
  obtain ⟨f, hf⟩ := e
  intro i j h
  exact LinearMap.ext fun y => hf (by rw [f.isIntertwining, f.isIntertwining, hx i j h])

section
variable {q : Q → H} (hq : ∀ i, π (q i) = i)
  {a : Q → l} {S : FRep l Q} (ha : S.HasCoefficient a)

include hq ha

private lemma sum_coeff_simple (hm : (S.comp π).homDim (X.comp r) ≤ 1) (hx : Factors r π X) :
    X.HasCoefficient (fun g => ∑ i, a i⁻¹ * X.char (g * r (q i))) := by
  let p := ∑ i, a i⁻¹ • X.ρ (r (q i))
  have eq : (fun g => ∑ i, a i⁻¹ * X.char (g * r (q i))) =
      (fun g => LinearMap.trace l X (X.ρ g * p)) := by
    funext g
    simp [p, Finset.mul_sum, char]
  rw [eq]
  obtain ⟨v, L, ha⟩ := ha
  obtain ⟨f, hf⟩ := finrank_le_one_iff.mp hm
  apply rank_one (X := X) (f v)
  intro x
  let P : S →ₗ[l] X :=
    ∑ i, (L ∘ₗ S.ρ i⁻¹).smulRight (X.ρ (r (q i)) x)
  have hP (u : S) : P u = ∑ i, L (S.ρ i⁻¹ u) • X.ρ (r (q i)) x := by simp [P]
  have he (t : H) (u : S) : P (S.ρ (π t) u) = X.ρ (r t) (P u) := by
    rw [hP, hP, map_sum]
    symm
    apply Fintype.sum_equiv (Equiv.mulLeft (π t))
    intro i
    have he : X.ρ (r t) * X.ρ (r (q i)) = X.ρ (r (q (π t * i))) := by
      rw [← map_mul, ← map_mul]
      exact hx _ _ (by rw [map_mul, hq, hq])
    rw [Equiv.coe_mulLeft, map_smul, ← Module.End.mul_apply, he,
      ← Module.End.mul_apply (S.ρ _), ← map_mul]
    simp
  let g : (S.comp π).Hom (X.comp r) := Hom.mk' _ _ P he
  obtain ⟨c, hc⟩ := hf g
  refine ⟨c, ?_⟩
  change (c • f) v = _
  rw [hc]
  change P v = _
  simp [hP, ha, p]

private lemma sum_coeff (hm : ∀ Y : FRep l G, Y.Simple → (S.comp π).homDim (Y.comp r) ≤ 1)
    (hs : X.Semisimple) (hx : Factors r π X) :
    X.HasCoefficient (fun g => ∑ i, a i⁻¹ * X.char (g * r (q i))) := by
  refine hs.induction (P := fun X => Factors r π X →
    X.HasCoefficient (fun g => ∑ i, a i⁻¹ * X.char (g * r (q i)))) ?_ ?_ ?_ hx
  · intro _ _ e ih hy
    simpa [e.char] using (ih (Factors.sub r hy e.embeds)).iso e
  · intro _
    simp; exact HasCoefficient.zero _
  · intro X Y sx _ ih hxy
    have ex : X.Embeds (X.prod Y) := (ses_prod ..).embeds
    have ey : Y.Embeds (X.prod Y) := (ses_prod ..).embeds.trans (prod_comm ..).embeds
    have cx := sum_coeff_simple r hq ha (hm _ sx) (Factors.sub r hxy ex)
    have cy := ih (Factors.sub r hxy ey)
    convert cx.prod cy using 1
    ext
    simp [mul_add, Finset.sum_add_distrib]

end

omit [Fintype Q] in
lemma descend_of_delta [CharZero l]
    (hm : ∀ (Y : FRep l G) (S : FRep l H),
      Y.Simple → S.Simple → S.homDim (Y.comp r) ≤ 1)
    (σ : k →+* l) (hs : X.Semisimple)
    (hc : ∀ g, X.char g ∈ Set.range σ)
    [Finite Q] (hπ : Surjective π)
    (hx : π.ker ≤ (X.comp r).ρ.ker)
    (hd : DeltaExpansion σ Q) :
    ∃ Z : FRep k G, (Z.map σ).Iso X := by
  classical
  let := Fintype.ofFinite Q
  have hx : Factors r π X := fun i j h => by
    have e : X.ρ (r (i * j⁻¹)) = 1 := hx (show π (i * j⁻¹) = 1 by simp [h])
    calc
      X.ρ (r i) = X.ρ (r (i * j⁻¹)) * X.ρ (r j) := by rw [← map_mul, ← map_mul]; simp
      _ = _ := by rw [e, one_mul]
  choose q hq using fun t => hπ t
  apply descend_of_coefficient σ hs hc
  intro Y ey hpos hcy
  obtain ⟨I, _, f, hsimple, hr, h₁, h₀⟩ := hd
  let a := fun i g => ∑ t : Q, f i t⁻¹ * Y.char (g * r (q t))
  have hy := Factors.sub r hx ey
  have hn : ∑ i, a i 1 = (Y.dim : l) := by
    unfold a
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    rw [Finset.sum_eq_single (1 : Q)]
    · rw [inv_one, h₁, one_mul, one_mul, char, hy (q 1) 1 (by rw [hq, map_one]), map_one]
      exact char_one_group ..
    · intro t _ ht
      rw [h₀ _ (by simpa using ht), zero_mul]
    · simp
  have : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact hpos.ne (by simp [h] at hn; exact_mod_cast hn)
  obtain ⟨i, hi⟩ := this
  obtain ⟨S, hs', ha⟩ := hsimple i
  refine ⟨a i, sum_coeff r hq ha (fun Z hz => hm Z _ hz (hs'.comp_of_surjective hπ))
    (ey.semisimple hs) hy, hi, fun g => ?_⟩
  change a i g ∈ σ.range
  exact sum_mem (fun t _ => σ.range.mul_mem (hr i _) (hcy _))

end OAI.NumberTheory.Langlands.FRep
