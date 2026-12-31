module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Regularize
public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Stabilize
public import Mathlib.Order.Zorn

/-!
# Pregauge separation by stabilization, regularization and Zorn

The version here tracks a protected set and an element whose floor price
has the indicated power lower bounds in combination with each protected
element. This is convenient when solving an extension problem with a target.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

variable {R : Type} [CommSemiring R] [Preorder R]
  {g : R → ℝ}

private lemma chain_node (s : Set (R → ℝ)) (sub : ∀ u ∈ s, Leaner u g)
    (chain : IsChain (· ≥ ·) s) (e) (he : e ∈ s) :
    ∃ v, Leaner v g ∧ ∀ u ∈ s, v ≤ u := by
  let C (x : R) (r : ℝ) := ∃ u ∈ s, u x = r
  have nt : ∀ u ∈ s, Tariff u := fun u hu => (sub u hu).tariff
  have fork {u v} (hu : u ∈ s) (hv : v ∈ s) : ∃ w ∈ s, w ≤ u ∧ w ≤ v := by
    rcases chain.total hu hv with h | h
    · exact ⟨v,hv,h,le_rfl⟩
    · exact ⟨u,hu,le_rfl,h⟩
  have m : Menu C := {
    cover x := ⟨_, e, he, rfl⟩
    nn := by
      rintro x _ ⟨u,hu,rfl⟩
      exact (nt u hu).nn x
    mono := by
      rintro x y _ h ⟨u,hu,rfl⟩
      exact ⟨_, ⟨u,hu,rfl⟩, (nt u hu).mono h⟩
    zero := ⟨e,he,(nt e he).zero⟩
    one := ⟨e,he,(nt e he).one⟩
    unit := by
      rintro _ ⟨u,hu,rfl⟩
      exact (nt u hu).one.ge
    times := by
      rintro x y _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
      obtain ⟨w,hw,hwu,hwv⟩ := fork hu hv
      exact ⟨_, ⟨w,hw,rfl⟩, ((nt w hw).times ..).trans
        (mul_le_mul (hwu x) (hwv y) ((nt w hw).nn y) ((nt u hu).nn x))⟩
    plus := by
      rintro x y _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
      obtain ⟨w,hw,hwu,hwv⟩ := fork hu hv
      exact ⟨_, ⟨w,hw,rfl⟩, ((nt w hw).plus ..).trans (add_le_add (hwu x) (hwv y))⟩
  }
  have lower (u) (hu : u ∈ s) : floor C ≤ u :=
    fun _ => m.floor_le ⟨u,hu,rfl⟩
  refine ⟨_, ⟨m.tariff, (lower e he).trans (sub e he).le, ?_⟩, lower⟩
  rintro z c h x
  have ee := (nt e he).value ((sub e he).preserves h)
  apply le_antisymm
  · exact (m.tariff.times z x).trans (mul_le_mul_of_nonneg_right
        ((lower e he z).trans ee.le) (m.floor_nn x))
  apply m.le_floor
  rintro _ ⟨u,hu,rfl⟩
  rw [(sub u hu).preserves h x]
  exact mul_le_mul_of_nonneg_left (lower u hu x) (((nt e he).nn z).trans ee.le)

private lemma pin (hg : Tariff g) (cm : Compatible R) (p : R) :
    ∃ h, Leaner h g ∧ Exact h p (regularize g p) := by
  let y := regularize g p
  let K x r := ∃ n : ℕ, x = p^n ∧ r = y^n
  have k : Retained (regularize g) K := {
    one := ⟨0,by simp⟩
    join := by
      rintro _ _ _ _ ⟨m,rfl,rfl⟩ ⟨n,rfl,rfl⟩
      exact ⟨_, ⟨m+n,rfl,(pow_add ..).symm⟩, (pow_add ..).le⟩
    sharp := by
      rintro _ _ ⟨n,rfl,rfl⟩
      exact hg.reg_pow cm p n
  }
  have r := hg.reg_leaner cm
  exact ⟨_, (k.stab_leaner r.tariff cm).trans r,
    k.stab_exact r.tariff cm (show K p y from ⟨1,by simp⟩)⟩

theorem Tariff.character (hg : Tariff g) (cm : Compatible R) :
    ∃ h, Leaner h g ∧ ∀ x y, h (x*y) = h x * h y := by
  obtain ⟨h,min⟩ : ∃ h, Minimal (Leaner · g) h := by
    obtain ⟨h,_,min⟩ := zorn_le_nonempty₀ (α := OrderDual (R → ℝ)) {u | Leaner u g}
      (fun s sub => chain_node s (fun _ hu => sub hu)) g hg.refl
    exact ⟨h,min⟩
  refine ⟨h,min.1,fun x y => ?_⟩
  obtain ⟨f,u,e⟩ := pin min.1.tariff cm x
  obtain rfl := u.le.antisymm (min.2 (u.trans min.1) u.le)
  rw [e y, ← u.tariff.value e]

/-- Given a retention class and an element p with the indicated power bounds,
obtain a multiplicative dominated tariff preserving retained values and the
requested lower bound at p. -/
theorem Retained.separate {K : R → ℝ → Prop}
    (k : Retained g K) (hg : Tariff g) (cm : Compatible R)
    (p : R) (d : ℝ) (hd : 0 ≤ d)
    (hyp : ∀ n : ℕ, 0 < n → ∀ u a, K u a → d^n * a ≤ g (p^n * u)) :
    ∃ h, Leaner h g ∧ (∀ x y, h (x*y) = h x * h y) ∧
      (∀ u a, K u a → h u = a) ∧ d ≤ h p := by
  have s := k.stab_leaner hg cm
  obtain ⟨f,t,e⟩ := pin s.tariff cm p
  obtain ⟨h,u,mul⟩ := t.tariff.character cm
  refine ⟨h, (u.trans t).trans s, mul, fun x a hx => ?_, ?_⟩
  · exact u.tariff.value ((u.trans t).preserves (k.stab_exact hg cm hx))
  rw [u.tariff.value (u.preserves e)]
  exact (s.tariff.powers p).le_growth hd
    (fun n hn => k.stab_lower hg cm _ _ (hyp n hn))

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter
